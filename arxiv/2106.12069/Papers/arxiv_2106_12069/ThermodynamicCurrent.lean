/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junaid Majeed Bhat, Gaëtan Cane, Cédric
   Bernardin, Abhishek Dhar, "Heat Transport in an Ordered Harmonic Chain in Presence of a
   Uniform Magnetic Field", arXiv:2106.12069, https://arxiv.org/abs/2106.12069, DOI:
   https://doi.org/10.1007/s10955-021-02848-5. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_12069.TemperatureProfile
public import Papers.arxiv_2106_12069.ThermoLimit

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# End-to-End Thermodynamic Heat Current, Limit Commutativity, and Non-Vacuity Witnesses

End-to-end convergence of the finite-chain Ornstein–Uhlenbeck nonequilibrium steady-state (NESS)
heat current to the thermodynamic Landauer formulas `\eqref{currth}` and `\eqref{currthf}`,
positivity of both finite-chain and thermodynamic heat currents for `T_R < T_L`, commutativity of
the zero-field `B → 0` and thermodynamic `N → ∞` limits (reproducing the
Rieder–Lebowitz–Lieb–Nakazawa–Roy–Dhar laws), trigonometric phase-amplitude identity and erratum
witnesses, and intended-domain non-vacuity witnesses across uniform and non-uniform chains under
standard Lean axioms.

## Main declarations

- `tendsto_steadyHeatCurrent`, `tendsto_steadyHeatCurrent_fixed_band_integrals`,
  `tendsto_steadyHeatCurrent_fixed_band_integrals_unit`,
  `tendsto_steadyHeatCurrent_free_band_integrals`,
  `tendsto_steadyHeatCurrent_free_band_integrals_unit`,
  `tendsto_steadyHeatCurrent_free_closed_form`.
- `steadyHeatCurrent_pos_of_lt`, `thermoHeatCurrent_pos`.
- `tendsto_steadyHeatCurrent_zero_B_fixed_rll`, `tendsto_steadyHeatCurrent_zero_B_free_rll`,
  `steadyHeatCurrent_limit_B_zero_commute`, `steadyHeatCurrent_limit_B_zero_commute_fixed`,
  `steadyHeatCurrent_limit_B_zero_commute_free`.
- `norm_sq_trig_combo_phase_form`, `phaseParam_asWritten_counterexample`,
  `uniform_fixed_ne_free_recurF_counterexample`.
- `table1_uniform_chain_witness`, `odd_uniform_profile_midpoint_witness`,
  `nonuniform_chain_full_pipeline_witness`.

## Source correspondence

`ordered_JStatPV7.tex` (`arXiv:2106.12069`):
- `\label{sec:size_current}` (Section 4, `\eqref{currth}`, `\eqref{currthf}`, Table 1, Fig.
  `\ref{curmag}`, and lines 546–556, 650–653): convergence `J_N → J_∞`, `B → 0` / `N → ∞` limit
  commutativity, and RLL zero-field current formulas.
- `\label{sec:concl}` (Section 5, lines 654–656): summary of NEGF two-Green's-function current,
  band-separated thermodynamic limit, and small-`ω` asymptotics.

## Formalization Notes

- Phase-amplitude relations (Section 4, line 555 of `ordered_JStatPV7.tex`): the source writes
  `R^\pm(q) \cos(\varphi^\pm(q))` on the left-hand side of both relations for the expansion of
  `1 + R^\pm(q) \sin(2 q N + \varphi^\pm(q))` and writes `|α|^2 - |β|^2` instead of
  `|β|^2 - |α|^2` in the coefficient of `\cos(2 q N)`. `norm_sq_trig_combo_phase_form` gives the
  exact trigonometric identity and `phaseParam_asWritten_counterexample` refutes both the
  duplicate `\cos` equality and the sign at `m = k = e = γ = 1, B = 2, q = π/2`.
- Fixed vs. free label slip (Section 4, line 513 of `ordered_JStatPV7.tex`): under the
  subsubsection "Fixed boundary conditions", the prose refers to `f_ℓ^±` "for free boundary
  conditions" before stating `\eqref{eq:fl}` for `c_ℓ = 2`;
  `uniform_fixed_ne_free_recurF_counterexample` witnesses that the fixed and free recurrences
  genuinely differ at `N = 2`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2106_12069

/-! ### 1. End-to-End Thermodynamic Limit of Steady-State Heat Current -/

/-- End-to-end thermodynamic limit `J_N → J_∞` for uniform charged harmonic chains under both
fixed and free boundary conditions, combining the NESS Plancherel–NEGF integral formula with
oscillatory transmission convergence. -/
theorem tendsto_steadyHeatCurrent {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (bc : ChainBoundary) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m k e γ B bc).steadyHeatCurrent T_L T_R)
      atTop (𝓝 (thermoHeatCurrent m k e γ B bc T_L T_R)) := by
  have hLim := (tendsto_integral_transmissionCoeff hm hk hγ e B bc).const_mul (T_L - T_R)
  rw [← thermoHeatCurrent_def] at hLim
  refine hLim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  symm
  exact steadyHeatCurrent_eq_integral_transmissionCoeff
    (MagneticChain.uniform N m k e γ B bc) hN hm hk hγ hTL hTR

/-- Fixed-boundary thermodynamic limit `\eqref{currth}` expressing `\lim_{N → ∞} J_N` as the sum
of the two phonon-band frequency integrals for general positive `m, k, γ`. -/
theorem tendsto_steadyHeatCurrent_fixed_band_integrals {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e B : ℝ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m k e γ B .fixed).steadyHeatCurrent T_L T_R)
      atTop
      (𝓝 ((T_L - T_R) * (γ / Real.pi) *
        ((∫ ω in (bandFreq m k e B true 0)..(bandFreq m k e B true Real.pi),
            k * ω * Real.sin (bandWavenumber m k e B true ω) / (k ^ 2 + γ ^ 2 * ω ^ 2)) +
          (∫ ω in (bandFreq m k e B false 0)..(bandFreq m k e B false Real.pi),
            k * ω * Real.sin (bandWavenumber m k e B false ω) / (k ^ 2 + γ ^ 2 * ω ^ 2))))) := by
  rw [← thermoHeatCurrent_fixed_eq_band_integrals hm hk hγ.le e B T_L T_R]
  exact tendsto_steadyHeatCurrent hm hk hγ e B .fixed hTL hTR

/-- Unit-coupling (`k = 1, e = 1`) fixed-boundary thermodynamic limit matching `\eqref{currth}`
verbatim. -/
theorem tendsto_steadyHeatCurrent_fixed_band_integrals_unit {m γ : ℝ} (hm : 0 < m) (hγ : 0 < γ)
    (B : ℝ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m 1 1 γ B .fixed).steadyHeatCurrent T_L T_R)
      atTop
      (𝓝 ((T_L - T_R) * (γ / Real.pi) *
        ((∫ ω in (bandFreq m 1 1 B true 0)..(bandFreq m 1 1 B true Real.pi),
            ω * Real.sin (bandWavenumber m 1 1 B true ω) / (1 + γ ^ 2 * ω ^ 2)) +
          (∫ ω in (bandFreq m 1 1 B false 0)..(bandFreq m 1 1 B false Real.pi),
            ω * Real.sin (bandWavenumber m 1 1 B false ω) / (1 + γ ^ 2 * ω ^ 2))))) := by
  rw [← thermoHeatCurrent_fixed_eq_band_integrals_unit hm hγ.le B T_L T_R]
  exact tendsto_steadyHeatCurrent hm one_pos hγ 1 B .fixed hTL hTR

/-- Free-boundary thermodynamic limit `\eqref{currthf}` expressing `\lim_{N → ∞} J_N` as the sum
of the two phonon-band frequency integrals for general positive `m, k, γ`. -/
theorem tendsto_steadyHeatCurrent_free_band_integrals {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e B : ℝ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m k e γ B .free).steadyHeatCurrent T_L T_R)
      atTop
      (𝓝 ((T_L - T_R) * (γ / Real.pi) *
        ((∫ ω in (bandFreq m k e B true 0)..(bandFreq m k e B true Real.pi),
            Real.sin (bandWavenumber m k e B true ω) / (-(e * B) + (γ ^ 2 / k + m) * ω)) +
          (∫ ω in (bandFreq m k e B false 0)..(bandFreq m k e B false Real.pi),
            Real.sin (bandWavenumber m k e B false ω) / (e * B + (γ ^ 2 / k + m) * ω))))) := by
  rw [← thermoHeatCurrent_free_eq_band_integrals hm hk hγ.le e B T_L T_R]
  exact tendsto_steadyHeatCurrent hm hk hγ e B .free hTL hTR

/-- Unit-coupling (`k = 1, e = 1`) free-boundary thermodynamic limit matching `\eqref{currthf}`
verbatim. -/
theorem tendsto_steadyHeatCurrent_free_band_integrals_unit {m γ : ℝ} (hm : 0 < m) (hγ : 0 < γ)
    (B : ℝ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m 1 1 γ B .free).steadyHeatCurrent T_L T_R)
      atTop
      (𝓝 ((T_L - T_R) * (γ / Real.pi) *
        ((∫ ω in (bandFreq m 1 1 B true 0)..(bandFreq m 1 1 B true Real.pi),
            Real.sin (bandWavenumber m 1 1 B true ω) / (-B + (γ ^ 2 + m) * ω)) +
          (∫ ω in (bandFreq m 1 1 B false 0)..(bandFreq m 1 1 B false Real.pi),
            Real.sin (bandWavenumber m 1 1 B false ω) / (B + (γ ^ 2 + m) * ω))))) := by
  rw [← thermoHeatCurrent_free_eq_band_integrals_unit hm hγ.le B T_L T_R]
  exact tendsto_steadyHeatCurrent hm one_pos hγ 1 B .free hTL hTR

/-- Free-boundary closed-form thermodynamic limit of `steadyHeatCurrent` for arbitrary `B`. -/
theorem tendsto_steadyHeatCurrent_free_closed_form {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e B : ℝ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    let a : ℝ := 1 + (γ * e * B) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2)
    Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m k e γ B .free).steadyHeatCurrent T_L T_R)
      atTop (𝓝 ((T_L - T_R) * (k * γ / (γ ^ 2 + m * k)) * (a - Real.sqrt (a ^ 2 - 1)))) := by
  intro a
  have h := thermoHeatCurrent_free_closed_form hm hk hγ e B T_L T_R
  dsimp only at h
  rw [← h]
  exact tendsto_steadyHeatCurrent hm hk hγ e B .free hTL hTR

/-- Strict positivity of the finite-chain steady-state heat current `C.steadyHeatCurrent T_L T_R`
when `T_R < T_L` for any (possibly non-uniform) chain `C` with `0 < C.N, C.m, C.k, C.γ`. -/
theorem steadyHeatCurrent_pos_of_lt (C : MagneticChain) (hN : 0 < C.N) (hm : 0 < C.m)
    (hk : 0 < C.k) (hγ : 0 < C.γ) {T_L T_R : ℝ} (hTR : 0 ≤ T_R) (hT : T_R < T_L) :
    0 < C.steadyHeatCurrent T_L T_R := by
  have hTL : 0 ≤ T_L := hTR.trans hT.le
  rw [steadyHeatCurrent_eq_integral_transmissionCoeff C hN hm hk hγ hTL hTR]
  refine mul_pos (sub_pos.mpr hT) ?_
  let g : ℝ → ℝ := fun ω ↦ (C.γ ^ 2 / Real.pi) * ω ^ 2 *
    (‖C.charDenom ω true C.N‖⁻¹ ^ 2 + ‖C.charDenom ω false C.N‖⁻¹ ^ 2)
  have hcont : ContinuousOn g (Set.Icc 1 2) := by
    have hnz : ∀ s : Bool, ∀ ω ∈ Set.Icc (1 : ℝ) 2, ‖C.charDenom ω s C.N‖ ≠ 0 := fun s ω hω ↦
      norm_ne_zero_iff.mpr (charDenom_ne_zero_of_ne_zero C ω hN hk.ne' hγ.ne'
        (by linarith [hω.1]) s)
    refine ContinuousOn.mul (continuous_const.mul (continuous_pow 2)).continuousOn ?_
    exact (((continuous_charDenom C true C.N).continuousOn.norm.inv₀ (hnz true)).pow 2).add
      (((continuous_charDenom C false C.N).continuousOn.norm.inv₀ (hnz false)).pow 2)
  have hpos_g : ∀ ω ∈ Set.Icc (1 : ℝ) 2, 0 < g ω := fun ω hω ↦ by
    have hne : C.charDenom ω true C.N ≠ 0 :=
      charDenom_ne_zero_of_ne_zero C ω hN hk.ne' hγ.ne' (by linarith [hω.1]) true
    have h1 : 0 < ‖C.charDenom ω true C.N‖⁻¹ ^ 2 :=
      sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne))
    have h2 : 0 ≤ ‖C.charDenom ω false C.N‖⁻¹ ^ 2 := by positivity
    have hωpos : 0 < ω := by linarith [hω.1]
    have hc : 0 < C.γ ^ 2 / Real.pi := div_pos (sq_pos_of_pos hγ) Real.pi_pos
    exact mul_pos (mul_pos hc (sq_pos_of_pos hωpos)) (add_pos_of_pos_of_nonneg h1 h2)
  have hint_pos : 0 < ∫ ω in (1 : ℝ)..2, g ω :=
    intervalIntegral.integral_pos (by norm_num) hcont
      (fun ω hω ↦ (hpos_g ω (Set.Ioc_subset_Icc_self hω)).le)
      ⟨1, ⟨le_rfl, by norm_num⟩, hpos_g 1 ⟨le_rfl, by norm_num⟩⟩
  have hIoc_pos : 0 < ∫ ω in Set.Ioc (1 : ℝ) 2, C.transmissionCoeff ω := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    refine lt_of_lt_of_eq hint_pos (intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      fun ω hω ↦ ?_)
    have hωne : ω ≠ 0 := by linarith [hω.1]
    rw [transmissionCoeff_eq_charDenom_of_ne_zero C ω hN hk.ne' hγ.ne' hωne]
  have hle : ∫ ω in Set.Ioc (1 : ℝ) 2, C.transmissionCoeff ω ≤ ∫ ω : ℝ, C.transmissionCoeff ω :=
    MeasureTheory.setIntegral_le_integral (integrable_transmissionCoeff_general C hm hk hγ)
      (Filter.Eventually.of_forall C.transmissionCoeff_nonneg)
  exact lt_of_lt_of_le hIoc_pos hle

/-- Strict positivity of the thermodynamic heat current `thermoHeatCurrent m k e γ B bc T_L T_R`
whenever `0 < m`, `0 < k`, `0 < γ`, and `T_R < T_L`. -/
theorem thermoHeatCurrent_pos {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e B : ℝ) (bc : ChainBoundary) {T_L T_R : ℝ} (hT : T_R < T_L) :
    0 < thermoHeatCurrent m k e γ B bc T_L T_R := by
  cases bc with
  | fixed =>
    rw [thermoHeatCurrent_fixed_eq_combined_q_integral hm hk hγ.le e B T_L T_R]
    refine mul_pos (mul_pos (sub_pos.mpr hT) (by positivity)) ?_
    let A : ℝ → ℝ := fun q ↦ k ^ 2 + 2 * γ ^ 2 * k * (1 - Real.cos q) / m
    have hA_pos (q : ℝ) : 0 < A q := by
      have h1 : 0 ≤ 2 * γ ^ 2 * k * (1 - Real.cos q) / m :=
        div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one q))) hm.le
      dsimp only [A]; linarith [sq_pos_of_pos hk]
    have hA_cont : Continuous A := by dsimp [A]; fun_prop
    let F : ℝ → ℝ := fun q ↦ Real.sin q ^ 2 * A q / (A q ^ 2 + (k * γ * e * B / m) ^ 2)
    have hF_cont : Continuous F := ((Real.continuous_sin.pow 2).mul hA_cont).div
      ((hA_cont.pow 2).add continuous_const) fun q ↦
      ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hA_pos q)) (sq_nonneg _))
    exact intervalIntegral.integral_pos Real.pi_pos hF_cont.continuousOn
      (fun q _ ↦ div_nonneg (mul_nonneg (sq_nonneg _) (hA_pos q).le) (by positivity))
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
        rw [Real.sin_pi_div_two, one_pow, one_mul]
        exact div_pos (hA_pos _) (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hA_pos _))
          (sq_nonneg _))⟩
  | free =>
    have h := thermoHeatCurrent_free_closed_form hm hk hγ e B T_L T_R
    rw [h]
    set a : ℝ := 1 + (γ * e * B) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2)
    have ha1 : 1 ≤ a := by
      dsimp only [a]; linarith [show 0 ≤ (γ * e * B) ^ 2 / (2 * (γ ^ 2 + m * k) ^ 2) by positivity]
    have hpos_factor : 0 < a - Real.sqrt (a ^ 2 - 1) := by
      have hprod : (a - Real.sqrt (a ^ 2 - 1)) * (a + Real.sqrt (a ^ 2 - 1)) = 1 := by
        linear_combination -(Real.sq_sqrt (by nlinarith : 0 ≤ a ^ 2 - 1))
      have hsum_pos : 0 < a + Real.sqrt (a ^ 2 - 1) := by linarith [Real.sqrt_nonneg (a ^ 2 - 1)]
      exact pos_of_mul_pos_left (hprod.symm ▸ zero_lt_one) hsum_pos.le
    exact mul_pos (mul_pos (sub_pos.mpr hT) (by positivity)) hpos_factor

/-! ### 2. Commutativity of `B → 0` and `N → ∞` Limits (RLL Formulas) -/

/-- Zero-field (`B = 0`) fixed-BC thermodynamic limit reproducing the Rieder–Lebowitz–Lieb–
Nakazawa–Roy–Dhar closed form. -/
theorem tendsto_steadyHeatCurrent_zero_B_fixed_rll {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e : ℝ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m k e γ 0 .fixed).steadyHeatCurrent T_L T_R)
      atTop (𝓝 ((T_L - T_R) *
        (2 * k * γ / (2 * γ ^ 2 + m * k + Real.sqrt (m * k * (m * k + 4 * γ ^ 2)))))) := by
  rw [← thermoHeatCurrent_fixed_zero_B hm hk hγ e T_L T_R]
  exact tendsto_steadyHeatCurrent hm hk hγ e 0 .fixed hTL hTR

/-- Zero-field (`B = 0`) free-BC thermodynamic limit reproducing the Rieder–Lebowitz–Lieb
closed form `(T_L - T_R) * k * γ / (m * k + γ^2)`. -/
theorem tendsto_steadyHeatCurrent_zero_B_free_rll {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e : ℝ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m k e γ 0 .free).steadyHeatCurrent T_L T_R)
      atTop (𝓝 ((T_L - T_R) * (k * γ / (m * k + γ ^ 2)))) := by
  rw [← thermoHeatCurrent_free_zero_B hm hk hγ.le e T_L T_R]
  exact tendsto_steadyHeatCurrent hm hk hγ e 0 .free hTL hTR

/-- Commutativity of the zero-field `B → 0` and thermodynamic `N → ∞` limits for arbitrary
boundary condition `bc`: taking `B → 0` first and `N → ∞` second yields the same limit
`thermoHeatCurrent m k e γ 0 bc T_L T_R` as taking `N → ∞` first and `B → 0` second. -/
theorem steadyHeatCurrent_limit_B_zero_commute {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k) (hγ : 0 < γ)
    (e : ℝ) (bc : ChainBoundary) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    (∀ N ≥ 1,
      Tendsto (fun B : ℝ ↦ (MagneticChain.uniform N m k e γ B bc).steadyHeatCurrent T_L T_R)
        (𝓝 0) (𝓝 ((MagneticChain.uniform N m k e γ 0 bc).steadyHeatCurrent T_L T_R))) ∧
    Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m k e γ 0 bc).steadyHeatCurrent T_L T_R)
      atTop (𝓝 (thermoHeatCurrent m k e γ 0 bc T_L T_R)) ∧
    (∀ B : ℝ,
      Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m k e γ B bc).steadyHeatCurrent T_L T_R)
        atTop (𝓝 (thermoHeatCurrent m k e γ B bc T_L T_R))) ∧
    Tendsto (fun B : ℝ ↦ thermoHeatCurrent m k e γ B bc T_L T_R)
      (𝓝 0) (𝓝 (thermoHeatCurrent m k e γ 0 bc T_L T_R)) := by
  refine ⟨fun N hN ↦ ?_, tendsto_steadyHeatCurrent hm hk hγ e 0 bc hTL hTR,
    fun B ↦ tendsto_steadyHeatCurrent hm hk hγ e B bc hTL hTR,
    tendsto_thermoHeatCurrent_nhds_zero hm hk hγ.le e bc T_L T_R⟩
  exact (continuous_steadyHeatCurrent_uniform N hN hm hk hγ bc T_L T_R).continuousAt

/-- Fixed-boundary specialization of `B → 0` / `N → ∞` limit commutativity identifying the common
iterated limit with the RLL closed form. -/
theorem steadyHeatCurrent_limit_B_zero_commute_fixed {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e : ℝ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    let J_0 : ℝ :=
      (T_L - T_R) *
        (2 * k * γ / (2 * γ ^ 2 + m * k + Real.sqrt (m * k * (m * k + 4 * γ ^ 2))))
    Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m k e γ 0 .fixed).steadyHeatCurrent T_L T_R)
      atTop (𝓝 J_0) ∧
    Tendsto (fun B : ℝ ↦ thermoHeatCurrent m k e γ B .fixed T_L T_R) (𝓝 0) (𝓝 J_0) := by
  intro J_0
  have h := steadyHeatCurrent_limit_B_zero_commute hm hk hγ e .fixed hTL hTR
  rw [thermoHeatCurrent_fixed_zero_B hm hk hγ e T_L T_R] at h
  exact ⟨h.2.1, h.2.2.2⟩

/-- Free-boundary specialization of `B → 0` / `N → ∞` limit commutativity identifying the common
iterated limit with `(T_L - T_R) * k * γ / (m * k + γ^2)`. -/
theorem steadyHeatCurrent_limit_B_zero_commute_free {m k γ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hγ : 0 < γ) (e : ℝ) {T_L T_R : ℝ} (hTL : 0 ≤ T_L) (hTR : 0 ≤ T_R) :
    let J_0 : ℝ := (T_L - T_R) * (k * γ / (m * k + γ ^ 2))
    Tendsto (fun N : ℕ ↦ (MagneticChain.uniform N m k e γ 0 .free).steadyHeatCurrent T_L T_R)
      atTop (𝓝 J_0) ∧
    Tendsto (fun B : ℝ ↦ thermoHeatCurrent m k e γ B .free T_L T_R) (𝓝 0) (𝓝 J_0) := by
  intro J_0
  have h := steadyHeatCurrent_limit_B_zero_commute hm hk hγ e .free hTL hTR
  rw [thermoHeatCurrent_free_zero_B hm hk hγ.le e T_L T_R] at h
  exact ⟨h.2.1, h.2.2.2⟩

/-! ### 3. Phase-Amplitude Form and Line-555 / Line-513 Erratum Witnesses -/

/-- Exact phase-amplitude decomposition of `‖α * sin θ + β * cos θ‖²` for `‖α‖² + ‖β‖² ≠ 0`:
if `R * cos φ = 2 * Re(α * conj β) / (‖α‖² + ‖β‖²)` and
`R * sin φ = (‖β‖² - ‖α‖²) / (‖α‖² + ‖β‖²)`, then
`‖α * sin θ + β * cos θ‖² = ((‖α‖² + ‖β‖²) / 2) * (1 + R * sin (2 * θ + φ))`. -/
theorem norm_sq_trig_combo_phase_form {α β : ℂ} (hne : ‖α‖ ^ 2 + ‖β‖ ^ 2 ≠ 0)
    {R φ : ℝ}
    (hcos : R * Real.cos φ = 2 * (α * starRingEnd ℂ β).re / (‖α‖ ^ 2 + ‖β‖ ^ 2))
    (hsin : R * Real.sin φ = (‖β‖ ^ 2 - ‖α‖ ^ 2) / (‖α‖ ^ 2 + ‖β‖ ^ 2)) (θ : ℝ) :
    ‖α * Real.sin θ + β * Real.cos θ‖ ^ 2 =
      ((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2) * (1 + R * Real.sin (2 * θ + φ)) := by
  have hExp : ‖α * Real.sin θ + β * Real.cos θ‖ ^ 2 =
      ‖α‖ ^ 2 * Real.sin θ ^ 2 + 2 * (α * starRingEnd ℂ β).re * Real.sin θ * Real.cos θ +
        ‖β‖ ^ 2 * Real.cos θ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hSin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hCos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [two_mul, Real.cos_add, sq, sq]
  rw [hExp, Real.sin_add,
    show R * (Real.sin (2 * θ) * Real.cos φ + Real.cos (2 * θ) * Real.sin φ) =
      (R * Real.cos φ) * Real.sin (2 * θ) + (R * Real.sin φ) * Real.cos (2 * θ) by ring,
    hcos, hsin, hSin2, hCos2]
  field_simp [hne]
  rw [show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
  ring

/-- Counterexample refuting line 555 of `ordered_JStatPV7.tex` on the positive-parameter chain
`m = k = e = γ = 1, B = 2` at `q = π / 2` along the lower branch `s = false`:
1. The two printed formulas written both with `R^-(q) cos(φ^-(q))` are unequal.
2. Even after replacing the second `\cos` by `\sin` while keeping the printed numerator
   `|α|² - |β|²`, substituting `1 + R * sin(2 * θ + φ)` at `θ = π` disagrees with
   `2 * |α * sin θ + β * cos θ|² / (|α|² + |β|²)`. -/
theorem phaseParam_asWritten_counterexample :
    let α : ℂ := fixedAlpha 1 1 1 1 2 false (Real.pi / 2)
    let β : ℂ := fixedBeta 1 1 1 1 2 false (Real.pi / 2)
    (2 * (α * starRingEnd ℂ β).re / (‖α‖ ^ 2 + ‖β‖ ^ 2) ≠
      (‖α‖ ^ 2 - ‖β‖ ^ 2) / (‖α‖ ^ 2 + ‖β‖ ^ 2)) ∧
    ∀ R φ : ℝ,
      R * Real.cos φ = 2 * (α * starRingEnd ℂ β).re / (‖α‖ ^ 2 + ‖β‖ ^ 2) →
      R * Real.sin φ = (‖α‖ ^ 2 - ‖β‖ ^ 2) / (‖α‖ ^ 2 + ‖β‖ ^ 2) →
      ((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2) * (1 + R * Real.sin (2 * Real.pi + φ)) ≠
        ‖α * Real.sin Real.pi + β * Real.cos Real.pi‖ ^ 2 := by
  intro α β
  set ω : ℝ := bandFreq 1 1 1 2 false (Real.pi / 2)
  have hω_pos : 0 < ω :=
    bandFreq_pos one_pos one_pos 1 2 false ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hω_lt1 : ω < 1 := by
    have h12 : Real.sqrt ((1 * 2) ^ 2 + 8 * 1 * 1 * (1 - 0)) = 2 * Real.sqrt 3 := by
      rw [show (1 * 2 : ℝ) ^ 2 + 8 * 1 * 1 * (1 - 0) = 2 ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    have : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [ω]
    rw [bandFreq_false, Real.cos_pi_div_two, h12]
    linarith
  have hα : α = (2 * ω : ℝ) * Complex.I := by
    dsimp only [α, ω]
    rw [fixedAlpha_def, Real.cos_pi_div_two]
    push_cast
    ring
  have hβ : β = ((1 + ω ^ 2 : ℝ) : ℂ) := by
    dsimp only [β, ω]
    rw [fixedBeta_def, Real.sin_pi_div_two]
    push_cast
    ring
  have hnα : ‖α‖ = 2 * ω := by
    rw [hα, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hnβ : ‖β‖ = 1 + ω ^ 2 := by
    rw [hβ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hRe : (α * starRingEnd ℂ β).re = 0 := by
    rw [hα, hβ]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hsum_pos : 0 < ‖α‖ ^ 2 + ‖β‖ ^ 2 := by rw [hnβ]; positivity
  have hdiff_neg : ‖α‖ ^ 2 - ‖β‖ ^ 2 < 0 := by
    rw [hnα, hnβ]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hω_lt1)]
  refine ⟨?_, fun R φ hcos hsin hBad ↦ ?_⟩
  · rw [hRe, mul_zero, zero_div]
    exact (div_neg_of_neg_of_pos hdiff_neg hsum_pos).ne'
  · have hsin_pi : Real.sin (2 * Real.pi + φ) = Real.sin φ := by
      rw [add_comm, Real.sin_add_two_pi]
    rw [hsin_pi, show R * Real.sin φ = (‖α‖ ^ 2 - ‖β‖ ^ 2) / (‖α‖ ^ 2 + ‖β‖ ^ 2) from hsin,
      Real.sin_pi, Real.cos_pi, Complex.ofReal_zero, mul_zero, zero_add, Complex.ofReal_neg,
      Complex.ofReal_one, mul_neg, mul_one, norm_neg] at hBad
    have hEq : ((‖α‖ ^ 2 + ‖β‖ ^ 2) / 2) *
        (1 + (‖α‖ ^ 2 - ‖β‖ ^ 2) / (‖α‖ ^ 2 + ‖β‖ ^ 2)) = ‖α‖ ^ 2 := by
      field_simp [hsum_pos.ne']
      ring
    rw [hEq] at hBad
    linarith

/-- Witness at `N = 2, m = k = e = γ = B = 1, ω = 1, s = true` showing fixed and free boundary
conditions produce distinct `f_N^s` polynomials (documenting the line-513 wording slip inside the
fixed-BC subsection of `ordered_JStatPV7.tex`). -/
theorem uniform_fixed_ne_free_recurF_counterexample :
    (MagneticChain.uniform 2 1 1 1 1 1 .fixed).recurF 1 true 2 ≠
      (MagneticChain.uniform 2 1 1 1 1 1 .free).recurF 1 true 2 := by
  have hFixed : (MagneticChain.uniform 2 1 1 1 1 1 .fixed).recurF 1 true 2 = 3 := by
    rw [uniform_fixed_recurF_eq_chebyshevU 2 1 one_ne_zero 1 1 1 1 true le_rfl]
    simp [halfBulkTrace_true, Polynomial.Chebyshev.U_two]
    norm_num
  have hFree : (MagneticChain.uniform 2 1 1 1 1 1 .free).recurF 1 true 2 = 0 := by
    have ha (n : ℕ) (hn : n < 2) :
        (MagneticChain.uniform 2 1 1 1 1 1 .free).aCoeff 1 n = 0 := by
      rw [MagneticChain.aCoeff_lt _ 1 hn]
      simp only [MagneticChain.uniform_m, MagneticChain.uniform_k, MagneticChain.uniform_bc,
        one_pow, mul_one, div_one, boundaryCoeff_free]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h0 | rfl
      · have hn0 : n = 0 := by omega
        subst hn0; norm_num
      · norm_num
    have hb (n : ℕ) (hn : n < 2) :
        (MagneticChain.uniform 2 1 1 1 1 1 .free).bCoeff 1 n = 1 := by
      rw [MagneticChain.bCoeff_lt _ 1 hn]; simp
    rw [MagneticChain.recurF_succ_succ, MagneticChain.recurF_one, MagneticChain.recurF_zero,
      ha 0 (by decide), ha 1 (by decide), hb 0 (by decide), hb 1 (by decide)]
    norm_num
  rw [hFixed, hFree]
  norm_num

/-! ### 4. Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness on the Table 1 parameters of `ordered_JStatPV7.tex`
(`m = k = e = 1, γ = 1 / 5, T_L = 1, T_R = 0`, `(N, B) ∈ {(10, 1), (20, 1), (10, 2), (20, 2)}`,
and both `.fixed` and `.free` boundary conditions), verifying joint satisfaction of Hurwitz
stability, spatial current conservation, strict positivity, strict magnetic-field decrease between
`B = 1` and `B = 2`, spectral overlap at `B = 1` vs. spectral gap at `B = 2`, and `J_N → J_∞`. -/
theorem table1_uniform_chain_witness (N : ℕ) (hN : N = 10 ∨ N = 20) (bc : ChainBoundary)
    (B : ℝ) (hB : B = 1 ∨ B = 2) :
    let C := MagneticChain.uniform N 1 1 1 (1 / 5) B bc
    C.driftMatrix.IsHurwitzStable ∧
    0 < C.steadyHeatCurrent 1 0 ∧
    C.steadyHeatCurrent 1 0 = C.steadyRightHeatFlux 1 0 ∧
    (∀ p : Fin (N - 1), C.bondHeatCurrent 1 0 p = C.steadyHeatCurrent 1 0) ∧
    (B = 1 → (Set.Icc (bandFreq 1 1 1 B false 0) (bandFreq 1 1 1 B false Real.pi) ∩
      Set.Icc (bandFreq 1 1 1 B true 0) (bandFreq 1 1 1 B true Real.pi)).Nonempty) ∧
    (B = 2 → Disjoint (Set.Icc (bandFreq 1 1 1 B false 0) (bandFreq 1 1 1 B false Real.pi))
      (Set.Icc (bandFreq 1 1 1 B true 0) (bandFreq 1 1 1 B true Real.pi))) ∧
    thermoHeatCurrent 1 1 1 (1 / 5) 2 bc 1 0 < thermoHeatCurrent 1 1 1 (1 / 5) 1 bc 1 0 ∧
    Tendsto (fun n : ℕ ↦ (MagneticChain.uniform n 1 1 1 (1 / 5) B bc).steadyHeatCurrent 1 0)
      atTop (𝓝 (thermoHeatCurrent 1 1 1 (1 / 5) B bc 1 0)) := by
  have hN2 : 2 ≤ N := by rcases hN with rfl | rfl <;> norm_num
  have hNpos : 0 < N := by omega
  have hγ : (0 : ℝ) < 1 / 5 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (MagneticChain.uniform N 1 1 1 (1 / 5) B bc).isHurwitzStable_driftMatrix
      hNpos one_pos one_pos hγ
  · exact steadyHeatCurrent_pos_of_lt _ hNpos one_pos one_pos hγ le_rfl zero_lt_one
  · exact (MagneticChain.uniform N 1 1 1 (1 / 5) B bc).steadyHeatCurrent_eq_steadyRightHeatFlux
      hNpos one_pos one_pos hγ zero_le_one le_rfl
  · intro p
    exact (MagneticChain.uniform N 1 1 1 (1 / 5) B bc).bondHeatCurrent_eq_steadyHeatCurrent
      hN2 one_pos one_pos hγ zero_le_one le_rfl p
  · rintro rfl
    rw [nonempty_inter_band_Icc_iff one_pos one_pos]
    norm_num
  · rintro rfl
    rw [disjoint_band_Icc_iff one_pos one_pos]
    norm_num
  · exact strictAntiOn_thermoHeatCurrent one_pos one_pos one_ne_zero hγ zero_lt_one bc
      (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (by norm_num)
  · exact tendsto_steadyHeatCurrent one_pos one_pos hγ 1 B bc zero_le_one le_rfl

/-- Odd-length uniform chain witness (`N = 3, m = k = e = 1, γ = 1 / 2, B = 1, T_L = 7 / 2,
T_R = 3 / 2`) verifying the exact midpoint temperature `T_1 = (T_L + T_R) / 2 = 5 / 2` and
spatial reflection antisymmetry around `5 / 2`. -/
theorem odd_uniform_profile_midpoint_witness (bc : ChainBoundary) :
    let C := MagneticChain.uniform 3 1 1 1 (1 / 2) 1 bc
    C.lambdaProfile ⟨1, by dsimp [C]; omega⟩ = 1 / 2 ∧
    (C.m / 2) * C.siteMeanSqVel (7 / 2) (3 / 2) ⟨1, by dsimp [C]; omega⟩ = 5 / 2 ∧
    C.lambdaProfile ⟨2, by dsimp [C]; omega⟩ = 1 - C.lambdaProfile ⟨0, by dsimp [C]; omega⟩ := by
  intro C
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have hMid : C.lambdaProfile ⟨1, by dsimp [C]; omega⟩ = 1 / 2 :=
    lambdaProfile_uniform_midpoint 3 (e := 1) 1 bc one_pos one_pos hγ ⟨1, by decide⟩ rfl
  have hTemp := half_m_siteMeanSqVel_eq_lambdaProfile C (show 0 < C.N by dsimp [C]; omega)
    one_pos one_pos hγ (by norm_num : (0 : ℝ) ≤ 7 / 2) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    ⟨1, by dsimp [C]; omega⟩
  rw [hMid] at hTemp
  have hRev := lambdaProfile_uniform_rev 3 (e := 1) 1 bc one_pos one_pos hγ ⟨0, by decide⟩
  exact ⟨hMid, by linarith, hRev⟩

/-- Intended-domain witness on a genuinely non-uniform (`B = ![1, 2, 0]`) 3-site harmonic chain,
verifying Hurwitz stability, NESS Lyapunov uniqueness, spatial bond-current conservation,
Landauer–NEGF spectral integral, positive steady-state heat current, and convex-combination
temperature profile simultaneously. -/
theorem nonuniform_chain_full_pipeline_witness (bc : ChainBoundary) :
    let C : MagneticChain := ⟨3, 1, 1, 1, 1, ![1, 2, 0], bc⟩
    C.driftMatrix.IsHurwitzStable ∧
    0 < C.steadyHeatCurrent 2 1 ∧
    C.steadyHeatCurrent 2 1 = C.steadyRightHeatFlux 2 1 ∧
    (∀ p : Fin 2, C.bondHeatCurrent 2 1 p = C.steadyHeatCurrent 2 1) ∧
    C.steadyHeatCurrent 2 1 = (2 - 1) * ∫ ω : ℝ, C.transmissionCoeff ω ∧
    (∀ l : Fin 3, (C.m / 2) * C.siteMeanSqVel 2 1 l =
      2 * C.lambdaProfile l + 1 * (1 - C.lambdaProfile l) ∧
      0 ≤ C.lambdaProfile l ∧ C.lambdaProfile l ≤ 1) := by
  intro C
  refine ⟨C.isHurwitzStable_driftMatrix (by dsimp [C]; omega) one_pos one_pos one_pos,
    steadyHeatCurrent_pos_of_lt C (by dsimp [C]; omega) one_pos one_pos one_pos zero_le_one
      (by norm_num),
    C.steadyHeatCurrent_eq_steadyRightHeatFlux (by dsimp [C]; omega) one_pos one_pos one_pos
      (by norm_num) zero_le_one,
    fun p ↦ C.bondHeatCurrent_eq_steadyHeatCurrent (by dsimp [C]; omega) one_pos one_pos one_pos
      (by norm_num) zero_le_one p,
    steadyHeatCurrent_eq_integral_transmissionCoeff C (by dsimp [C]; omega) one_pos one_pos one_pos
      (by norm_num) zero_le_one,
    fun l ↦ ⟨half_m_siteMeanSqVel_eq_lambdaProfile C (by dsimp [C]; omega) one_pos one_pos one_pos
        (by norm_num) zero_le_one l,
      lambdaProfile_nonneg C one_pos one_pos l,
      lambdaProfile_le_one C one_pos one_pos one_pos l⟩⟩

end Papers.arxiv_2106_12069
