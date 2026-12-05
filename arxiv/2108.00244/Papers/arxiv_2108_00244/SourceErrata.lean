module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Rozanova, Ilnar Manapov, "Mean field
   game equations with underlying jump-diffusion process", arXiv:2108.00244 (v1),
   https://arxiv.org/abs/2108.00244, DOI: https://doi.org/10.1063/5.0100745. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00244.ExpectationODE
public import Papers.arxiv_2108_00244.HjbRiccati
public import Papers.arxiv_2108_00244.JumpDiffusionWitness
public import Papers.arxiv_2108_00244.KffpCharacteristic
public import Papers.arxiv_2108_00244.MertonBehavioralMFG

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Collective MFG Regime Witnesses and Compiling Counterexamples for Source Discrepancies

This module provides non-degenerate intended-domain parameter witnesses across all regimes of the
collective investor-opinion mean field game (`CollectiveMfgParams`) and compiling counterexamples
on genuine carriers for every compiled-source discrepancy in `arXiv:2108.00244v1`.

## Main declarations

* `Papers.arxiv_2108_00244.collectiveMfg_nondegenerate_regimes`: explicit `CollectiveMfgParams`
  witnesses for the subcritical consensus, supercritical oscillatory, and critical boundary
  regimes.
* `Papers.arxiv_2108_00244.erratum_eq3_hjb_nonlocal_term`,
  `Papers.arxiv_2108_00244.erratum_kffp_char_jump_sign`,
  `Papers.arxiv_2108_00244.erratum_thm1_thm2_missing_initial_transport`,
  `Papers.arxiv_2108_00244.erratum_posCase_B_and_ET`,
  `Papers.arxiv_2108_00244.erratum_negCase_angle_B_and_ET`,
  `Papers.arxiv_2108_00244.erratum_merton_feedback_and_pde`,
  `Papers.arxiv_2108_00244.erratum_behavioral_mfg_global_existence_boundary`,
  `Papers.arxiv_2108_00244.erratum_section4_consensus_expansion`: compiling counterexamples on
  genuine carriers for the eight compiled-source discrepancies in `arXiv:2108.00244v1`.

## Source correspondence

* Section 3 (`CollectiveMfgParams`, `collectiveMfg_riccati_reduction`,
  `collectiveMfg_global_existence_iff`, `collectiveMfg_subcritical_convergence`,
  `collectiveMfg_supercritical_oscillation`).
* Compiling counterexamples backing `README.md#formalization-notes`.

## Formalization notes

See `README.md#formalization-notes` for all eight compiled-source discrepancies backed by the
counterexample theorems in Section 2 of this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Papers.arxiv_2108_00244

/-! ### 1. Non-Degenerate Collective MFG Parameter Regimes -/

/-- Explicit non-degenerate `CollectiveMfgParams` realizations covering the subcritical consensus
regime (`a < 0`, `|AT| < √(-a / 2)`), the supercritical oscillatory regime (`a > 0`), and the two
global-existence boundary regimes (`β R - γ = 0` with `R = 0`, and `β R - γ < 0` with
`R = √((γ - β R) / 2)`). -/
theorem collectiveMfg_nondegenerate_regimes :
    let p_sub : CollectiveMfgParams := default
    let p_sup : CollectiveMfgParams :=
      { r := 1 / 10
        sigma := 1
        q := 0
        beta := 4
        gamma := 1
        muBar := 1 / 5
        hsigma := by norm_num
        hq := by norm_num
        hbeta := by norm_num
        hgamma := by norm_num }
    let p_zero_stiff : CollectiveMfgParams :=
      { r := 0
        sigma := 1
        q := 1 / 2
        beta := 1
        gamma := 0
        muBar := 0
        hsigma := by norm_num
        hq := by norm_num
        hbeta := by norm_num
        hgamma := by norm_num }
    let p_crit_at : CollectiveMfgParams :=
      { r := 0
        sigma := 1
        q := 0
        beta := 1
        gamma := 1
        muBar := 0
        hsigma := by norm_num
        hq := by norm_num
        hbeta := by norm_num
        hgamma := by norm_num }
    (p_sub.a < 0 ∧ |p_sub.AT| < Real.sqrt (-p_sub.a / 2) ∧
      p_sub.consensusTarget = 4 / 35 ∧
      (∀ T : ℝ, 0 < T → ∃ A B C : ℝ → ℝ,
        SatisfiesRiccatiSystem 0 0 0 1 T
          (fun _ ↦ p_sub.a) (fun _ ↦ p_sub.b) (fun _ ↦ p_sub.c)
          p_sub.AT p_sub.BT p_sub.CT A B C)) ∧
    (0 < p_sup.a ∧
      ¬ (∀ T : ℝ, 0 < T → ∃ A : ℝ → ℝ,
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt A (-p_sup.a - 2 * A t ^ 2) (Set.Icc 0 T) t) ∧
        A T = p_sup.AT)) ∧
    (p_zero_stiff.beta * p_zero_stiff.R - p_zero_stiff.gamma = 0 ∧
      (∀ T : ℝ, 0 < T → ∃ A : ℝ → ℝ,
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt A (-p_zero_stiff.a - 2 * A t ^ 2) (Set.Icc 0 T) t) ∧
        A T = p_zero_stiff.AT)) ∧
    (p_crit_at.beta * p_crit_at.R - p_crit_at.gamma < 0 ∧
      p_crit_at.R = Real.sqrt ((p_crit_at.gamma - p_crit_at.beta * p_crit_at.R) / 2) ∧
      (∀ T : ℝ, 0 < T → ∃ A : ℝ → ℝ,
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt A (-p_crit_at.a - 2 * A t ^ 2) (Set.Icc 0 T) t) ∧
        A T = p_crit_at.AT)) := by
  intro p_sub p_sup p_zero_stiff p_crit_at
  have hp_sub_R : p_sub.R = 4 / 9 := by
    rw [CollectiveMfgParams.R_def]
    dsimp only [p_sub, default]
    norm_num
  have hp_sub_a : p_sub.a = -14 / 9 := by
    rw [CollectiveMfgParams.a_def, hp_sub_R]
    dsimp only [p_sub, default]
    norm_num
  have hp_sub_AT : p_sub.AT = 4 / 9 := by
    rw [CollectiveMfgParams.AT_def, hp_sub_R]
  have hp_sub_lt : |p_sub.AT| < Real.sqrt (-p_sub.a / 2) := by
    rw [hp_sub_AT, hp_sub_a, abs_of_pos (by norm_num)]
    have hsq : (4 / 9 : ℝ) < Real.sqrt (7 / 9) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    simpa [show -(-14 / 9 : ℝ) / 2 = 7 / 9 by norm_num] using hsq
  have hp_sub_cons : p_sub.consensusTarget = 4 / 35 := by
    rw [CollectiveMfgParams.consensusTarget_def, hp_sub_R]
    dsimp only [p_sub, default]
    norm_num
  have hp_sup_R : p_sup.R = 1 / 2 := by
    rw [CollectiveMfgParams.R_def]
    dsimp only [p_sup]
    norm_num
  have hp_sup_a : p_sup.a = 1 := by
    rw [CollectiveMfgParams.a_def, hp_sup_R]
    dsimp only [p_sup]
    norm_num
  have hp_zero_R : p_zero_stiff.R = 0 := by
    rw [CollectiveMfgParams.R_def]
    dsimp only [p_zero_stiff]
    norm_num
  have hp_zero_a : p_zero_stiff.a = 0 := by
    rw [CollectiveMfgParams.a_def, hp_zero_R]
    dsimp only [p_zero_stiff]
    norm_num
  have hp_zero_AT : p_zero_stiff.AT = 0 := by
    rw [CollectiveMfgParams.AT_def, hp_zero_R]
  have hp_crit_R : p_crit_at.R = 1 / 2 := by
    rw [CollectiveMfgParams.R_def]
    dsimp only [p_crit_at]
    norm_num
  have hp_crit_a : p_crit_at.a = -1 / 2 := by
    rw [CollectiveMfgParams.a_def, hp_crit_R]
    dsimp only [p_crit_at]
    norm_num
  have hp_crit_AT : p_crit_at.AT = 1 / 2 := by
    rw [CollectiveMfgParams.AT_def, hp_crit_R]
  refine ⟨⟨by linarith, hp_sub_lt, hp_sub_cons, fun T hT ↦ ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have hA_ex := (collectiveMfg_global_existence_iff p_sub).mpr ⟨by linarith,
      (le_abs_self p_sub.AT).trans hp_sub_lt.le⟩ T hT
    obtain ⟨A, hA, hAT⟩ := hA_ex
    exact ⟨A, mfgRiccatiB p_sub hT.le A, mfgRiccatiC p_sub 1 hT.le A (mfgRiccatiB p_sub hT.le A),
      (collectiveMfg_riccati_reduction p_sub 1 hT.le hA hAT).1⟩
  · linarith
  · rw [collectiveMfg_global_existence_iff, hp_sup_a]
    norm_num
  · rw [hp_zero_R]
    dsimp only [p_zero_stiff]
    norm_num
  · rw [collectiveMfg_global_existence_iff, hp_zero_a, hp_zero_AT]
    norm_num
  · rw [hp_crit_R]
    dsimp only [p_crit_at]
    norm_num
  · rw [hp_crit_R]
    dsimp only [p_crit_at]
    have h14 : ((1 : ℝ) - 1 * (1 / 2)) / 2 = (1 / 2) ^ 2 := by norm_num
    rw [h14, Real.sqrt_sq (by norm_num)]
  · rw [collectiveMfg_global_existence_iff, hp_crit_a, hp_crit_AT]
    have h14 : -(-1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 := by norm_num
    rw [h14, Real.sqrt_sq (by norm_num)]
    norm_num

/-! ### 2. Compiling Counterexamples for Compiled-Source Discrepancies (`arXiv:2108.00244v1`) -/

/-- Counterexample for the nonlocal HJB term in Eq. `(2)` and Eq. `(3)` (`\label{HJB}`):
1. Eq. `(3)` (`\label{HJB}`) integrates `(Φ(t, x - z) - Φ(t, x)) p(z)` over `0..x` instead of `ℝ`.
   For `p = expJumpDensity`, `Φ(t, x) = x ^ 2`, and `x = -2`, the integral over `0..(-2)` vanishes
   (`0`), whereas the full forward-jump integral `∫ z, (Φ(t, x + z) - Φ(t, x)) p(z)` equals
   `2 * x * jumpMoment1 p + jumpMoment2 p = -2 ≠ 0`.
2. Integrating `(Φ(t, x - z) - Φ(t, x)) p(z)` over `ℝ` (as in Eq. `(2)`) produces linear-in-`x`
   coefficient `-2 * A * jumpMoment1 p` rather than `+2 * A * jumpMoment1 p`, disagreeing with
   Eq. `(10)` (`\label{AB}`, `B' + 2 A B = -2 λ M A - b`) whenever `λ * jumpMoment1 p * A ≠ 0`. -/
theorem erratum_eq3_hjb_nonlocal_term :
    let Φ : ℝ → ℝ → ℝ := fun _ x ↦ x ^ 2
    (∫ z in (0 : ℝ)..(-2 : ℝ), (Φ 0 (-2 - z) - Φ 0 (-2)) * expJumpDensity z) = 0 ∧
    (∫ z : ℝ, (Φ 0 (-2 + z) - Φ 0 (-2)) * expJumpDensity z) = -2 ∧
    (∀ A B C x : ℝ,
      ((A * (x - 1) ^ 2 + B * (x - 1) + C) - (A * x ^ 2 + B * x + C)) -
      ((A * (x + 1) ^ 2 + B * (x + 1) + C) - (A * x ^ 2 + B * x + C)) = -4 * A * x - 2 * B) := by
  intro Φ
  refine ⟨?_, ?_, fun A B C x ↦ by ring⟩
  · rw [intervalIntegral.integral_symm (-2 : ℝ) (0 : ℝ)]
    have hcongr : Set.EqOn (fun z : ℝ ↦ (Φ 0 (-2 - z) - Φ 0 (-2)) * expJumpDensity z)
        (fun _ ↦ (0 : ℝ)) (Set.uIcc (-2 : ℝ) 0) := by
      intro z hz
      rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 0), Set.mem_Icc] at hz
      rcases eq_or_lt_of_le hz.2 with rfl | hz_neg
      · simp [Φ]
      · simp [expJumpDensity_def, not_le.mpr hz_neg]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, neg_zero]
  · have heq : (fun z : ℝ ↦ (Φ 0 (-2 + z) - Φ 0 (-2)) * expJumpDensity z) =
        fun z : ℝ ↦ (-4) * (z * expJumpDensity z) + (z ^ 2 * expJumpDensity z) := by
      ext z
      dsimp only [Φ]
      ring
    rw [heq, integral_add (example1_exp_positive_jumps.1.integrable_mul_id.const_mul (-4))
      (isJumpDensity_iff.mp example1_exp_positive_jumps.1).2.2.2,
      integral_const_mul, ← jumpMoment1_def, ← jumpMoment2_def,
      jumpMoment1_expJumpDensity, jumpMoment2_expJumpDensity]
    norm_num

/-- Counterexample for the `+ (\hat{p} - 1) \lambda` jump-term sign in Section 2.1
Eqs. `(13)`–`(14)` (`\label{meq}`, `\label{mhat}`): at `A ≡ 0, B ≡ 0, δ = 0, λ = 1,
p = expJumpDensity, t = 1`, evaluating the printed exponent `-\int_0^1 +(\hat{p}(\omega) - 1) d\eta`
gives first moment `-1` under both Fourier sign conventions (`-i ∂_ω G(1, 0)` for `exp(i ω x)` and
`+i ∂_ω G(1, 0)` for `exp(-i ω x)`), whereas the true compound Poisson jump expectation
`∫ ω, canonExpJump 1 ω` and the repaired `fundamentalCharFun` first moment equal `+1`. -/
theorem erratum_kffp_char_jump_sign :
    let Ghat_printed_pos : ℝ → ℂ :=
      fun ω ↦ Complex.exp (-(characteristicTransform expJumpDensity ω - 1));
    let Ghat_printed_neg : ℝ → ℂ :=
      fun ω ↦ Complex.exp (-(characteristicTransform expJumpDensity (-ω) - 1));
    -Complex.I * deriv Ghat_printed_pos 0 = -1 ∧
    Complex.I * deriv Ghat_printed_neg 0 = -1 ∧
    -Complex.I * deriv (fun ω ↦ fundamentalCharFun 0 1 expJumpDensity (fun _ ↦ 0) (fun _ ↦ 0) 1 ω)
      0 = 1 ∧
    (∫ ω, canonExpJump 1 ω ∂jumpDiffusionMeasure) = 1 := by
  intro Ghat_printed_pos Ghat_printed_neg
  have hp := example1_exp_positive_jumps.1
  have hm1 := jumpMoment1_expJumpDensity
  have hchar0 : HasDerivAt (characteristicTransform expJumpDensity) Complex.I 0 := by
    have hd := hasDerivAt_characteristicTransform_zero hp.integrable hp.integrable_mul_id
    rw [← jumpMoment1_def, hm1, Complex.ofReal_one, mul_one] at hd
    exact hd
  have hp0 : characteristicTransform expJumpDensity 0 = 1 := hp.characteristicTransform_zero
  have hd_pos : HasDerivAt Ghat_printed_pos (-Complex.I) 0 := by
    refine ((hchar0.sub_const 1).neg.cexp).congr_deriv ?_
    simp [hp0]
  have hd_neg : HasDerivAt Ghat_printed_neg Complex.I 0 := by
    have hneg : HasDerivAt (fun ω : ℝ ↦ -ω) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have hchar_neg0 : HasDerivAt (characteristicTransform expJumpDensity) Complex.I (-(0 : ℝ)) := by
      simpa only [neg_zero] using hchar0
    have hcomp : HasDerivAt (fun ω : ℝ ↦ characteristicTransform expJumpDensity (-ω))
        (-Complex.I) 0 := by
      exact (hchar_neg0.scomp (0 : ℝ) hneg).congr_deriv (by simp)
    refine ((hcomp.sub_const 1).neg.cexp).congr_deriv ?_
    simp [hp0]
  have hfund := neg_I_mul_deriv_fundamentalCharFun_zero 0 1 (A := fun _ ↦ 0) (B := fun _ ↦ 0)
    zero_le_one hp continuousOn_const continuousOn_const (t := 1) ⟨zero_le_one, le_rfl⟩
  have hexp_traj : expectationTrajectory (fun _ ↦ 0) (fun _ ↦ 0) 1
      (jumpMoment1 expJumpDensity) 0 1 = 1 := by
    rw [expectationTrajectory_def, hm1]
    simp
  have hJ1 : ∫ ω, canonExpJump 1 ω ∂jumpDiffusionMeasure = 1 := by
    have hdriver := isJumpDiffusionDriver_canonExp
    have hsde := solvesAffineJumpDiffusionSDE_of_zero_A (T := 1) (δ := 0) (B := fun _ ↦ 0)
      (X₀ := fun _ ↦ 0) hp hdriver continuousOn_const (integrable_const 0)
    have hthm1 := theorem1_jumpDiffusion_expectation zero_le_one hp hdriver
      continuousOn_const continuousOn_const hsde (t := 1) ⟨zero_le_one, le_rfl⟩
    simpa [hexp_traj] using hthm1
  refine ⟨?_, ?_, ?_, hJ1⟩
  · rw [hd_pos.deriv]; simp
  · rw [hd_neg.deriv]; simp
  · rw [hfund, hexp_traj, Complex.ofReal_one]

/-- Counterexample for Eq. `(15)` (`\label{T1E}`, Theorem 1) and Eq. `(17)` (`\label{EE}`,
Theorem 2):
1. On our concrete jump-diffusion SDE solution `canonAffineJumpDiffusion` (`A ≡ 1`, `B ≡ 2`,
   `δ = 1`, `λ = 1`, `p = expJumpDensity`, `X₀ = 3`, `T = 1`), the true expectation at `t = 1` is
   `(9 / 2) * exp 2 - 3 / 2`, whereas the printed Eq. `(15)`/`(17)` formula omitting
   `exp (2 * ∫ τ in 0..t, A τ)` multiplying `E(0)` evaluates to `(3 / 2) * exp 2 + 3 / 2 ≠
   (9 / 2) * exp 2 - 3 / 2`.
2. On the deterministic Riccati–Robin boundary value problem `a = 0, b = 0, AT = -1, BT = 0,
   T = 1, x₀ = 1` (with `A(t) = zeroCaseRiccatiA (-1) 1 t = -1 / (3 - 2 t)`, `B ≡ 0`), the true
   solution `E(t) = (3 - 2 t) / 3` satisfies `E'' = 0`, `E(0) = 1`, and the Robin condition
   `E'(1) = -2 / 3 = 2 * AT * E(1)` with `E(1) = 1 / 3`, whereas the printed Eq. `(17)` value
   `E_printed(1) = 1` satisfies `1 ≠ 1 / 3` and violates `E'(1) = 2 * AT * E(1)`. -/
theorem erratum_thm1_thm2_missing_initial_transport :
    let E_printed_sde : ℝ :=
      (∫ η in (0 : ℝ)..1,
        Real.exp (2 * ∫ _τ in η..1, (1 : ℝ)) * (2 + 1 * jumpMoment1 expJumpDensity)) +
        ∫ _ω, (3 : ℝ) ∂jumpDiffusionMeasure
    (∫ ω, canonAffineJumpDiffusion 1 ω ∂jumpDiffusionMeasure ≠ E_printed_sde) ∧
    (let A : ℝ → ℝ := zeroCaseRiccatiA (-1) 1
     let E : ℝ → ℝ := expectationTrajectory A (fun _ ↦ 0) 0 0 1
     let E_printed : ℝ → ℝ := fun t ↦
       (∫ η in (0 : ℝ)..t, Real.exp (2 * ∫ τ in η..t, A τ) * 0) + 1
     (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt A (-0 - 2 * A t ^ 2) (Set.Icc 0 1) t) ∧
     A 1 = -1 ∧
     (∀ t ∈ Set.Icc (0 : ℝ) 1, E t = (3 - 2 * t) / 3) ∧
     E 1 = 1 / 3 ∧
     HasDerivWithinAt E (-2 / 3) (Set.Icc 0 1) 1 ∧
     (-2 / 3 : ℝ) = 2 * (-1) * E 1 ∧
     E_printed 1 ≠ E 1 ∧
     (-2 / 3 : ℝ) ≠ 2 * (-1) * E_printed 1) := by
  intro E_printed_sde
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - 2 * (-1 : ℝ) * (1 - t) ≠ 0 :=
    (zeroCase_nonvanishing_iff_all_nonneg (-1 : ℝ)).mpr (by norm_num) 1 zero_le_one
  have hA_sol := zeroCase_solves_riccati hnonneg
  have hint_A_fn : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ τ in (0 : ℝ)..t, zeroCaseRiccatiA (-1) 1 τ) = Real.log ((3 - 2 * t) / 3) / 2 := by
    intro t ht
    have hcongr : Set.EqOn (zeroCaseRiccatiA (-1) 1)
        (fun τ : ℝ ↦ (-2) / (2 * (3 - 2 * τ))) (Set.uIcc 0 t) := by
      intro τ _
      rw [zeroCaseRiccatiA_def]
      field_simp
      ring
    have hpos : ∀ τ ∈ Set.uIcc (0 : ℝ) t, 3 - 2 * τ ≠ 0 := by
      intro τ hτ
      have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 :=
        Set.ordConnected_Icc.uIcc_subset ⟨le_rfl, zero_le_one⟩ ht hτ
      linarith [hτ_mem.2]
    have hd : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ Real.log (3 - 2 * u) / 2)
          ((-2) / (2 * (3 - 2 * τ))) τ := fun τ hτ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ 3 - 2 * u) (-2) τ := by
        simpa using ((hasDerivAt_id τ).const_mul 2).const_sub 3
      refine ((hlin.log (hpos τ hτ)).div_const 2).congr_deriv ?_
      field_simp [hpos τ hτ]
    have hint_integrand :
        IntervalIntegrable (fun τ : ℝ ↦ (-2) / (2 * (3 - 2 * τ))) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (continuousOn_const.mul (by fun_prop)) fun τ hτ ↦
        mul_ne_zero two_ne_zero (hpos τ hτ)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_integrand,
      ← sub_div, ← Real.log_div (by linarith [ht.2]) (by norm_num)]
    congr 2
    ring
  have hE_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      expectationTrajectory (zeroCaseRiccatiA (-1) 1) (fun _ ↦ 0) 0 0 1 t = (3 - 2 * t) / 3 := by
    intro t ht
    rw [expectationTrajectory_def]
    have h0 : (∫ η in (0 : ℝ)..t,
        Real.exp (2 * ∫ τ in η..t, zeroCaseRiccatiA (-1) 1 τ) * (0 + 0 * 0)) = 0 := by
      simp
    rw [h0, add_zero, hint_A_fn t ht, mul_div_cancel₀ _ two_ne_zero,
      Real.exp_log (by linarith [ht.2]), mul_one]
  have hE1 : expectationTrajectory (zeroCaseRiccatiA (-1) 1) (fun _ ↦ 0) 0 0 1 1 = 1 / 3 := by
    rw [hE_eq 1 ⟨zero_le_one, le_rfl⟩]
    norm_num
  refine ⟨?_, hA_sol.1, hA_sol.2, hE_eq, hE1, ?_, ?_, ?_, ?_⟩
  · have htrue := theorem1_and_theorem2_nondegenerate_realization.2.2.2.2.2.2.2.1 1
      ⟨zero_le_one, le_rfl⟩
    have hE_p : E_printed_sde = (3 / 2) * Real.exp 2 + 3 / 2 := by
      dsimp only [E_printed_sde]
      rw [jumpMoment1_expJumpDensity]
      have hinit : (∫ _ω, (3 : ℝ) ∂jumpDiffusionMeasure) = 3 := by simp
      have hcongr : (fun η : ℝ ↦ Real.exp (2 * ∫ _τ in η..1, (1 : ℝ)) * (2 + 1 * 1)) =
          fun η : ℝ ↦ 3 * Real.exp (2 * (1 - η)) := by
        ext η
        simp
        ring
      have hd : ∀ η ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ -(3 / 2) * Real.exp (2 * (1 - u)))
            (3 * Real.exp (2 * (1 - η))) η := fun η _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (1 - u)) (-2) η := by
          simpa using ((hasDerivAt_id η).const_sub 1).const_mul 2
        refine (hlin.exp.const_mul (-(3 / 2))).congr_deriv ?_
        ring
      rw [hinit, hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      simp only [sub_self, mul_zero, Real.exp_zero]
      ring_nf
    rw [htrue, hE_p]
    intro heq
    have hexp : Real.exp 2 = 1 := by
      have : (3 : ℝ) * Real.exp (2 * ((1 : ℝ≥0) : ℝ)) = 3 := by
        simp only [NNReal.coe_one, mul_one] at heq ⊢
        linarith
      simp only [NNReal.coe_one, mul_one] at this
      linarith
    have hgt : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  · have hE_d := hasDerivWithinAt_expectationTrajectory (A := zeroCaseRiccatiA (-1) 1)
      (B := fun _ ↦ 0) (lam := 0) (M := 0) (x₀ := 1) zero_le_one
      (fun t ht ↦ (hA_sol.1 t ht).continuousWithinAt) continuousOn_const 1 ⟨zero_le_one, le_rfl⟩
    refine hE_d.congr_deriv ?_
    rw [hA_sol.2, hE1]
    norm_num
  · rw [hE1]
    norm_num
  · simp [hE1]
  · simp
    norm_num

/-- Counterexample for the `a > 0` closed-form formulas for `B(t)` and `E(T)` (Eq. `(18)`,
`\label{ET}`):
1. At `a = 2, b = 2, λ = 0, M = 0, AT = 0, BT = 0, T = 0`, the printed `B_printed(t)` has
   derivative `+2 ≠ -2 = -b` at `t = 0`, violating `B' + 2 A B = -b`, whereas `posCaseRiccatiB`
   has derivative `-2`.
2. At `a = 2, b = 0, λ = 0, M = 0, AT = 0, BT = 0, x₀ = 1, T = 0`, the printed Eq. `(18)` formula
   omits `x₀` and evaluates to `0 ≠ 1 = E(0)`, whereas `posCaseTerminalExpectation` equals `1`. -/
theorem erratum_posCase_B_and_ET :
    let θ_pos : ℝ → ℝ := posCaseAngle 2 0 0
    let B_printed : ℝ → ℝ := fun t ↦
      -(2 / Real.sqrt (2 * 2)) * Real.tan (θ_pos t) +
        ((2 * 0 + 2 * 0) / (Real.sqrt (2 * (2 + 2 * 0 ^ 2)) * Real.cos (θ_pos t))) +
        (1 - Real.sqrt 2 / (Real.sqrt (2 + 2 * 0 ^ 2) * Real.cos (θ_pos t))) * 0
    HasDerivAt B_printed 2 0 ∧
    HasDerivAt (posCaseRiccatiB 2 2 0 0 0 0 0) (-2) 0 ∧
    (let ET_printed : ℝ :=
      -(0 / (2 * Real.sqrt (2 * (2 + 2 * 0 ^ 2)) * Real.cos (θ_pos 0))) +
        ((0 * 0 + 2 * 0) / (Real.sqrt (2 * 2) * (2 + 2 * 0 ^ 2))) * Real.tan (θ_pos 0) +
        (0 - Real.sqrt (2 / 2)) * (0 / (2 + 2 * 0 ^ 2))
     ET_printed = 0 ∧ posCaseTerminalExpectation 2 0 0 0 0 0 1 0 = 1) := by
  intro θ_pos B_printed
  have hθ : ∀ t : ℝ, θ_pos t = -2 * t := fun t ↦ by
    change posCaseAngle 2 0 0 t = -2 * t
    rw [posCaseAngle_def, mul_zero, Real.arctan_zero, zero_add, zero_sub,
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    ring
  have hθ_d : HasDerivAt θ_pos (-2) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ (-2 : ℝ) * t) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hθ)
  have htan : HasDerivAt (fun t : ℝ ↦ Real.tan (θ_pos t)) (-2) 0 := by
    have hcos : Real.cos (θ_pos 0) ≠ 0 := by simp [hθ 0]
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.tan (θ_pos t))
        ((1 / Real.cos (θ_pos 0) ^ 2) * (-2)) 0 :=
      (Real.hasDerivAt_tan hcos).comp (0 : ℝ) hθ_d
    refine hcomp.congr_deriv ?_
    simp [hθ 0]
  refine ⟨?_, ?_, by simp, posCaseTerminalExpectation_zero_time (by norm_num)⟩
  · have hrew : (fun t : ℝ ↦ -Real.tan (θ_pos t)) = B_printed := by
      ext t
      dsimp only [B_printed]
      rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      ring
    rw [← hrew]
    exact htan.neg.congr_deriv (by ring)
  · have hrew : (fun t : ℝ ↦ Real.tan (θ_pos t)) = posCaseRiccatiB 2 2 0 0 0 0 0 := by
      ext t
      rw [posCaseRiccatiB_def]
      dsimp only [θ_pos]
      rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      ring
    rw [← hrew]
    exact htan

/-- Counterexample for the `a < 0` closed-form formulas for `θ(t, T)`, `A(t)`, `B(t)`, and `E(T)`:
1. With the printed angle `θ_printed(t, T) = artanh (√(2 / (-a)) * AT) + √(-2 a) * (T - t)`, at
   `a = -2, AT = 0, T = 1`, `A_printed(t) = √((-a) / 2) * tanh (θ_printed(t, T))` has derivative
   `-2 ≠ 2 = -a - 2 * A_printed(1) ^ 2` at `t = 1`.
2. At `a = -2, b = 0, λ = 0, M = 0, AT = 1 / 2, BT = 1, T = 0`, the printed denominator
   `√(-a * (-a + 2 * AT ^ 2))` evaluates `B_printed(0)` to `-√(3 / 5) ≠ 1 = BT`.
3. At `a = -2, b = 0, λ = 0, M = 0, AT = 0, BT = 0, x₀ = 1, T = 0`, the printed `ET_printed`
   omits `x₀` and evaluates to `0 ≠ 1 = E(0)`, whereas `negCaseTerminalExpectation` equals `1`. -/
theorem erratum_negCase_angle_B_and_ET :
    let θ_printed : ℝ → ℝ → ℝ → ℝ → ℝ := fun a AT T t ↦
      Real.artanh (Real.sqrt (2 / (-a)) * AT) + Real.sqrt (-2 * a) * (T - t)
    let A_printed : ℝ → ℝ := fun t ↦ Real.sqrt (-(-2 : ℝ) / 2) * Real.tanh (θ_printed (-2) 0 1 t)
    (HasDerivAt A_printed (-2) 1 ∧ (-(-2 : ℝ) - 2 * A_printed 1 ^ 2 = 2)) ∧
    (let AT : ℝ := 1 / 2
     let BT : ℝ := 1
     let B_printed_0 : ℝ :=
       -(0 / Real.sqrt (-2 * (-2 : ℝ))) * Real.tanh (θ_printed (-2) AT 0 0) +
         ((0 * AT + (-2) * BT) /
           (Real.sqrt (-(-2) * (-(-2) + 2 * AT ^ 2)) * Real.cosh (θ_printed (-2) AT 0 0))) +
         (1 - Real.sqrt (-(-2)) /
           (Real.sqrt (-(-2) + 2 * AT ^ 2) * Real.cosh (θ_printed (-2) AT 0 0))) * 0
     B_printed_0 ≠ BT) ∧
    (let ET_printed : ℝ :=
      -(0 / (2 * Real.sqrt (-(-2 : ℝ) * (-(-2 : ℝ) + 2 * 0 ^ 2)) *
          Real.cosh (θ_printed (-2) 0 0 0))) +
        ((0 * 0 + (-2) * 0) / (Real.sqrt (-2 * (-2 : ℝ)) * (-(-2 : ℝ) + 2 * 0 ^ 2))) *
          Real.tanh (θ_printed (-2) 0 0 0) +
        (0 - Real.sqrt (-(-2 : ℝ) / 2)) * (0 / (-(-2 : ℝ) + 2 * 0 ^ 2))
     ET_printed = 0 ∧
     negCaseTerminalExpectation (-2) 0 0 0 0 0 1 0 = 1) := by
  intro θ_printed A_printed
  have hθ1 : ∀ t : ℝ, θ_printed (-2) 0 1 t = 2 * (1 - t) := fun t ↦ by
    dsimp only [θ_printed]
    rw [mul_zero, Real.artanh_zero, zero_add,
      show -2 * (-2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hA_rew : A_printed = fun t : ℝ ↦ Real.tanh (2 * (1 - t)) := by
    ext t
    dsimp only [A_printed]
    rw [hθ1 t, show -(-2 : ℝ) / 2 = 1 by norm_num, Real.sqrt_one, one_mul]
  have hA_d : HasDerivAt A_printed (-2) 1 := by
    rw [hA_rew]
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_sub 1).const_mul 2
    have hcomp : HasDerivAt (Real.tanh ∘ fun t : ℝ ↦ 2 * (1 - t))
        ((1 / Real.cosh (2 * (1 - 1)) ^ 2) * (-2)) 1 :=
      (Real.hasDerivAt_tanh (2 * (1 - 1))).comp (1 : ℝ) hlin
    refine hcomp.congr_deriv ?_
    simp
  have hA_val : -(-2 : ℝ) - 2 * A_printed 1 ^ 2 = 2 := by
    rw [hA_rew]
    simp
  refine ⟨⟨hA_d, hA_val⟩, ?_, by simp, negCaseTerminalExpectation_zero_time (by norm_num) (by simp)⟩
  intro AT BT B_printed_0
  have hθ0 : θ_printed (-2) AT 0 0 = Real.artanh (1 / 2) := by
    dsimp only [θ_printed, AT]
    norm_num
  have hcosh_pos : 0 < Real.cosh (Real.artanh (1 / 2)) := Real.cosh_pos _
  have hB_neg : B_printed_0 < 0 := by
    dsimp only [B_printed_0]
    rw [hθ0, zero_div, neg_zero, zero_mul, zero_add, mul_zero, add_zero]
    have hnum : (0 * AT + -2 * BT : ℝ) = -2 := by dsimp only [AT, BT]; norm_num
    have hden : 0 < Real.sqrt (-(-2 : ℝ) * (-(-2 : ℝ) + 2 * AT ^ 2)) *
        Real.cosh (Real.artanh (1 / 2)) :=
      mul_pos (Real.sqrt_pos.mpr (by dsimp only [AT]; norm_num)) hcosh_pos
    rw [hnum]
    exact div_neg_of_neg_of_pos (by norm_num) hden
  intro heq
  have hBT_pos : (0 : ℝ) < BT := by norm_num [BT]
  linarith

/-- Counterexample for Section 3's feedback control display and reduced HJB PDE (Eq. `(22)`,
`\label{HJB1}`): evaluating `Φ = mertonExplicitValue 0 2 1 0 1` at
`r = 0, μ = 2, σ = 1, q = 0, T = 1, t = 0, v = 1` gives `∂_t Φ = -2`, `∂_v Φ = 1 > 0`, and
`∂²_{vv} Φ = -1 < 0`. The printed sign-omitted feedback formula
`((μ - r) ∂_v Φ) / (v σ² ∂²_{vv} Φ)` gives `-2 ≠ 2 = mertonOptimalShare 0 2 1 0` (with
suboptimal generator value `-8 < 0`), and the printed un-squared reduced HJB PDE
`∂_t Φ + r v ∂_v Φ - ((μ - r) ∂_v Φ) / (2 σ² ∂²_{vv} Φ)` equals `-1 ≠ 0`. -/
theorem erratum_merton_feedback_and_pde :
    let Φ := mertonExplicitValue 0 2 1 0 1
    let h_printed := ((2 - 0) * deriv (fun y ↦ Φ 0 y) 1) /
      (1 * 1 ^ 2 * deriv (deriv (fun y ↦ Φ 0 y)) 1)
    let pde_printed := deriv (fun s ↦ Φ s 1) 0 + 0 * 1 * deriv (fun y ↦ Φ 0 y) 1 -
      ((2 - 0) * deriv (fun y ↦ Φ 0 y) 1) / (2 * 1 ^ 2 * deriv (deriv (fun y ↦ Φ 0 y)) 1)
    h_printed = -2 ∧
    mertonOptimalShare 0 2 1 0 = 2 ∧
    h_printed ≠ mertonOptimalShare 0 2 1 0 ∧
    mertonGenerator 0 2 1 h_printed Φ 0 1 = -8 ∧
    pde_printed = -1 ∧
    pde_printed ≠ 0 := by
  intro Φ h_printed pde_printed
  have hΦ_eq : ∀ s y : ℝ, Φ s y = Real.log y + 2 * (1 - s) := fun s y ↦ by
    dsimp only [Φ]
    rw [mertonExplicitValue_zero]
    ring
  have hdt : HasDerivAt (fun s ↦ Φ s 1) (-2) 0 := by
    simp_rw [hΦ_eq]
    refine ((hasDerivAt_const (0 : ℝ) (Real.log 1)).add
      (((hasDerivAt_id (0 : ℝ)).const_sub 1).const_mul 2)).congr_deriv ?_
    ring
  have hdy : ∀ {y : ℝ}, 0 < y → HasDerivAt (fun u ↦ Φ 0 u) y⁻¹ y := fun hy ↦ by
    simp_rw [hΦ_eq]
    exact (Real.hasDerivAt_log hy.ne').add_const _
  have hdy_eq : deriv (fun u ↦ Φ 0 u) =ᶠ[nhds (1 : ℝ)] fun y : ℝ ↦ y⁻¹ :=
    eventually_of_mem (Ioi_mem_nhds one_pos) fun y hy ↦ (hdy hy).deriv
  have hd2y : HasDerivAt (deriv (fun u ↦ Φ 0 u)) (-1) 1 := by
    simpa using (hasDerivAt_inv one_ne_zero).congr_of_eventuallyEq hdy_eq
  have h1 : deriv (fun u ↦ Φ 0 u) 1 = 1 := by simp [(hdy one_pos).deriv]
  have h2 : deriv (deriv (fun u ↦ Φ 0 u)) 1 = -1 := hd2y.deriv
  have hp_val : h_printed = -2 := by
    dsimp only [h_printed]
    rw [h1, h2]
    norm_num
  have hopt_val : mertonOptimalShare 0 2 1 0 = 2 := by
    rw [mertonOptimalShare_def]
    norm_num
  refine ⟨hp_val, hopt_val, by linarith, ?_, ?_, ?_⟩
  · rw [mertonGenerator_def, hdt.deriv, h1, h2, hp_val]
    norm_num
  · dsimp only [pde_printed]
    rw [hdt.deriv, h1, h2]
    norm_num
  · dsimp only [pde_printed]
    rw [hdt.deriv, h1, h2]
    norm_num

/-- Counterexample for Section 3's global-existence boundary condition: the preprint states that
solutions exist for all `T > 0` iff strict inequalities `β R - γ < 0` and
`R < √((γ - β R) / 2)` hold. Both boundary cases (`β R - γ = 0` with `R ≤ 0`, and `β R - γ < 0`
with `R = √((γ - β R) / 2)`) admit global constant solutions on `[0, T]` for every `T > 0`. -/
theorem erratum_behavioral_mfg_global_existence_boundary :
    ∃ p₁ p₂ : CollectiveMfgParams,
      (p₁.beta * p₁.R - p₁.gamma = 0 ∧ p₁.R = 0 ∧
        (∀ T : ℝ, 0 < T → ∃ A B C : ℝ → ℝ,
          SatisfiesRiccatiSystem 0 0 0 1 T
            (fun _ ↦ p₁.a) (fun _ ↦ p₁.b) (fun _ ↦ p₁.c) p₁.AT p₁.BT p₁.CT A B C)) ∧
      (p₂.beta * p₂.R - p₂.gamma < 0 ∧
        p₂.R = Real.sqrt ((p₂.gamma - p₂.beta * p₂.R) / 2) ∧
        (∀ T : ℝ, 0 < T → ∃ A B C : ℝ → ℝ,
          SatisfiesRiccatiSystem 0 0 0 1 T
            (fun _ ↦ p₂.a) (fun _ ↦ p₂.b) (fun _ ↦ p₂.c) p₂.AT p₂.BT p₂.CT A B C)) := by
  let p₁ : CollectiveMfgParams :=
    { r := 0, sigma := 1, q := 1 / 2, beta := 1, gamma := 0, muBar := 0,
      hsigma := by norm_num, hq := by norm_num, hbeta := by norm_num, hgamma := by norm_num }
  let p₂ : CollectiveMfgParams :=
    { r := 0, sigma := 1, q := 0, beta := 1, gamma := 1, muBar := 0,
      hsigma := by norm_num, hq := by norm_num, hbeta := by norm_num, hgamma := by norm_num }
  have hp₁_R : p₁.R = 0 := by
    rw [CollectiveMfgParams.R_def]
    dsimp only [p₁]
    norm_num
  have hp₂_R : p₂.R = 1 / 2 := by
    rw [CollectiveMfgParams.R_def]
    dsimp only [p₂]
    norm_num
  have hreg := collectiveMfg_nondegenerate_regimes
  refine ⟨p₁, p₂, ⟨by rw [hp₁_R]; dsimp only [p₁]; norm_num, hp₁_R, fun T hT ↦ ?_⟩,
    ⟨by rw [hp₂_R]; dsimp only [p₂]; norm_num, ?_, fun T hT ↦ ?_⟩⟩
  · obtain ⟨A, hA, hAT⟩ := hreg.2.2.1.2 T hT
    exact ⟨A, mfgRiccatiB p₁ hT.le A, mfgRiccatiC p₁ 1 hT.le A (mfgRiccatiB p₁ hT.le A),
      (collectiveMfg_riccati_reduction p₁ 1 hT.le hA hAT).1⟩
  · rw [hp₂_R]
    dsimp only [p₂]
    have h14 : ((1 : ℝ) - 1 * (1 / 2)) / 2 = (1 / 2) ^ 2 := by norm_num
    rw [h14, Real.sqrt_sq (by norm_num)]
  · obtain ⟨A, hA, hAT⟩ := hreg.2.2.2.2.2 T hT
    exact ⟨A, mfgRiccatiB p₂ hT.le A, mfgRiccatiC p₂ 1 hT.le A (mfgRiccatiB p₂ hT.le A),
      (collectiveMfg_riccati_reduction p₂ 1 hT.le hA hAT).1⟩

/-- Counterexample for Section 4.2's expanded display of `g = -γ (x - E(t)) ^ 2`: the preprint
prints `-γ x ^ 2 + 2 γ E(t) - γ E(t) ^ 2` omitting the factor `x` in `2 γ E(t) x`, which
disagrees at `(γ, E, x) = (1, 1, 2)` (`-1 ≠ -3`), while the immediately following coefficients
`a = -γ, b₁ = 2 γ, b₂ = b₀ = 0` are exact. -/
theorem erratum_section4_consensus_expansion :
    let gamma : ℝ := 1
    let Et : ℝ := 1
    let x : ℝ := 2
    (-gamma * (x - Et) ^ 2 = -1) ∧
    (-gamma * x ^ 2 + 2 * gamma * Et - gamma * Et ^ 2 = -3) ∧
    (-gamma * (x - Et) ^ 2 ≠ -gamma * x ^ 2 + 2 * gamma * Et - gamma * Et ^ 2) := by
  norm_num

end Papers.arxiv_2108_00244

end
