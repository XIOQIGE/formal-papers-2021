module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Qingqing Wu, Chau Yuen,
   "Scalable Channel Estimation and Reflection Optimization for Reconfigurable Intelligent
   Surface-Enhanced OFDM Systems", arXiv:2110.12799 (v1), https://arxiv.org/abs/2110.12799.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2110_12799.ChannelEstimation
public import Papers.arxiv_2110_12799.ErgodicRateAsymptotics
public import Papers.arxiv_2110_12799.ErgodicRateBounds
public import Papers.arxiv_2110_12799.PowerAndReflectionOpt
public import Papers.arxiv_2110_12799.SystemModel

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.HasLaw

/-!
# Intended-Domain Non-Vacuity Witnesses and Source-Errata Counterexamples

This module provides:

1. **Non-degenerate intended-domain joint witnesses** inhabiting the deterministic and stochastic
   hypotheses of all headline theorems across `SystemModel`, `ChannelEstimation`,
   `PowerAndReflectionOpt`, `ErgodicRateBounds`, and `ErgodicRateAsymptotics` on genuine RIS-OFDM
   systems with $N = 4$ subcarriers, $L_d = 2$, $L_u = 2$, $L_v = 2$ ($L_r = 3$), $M = 2$ RIS
   reflecting elements, and $Q = 2$ training slots, together with genuine `Measure.pi` product
   probability spaces for i.i.d. proper complex Gaussian Rician channels and i.i.d. uniform random
   RIS phase shifts on $(0, 2\pi]$.
2. **Compiling counterexamples backing `## Formalization Notes` in
   `Papers/arxiv_2110_12799/README.md`** on genuine intended-domain RIS-OFDM channels and proper
   complex Gaussian product probability spaces satisfying all standing assumptions of
   `arXiv:2110.12799v1`:
   * **Erratum 1 (Eq. (9) `` multi-tap water-filling vs. Parseval–Jensen bound,
     `bare_jrnl_comsoc.tex:111-115`)**: on a frequency-selective 2-subcarrier, 2-tap RIS-OFDM
     channel obeying every standing assumption (`N = 2`, `N_CP = 2 ≥ L_r`, `L_d = 2`, `L_u = 2`,
     `L_v = 1`, `L_r = 2 ≥ L_d`, `M = 1`, `Q = 1`, $\tilde{\mathbf{d}} = [1, 1]^T$,
     $\mathbf{u}_1 = [1/10, 1/10]^T$, $\mathbf{v}_1 = [1]$, `uniformPhaseProductMeasure 1`,
     $\sigma_w^2 = 1$, $P_{\mathrm{DL}} = 1/3$), subcarrier $0$ has gain $\ge 81/25$ and
     subcarrier $1$ has gain $0$, yielding `(1/4) * log₂(52/25) ≤ ergodicAchievableRate` while
     `jensenUpperBoundRate = (1/2) * log₂(401/300) < ergodicAchievableRate`
     (`erratum_eq9_multitap_waterfill_gt_jensen`).
   * **Erratum 2 (Proposition 1 / compiled Eq. (10) fixed-$Q$ asymptotics,
     `bare_jrnl_comsoc.tex:117-120`)**: for any fixed training-slot count $Q \ge 1$ and pure-LoS
     reflected link ($\kappa_r = 1$, $\rho_r^2 > 0$), as $M \to \infty$ the absolute error
     $\mathbb{E}[\max_q \|\mathbf{h}_q\|^2] - \mathrm{RHS}(M, Q)$ diverges to $+\infty$
     (`erratum_propOne_fixedQ_sub_tendsto_atTop`) and the ratio
     $\mathbb{E}[\max_q \|\mathbf{h}_q\|^2] / \mathrm{RHS}(M, Q)$ converges to
     $H_Q / (\log Q + C) > 1$ rather than $1$ (`erratum_propOne_fixedQ_div_not_tendsto_one`).
   * **Erratum 3 (Squared vs. linear LoS proportions in compiled Eqs. (14)–(15) / ``,
     `bare_jrnl_comsoc.tex:130, 132-134`)**: under compiled Eq. (12)'s tap-0 distribution
     $h_{q,1} \sim \mathcal{CN}(0, \kappa_d \rho_d^2 + M \kappa_r \rho_r^2)$, for any non-trivial
     Rician LoS proportions $0 < \kappa_d, \kappa_r < 1$ (e.g., $\kappa_d = \kappa_r = 1/2$,
     $\rho_d^2 = \rho_r^2 = 1$, $M = 2$, $L_r = 3$, $Q = 2$), the exact expected tap-0 maximum is
     $(\kappa_d \rho_d^2 + M \kappa_r \rho_r^2) H_Q = 9/4$, strictly larger than the squared-factor
     formula $(\kappa_d^2 \rho_d^2 + M \kappa_r^2 \rho_r^2) H_Q = 9/8$
     (`erratum_eq14_15_squaredKappa_expectation_ne`), and consequently the Rényi law equivalence of
     compiled Eq. (14) fails with squared $\kappa_d^2, \kappa_r^2$
     (`erratum_eq14_squaredKappa_not_hasLaw`).

## Main declarations

* **Product probability spaces & intended-domain witnesses**:
  `ricianProductMeasure`, `iIndepFun_eval_ricianProductMeasure`,
  `hasLaw_eval_ricianProductMeasure`, `uniformPhaseProductMeasure`,
  `iIndepFun_eval_uniformPhaseProductMeasure`, `hasLaw_eval_uniformPhaseProductMeasure`,
  `jointWitness_deterministic_risOfdm`, `jointWitness_stochastic_rician_sandwich_and_asymptotics`,
  `jointWitness_stochastic_uniformRandomPhases`.
* **Errata counterexamples**:
  `erratum_eq9_multitap_waterfill_gt_jensen`,
  `erratum_propOne_fixedQ_sub_tendsto_atTop`, `erratum_propOne_fixedQ_div_tendsto`,
  `erratum_propOne_fixedQ_div_not_tendsto_one`,
  `erratum_propOne_fixedQ_concrete_Q1`,
  `erratum_eq14_15_squaredKappa_expectation_ne`,
  `erratum_eq14_squaredKappa_not_hasLaw`,
  `erratum_eq14_15_concrete_witness`.

## Source correspondence & errata

* `bare_jrnl_comsoc.tex` (`arXiv:2110.12799v1`):
  - Compiled Eq. (9) (``, `bare_jrnl_comsoc.tex:111-115`):
    `erratum_eq9_multitap_waterfill_gt_jensen`.
  - Proposition 1 / compiled Eq. (10) (`bare_jrnl_comsoc.tex:117-120`):
    `erratum_propOne_fixedQ_sub_tendsto_atTop`, `erratum_propOne_fixedQ_div_tendsto`,
    `erratum_propOne_fixedQ_div_not_tendsto_one`, `erratum_propOne_fixedQ_concrete_Q1`.
  - Compiled Eqs. (14)–(15) (``, `bare_jrnl_comsoc.tex:130, 132-134`):
    `erratum_eq14_15_squaredKappa_expectation_ne`, `erratum_eq14_squaredKappa_not_hasLaw`,
    `erratum_eq14_15_concrete_witness`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal

namespace Papers.arxiv_2110_12799

/-! ### 1. Canonical Product Probability Measures for Multi-Slot Rician and Random-Phase Models -/

section ProductProbabilitySpaces

/-- Product probability measure of `Q` independent proper complex Gaussian $L_r$-tap Rician
composite channels with covariance `ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq`. -/
noncomputable def ricianProductMeasure (M L_r Q : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    Measure (Fin Q → Fin L_r → ℂ) :=
  Measure.pi fun _ : Fin Q ↦
    TauCeti.Probability.properComplexGaussianMeasure 0 (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq)

/-- Definitional formula for `ricianProductMeasure`. -/
theorem ricianProductMeasure_def (M L_r Q : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq =
      Measure.pi fun _ : Fin Q ↦ TauCeti.Probability.properComplexGaussianMeasure 0
        (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq) := rfl

/-- `ricianProductMeasure` is a probability measure for all parameters. -/
theorem isProbabilityMeasure_ricianProductMeasure (M L_r Q : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    IsProbabilityMeasure (ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq) := by
  rw [ricianProductMeasure_def]
  infer_instance

/-- The `Q` coordinate channel vectors under `ricianProductMeasure` are mutually independent. -/
theorem iIndepFun_eval_ricianProductMeasure (M L_r Q : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) :
    iIndepFun (fun (q : Fin Q) (ω : Fin Q → Fin L_r → ℂ) ↦ ω q)
      (ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq) := by
  rw [ricianProductMeasure_def]
  exact iIndepFun_pi (fun _ ↦ aemeasurable_id)

/-- Each slot channel vector `ω q` under `ricianProductMeasure` has law
`properComplexGaussianMeasure 0 (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq)`. -/
theorem hasLaw_eval_ricianProductMeasure (M L_r Q : ℕ) (κ_d κ_r ρ_dSq ρ_rSq : ℝ) (q : Fin Q) :
    HasLaw (fun ω : Fin Q → Fin L_r → ℂ ↦ ω q)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq))
      (ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq) := by
  refine ⟨(measurable_pi_apply q).aemeasurable, ?_⟩
  rw [ricianProductMeasure_def]
  have hmap := Measure.pi_map_eval (μ := fun _ : Fin Q ↦
    TauCeti.Probability.properComplexGaussianMeasure 0
      (ricianCovMatrix M L_r κ_d κ_r ρ_dSq ρ_rSq)) q
  simpa [Function.eval] using hmap

/-- Product probability measure of `M` independent uniform random RIS phase shifts on `(0, 2π]`. -/
noncomputable def uniformPhaseProductMeasure (M : ℕ) : Measure (Fin M → ℝ) :=
  Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)

/-- Definitional formula for `uniformPhaseProductMeasure`. -/
theorem uniformPhaseProductMeasure_def (M : ℕ) :
    uniformPhaseProductMeasure M =
      Measure.pi fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) := rfl

/-- `uniformPhaseProductMeasure M` is a probability measure. -/
theorem isProbabilityMeasure_uniformPhaseProductMeasure (M : ℕ) :
    IsProbabilityMeasure (uniformPhaseProductMeasure M) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  rw [uniformPhaseProductMeasure_def]
  infer_instance

/-- The `M` phase-shift coordinates under `uniformPhaseProductMeasure M` are mutually independent.
-/
theorem iIndepFun_eval_uniformPhaseProductMeasure (M : ℕ) :
    iIndepFun (fun (m : Fin M) (θ : Fin M → ℝ) ↦ θ m) (uniformPhaseProductMeasure M) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  rw [uniformPhaseProductMeasure_def]
  exact iIndepFun_pi (fun _ ↦ aemeasurable_id)

/-- Each phase-shift coordinate `θ m` under `uniformPhaseProductMeasure M` has law
`uniformMeasure 0 (2 * Real.pi)`. -/
theorem hasLaw_eval_uniformPhaseProductMeasure (M : ℕ) (m : Fin M) :
    HasLaw (fun θ : Fin M → ℝ ↦ θ m) (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))
      (uniformPhaseProductMeasure M) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  refine ⟨(measurable_pi_apply m).aemeasurable, ?_⟩
  rw [uniformPhaseProductMeasure_def]
  have hmap := Measure.pi_map_eval
    (μ := fun _ : Fin M ↦ TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) m
  simpa [Function.eval] using hmap

end ProductProbabilitySpaces

/-! ### 2. Non-Degenerate Intended-Domain Joint Witnesses -/

section IntendedDomainWitnesses

/-- **Intended-domain deterministic RIS-OFDM joint witness** (`N = 4` subcarriers, `N_CP = 3`,
`L_d = 2`, `L_u = 2`, `L_v = 2`, `L_r = 3`, `M = 2` RIS elements, `Q = 2` candidate reflection
patterns, `P_DL = 4`, `P_UL = 2`, `σ_w^2 = 1`): simultaneously inhabits the channel model
(`SystemModel`), noiseless LS & truncated channel estimation (`ChannelEstimation`), and
water-filling + candidate-slot reflection optimization (`PowerAndReflectionOpt`). -/
theorem jointWitness_deterministic_risOfdm :
    ∃ (d_tilde : Fin 2 → ℂ) (u : Fin 2 → Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ)
      (Φ : Fin 2 → Fin 2 → ℂ),
      (∀ q, IsUnitModulus (Φ q)) ∧
      (let d := directChannel (N := 4) (by omega) d_tilde
       let R := cascadedChannelMatrix (N := 4) (by omega) u v
       let h₀ := compositeChannel d R (Φ 0)
       let x := dftPilot (N := 4) 0
       let P_slot : Fin 2 → Fin 4 → ℝ := fun q ↦ slotWaterfillPower 4 2 1 4 d R (Φ q)
       let R_slot : Fin 2 → ℝ := fun q ↦ achievableRate 4 3 1 d R (P_slot q) (Φ q)
       IsNormalizedPilot x ∧
       truncatedChannelEstimate 3 4 (by omega)
         (lsChannelEstimate 2 x (uplinkReceivedSignal 2 x d R (Φ 0) 0)) = h₀ ∧
       IsJointFeasible 4
         (proposedPowerOpt P_slot R_slot, proposedReflectionOpt Φ R_slot) ∧
       0 < achievableRate 4 3 1 d R
         (proposedPowerOpt P_slot R_slot) (proposedReflectionOpt Φ R_slot)) := by
  let d_tilde : Fin 2 → ℂ := ![1, 1]
  let u : Fin 2 → Fin 2 → ℂ := fun _ ↦ ![1, 0]
  let v : Fin 2 → Fin 2 → ℂ := fun _ ↦ ![1, 0]
  let Φ : Fin 2 → Fin 2 → ℂ := ![fun _ ↦ (1 : ℂ), fun m ↦ if m = 0 then (1 : ℂ) else (-1 : ℂ)]
  have hΦ : ∀ q, IsUnitModulus (Φ q) := by
    intro q m
    fin_cases q <;> fin_cases m <;> simp [Φ]
  refine ⟨d_tilde, u, v, Φ, hΦ, ?_⟩
  dsimp only
  let d := directChannel (N := 4) (by omega) d_tilde
  let R := cascadedChannelMatrix (N := 4) (by omega) u v
  let P_slot : Fin 2 → Fin 4 → ℝ := fun q ↦ slotWaterfillPower 4 2 1 4 d R (Φ q)
  let R_slot : Fin 2 → ℝ := fun q ↦ achievableRate 4 3 1 d R (P_slot q) (Φ q)
  refine ⟨isNormalizedPilot_dftPilot (N := 4) 0, ?_, ?_, ?_⟩
  · exact truncatedChannelEstimate_noiseless (L_d := 2) (L_u := 2) (L_v := 2) (N := 4)
      (by omega) (by omega) (by omega) (by norm_num) (dftPilot_ne_zero (N := 4) 0) d_tilde u v
      (Φ 0)
  · exact isJointFeasible_proposedOpt
      (fun q ↦ isFeasiblePower_slotWaterfillPower (by norm_num) (by norm_num) d R (Φ q)) hΦ R_slot
  · have hge : achievableRate 4 3 1 d R (fun _ ↦ (1 : ℝ)) (Φ 0) ≤
        achievableRate 4 3 1 d R (proposedPowerOpt P_slot R_slot)
          (proposedReflectionOpt Φ R_slot) :=
      proposedOpt_isMax_trainingSet 3 (by norm_num) (by norm_num) d R Φ 0
        ⟨fun _ ↦ zero_le_one, by simp⟩
    have hcomp0 : compositeChannel d R (Φ 0) 0 = 3 := by
      simp [compositeChannel_apply, Matrix.mulVec, dotProduct, d, R, directChannel_apply,
        cascadedChannelMatrix_apply, reflectedChannel_apply, linearConv_apply, d_tilde, u, v, Φ]
      norm_num
    have hcomp1 : compositeChannel d R (Φ 0) 1 = 1 := by
      simp [compositeChannel_apply, Matrix.mulVec, dotProduct, d, R, directChannel_apply,
        cascadedChannelMatrix_apply, reflectedChannel_apply, linearConv_apply, d_tilde, u, v, Φ,
        Fin.sum_univ_two]
    have hcomp2 : compositeChannel d R (Φ 0) 2 = 0 := by
      simp [compositeChannel_apply, Matrix.mulVec, dotProduct, d, R, directChannel_apply,
        cascadedChannelMatrix_apply, reflectedChannel_apply, linearConv_apply, d_tilde, u, v, Φ,
        Fin.sum_univ_two]
    have hcomp3 : compositeChannel d R (Φ 0) 3 = 0 := by
      simp [compositeChannel_apply, Matrix.mulVec, dotProduct, d, R, directChannel_apply,
        cascadedChannelMatrix_apply, reflectedChannel_apply, d_tilde, u, v, Φ]
    have hgain0 : subcarrierGain d R (Φ 0) 0 = 16 := by
      rw [subcarrierGain_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hdft : ∀ k : Fin 4, dftMatrix 4 0 k = 1 := fun k ↦ by simp [dftMatrix_apply]
      simp_rw [hdft, one_mul]
      rw [hcomp0, hcomp1, hcomp2, hcomp3]
      norm_num
    have hpos_eq : 0 < achievableRate 4 3 1 d R (fun _ ↦ (1 : ℝ)) (Φ 0) := by
      rw [achievableRate_apply]
      refine mul_pos (by norm_num) ?_
      refine Finset.sum_pos' (fun n _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
      · exact Real.logb_nonneg one_lt_two (le_add_of_nonneg_right
          (div_nonneg (mul_nonneg (subcarrierGain_nonneg d R (Φ 0) n) zero_le_one) zero_le_one))
      · rw [hgain0]
        exact Real.logb_pos one_lt_two (by norm_num)
    exact lt_of_lt_of_le hpos_eq hge

/-- **Intended-domain stochastic Rician witness**: inhabits the non-asymptotic sandwich theorem
(`integral_finFamilyMax_norm_sq_sandwich`) for $M = 2$, $L_r = 3$, $Q = 2$,
$\kappa_d = \kappa_r = 1/2$, $\rho_d^2 = \rho_r^2 = 1$, and simultaneously inhabits the joint
$(M, Q) \to (\infty, \infty)$ expected-energy ratio limit (`tendsto_propOne_jointDiv_atTop`) on the
genuine `Measure.pi` family of proper complex Gaussian channel vectors. -/
theorem jointWitness_stochastic_rician_sandwich_and_asymptotics :
    (let P := ricianProductMeasure 2 3 2 (1 / 2) (1 / 2) 1 1
     (9 / 4 + 3 / 2 : ℝ) ≤
       ∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin 3, ‖ω' q n‖ ^ 2) ω ∂P ∧
     ∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin 3, ‖ω' q n‖ ^ 2) ω ∂P ≤ 9 / 2) ∧
    Tendsto (fun p : ℕ × ℕ ↦
      (∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin 3, ‖ω' q n‖ ^ 2) ω
        ∂ricianProductMeasure p.1 3 (p.2 + 1) (1 / 2) 1 1 1) /
        propOneLogFormula p.1 (p.2 + 1) (1 / 2) 1 1 1) (atTop ×ˢ atTop) (𝓝 1) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have _ := isProbabilityMeasure_ricianProductMeasure 2 3 2 (1 / 2) (1 / 2) 1 1
    have hs := integral_finFamilyMax_norm_sq_sandwich (M := 2) (L_r := 3) (Q := 2) (by omega)
      (κ_d := 1 / 2) (κ_r := 1 / 2) (ρ_dSq := 1) (ρ_rSq := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (iIndepFun_eval_ricianProductMeasure 2 3 2 (1 / 2) (1 / 2) 1 1)
      (hasLaw_eval_ricianProductMeasure 2 3 2 (1 / 2) (1 / 2) 1 1)
    have hH2 : (harmonic 2 : ℝ) = 3 / 2 := by
      rw [harmonic_succ, harmonic_succ, harmonic_zero]
      push_cast
      norm_num
    rw [hH2] at hs
    norm_num at hs ⊢
    exact hs
  · have _ : ∀ M Q, IsProbabilityMeasure (ricianProductMeasure M 3 Q (1 / 2) 1 1 1) :=
      fun M Q ↦ isProbabilityMeasure_ricianProductMeasure M 3 Q (1 / 2) 1 1 1
    exact tendsto_propOne_jointDiv_atTop (L_r := 3) (by omega)
      (κ_d := 1 / 2) (ρ_dSq := 1) (ρ_rSq := 1)
      (by norm_num) (by norm_num) (by norm_num) one_pos
      (h := fun M Q (q : Fin Q) (ω : Fin Q → Fin 3 → ℂ) ↦ ω q)
      (fun M Q _ ↦ iIndepFun_eval_ricianProductMeasure M 3 Q (1 / 2) 1 1 1)
      (fun M Q _ ↦ hasLaw_eval_ricianProductMeasure M 3 Q (1 / 2) 1 1 1)

/-- **Intended-domain stochastic uniform-phase witness**: inhabits the finite-$M$ composite channel
first/second moment theorems (`integral_compositeChannel_randomPhase`,
`integral_sum_norm_sq_compositeChannel_randomPhase`) on `uniformPhaseProductMeasure 2` with
$N = 4$, $M = 2$, and non-zero direct and reflected links. -/
theorem jointWitness_stochastic_uniformRandomPhases :
    let P := uniformPhaseProductMeasure 2
    let d : Fin 4 → ℂ := ![1, 1, 0, 0]
    let R : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1], ![0, 0], ![0, 0]]
    (∫ θ, compositeChannel d R (fun m ↦ phaseExp (θ m)) 0 ∂P = 1) ∧
    (∫ θ, (∑ k : Fin 4, ‖compositeChannel d R (fun m ↦ phaseExp (θ m)) k‖ ^ 2) ∂P = 5) := by
  have _ := isProbabilityMeasure_uniformPhaseProductMeasure 2
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [integral_compositeChannel_randomPhase _ _ (hasLaw_eval_uniformPhaseProductMeasure 2) 0]
    simp
  · rw [integral_sum_norm_sq_compositeChannel_randomPhase _ _
      (iIndepFun_eval_uniformPhaseProductMeasure 2) (hasLaw_eval_uniformPhaseProductMeasure 2)]
    simp [Fin.sum_univ_four, Fin.sum_univ_two]
    norm_num

end IntendedDomainWitnesses

/-! ### 3. Compiling Counterexamples for Formalization Notes -/

section SourceErrataCounterexamples

/-- **Finite-SNR multi-tap strict violation of the Parseval–Jensen bound under water-filling**:
on a non-degenerate 2-subcarrier, 2-tap frequency-selective RIS-OFDM channel obeying every
standing assumption of `arXiv:2110.12799v1` (`N = 2`, `N_CP = 2 ≥ L_r`, `L_d = 2`, `L_u = 2`,
`L_v = 1` so `L_r = 2 ≥ L_d`, `M = 1`, `Q = 1`, direct taps `![1, 1]`, reflected taps
`![1/10, 1/10]` and `![1]`, and i.i.d. uniform random RIS phase on `(0, 2π]` under
`uniformPhaseProductMeasure 1`) with `σ_w^2 = 1` and `P_DL = 1/3`:
* every phase configuration satisfies `IsUnitModulus (Φω 0 θ)`, with subcarrier `0` gain
  `4 * ‖1 + (1/10) * phaseExp (θ 0)‖^2 ≥ 81/25` and subcarrier `1` gain `0`,
* water-filling allocates `(1/3, 0)` everywhere and satisfies
  `(1/4) * Real.logb 2 (52 / 25) ≤ ergodicAchievableRate`,
* `jensenUpperBoundRate = (1/2) * Real.logb 2 (401 / 300)`, and
* `jensenUpperBoundRate < ergodicAchievableRate`, while equal-power allocation satisfies
  `ergodicEqualPowerRate ≤ jensenUpperBoundRate`. -/
theorem erratum_eq9_multitap_waterfill_gt_jensen :
    let d : Fin 2 → ℂ := directChannel (N := 2) (by omega) ![1, 1]
    let R : Matrix (Fin 2) (Fin 1) ℂ :=
      cascadedChannelMatrix (N := 2) (by omega) (fun _ ↦ ![1 / 10, 1 / 10]) (fun _ ↦ ![1])
    let P : Measure (Fin 1 → ℝ) := uniformPhaseProductMeasure 1
    let dω : (Fin 1 → ℝ) → Fin 2 → ℂ := fun _ ↦ d
    let Rω : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ R
    let Φω : Fin 1 → (Fin 1 → ℝ) → Fin 1 → ℂ := fun _ θ m ↦ phaseExp (θ m)
    (∀ θ, IsUnitModulus (Φω 0 θ)) ∧
    (1 / 4 : ℝ) * Real.logb 2 (52 / 25) ≤ ergodicAchievableRate P 2 2 1 (1 / 3) dω Rω Φω ∧
    jensenUpperBoundRate P 2 2 1 (1 / 3) dω Rω Φω = (1 / 2 : ℝ) * Real.logb 2 (401 / 300) ∧
    jensenUpperBoundRate P 2 2 1 (1 / 3) dω Rω Φω <
      ergodicAchievableRate P 2 2 1 (1 / 3) dω Rω Φω ∧
    ergodicEqualPowerRate P 2 2 1 (1 / 3) dω Rω Φω ≤
      jensenUpperBoundRate P 2 2 1 (1 / 3) dω Rω Φω := by
  have _ := isProbabilityMeasure_uniformPhaseProductMeasure 1
  dsimp only
  let d : Fin 2 → ℂ := directChannel (N := 2) (by omega) ![1, 1]
  let R : Matrix (Fin 2) (Fin 1) ℂ :=
    cascadedChannelMatrix (N := 2) (by omega) (fun _ ↦ ![1 / 10, 1 / 10]) (fun _ ↦ ![1])
  let P : Measure (Fin 1 → ℝ) := uniformPhaseProductMeasure 1
  let dω : (Fin 1 → ℝ) → Fin 2 → ℂ := fun _ ↦ d
  let Rω : (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 1) ℂ := fun _ ↦ R
  let Φω : Fin 1 → (Fin 1 → ℝ) → Fin 1 → ℂ := fun _ θ m ↦ phaseExp (θ m)
  have hφ : ∀ θ, IsUnitModulus (Φω 0 θ) := fun θ ↦ isUnitModulus_phaseExp (fun m ↦ θ m)
  have hd_eq : ∀ k : Fin 2, d k = 1 := fun k ↦ by
    fin_cases k <;> simp [d, directChannel_apply]
  have hR_eq : ∀ k : Fin 2, R k 0 = 1 / 10 := fun k ↦ by
    fin_cases k <;>
      simp [R, cascadedChannelMatrix_apply, reflectedChannel_apply, linearConv_apply]
  have hcomp_eq : ∀ (θ : Fin 1 → ℝ) (k : Fin 2),
      compositeChannel d R (Φω 0 θ) k = 1 + (1 / 10 : ℂ) * phaseExp (θ 0) := fun θ k ↦ by
    simp only [compositeChannel_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    rw [hd_eq k, hR_eq k]
  have hdft00 : dftMatrix 2 0 0 = 1 := by simp [dftMatrix_apply]
  have hdft01 : dftMatrix 2 0 1 = 1 := by simp [dftMatrix_apply]
  have hdft10 : dftMatrix 2 1 0 = 1 := by simp [dftMatrix_apply]
  have hdft11 : dftMatrix 2 1 1 = -1 := by
    simp only [dftMatrix_apply, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat]
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = -(Real.pi * Complex.I) := by
      ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hgain0_eq : ∀ θ : Fin 1 → ℝ,
      subcarrierGain d R (Φω 0 θ) 0 =
        4 * ‖(1 : ℂ) + (1 / 10 : ℂ) * phaseExp (θ 0)‖ ^ 2 := fun θ ↦ by
    rw [subcarrierGain_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdft00, hdft01,
      hcomp_eq θ 0, hcomp_eq θ 1]
    have h2 : (1 : ℂ) * (1 + 1 / 10 * phaseExp (θ 0)) +
        1 * (1 + 1 / 10 * phaseExp (θ 0)) = (2 : ℂ) * (1 + 1 / 10 * phaseExp (θ 0)) := by
      ring
    rw [h2, norm_mul, mul_pow]
    have hn2 : ‖(2 : ℂ)‖ ^ 2 = (4 : ℝ) := by norm_num
    rw [hn2]
  have hgain1_eq : ∀ θ : Fin 1 → ℝ, subcarrierGain d R (Φω 0 θ) 1 = 0 := fun θ ↦ by
    rw [subcarrierGain_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdft10, hdft11,
      hcomp_eq θ 0, hcomp_eq θ 1]
    simp
  have hgain0_ge : ∀ θ : Fin 1 → ℝ, 81 / 25 ≤ subcarrierGain d R (Φω 0 θ) 0 := fun θ ↦ by
    rw [hgain0_eq θ]
    have hlow : (9 / 10 : ℝ) ≤ ‖(1 : ℂ) + (1 / 10 : ℂ) * phaseExp (θ 0)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(1 / 10 : ℂ) * phaseExp (θ 0))
      have hsub : (1 : ℂ) - -(1 / 10 : ℂ) * phaseExp (θ 0) =
          (1 : ℂ) + (1 / 10 : ℂ) * phaseExp (θ 0) := by ring
      have hn1 : ‖(1 : ℂ)‖ = 1 := norm_one
      have hn2 : ‖-(1 / 10 : ℂ) * phaseExp (θ 0)‖ = 1 / 10 := by
        rw [norm_mul, norm_neg, show ‖(1 / 10 : ℂ)‖ = (1 / 10 : ℝ) by norm_num,
          norm_phaseExp, mul_one]
      rw [hsub, hn1, hn2] at htri
      linarith
    nlinarith [sq_nonneg (‖(1 : ℂ) + (1 / 10 : ℂ) * phaseExp (θ 0)‖ - 9 / 10)]
  have hgain0_le : ∀ θ : Fin 1 → ℝ, subcarrierGain d R (Φω 0 θ) 0 ≤ 121 / 25 := fun θ ↦ by
    rw [hgain0_eq θ]
    have hup : ‖(1 : ℂ) + (1 / 10 : ℂ) * phaseExp (θ 0)‖ ≤ 11 / 10 := by
      have htri := norm_add_le (1 : ℂ) ((1 / 10 : ℂ) * phaseExp (θ 0))
      have hn1 : ‖(1 : ℂ)‖ = 1 := norm_one
      have hn2 : ‖(1 / 10 : ℂ) * phaseExp (θ 0)‖ = 1 / 10 := by
        rw [norm_mul, show ‖(1 / 10 : ℂ)‖ = (1 / 10 : ℝ) by norm_num, norm_phaseExp, mul_one]
      linarith
    have hnn : 0 ≤ ‖(1 : ℂ) + (1 / 10 : ℂ) * phaseExp (θ 0)‖ := norm_nonneg _
    nlinarith
  have hgain0_meas : Measurable (fun θ : Fin 1 → ℝ ↦ subcarrierGain d R (Φω 0 θ) 0) := by
    simp_rw [hgain0_eq]
    have hc : Continuous (fun θ : Fin 1 → ℝ ↦ (1 : ℂ) + (1 / 10 : ℂ) * phaseExp (θ 0)) :=
      continuous_const.add (continuous_const.mul (continuous_phaseExp.comp (continuous_apply 0)))
    exact (continuous_const.mul (hc.norm.pow 2)).measurable
  have hwf_rate_eq : ∀ θ : Fin 1 → ℝ,
      achievableRate 2 2 1 d R (slotWaterfillPower 2 1 1 (1 / 3) d R (Φω 0 θ)) (Φω 0 θ) =
        (1 / 4 : ℝ) * Real.logb 2 (1 + subcarrierGain d R (Φω 0 θ) 0 * (1 / 3)) := fun θ ↦ by
    have hg0_pos : 0 < subcarrierGain d R (Φω 0 θ) 0 := by linarith [hgain0_ge θ]
    have hp1 : slotWaterfillPower 2 1 1 (1 / 3) d R (Φω 0 θ) 1 = 0 :=
      slotWaterfillPower_eq_zero_of_gain_zero (by rw [hgain1_eq θ])
    have hsum : ∑ n : Fin 2, slotWaterfillPower 2 1 1 (1 / 3) d R (Φω 0 θ) n = 1 / 3 :=
      sum_slotWaterfillPower_eq one_pos (by norm_num) d R (Φω 0 θ) ⟨0, hg0_pos⟩
    rw [Fin.sum_univ_two, hp1, add_zero] at hsum
    rw [achievableRate_apply, Fin.sum_univ_two, hsum, hp1, hgain1_eq θ, zero_mul, zero_div,
      add_zero, Real.logb_one, add_zero, div_one]
    norm_num
  have heq_rate_eq : ∀ θ : Fin 1 → ℝ,
      achievableRate 2 2 1 d R (fun _ : Fin 2 ↦ (1 / 3 : ℝ) / 2) (Φω 0 θ) =
        (1 / 4 : ℝ) * Real.logb 2 (1 + subcarrierGain d R (Φω 0 θ) 0 * (1 / 6)) := fun θ ↦ by
    rw [achievableRate_apply, Fin.sum_univ_two, hgain1_eq θ, zero_mul, zero_div, add_zero,
      Real.logb_one, add_zero, div_one]
    norm_num
  have hwf_sup_eq : (fun θ : Fin 1 → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (fun q : Fin 1 ↦
      achievableRate 2 2 1 (dω θ) (Rω θ)
        (slotWaterfillPower 2 1 1 (1 / 3) (dω θ) (Rω θ) (Φω q θ)) (Φω q θ))) =
      fun θ ↦ (1 / 4 : ℝ) * Real.logb 2 (1 + subcarrierGain d R (Φω 0 θ) 0 * (1 / 3)) := by
    ext θ
    have hs : Finset.univ.sup' Finset.univ_nonempty (fun q : Fin 1 ↦
        achievableRate 2 2 1 d R (slotWaterfillPower 2 1 1 (1 / 3) d R (Φω q θ)) (Φω q θ)) =
        achievableRate 2 2 1 d R (slotWaterfillPower 2 1 1 (1 / 3) d R (Φω 0 θ)) (Φω 0 θ) := by
      refine le_antisymm ?_ (Finset.le_sup' (fun q : Fin 1 ↦ achievableRate 2 2 1 d R
        (slotWaterfillPower 2 1 1 (1 / 3) d R (Φω q θ)) (Φω q θ)) (Finset.mem_univ 0))
      rw [Finset.sup'_le_iff]; intro q _; fin_cases q; exact le_rfl
    rw [hs, hwf_rate_eq θ]
  have heq_sup_eq : (fun θ : Fin 1 → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (fun q : Fin 1 ↦
      achievableRate 2 2 1 (dω θ) (Rω θ) (fun _ ↦ (1 / 3 : ℝ) / 2) (Φω q θ))) =
      fun θ ↦ (1 / 4 : ℝ) * Real.logb 2 (1 + subcarrierGain d R (Φω 0 θ) 0 * (1 / 6)) := by
    ext θ
    have hs : Finset.univ.sup' Finset.univ_nonempty (fun q : Fin 1 ↦
        achievableRate 2 2 1 d R (fun _ ↦ (1 / 3 : ℝ) / 2) (Φω q θ)) =
        achievableRate 2 2 1 d R (fun _ ↦ (1 / 3 : ℝ) / 2) (Φω 0 θ) := by
      refine le_antisymm ?_ (Finset.le_sup' (fun q : Fin 1 ↦ achievableRate 2 2 1 d R
        (fun _ ↦ (1 / 3 : ℝ) / 2) (Φω q θ)) (Finset.mem_univ 0))
      rw [Finset.sup'_le_iff]; intro q _; fin_cases q; exact le_rfl
    rw [hs, heq_rate_eq θ]
  have hint_wf : Integrable (fun θ : Fin 1 → ℝ ↦
      (1 / 4 : ℝ) * Real.logb 2 (1 + subcarrierGain d R (Φω 0 θ) 0 * (1 / 3))) P := by
    refine Integrable.of_bound ?_ ((1 / 4 : ℝ) * Real.logb 2 (1 + (121 / 25) * (1 / 3)))
      (.of_forall fun θ ↦ ?_)
    · simp only [Real.logb]
      exact (((Real.measurable_log.comp
        (measurable_const.add (hgain0_meas.mul_const (1 / 3)))).div_const
          (Real.log 2)).const_mul (1 / 4)).aestronglyMeasurable
    · have hg_nn : 0 ≤ subcarrierGain d R (Φω 0 θ) 0 := by linarith [hgain0_ge θ]
      have harg1 : 1 ≤ 1 + subcarrierGain d R (Φω 0 θ) 0 * (1 / 3) := by linarith
      have hnn : 0 ≤ (1 / 4 : ℝ) * Real.logb 2 (1 + subcarrierGain d R (Φω 0 θ) 0 * (1 / 3)) :=
        mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two harg1)
      rw [Real.norm_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (by linarith) ?_)
        (by norm_num)
      linarith [hgain0_le θ]
  have hint_eq : Integrable (fun θ : Fin 1 → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q : Fin 1 ↦ achievableRate 2 2 1 (dω θ) (Rω θ)
        (fun _ ↦ (1 / 3 : ℝ) / 2) (Φω q θ))) P := by
    rw [heq_sup_eq]
    refine Integrable.of_bound ?_ ((1 / 4 : ℝ) * Real.logb 2 (1 + (121 / 25) * (1 / 6)))
      (.of_forall fun θ ↦ ?_)
    · simp only [Real.logb]
      exact (((Real.measurable_log.comp
        (measurable_const.add (hgain0_meas.mul_const (1 / 6)))).div_const
          (Real.log 2)).const_mul (1 / 4)).aestronglyMeasurable
    · have hg_nn : 0 ≤ subcarrierGain d R (Φω 0 θ) 0 := by linarith [hgain0_ge θ]
      have harg1 : 1 ≤ 1 + subcarrierGain d R (Φω 0 θ) 0 * (1 / 6) := by linarith
      have hnn : 0 ≤ (1 / 4 : ℝ) * Real.logb 2 (1 + subcarrierGain d R (Φω 0 θ) 0 * (1 / 6)) :=
        mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two harg1)
      rw [Real.norm_of_nonneg hnn]
      refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (by linarith) ?_)
        (by norm_num)
      linarith [hgain0_le θ]
  have herg_ge : (1 / 4 : ℝ) * Real.logb 2 (52 / 25) ≤
      ergodicAchievableRate P 2 2 1 (1 / 3) dω Rω Φω := by
    rw [ergodicAchievableRate_apply, hwf_sup_eq]
    have hc : ∫ _ : Fin 1 → ℝ, (1 / 4 : ℝ) * Real.logb 2 (52 / 25) ∂P =
        (1 / 4 : ℝ) * Real.logb 2 (52 / 25) := by
      rw [integral_const, probReal_univ, one_smul]
    calc (1 / 4 : ℝ) * Real.logb 2 (52 / 25)
        = ∫ _ : Fin 1 → ℝ, (1 / 4 : ℝ) * Real.logb 2 (52 / 25) ∂P := hc.symm
      _ ≤ ∫ θ : Fin 1 → ℝ,
          (1 / 4 : ℝ) * Real.logb 2 (1 + subcarrierGain d R (Φω 0 θ) 0 * (1 / 3)) ∂P := by
        refine integral_mono (integrable_const _) hint_wf fun θ ↦ ?_
        refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (by norm_num) ?_)
          (by norm_num)
        linarith [hgain0_ge θ]
  have hnorm_exp : ∫ θ : Fin 1 → ℝ, Finset.univ.sup' Finset.univ_nonempty (fun q : Fin 1 ↦
      ∑ k : Fin 2, ‖compositeChannel (dω θ) (Rω θ) (Φω q θ) k‖ ^ 2) ∂P = 101 / 50 := by
    have hsup : (fun θ : Fin 1 → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (fun q : Fin 1 ↦
        ∑ k : Fin 2, ‖compositeChannel (dω θ) (Rω θ) (Φω q θ) k‖ ^ 2)) =
        fun θ ↦ ∑ k : Fin 2, ‖compositeChannel d R (fun m ↦ phaseExp (θ m)) k‖ ^ 2 := by
      ext θ
      refine le_antisymm ?_ (Finset.le_sup' (fun q : Fin 1 ↦
        ∑ k : Fin 2, ‖compositeChannel d R (Φω q θ) k‖ ^ 2) (Finset.mem_univ 0))
      rw [Finset.sup'_le_iff]; intro q _; fin_cases q; exact le_rfl
    rw [hsup, integral_sum_norm_sq_compositeChannel_randomPhase d R
      (iIndepFun_eval_uniformPhaseProductMeasure 1) (hasLaw_eval_uniformPhaseProductMeasure 1)]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
      hd_eq 0, hd_eq 1, hR_eq 0, hR_eq 1]
    norm_num
  have hjens : jensenUpperBoundRate P 2 2 1 (1 / 3) dω Rω Φω =
      (1 / 2 : ℝ) * Real.logb 2 (401 / 300) := by
    rw [jensenUpperBoundRate_apply, hnorm_exp]
    norm_num
  have hlt : (1 / 2 : ℝ) * Real.logb 2 (401 / 300) < (1 / 4 : ℝ) * Real.logb 2 (52 / 25) := by
    have hsq : (1 / 2 : ℝ) * Real.logb 2 (401 / 300) =
        (1 / 4 : ℝ) * Real.logb 2 ((401 / 300 : ℝ) ^ 2) := by
      rw [Real.logb_pow]; ring
    rw [hsq]
    refine mul_lt_mul_of_pos_left
      (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)) (by norm_num)
  have hint_norm : Integrable (fun θ : Fin 1 → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun q : Fin 1 ↦ ∑ k : Fin 2, ‖compositeChannel (dω θ) (Rω θ) (Φω q θ) k‖ ^ 2)) P :=
    integrable_finFamilyMax_norm_sq_compositeChannel_randomPhase (P := P) (Q := 1) d R
      (θ := fun _ m θ ↦ θ m) fun _ m ↦ (hasLaw_eval_uniformPhaseProductMeasure 1 m).aemeasurable
  have heq_le : ergodicEqualPowerRate P 2 2 1 (1 / 3) dω Rω Φω ≤
      jensenUpperBoundRate P 2 2 1 (1 / 3) dω Rω Φω :=
    ergodicEqualPowerRate_le_jensenUpperBoundRate (P := P) (M := 1) (Q := 1) 2 2 one_pos
      (by norm_num) dω Rω Φω hint_eq hint_norm
  exact ⟨hφ, herg_ge, hjens, hjens ▸ lt_of_lt_of_le hlt herg_ge, heq_le⟩

/-- **Fixed-$Q$ absolute divergence**: for any fixed training-slot count $Q \ge 1$, any delay
spread $L_r > 1$, and pure-LoS reflected links ($\kappa_r = 1$, $\rho_r^2 > 0$, $\kappa_d = 1$),
the exact expected maximum channel energy exceeds the logarithmic approximation formula
`propOneLogFormula` by $(\rho_d^2 + M \rho_r^2)(H_Q - \log Q - C)$, which diverges to $+\infty$
as $M \to \infty$ rather than converging to $0$. -/
theorem erratum_propOne_fixedQ_sub_tendsto_atTop {L_r Q : ℕ} (hLr : 1 < L_r) [NeZero Q]
    {ρ_dSq ρ_rSq : ℝ} (hρd : 0 ≤ ρ_dSq) (hρr : 0 < ρ_rSq) :
    Tendsto (fun M : ℕ ↦
      (∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin L_r, ‖ω' q n‖ ^ 2) ω
        ∂ricianProductMeasure M L_r Q 1 1 ρ_dSq ρ_rSq) -
        propOneLogFormula M Q 1 1 ρ_dSq ρ_rSq) atTop atTop := by
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hgap : 0 < (harmonic Q : ℝ) - (Real.log Q + Real.eulerMascheroniConstant) := by
    have hlt := ProbabilityTheory.lt_const_mul_harmonic_log_eulerMascheroni hQ1 one_pos
    simp only [inv_one, one_mul] at hlt
    linarith
  have heq : ∀ M : ℕ,
      (∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin L_r, ‖ω' q n‖ ^ 2) ω
        ∂ricianProductMeasure M L_r Q 1 1 ρ_dSq ρ_rSq) -
        propOneLogFormula M Q 1 1 ρ_dSq ρ_rSq =
      (ρ_dSq + (M : ℝ) * ρ_rSq) *
        ((harmonic Q : ℝ) - (Real.log Q + Real.eulerMascheroniConstant)) := fun M ↦ by
    have _ := isProbabilityMeasure_ricianProductMeasure M L_r Q 1 1 ρ_dSq ρ_rSq
    rw [integral_finFamilyMax_norm_sq_pureLos hLr hρd hρr.le
      (iIndepFun_eval_ricianProductMeasure M L_r Q 1 1 ρ_dSq ρ_rSq)
      (hasLaw_eval_ricianProductMeasure M L_r Q 1 1 ρ_dSq ρ_rSq),
      propOneLogFormula_apply]
    ring
  simp_rw [heq]
  have hlin : Tendsto (fun M : ℕ ↦ ρ_dSq + (M : ℝ) * ρ_rSq) atTop atTop :=
    tendsto_atTop_add_const_left _ ρ_dSq
      (tendsto_natCast_atTop_atTop.atTop_mul_const hρr)
  exact hlin.atTop_mul_const hgap

/-- **Fixed-$Q$ ratio limit**: for any fixed $Q \ge 1$ and pure-LoS links
($\kappa_d = \kappa_r = 1$, $\rho_r^2 > 0$), the ratio of $\mathbb{E}[\max_q \|\mathbf{h}_q\|^2]$
to `propOneLogFormula M Q 1 1 ρ_dSq ρ_rSq` equals the constant $H_Q / (\log Q + C) > 1$ for all
$M \ge 1$, hence converges to $H_Q / (\log Q + C)$ as $M \to \infty$. -/
theorem erratum_propOne_fixedQ_div_tendsto {L_r Q : ℕ} (hLr : 1 < L_r) [NeZero Q]
    {ρ_dSq ρ_rSq : ℝ} (hρd : 0 ≤ ρ_dSq) (hρr : 0 < ρ_rSq) :
    Tendsto (fun M : ℕ ↦
      (∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin L_r, ‖ω' q n‖ ^ 2) ω
        ∂ricianProductMeasure M L_r Q 1 1 ρ_dSq ρ_rSq) /
        propOneLogFormula M Q 1 1 ρ_dSq ρ_rSq) atTop
      (𝓝 ((harmonic Q : ℝ) / (Real.log Q + Real.eulerMascheroniConstant))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have _ := isProbabilityMeasure_ricianProductMeasure M L_r Q 1 1 ρ_dSq ρ_rSq
  rw [integral_finFamilyMax_norm_sq_pureLos hLr hρd hρr.le
    (iIndepFun_eval_ricianProductMeasure M L_r Q 1 1 ρ_dSq ρ_rSq)
    (hasLaw_eval_ricianProductMeasure M L_r Q 1 1 ρ_dSq ρ_rSq),
    propOneLogFormula_apply]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hvar : 0 < ρ_dSq + (M : ℝ) * ρ_rSq := by positivity
  have hden : (1 * ρ_dSq + (M : ℝ) * 1 * ρ_rSq) * (Real.log Q + Real.eulerMascheroniConstant) +
      (1 - 1) * ρ_dSq + (M : ℝ) * (1 - 1) * ρ_rSq =
      (ρ_dSq + (M : ℝ) * ρ_rSq) * (Real.log Q + Real.eulerMascheroniConstant) := by ring
  rw [hden, mul_div_mul_left _ _ hvar.ne']

/-- **Disproof of relative convergence at fixed $Q$**: for any fixed $Q \ge 1$ and pure-LoS links
($\kappa_d = \kappa_r = 1$, $\rho_r^2 > 0$), the ratio of $\mathbb{E}[\max_q \|\mathbf{h}_q\|^2]$
to `propOneLogFormula M Q 1 1 ρ_dSq ρ_rSq` does not converge to $1$ as $M \to \infty$. -/
theorem erratum_propOne_fixedQ_div_not_tendsto_one {L_r Q : ℕ} (hLr : 1 < L_r) [NeZero Q]
    {ρ_dSq ρ_rSq : ℝ} (hρd : 0 ≤ ρ_dSq) (hρr : 0 < ρ_rSq) :
    ¬ Tendsto (fun M : ℕ ↦
      (∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin L_r, ‖ω' q n‖ ^ 2) ω
        ∂ricianProductMeasure M L_r Q 1 1 ρ_dSq ρ_rSq) /
        propOneLogFormula M Q 1 1 ρ_dSq ρ_rSq) atTop (𝓝 1) := by
  intro hlim
  have hlim' := erratum_propOne_fixedQ_div_tendsto hLr hρd hρr (Q := Q)
  have heq : (harmonic Q : ℝ) / (Real.log Q + Real.eulerMascheroniConstant) = 1 :=
    tendsto_nhds_unique hlim' hlim
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hlog_pos : 0 < Real.log Q + Real.eulerMascheroniConstant := by
    have hlog_nn : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ1)
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hlt := ProbabilityTheory.lt_const_mul_harmonic_log_eulerMascheroni hQ1 one_pos
  simp only [inv_one, one_mul] at hlt
  have hgt : 1 < (harmonic Q : ℝ) / (Real.log Q + Real.eulerMascheroniConstant) :=
    (one_lt_div hlog_pos).mpr hlt
  linarith

/-- Concrete fixed-$Q$ counterexample at $Q = 1$, $L_r = 3$, $\kappa_d = \kappa_r = 1$,
$\rho_d^2 = \rho_r^2 = 1$: exact expected energy is $1 + M$ while `propOneLogFormula` is
$(1 + M) C$, whose difference diverges to $+\infty$ and whose ratio is $1 / C > 1$ (never
approaching $1$). -/
theorem erratum_propOne_fixedQ_concrete_Q1 :
    Tendsto (fun M : ℕ ↦
      (∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin 3, ‖ω' q n‖ ^ 2) ω
        ∂ricianProductMeasure M 3 1 1 1 1 1) -
        propOneLogFormula M 1 1 1 1 1) atTop atTop ∧
    ¬ Tendsto (fun M : ℕ ↦
      (∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ∑ n : Fin 3, ‖ω' q n‖ ^ 2) ω
        ∂ricianProductMeasure M 3 1 1 1 1 1) /
        propOneLogFormula M 1 1 1 1 1) atTop (𝓝 1) :=
  ⟨erratum_propOne_fixedQ_sub_tendsto_atTop (L_r := 3) (Q := 1) (by omega) zero_le_one one_pos,
   erratum_propOne_fixedQ_div_not_tendsto_one (L_r := 3) (Q := 1) (by omega) zero_le_one one_pos⟩

/-- **Squared vs. linear LoS proportions in tap-0 maximum expectation**: under the tap-0
distribution $h_{q,1} \sim \mathcal{CN}(0, \kappa_d \rho_d^2 + M \kappa_r \rho_r^2)$, whenever
$\kappa_d^2 \rho_d^2 + M \kappa_r^2 \rho_r^2 < \kappa_d \rho_d^2 + M \kappa_r \rho_r^2$, the exact
expectation $\mathbb{E}[\max_q |h_{q,1}|^2] = (\kappa_d \rho_d^2 + M \kappa_r \rho_r^2) H_Q$ is
strictly greater than the squared-proportion expression
$(\kappa_d^2 \rho_d^2 + M \kappa_r^2 \rho_r^2) H_Q$. -/
theorem erratum_eq14_15_squaredKappa_expectation_ne {M L_r Q : ℕ} (hLr : 1 < L_r) [NeZero Q]
    {κ_d κ_r ρ_dSq ρ_rSq : ℝ} (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r)
    (hκr1 : κ_r ≤ 1) (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq)
    (hstrict : κ_d ^ 2 * ρ_dSq + (M : ℝ) * κ_r ^ 2 * ρ_rSq <
      κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq) :
    (κ_d ^ 2 * ρ_dSq + (M : ℝ) * κ_r ^ 2 * ρ_rSq) * (harmonic Q : ℝ) <
      ∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ‖ω' q ⟨0, by omega⟩‖ ^ 2) ω
        ∂ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq := by
  have _ := isProbabilityMeasure_ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq
  rw [integral_finFamilyMax_tapZero_eq hLr hκd0 hκd1 hκr0 hκr1 hρd hρr
    (iIndepFun_eval_ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq)
    (hasLaw_eval_ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq)]
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hHpos : (0 : ℝ) < (harmonic Q : ℝ) := by
    have hlt := ProbabilityTheory.lt_const_mul_harmonic_log_eulerMascheroni hQ1 one_pos
    simp only [inv_one, one_mul] at hlt
    have hlog_nn : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ1)
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  exact mul_lt_mul_of_pos_right hstrict hHpos

/-- **Disproof of squared-proportion Rényi law**: under the tap-0 distribution
$h_{q,1} \sim \mathcal{CN}(0, \kappa_d \rho_d^2 + M \kappa_r \rho_r^2)$, the maximum
$\max_q |h_{q,1}|^2$ does not have the law of
$(\kappa_d^2 \rho_d^2 + M \kappa_r^2 \rho_r^2) \sum_{j=1}^Q \frac{\gamma_j}{Q - j + 1}$ whenever
$\kappa_d^2 \rho_d^2 + M \kappa_r^2 \rho_r^2 < \kappa_d \rho_d^2 + M \kappa_r \rho_r^2$. -/
theorem erratum_eq14_squaredKappa_not_hasLaw {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {M L_r Q : ℕ} (hLr : 1 < L_r) [NeZero Q]
    {κ_d κ_r ρ_dSq ρ_rSq : ℝ} (hκd0 : 0 ≤ κ_d) (hκd1 : κ_d ≤ 1) (hκr0 : 0 ≤ κ_r)
    (hκr1 : κ_r ≤ 1) (hρd : 0 ≤ ρ_dSq) (hρr : 0 ≤ ρ_rSq)
    (hstrict : κ_d ^ 2 * ρ_dSq + (M : ℝ) * κ_r ^ 2 * ρ_rSq <
      κ_d * ρ_dSq + (M : ℝ) * κ_r * ρ_rSq)
    {γ : Fin Q → Ω' → ℝ} (hγlaw : ∀ j, HasLaw (γ j) (ProbabilityTheory.expMeasure 1) P') :
    ¬ HasLaw (ProbabilityTheory.finFamilyMax (fun q (ω : Fin Q → Fin L_r → ℂ) ↦
        ‖ω q ⟨0, by omega⟩‖ ^ 2))
      (P'.map (fun ω' ↦
        (κ_d ^ 2 * ρ_dSq + (M : ℝ) * κ_r ^ 2 * ρ_rSq) * ProbabilityTheory.renyiExpSumRev γ ω'))
      (ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq) := by
  intro hlaw_sq
  have _ := isProbabilityMeasure_ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq
  let c : ℝ := κ_d ^ 2 * ρ_dSq + (M : ℝ) * κ_r ^ 2 * ρ_rSq
  have hint_id1 : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure 1) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure one_pos 1
  have hint_exp : ∀ j : Fin Q, Integrable (γ j) P' := fun j ↦
    (hγlaw j).integrable_comp hint_id1
  have hmean_exp : ∀ j : Fin Q, ∫ ω', γ j ω' ∂P' = 1 := fun j ↦ by
    rw [(hγlaw j).integral_eq, TauCeti.Probability.integral_id_expMeasure one_pos, inv_one]
  have heq_renyi : ProbabilityTheory.renyiExpSumRev γ =
      fun ω' ↦ ∑ j : Fin Q, (((Q - (j : ℕ) : ℕ) : ℝ)⁻¹ * γ j ω') := by
    ext ω'
    rw [ProbabilityTheory.renyiExpSumRev_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_inv_mul]
  have hint_renyi : Integrable (ProbabilityTheory.renyiExpSumRev γ) P' := by
    rw [heq_renyi]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hint_exp j).const_mul _
  have hint_rhs : Integrable (fun ω' ↦ c * ProbabilityTheory.renyiExpSumRev γ ω') P' :=
    hint_renyi.const_mul c
  have hmean_renyi : ∫ ω', ProbabilityTheory.renyiExpSumRev γ ω' ∂P' = (harmonic Q : ℝ) := by
    rw [heq_renyi, integral_finsetSum Finset.univ fun j _ ↦ (hint_exp j).const_mul _]
    simp_rw [integral_const_mul, hmean_exp, mul_one]
    have hrev : (∑ j : Fin Q, (((Q - (j : ℕ) : ℕ) : ℝ))⁻¹) =
        ∑ j : Fin Q, (((j : ℕ) + 1 : ℝ))⁻¹ := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
      rw [Fin.revPerm_apply]
      have hj : (j : ℕ) < Q := j.isLt
      have hsub : (Fin.rev j : ℕ) + 1 = Q - (j : ℕ) := by rw [Fin.val_rev]; omega
      rw [← hsub]; push_cast; rfl
    rw [hrev, harmonic, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; rfl
  have hEq_int :
      ∫ ω, ProbabilityTheory.finFamilyMax (fun q (ω' : Fin Q → Fin L_r → ℂ) ↦
          ‖ω' q ⟨0, by omega⟩‖ ^ 2) ω ∂ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq =
        c * (harmonic Q : ℝ) := by
    have h1 : ∫ ω, ProbabilityTheory.finFamilyMax (fun q (ω' : Fin Q → Fin L_r → ℂ) ↦
          ‖ω' q ⟨0, by omega⟩‖ ^ 2) ω ∂ricianProductMeasure M L_r Q κ_d κ_r ρ_dSq ρ_rSq =
        ∫ x : ℝ, x ∂(P'.map (fun ω' ↦ c * ProbabilityTheory.renyiExpSumRev γ ω')) :=
      hlaw_sq.integral_eq
    have h2 : ∫ x : ℝ, x ∂(P'.map (fun ω' ↦ c * ProbabilityTheory.renyiExpSumRev γ ω')) =
        ∫ ω', c * ProbabilityTheory.renyiExpSumRev γ ω' ∂P' := by
      simpa using integral_map hint_rhs.aemeasurable aestronglyMeasurable_id
    rw [h1, h2, integral_const_mul, hmean_renyi]
  have hlt := erratum_eq14_15_squaredKappa_expectation_ne hLr hκd0 hκd1 hκr0 hκr1 hρd hρr hstrict
    (Q := Q)
  linarith

/-- Concrete squared-proportion counterexample at $M = 2$, $L_r = 3$, $Q = 2$,
$\kappa_d = \kappa_r = 1/2$, $\rho_d^2 = \rho_r^2 = 1$: the exact tap-0 maximum expectation is
$9/4$, whereas the squared-proportion expression evaluates to $9/8 < 9/4$, and the
squared-proportion Rényi law fails on the i.i.d. `expMeasure 1` product space. -/
theorem erratum_eq14_15_concrete_witness :
    (∫ ω, ProbabilityTheory.finFamilyMax (fun q ω' ↦ ‖ω' q ⟨0, by omega⟩‖ ^ 2) ω
        ∂ricianProductMeasure 2 3 2 (1 / 2) (1 / 2) 1 1 = 9 / 4) ∧
    (((1 / 2 : ℝ) ^ 2 * 1 + (2 : ℝ) * (1 / 2) ^ 2 * 1) * (harmonic 2 : ℝ) = 9 / 8) ∧
    (¬ HasLaw (ProbabilityTheory.finFamilyMax (fun q (ω : Fin 2 → Fin 3 → ℂ) ↦
        ‖ω q ⟨0, by omega⟩‖ ^ 2))
      ((Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.expMeasure (1 : ℝ)).map
        (fun ω' ↦ ((1 / 2 : ℝ) ^ 2 * 1 + (2 : ℝ) * (1 / 2) ^ 2 * 1) *
          ProbabilityTheory.renyiExpSumRev (fun j (x : Fin 2 → ℝ) ↦ x j) ω'))
      (ricianProductMeasure 2 3 2 (1 / 2) (1 / 2) 1 1)) := by
  have _ := isProbabilityMeasure_ricianProductMeasure 2 3 2 (1 / 2) (1 / 2) 1 1
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure
      (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.expMeasure (1 : ℝ)) := inferInstance
  have hH2 : (harmonic 2 : ℝ) = 3 / 2 := by
    rw [harmonic_succ, harmonic_succ, harmonic_zero]
    push_cast
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_finFamilyMax_tapZero_eq (M := 2) (L_r := 3) (Q := 2) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (iIndepFun_eval_ricianProductMeasure 2 3 2 (1 / 2) (1 / 2) 1 1)
      (hasLaw_eval_ricianProductMeasure 2 3 2 (1 / 2) (1 / 2) 1 1), hH2]
    norm_num
  · rw [hH2]; norm_num
  · refine erratum_eq14_squaredKappa_not_hasLaw (M := 2) (L_r := 3) (Q := 2) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, ?_⟩
    simpa [Function.eval] using
      Measure.pi_map_eval (μ := fun _ : Fin 2 ↦ ProbabilityTheory.expMeasure (1 : ℝ)) j

end SourceErrataCounterexamples

end Papers.arxiv_2110_12799
