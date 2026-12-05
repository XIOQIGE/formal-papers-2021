module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2108_06007.OptimalThresholds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Multi-Sensor Extension, Parametric Tradeoff Properties, and Fig. 5 Witnesses

Formalization of Remark 1 (`AgeVSenergy.tex:184–185`) and Section VI (`\label{sec:simulation}`,
`AgeVSenergy.tex:525–568`) of `AgeVSenergy.tex`
(`arXiv:2108.06007v1`) under standard Lean axioms:

- **Remark 1 (`AgeVSenergy.tex:184–185`)**:
  - Multi-sensor orthogonal frequency bands decoupling and additive two-thresholds optimality:
    `multiSensor_orthogonal_optimal`.
  - Round-robin scheduling (`N ≥ 1` slots per round): `roundLinearAge`,
    `roundTimeAvgAoIR_eq_slotAvg_add_half`, `roundRobinScaledParams`,
    `roundRobin_finiteHorizonAvgCost_eq`, `roundRobin_redefinedSlot_optimal`.
- **Section VI parametric tradeoff properties (Figs. 6–8)**:
  `mkParamsWithOmega`, `mkParamsWithES`, `mkParamsWithET`, `optWeightedCost_mono_ω`,
  `optWeightedCost_concave_ω`, `optWeightedCost_mono_eS`, `optWeightedCost_mono_eT`,
  `twoThreshold_dominates_singleThreshold_of_fig5b`, `fig8_zeroSensing_singleThreshold_witness`.
- **Exact Section VI Fig. 5(a)–(c) optimal threshold policies**:
  `closedFormWeightedCostQ`, `fig5aParams`, `fig5bParams`, `fig5cParams`,
  `fig5a_optimal_policy` (`(1, 3)`), `fig5b_optimal_policy` (`(3, 8)`),
  `fig5c_optimal_policy` (`(2, 10)`), and `fig5_comparative_thresholds`.

## Source correspondence

Anchored to `AgeVSenergy.tex` (`arXiv:2108.06007v1`, Section II.B
Remark 1, lines 184–185, and Section VI `\label{sec:simulation}`, lines 525–568).

## Formalization Notes

None (at `AgeVSenergy.tex:559`, the prose swaps the parameter labels `E_t = 0, E_s = 2` relative
to Fig. 8's legend `E_t = 2, E_s = 0` and Theorem 3's `E_s = 0` corollary at line 517;
`fig8_zeroSensing_singleThreshold_witness` matches Fig. 8's legend `E_s = 0, E_t = 2`).
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Remark 1: Multi-Sensor Orthogonal Frequency Bands and Round-Robin Extension -/

/-- Remark 1 (`AgeVSenergy.tex:184–185`, orthogonal frequency bands): for `M` independent
sensors on orthogonal bands with parameters `params s` and initial states `x₀ s`, selecting an
optimal two-thresholds stationary policy for each sensor independently minimizes the total
multi-sensor weighted cost across all per-sensor Markov policies. -/
theorem multiSensor_orthogonal_optimal {M : ℕ} (params : Fin M → StatusUpdateParams)
    (x₀ : Fin M → AoIState) :
    ∃ (θT θR : Fin M → ℕ) (hT : ∀ s, 1 ≤ θT s) (hTR : ∀ s, θT s ≤ θR s)
      (gStar : Fin M → ℝ),
      (∀ s, gStar s = closedFormWeightedCost (params s) (θT s) (θR s) - 1 / 2) ∧
      Filter.Tendsto (fun K ↦ ∑ s : Fin M,
        finiteHorizonAvgCost (params s)
          (twoThresholdPolicy (θT s) (θR s) (hT s) (hTR s)).toPolicy.toMarkov (x₀ s) K)
        Filter.atTop (nhds (∑ s : Fin M, gStar s)) ∧
      (∀ (π : Fin M → MarkovPolicy),
        ∑ s : Fin M, avgCostLimsup (params s)
          (twoThresholdPolicy (θT s) (θR s) (hT s) (hTR s)).toPolicy.toMarkov (x₀ s) ≤
        ∑ s : Fin M, avgCostLimsup (params s) (π s) (x₀ s)) ∧
      (∀ (π : Fin M → MarkovPolicy) (c : Fin M → ℝ),
        (∀ s, HasAvgCost (params s) (π s) (x₀ s) (c s)) →
        ∑ s : Fin M, gStar s ≤ ∑ s : Fin M, c s) := by
  have hsingle := fun s : Fin M ↦ exists_twoThreshold_optimal_avgPolicy (params s)
  choose θT θR hT hTR gStar hg havg hlim hhas using hsingle
  refine ⟨θT, θR, hT, hTR, gStar, hg, ?_, fun π ↦ ?_, fun π c hc ↦ ?_⟩
  · have hsum : ∀ s : Finset (Fin M), Filter.Tendsto (fun K ↦ ∑ i ∈ s,
        finiteHorizonAvgCost (params i)
          (twoThresholdPolicy (θT i) (θR i) (hT i) (hTR i)).toPolicy.toMarkov (x₀ i) K)
        Filter.atTop (nhds (∑ i ∈ s, gStar i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (havg a (x₀ a)).add ih
    exact hsum Finset.univ
  · exact Finset.sum_le_sum fun s _ ↦ hlim s (π s) (x₀ s)
  · exact Finset.sum_le_sum fun s _ ↦ hhas s (π s) (x₀ s) (hc s)

/-- Continuous-time physical AoI trajectory under round-robin scheduling with round duration `N`,
where a scheduling round equals `N` physical time units and the slot-start AoI at round `k` is
`N * a k`. -/
noncomputable def roundLinearAge (N : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  (N : ℝ) * slotLinearAge a (t / N)

theorem roundLinearAge_def (N : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    roundLinearAge N a t = (N : ℝ) * slotLinearAge a (t / N) := by
  unfold roundLinearAge; rfl

theorem roundLinearAge_apply (N : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    roundLinearAge N a t = (N : ℝ) * slotLinearAge a (t / N) :=
  roundLinearAge_def N a t

/-- On each scheduling round `[k * N, (k + 1) * N)`, `roundLinearAge N a t` grows linearly with
unit slope from `(N : ℝ) * a k`. -/
theorem roundLinearAge_eq_on_round {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) {k : ℕ} {t : ℝ}
    (hk : ((k * N : ℕ) : ℝ) ≤ t) (ht : t < (((k + 1) * N : ℕ) : ℝ)) :
    roundLinearAge N a t = (N : ℝ) * a k + (t - ((k * N : ℕ) : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlo : (k : ℝ) ≤ t / (N : ℝ) := by
    rw [le_div_iff₀ hNpos]; push_cast at hk; exact hk
  have hhi : t / (N : ℝ) < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hNpos]; push_cast at ht; linarith
  rw [roundLinearAge_apply, slotLinearAge_eq_on_slot a hlo hhi]
  push_cast; field_simp [hNpos.ne']

/-- Remark 1 (`AgeVSenergy.tex:185`, redefined-slot trapezoid identity): over `K ≥ 1` scheduling
rounds of length `N ≥ 1`, the physical time-average AoI on `[0, K * N]` equals
`N * ((∑ k ∈ range K, aR k) / K + 1 / 2)`. -/
theorem roundTimeAvgAoIR_eq_slotAvg_add_half {N : ℕ} (hN : 1 ≤ N) (aR : ℕ → ℝ) {K : ℕ}
    (hK : 1 ≤ K) :
    (∫ t in (0 : ℝ)..((K * N : ℕ) : ℝ), roundLinearAge N aR t) / ((K * N : ℕ) : ℝ) =
      (N : ℝ) * ((∑ k ∈ Finset.range K, aR k) / K + 1 / 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hmul_eq : (∫ t in (0 : ℝ)..((K * N : ℕ) : ℝ), roundLinearAge N aR t) =
      (N : ℝ) * ((N : ℝ) * ∫ u in (0 : ℝ)..(K : ℝ), slotLinearAge aR u) := by
    simp_rw [roundLinearAge_apply]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (slotLinearAge aR) hNpos.ne', smul_eq_mul, zero_div]
    push_cast
    rw [mul_div_cancel_right₀ _ hNpos.ne']
  rw [hmul_eq, ← timeAvgAoIR_eq_slotAvg_add_half aR hK]
  push_cast; field_simp [hNpos.ne', hKpos.ne']

/-- Rescaled MDP parameters obtained by dividing `ω` by round length `N ≥ 1` when redefining a
slot as a scheduling round of length `N`. -/
noncomputable def roundRobinScaledParams (params : StatusUpdateParams) (N : ℕ) (hN : 1 ≤ N) :
    StatusUpdateParams where
  p := params.p
  eS := params.eS
  eT := params.eT
  ω := params.ω / (N : ℝ)
  hp0 := params.hp0
  hp1 := params.hp1
  heS := params.heS
  heT := params.heT
  hω := div_pos params.hω (Nat.cast_pos.mpr hN)

@[simp]
theorem roundRobinScaledParams_p (params : StatusUpdateParams) (N : ℕ) (hN : 1 ≤ N) :
    (roundRobinScaledParams params N hN).p = params.p := by
  unfold roundRobinScaledParams; rfl

@[simp]
theorem roundRobinScaledParams_eS (params : StatusUpdateParams) (N : ℕ) (hN : 1 ≤ N) :
    (roundRobinScaledParams params N hN).eS = params.eS := by
  unfold roundRobinScaledParams; rfl

@[simp]
theorem roundRobinScaledParams_eT (params : StatusUpdateParams) (N : ℕ) (hN : 1 ≤ N) :
    (roundRobinScaledParams params N hN).eT = params.eT := by
  unfold roundRobinScaledParams; rfl

@[simp]
theorem roundRobinScaledParams_ω (params : StatusUpdateParams) (N : ℕ) (hN : 1 ≤ N) :
    (roundRobinScaledParams params N hN).ω = params.ω / (N : ℝ) := by
  unfold roundRobinScaledParams; rfl

/-- Physical round-robin `K`-round weighted average cost equals `N` times the normalized MDP
finite-horizon average cost with rescaled weight `ω / N`. -/
theorem roundRobin_finiteHorizonAvgCost_eq (params : StatusUpdateParams) {N : ℕ} (hN : 1 ≤ N)
    (π : MarkovPolicy) (x₀ : AoIState) (K : ℕ) :
    (N : ℝ) * finiteHorizonAvgAoIR params.p params.hp0.le params.hp1.le π x₀ K +
        params.ω * finiteHorizonAvgEnergy params π x₀ K =
      (N : ℝ) * finiteHorizonAvgCost (roundRobinScaledParams params N hN) π x₀ K := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [finiteHorizonAvgCost_eq_add]
  have hE : finiteHorizonAvgEnergy (roundRobinScaledParams params N hN) π x₀ K =
      finiteHorizonAvgEnergy params π x₀ K := rfl
  have hA : finiteHorizonAvgAoIR (roundRobinScaledParams params N hN).p
        (roundRobinScaledParams params N hN).hp0.le
        (roundRobinScaledParams params N hN).hp1.le π x₀ K =
      finiteHorizonAvgAoIR params.p params.hp0.le params.hp1.le π x₀ K := rfl
  rw [hE, hA, roundRobinScaledParams_ω]
  field_simp [hNne]

/-- Remark 1 (`AgeVSenergy.tex:185`, round-robin optimality): under round-robin scheduling with
round length `N ≥ 1`, there exists a two-thresholds stationary policy `twoThresholdPolicy θT θR`
minimizing the physical weighted round-robin cost `N * avgAoIR + ω * avgEnergy` over all Markov
policies. -/
theorem roundRobin_redefinedSlot_optimal (params : StatusUpdateParams) {N : ℕ} (hN : 1 ≤ N) :
    let params' := roundRobinScaledParams params N hN
    ∃ (θT θR : ℕ) (hT : 1 ≤ θT) (hTR : θT ≤ θR) (dStar eStar : ℝ),
      dStar = closedFormAoIR params.p θT θR - 1 / 2 ∧
      eStar = closedFormEnergy params θT θR ∧
      (∀ x₀ : AoIState,
        HasAvgAoIR params.p params.hp0.le params.hp1.le
          (twoThresholdPolicy θT θR hT hTR).toPolicy.toMarkov x₀ dStar ∧
        HasAvgEnergy params
          (twoThresholdPolicy θT θR hT hTR).toPolicy.toMarkov x₀ eStar) ∧
      (∀ (π : MarkovPolicy) (x₀ : AoIState),
        avgCostLimsup params' (twoThresholdPolicy θT θR hT hTR).toPolicy.toMarkov x₀ ≤
          avgCostLimsup params' π x₀) ∧
      (∀ (π : MarkovPolicy) (x₀ : AoIState) {d e : ℝ},
        HasAvgAoIR params.p params.hp0.le params.hp1.le π x₀ d →
        HasAvgEnergy params π x₀ e →
        (N : ℝ) * dStar + params.ω * eStar ≤ (N : ℝ) * d + params.ω * e) := by
  intro params'
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨θT, θR, hT, hTR, gStar, hg, _, hlim, hopt⟩ :=
    exists_twoThreshold_optimal_avgPolicy params'
  refine ⟨θT, θR, hT, hTR, closedFormAoIR params.p θT θR - 1 / 2,
    closedFormEnergy params θT θR, rfl, rfl, fun x₀ ↦ ?_, hlim, fun π x₀ d e hd he ↦ ?_⟩
  · exact ⟨hasAvgAoIR_twoThresholdPolicy params θT θR hT hTR x₀,
      hasAvgEnergy_twoThresholdPolicy params θT θR hT hTR x₀⟩
  · have hc' : HasAvgCost params' π x₀ (d + params'.ω * e) :=
      hasAvgCost_of_hasAvgAoIR_of_hasAvgEnergy params' hd he
    have hle := hopt π x₀ hc'
    have hAoI_eq : closedFormAoIR params'.p θT θR = closedFormAoIR params.p θT θR := by
      simp [closedFormAoIR_def, params']
    have hE_eq : closedFormEnergy params' θT θR = closedFormEnergy params θT θR := by
      simp [closedFormEnergy_def, params']
    have hg_eq : gStar = closedFormAoIR params.p θT θR - 1 / 2 +
        params'.ω * closedFormEnergy params θT θR := by
      rw [hg, closedFormWeightedCost_def, hAoI_eq, hE_eq]; ring
    rw [hg_eq] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hNpos.le
    have hNω : (N : ℝ) * params'.ω = params.ω := by
      dsimp [params']; rw [roundRobinScaledParams_ω, mul_div_cancel₀ _ hNpos.ne']
    rw [mul_add, ← mul_assoc, hNω, mul_add, ← mul_assoc, hNω] at hmul
    linarith

/-! ### Section VI Parametric Monotonicity and Concavity Properties (Figs. 6–8) -/

/-- Parameter record obtained from `params` by replacing the weighting factor with `ω > 0`. -/
def mkParamsWithOmega (params : StatusUpdateParams) (ω : ℝ) (hω : 0 < ω) :
    StatusUpdateParams where
  p := params.p
  eS := params.eS
  eT := params.eT
  ω := ω
  hp0 := params.hp0
  hp1 := params.hp1
  heS := params.heS
  heT := params.heT
  hω := hω

/-- Parameter record obtained from `params` by replacing the sensing energy with `eS ≥ 0`. -/
def mkParamsWithES (params : StatusUpdateParams) (eS : ℝ) (heS : 0 ≤ eS) :
    StatusUpdateParams where
  p := params.p
  eS := eS
  eT := params.eT
  ω := params.ω
  hp0 := params.hp0
  hp1 := params.hp1
  heS := heS
  heT := params.heT
  hω := params.hω

/-- Parameter record obtained from `params` by replacing the transmit energy with `eT > 0`. -/
def mkParamsWithET (params : StatusUpdateParams) (eT : ℝ) (heT : 0 < eT) :
    StatusUpdateParams where
  p := params.p
  eS := params.eS
  eT := eT
  ω := params.ω
  hp0 := params.hp0
  hp1 := params.hp1
  heS := params.heS
  heT := heT
  hω := params.hω

private lemma closedFormEnergy_pos (params : StatusUpdateParams) {θT θR : ℕ}
    (hT : 1 ≤ θT) (hTR : θT ≤ θR) :
    0 < closedFormEnergy params θT θR := by
  rw [closedFormEnergy_def]
  have h1pT : 0 < 1 - params.p ^ θT :=
    sub_pos.mpr (pow_lt_one₀ params.hp0.le params.hp1 (Nat.ne_of_gt hT))
  have h1p : 0 < 1 - params.p := sub_pos.mpr params.hp1
  have hD := stationaryDenom_pos params.hp0 params.hp1 hT hTR
  have hnum : 0 < (1 - params.p ^ θT) / (1 - params.p) * params.eT + params.eS := by
    have hterm : 0 < (1 - params.p ^ θT) / (1 - params.p) * params.eT :=
      mul_pos (div_pos h1pT h1p) params.heT
    linarith [params.heS]
  exact div_pos hnum hD

/-- Optimal weighted cost is strictly increasing in the weighting factor `ω` (Fig. 6). -/
theorem optWeightedCost_mono_ω (params : StatusUpdateParams) {ω₁ ω₂ : ℝ}
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hω_le : ω₁ ≤ ω₂)
    {θT₁ θR₁ θT₂ θR₂ : ℕ} (hT₁ : 1 ≤ θT₁) (hTR₁ : θT₁ ≤ θR₁)
    (hT₂ : 1 ≤ θT₂) (hTR₂ : θT₂ ≤ θR₂)
    (hopt₁ : ∀ (π : MarkovPolicy) {c : ℝ},
      HasAvgCost (mkParamsWithOmega params ω₁ hω₁) π AoIState.init c →
      closedFormWeightedCost (mkParamsWithOmega params ω₁ hω₁) θT₁ θR₁ - 1 / 2 ≤ c) :
    closedFormWeightedCost (mkParamsWithOmega params ω₁ hω₁) θT₁ θR₁ ≤
      closedFormWeightedCost (mkParamsWithOmega params ω₂ hω₂) θT₂ θR₂ := by
  have h1 := twoThreshold_minimizes_closedFormWeightedCost (mkParamsWithOmega params ω₁ hω₁)
    hT₁ hTR₁ hopt₁ hT₂ hTR₂
  have hE_nonneg : 0 ≤ closedFormEnergy (mkParamsWithOmega params ω₁ hω₁) θT₂ θR₂ :=
    (closedFormEnergy_pos _ hT₂ hTR₂).le
  have h2 : closedFormWeightedCost (mkParamsWithOmega params ω₁ hω₁) θT₂ θR₂ ≤
      closedFormWeightedCost (mkParamsWithOmega params ω₂ hω₂) θT₂ θR₂ := by
    simp only [closedFormWeightedCost_def, mkParamsWithOmega, closedFormEnergy_def] at hE_nonneg ⊢
    nlinarith
  exact h1.trans h2

/-- Optimal weighted cost is concave in the weighting factor `ω` (Fig. 6,
`AgeVSenergy.tex:535`). -/
theorem optWeightedCost_concave_ω (params : StatusUpdateParams) {ω₁ ω₂ ω₃ t : ℝ}
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hω₃ : 0 < ω₃)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hω₃_eq : ω₃ = (1 - t) * ω₁ + t * ω₂)
    {θT₁ θR₁ θT₂ θR₂ θT₃ θR₃ : ℕ}
    (hT₁ : 1 ≤ θT₁) (hTR₁ : θT₁ ≤ θR₁)
    (hT₂ : 1 ≤ θT₂) (hTR₂ : θT₂ ≤ θR₂)
    (hT₃ : 1 ≤ θT₃) (hTR₃ : θT₃ ≤ θR₃)
    (hopt₁ : ∀ (π : MarkovPolicy) {c : ℝ},
      HasAvgCost (mkParamsWithOmega params ω₁ hω₁) π AoIState.init c →
      closedFormWeightedCost (mkParamsWithOmega params ω₁ hω₁) θT₁ θR₁ - 1 / 2 ≤ c)
    (hopt₂ : ∀ (π : MarkovPolicy) {c : ℝ},
      HasAvgCost (mkParamsWithOmega params ω₂ hω₂) π AoIState.init c →
      closedFormWeightedCost (mkParamsWithOmega params ω₂ hω₂) θT₂ θR₂ - 1 / 2 ≤ c) :
    (1 - t) * closedFormWeightedCost (mkParamsWithOmega params ω₁ hω₁) θT₁ θR₁ +
        t * closedFormWeightedCost (mkParamsWithOmega params ω₂ hω₂) θT₂ θR₂ ≤
      closedFormWeightedCost (mkParamsWithOmega params ω₃ hω₃) θT₃ θR₃ := by
  have h1 := twoThreshold_minimizes_closedFormWeightedCost (mkParamsWithOmega params ω₁ hω₁)
    hT₁ hTR₁ hopt₁ hT₃ hTR₃
  have h2 := twoThreshold_minimizes_closedFormWeightedCost (mkParamsWithOmega params ω₂ hω₂)
    hT₂ hTR₂ hopt₂ hT₃ hTR₃
  have hlin : (1 - t) * closedFormWeightedCost (mkParamsWithOmega params ω₁ hω₁) θT₃ θR₃ +
      t * closedFormWeightedCost (mkParamsWithOmega params ω₂ hω₂) θT₃ θR₃ =
      closedFormWeightedCost (mkParamsWithOmega params ω₃ hω₃) θT₃ θR₃ := by
    simp only [closedFormWeightedCost_def, mkParamsWithOmega, closedFormAoIR_def,
      closedFormEnergy_def]
    rw [hω₃_eq]; ring
  nlinarith [sub_nonneg.mpr ht1]

/-- Optimal weighted cost is nondecreasing in sensing energy `E_s` (Fig. 6). -/
theorem optWeightedCost_mono_eS (params : StatusUpdateParams) {eS₁ eS₂ : ℝ}
    (heS₁ : 0 ≤ eS₁) (heS₂ : 0 ≤ eS₂) (hle : eS₁ ≤ eS₂)
    {θT₁ θR₁ θT₂ θR₂ : ℕ} (hT₁ : 1 ≤ θT₁) (hTR₁ : θT₁ ≤ θR₁)
    (hT₂ : 1 ≤ θT₂) (hTR₂ : θT₂ ≤ θR₂)
    (hopt₁ : ∀ (π : MarkovPolicy) {c : ℝ},
      HasAvgCost (mkParamsWithES params eS₁ heS₁) π AoIState.init c →
      closedFormWeightedCost (mkParamsWithES params eS₁ heS₁) θT₁ θR₁ - 1 / 2 ≤ c) :
    closedFormWeightedCost (mkParamsWithES params eS₁ heS₁) θT₁ θR₁ ≤
      closedFormWeightedCost (mkParamsWithES params eS₂ heS₂) θT₂ θR₂ := by
  have h1 := twoThreshold_minimizes_closedFormWeightedCost (mkParamsWithES params eS₁ heS₁)
    hT₁ hTR₁ hopt₁ hT₂ hTR₂
  have hD : 0 < (θR₂ : ℝ) * (1 - params.p ^ θT₂) + (θT₂ : ℝ) * params.p ^ θT₂ :=
    stationaryDenom_pos params.hp0 params.hp1 hT₂ hTR₂
  have h2 : closedFormWeightedCost (mkParamsWithES params eS₁ heS₁) θT₂ θR₂ ≤
      closedFormWeightedCost (mkParamsWithES params eS₂ heS₂) θT₂ θR₂ := by
    simp only [closedFormWeightedCost_def, closedFormEnergy_def, mkParamsWithES]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) hD.le) params.hω.le)
  exact h1.trans h2

/-- Optimal weighted cost is nondecreasing in transmission energy `E_t`. -/
theorem optWeightedCost_mono_eT (params : StatusUpdateParams) {eT₁ eT₂ : ℝ}
    (heT₁ : 0 < eT₁) (heT₂ : 0 < eT₂) (hle : eT₁ ≤ eT₂)
    {θT₁ θR₁ θT₂ θR₂ : ℕ} (hT₁ : 1 ≤ θT₁) (hTR₁ : θT₁ ≤ θR₁)
    (hT₂ : 1 ≤ θT₂) (hTR₂ : θT₂ ≤ θR₂)
    (hopt₁ : ∀ (π : MarkovPolicy) {c : ℝ},
      HasAvgCost (mkParamsWithET params eT₁ heT₁) π AoIState.init c →
      closedFormWeightedCost (mkParamsWithET params eT₁ heT₁) θT₁ θR₁ - 1 / 2 ≤ c) :
    closedFormWeightedCost (mkParamsWithET params eT₁ heT₁) θT₁ θR₁ ≤
      closedFormWeightedCost (mkParamsWithET params eT₂ heT₂) θT₂ θR₂ := by
  have h1 := twoThreshold_minimizes_closedFormWeightedCost (mkParamsWithET params eT₁ heT₁)
    hT₁ hTR₁ hopt₁ hT₂ hTR₂
  have hD : 0 < (θR₂ : ℝ) * (1 - params.p ^ θT₂) + (θT₂ : ℝ) * params.p ^ θT₂ :=
    stationaryDenom_pos params.hp0 params.hp1 hT₂ hTR₂
  have hcoeff : 0 ≤ (1 - params.p ^ θT₂) / (1 - params.p) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ params.hp0.le params.hp1.le))
      (sub_pos.mpr params.hp1).le
  have h2 : closedFormWeightedCost (mkParamsWithET params eT₁ heT₁) θT₂ θR₂ ≤
      closedFormWeightedCost (mkParamsWithET params eT₂ heT₂) θT₂ θR₂ := by
    simp only [closedFormWeightedCost_def, closedFormEnergy_def, mkParamsWithET]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by nlinarith) hD.le) params.hω.le)
  exact h1.trans h2

/-! ### Exact Rational Closed-Form Cost Evaluator and Global Optimality Helper -/

/-- Exact rational evaluation of `closedFormWeightedCost` for rational parameters. -/
def closedFormWeightedCostQ (p eS eT ω : ℚ) (θT θR : ℕ) : ℚ :=
  (θT : ℚ) / 2 +
    (θR : ℚ) * ((θR : ℚ) - (θT : ℚ)) * (1 - p ^ θT) /
      (2 * ((θR : ℚ) * (1 - p ^ θT) + (θT : ℚ) * p ^ θT)) +
    1 / (1 - p) +
    ω * (((1 - p ^ θT) / (1 - p) * eT + eS) /
      ((θR : ℚ) * (1 - p ^ θT) + (θT : ℚ) * p ^ θT))

/-- Exact rational auxiliary parameter `A` for Theorem 3. -/
def coeffAQ (p : ℚ) (θT : ℕ) : ℚ :=
  (θT : ℚ) * p ^ θT / (1 - p ^ θT)

/-- Exact rational auxiliary parameter `B` for Theorem 3. -/
def coeffBQ (p eS eT : ℚ) (θT : ℕ) : ℚ :=
  eT / (1 - p) + eS / (1 - p ^ θT)

/-- Exact rational radicand `A^2 + θ_t A + 2 ω B` in Theorem 3. -/
def radQ (p eS eT ω : ℚ) (θT : ℕ) : ℚ :=
  let A := coeffAQ p θT
  let B := coeffBQ p eS eT θT
  A ^ 2 + (θT : ℚ) * A + 2 * ω * B

private lemma closedFormWeightedCost_eq_ratCast (params : StatusUpdateParams)
    {p eS eT ω : ℚ} (hp : params.p = (p : ℝ)) (heS : params.eS = (eS : ℝ))
    (heT : params.eT = (eT : ℝ)) (hω : params.ω = (ω : ℝ)) (θT θR : ℕ) :
    closedFormWeightedCost params θT θR = (closedFormWeightedCostQ p eS eT ω θT θR : ℝ) := by
  rw [closedFormWeightedCost_def, closedFormAoIR_def, closedFormEnergy_def,
    closedFormWeightedCostQ, hp, heS, heT, hω]
  push_cast; rfl

private lemma coeffA_eq_ratCast (params : StatusUpdateParams) {p : ℚ}
    (hp : params.p = (p : ℝ)) (θT : ℕ) :
    coeffA params.p θT = (coeffAQ p θT : ℝ) := by
  rw [coeffA_def, coeffAQ, hp]; push_cast; rfl

private lemma coeffB_eq_ratCast (params : StatusUpdateParams) {p eS eT : ℚ}
    (hp : params.p = (p : ℝ)) (heS : params.eS = (eS : ℝ)) (heT : params.eT = (eT : ℝ))
    (θT : ℕ) :
    coeffB params θT = (coeffBQ p eS eT θT : ℝ) := by
  rw [coeffB_def, coeffBQ, hp, heS, heT]; push_cast; rfl

private lemma realOptThetaR_interval_of_rat (params : StatusUpdateParams) {p eS eT ω : ℚ}
    (hp : params.p = (p : ℝ)) (heS : params.eS = (eS : ℝ)) (heT : params.eT = (eT : ℝ))
    (hω : params.ω = (ω : ℝ)) {t c : ℕ} (ht : 1 ≤ t)
    (hlo : ((c : ℚ) + coeffAQ p t) ^ 2 < radQ p eS eT ω t)
    (hhi : radQ p eS eT ω t < ((c + 1 : ℚ) + coeffAQ p t) ^ 2) :
    (c : ℝ) < realOptThetaR params t ∧ realOptThetaR params t < (c + 1 : ℝ) := by
  have hApos : 0 < coeffA params.p t := by
    rw [coeffA_def]
    exact div_pos (mul_pos (Nat.cast_pos.mpr ht) (pow_pos params.hp0 t))
      (sub_pos.mpr (pow_lt_one₀ params.hp0.le params.hp1 (Nat.ne_of_gt ht)))
  have hrad : (coeffA params.p t) ^ 2 + (t : ℝ) * coeffA params.p t +
      2 * params.ω * coeffB params t = (radQ p eS eT ω t : ℝ) := by
    rw [coeffA_eq_ratCast params hp t, coeffB_eq_ratCast params hp heS heT t, hω, radQ]
    push_cast; rfl
  have hloR : ((c : ℝ) + coeffA params.p t) ^ 2 <
      (coeffA params.p t) ^ 2 + (t : ℝ) * coeffA params.p t +
        2 * params.ω * coeffB params t := by
    rw [hrad, coeffA_eq_ratCast params hp t]
    exact_mod_cast hlo
  have hhiR : (coeffA params.p t) ^ 2 + (t : ℝ) * coeffA params.p t +
      2 * params.ω * coeffB params t < ((c + 1 : ℝ) + coeffA params.p t) ^ 2 := by
    rw [hrad, coeffA_eq_ratCast params hp t]
    exact_mod_cast hhi
  have hcA : 0 ≤ (c : ℝ) + coeffA params.p t := by positivity
  have hc1A : 0 ≤ (c + 1 : ℝ) + coeffA params.p t := by positivity
  have hsq1 : (c : ℝ) + coeffA params.p t <
      Real.sqrt ((coeffA params.p t) ^ 2 + (t : ℝ) * coeffA params.p t +
        2 * params.ω * coeffB params t) := by
    calc (c : ℝ) + coeffA params.p t
        = Real.sqrt (((c : ℝ) + coeffA params.p t) ^ 2) := (Real.sqrt_sq hcA).symm
      _ < Real.sqrt _ := Real.sqrt_lt_sqrt (sq_nonneg _) hloR
  have hBpos : 0 < coeffB params t := by
    rw [coeffB_def]
    exact add_pos_of_pos_of_nonneg (div_pos params.heT (sub_pos.mpr params.hp1))
      (div_nonneg params.heS (sub_nonneg.mpr (pow_le_one₀ params.hp0.le params.hp1.le)))
  have hsq2 : Real.sqrt ((coeffA params.p t) ^ 2 + (t : ℝ) * coeffA params.p t +
      2 * params.ω * coeffB params t) < (c + 1 : ℝ) + coeffA params.p t := by
    calc Real.sqrt _
        < Real.sqrt (((c + 1 : ℝ) + coeffA params.p t) ^ 2) :=
          Real.sqrt_lt_sqrt (by nlinarith [params.hω, sq_nonneg (coeffA params.p t)]) hhiR
      _ = (c + 1 : ℝ) + coeffA params.p t := Real.sqrt_sq hc1A
  rw [realOptThetaR_def]
  exact ⟨by linarith, by linarith⟩

/-- Boolean check certifying strict floor/ceiling brackets and strict optimality over `1..C`
for rational parameters. -/
def checkFig5Grid (p eS eT ω : ℚ) (C c θT₀ θR₀ : ℕ) : Bool :=
  (List.range' 1 C).all fun t ↦
    let a := coeffAQ p t
    let r := radQ p eS eT ω t
    let rLo := max t c
    let rHi := max t (c + 1)
    decide (((c : ℚ) + a) ^ 2 < r) &&
    decide (r < ((c + 1 : ℚ) + a) ^ 2) &&
    if t == θT₀ then
      decide (rLo == θR₀ ||
        closedFormWeightedCostQ p eS eT ω θT₀ θR₀ < closedFormWeightedCostQ p eS eT ω θT₀ rLo) &&
      decide (rHi == θR₀ ||
        closedFormWeightedCostQ p eS eT ω θT₀ θR₀ < closedFormWeightedCostQ p eS eT ω θT₀ rHi)
    else
      decide (closedFormWeightedCostQ p eS eT ω θT₀ θR₀ <
        closedFormWeightedCostQ p eS eT ω t rLo) &&
      decide (closedFormWeightedCostQ p eS eT ω θT₀ θR₀ <
        closedFormWeightedCostQ p eS eT ω t rHi)

private lemma fig5_global_min_of_rat (params : StatusUpdateParams)
    {p eS eT ω : ℚ} (hp : params.p = (p : ℝ)) (heS : params.eS = (eS : ℝ))
    (heT : params.eT = (eT : ℝ)) (hω : params.ω = (ω : ℝ))
    (C c θT₀ θR₀ : ℕ)
    (hC1 : 1 ≤ C) (hc_lt_C : c + 1 ≤ C)
    (hT₀1 : 1 ≤ θT₀) (hT₀_le_c : θT₀ ≤ c) (hT₀_lt_C : θT₀ < C) (hTR₀ : θT₀ ≤ θR₀)
    (hθR₀_mem : θR₀ = c ∨ θR₀ = c + 1)
    (hM_bnd : 2 * ω * ((eT + eS) / (1 - p)) < (C : ℚ) ^ 2)
    (hgrid : checkFig5Grid p eS eT ω C c θT₀ θR₀ = true) :
    (∀ (t r : ℕ), 1 ≤ t → t ≤ r → (t, r) ≠ (θT₀, θR₀) →
      closedFormWeightedCost params θT₀ θR₀ < closedFormWeightedCost params t r) ∧
    (∀ (t r : ℕ), 1 ≤ t → t ≤ r →
      closedFormWeightedCost params θT₀ θR₀ ≤ closedFormWeightedCost params t r) ∧
    (∀ x₀ : AoIState,
      HasAvgCost params (twoThresholdPolicy θT₀ θR₀ hT₀1 hTR₀).toPolicy.toMarkov x₀
        (closedFormWeightedCost params θT₀ θR₀ - 1 / 2)) ∧
    (∀ (π : MarkovPolicy) (x₀ : AoIState),
      avgCostLimsup params (twoThresholdPolicy θT₀ θR₀ hT₀1 hTR₀).toPolicy.toMarkov x₀ ≤
        avgCostLimsup params π x₀) ∧
    (∀ (π : MarkovPolicy) (x₀ : AoIState) {cost : ℝ},
      HasAvgCost params π x₀ cost → closedFormWeightedCost params θT₀ θR₀ - 1 / 2 ≤ cost) := by
  have hgrid_mem : ∀ t : ℕ, 1 ≤ t → t ≤ C →
      let a := coeffAQ p t
      let r := radQ p eS eT ω t
      let rLo := max t c
      let rHi := max t (c + 1)
      ((c : ℚ) + a) ^ 2 < r ∧ r < ((c + 1 : ℚ) + a) ^ 2 ∧
      (t = θT₀ →
        (rLo = θR₀ ∨
          closedFormWeightedCostQ p eS eT ω θT₀ θR₀ < closedFormWeightedCostQ p eS eT ω θT₀ rLo) ∧
        (rHi = θR₀ ∨
          closedFormWeightedCostQ p eS eT ω θT₀ θR₀ < closedFormWeightedCostQ p eS eT ω θT₀ rHi)) ∧
      (t ≠ θT₀ →
        closedFormWeightedCostQ p eS eT ω θT₀ θR₀ < closedFormWeightedCostQ p eS eT ω t rLo ∧
        closedFormWeightedCostQ p eS eT ω θT₀ θR₀ < closedFormWeightedCostQ p eS eT ω t rHi) := by
    intro t ht1 htC
    have ht_mem : t ∈ List.range' 1 C := List.mem_range'.mpr ⟨t - 1, by omega, by omega⟩
    have hball := List.all_eq_true.mp hgrid t ht_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hball
    rcases hball with ⟨⟨h1, h2⟩, hrest⟩
    refine ⟨h1, h2, fun hteq ↦ ?_, fun htne ↦ ?_⟩
    · rw [hteq]
      simp only [hteq, beq_self_eq_true, ↓reduceIte,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hrest
      exact hrest
    · simp only [beq_false_of_ne htne, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at hrest
      exact hrest
  have hC_ge_cut : lineSearchCutoff params ≤ C := by
    rw [lineSearchCutoff_def]
    refine max_le hC1 ?_
    have hM_real :
        2 * params.ω * ((params.eT + params.eS) / (1 - params.p)) < (C : ℝ) ^ 2 := by
      rw [hp, heS, heT, hω]; exact_mod_cast hM_bnd
    have hsqrt :
        Real.sqrt (2 * params.ω * ((params.eT + params.eS) / (1 - params.p))) < (C : ℝ) :=
      Real.sqrt_lt' (Nat.cast_pos.mpr hC1) |>.mpr hM_real
    have hfl :
        Nat.floor (Real.sqrt (2 * params.ω * ((params.eT + params.eS) / (1 - params.p)))) < C :=
      (Nat.floor_lt (Real.sqrt_nonneg _)).mpr hsqrt
    omega
  obtain ⟨_, hline⟩ := line_search_bound params
  have hdiag_mono : ∀ t : ℕ, C ≤ t →
      closedFormWeightedCost params C C ≤ closedFormWeightedCost params t t := by
    intro t hCt
    induction t, hCt using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact ih.trans (hline k (hC_ge_cut.trans hk)).2.2.2.le
  have hstrict : ∀ t r : ℕ, 1 ≤ t → t ≤ r → (t, r) ≠ (θT₀, θR₀) →
      closedFormWeightedCost params θT₀ θR₀ < closedFormWeightedCost params t r := by
    intro t r ht htr hne
    by_cases htC : t ≤ C
    · obtain ⟨hloQ, hhiQ, hsame, hdiff⟩ := hgrid_mem t ht htC
      obtain ⟨hc_lt, hlt_c1⟩ := realOptThetaR_interval_of_rat params hp heS heT hω ht hloQ hhiQ
      by_cases hteq : t = θT₀
      · have hr_ne : r ≠ θR₀ := fun h ↦ hne (Prod.ext hteq h)
        have htr' : θT₀ ≤ r := hteq ▸ htr
        have hr1 : 1 ≤ r := hT₀1.trans htr'
        have hc_lt' : (c : ℝ) < realOptThetaR params θT₀ := hteq ▸ hc_lt
        have hlt_c1' : realOptThetaR params θT₀ < (c + 1 : ℝ) := hteq ▸ hlt_c1
        have hsame' := hsame hteq
        rw [hteq] at hsame'
        obtain ⟨hlo_opt, hhi_opt⟩ := hsame'
        have hcost_c : closedFormWeightedCost params θT₀ θR₀ ≤
            closedFormWeightedCost params θT₀ c := by
          rcases hθR₀_mem with hR | hR
          · rw [hR]
          · have hmax : max θT₀ c = c := max_eq_right hT₀_le_c
            rcases hlo_opt with heq | hltQ
            · omega
            · rw [hmax] at hltQ
              rw [closedFormWeightedCost_eq_ratCast params hp heS heT hω,
                closedFormWeightedCost_eq_ratCast params hp heS heT hω]
              exact le_of_lt (by exact_mod_cast hltQ)
        have hcost_c1 : closedFormWeightedCost params θT₀ θR₀ ≤
            closedFormWeightedCost params θT₀ (c + 1) := by
          rcases hθR₀_mem with hR | hR
          · have hmax : max θT₀ (c + 1) = c + 1 := max_eq_right (by omega)
            rcases hhi_opt with heq | hltQ
            · omega
            · rw [hmax] at hltQ
              rw [closedFormWeightedCost_eq_ratCast params hp heS heT hω,
                closedFormWeightedCost_eq_ratCast params hp heS heT hω]
              exact le_of_lt (by exact_mod_cast hltQ)
          · rw [hR]
        have hlt_other : ∀ r' : ℕ, r' = c ∨ r' = c + 1 → r' ≠ θR₀ →
            closedFormWeightedCost params θT₀ θR₀ < closedFormWeightedCost params θT₀ r' := by
          intro r' hr' hr'ne
          rcases hr' with hr_eq | hr_eq
          · rw [hr_eq] at hr'ne ⊢
            rcases hθR₀_mem with hR | hR
            · exact absurd hR.symm hr'ne
            · have hmax : max θT₀ c = c := max_eq_right hT₀_le_c
              rcases hlo_opt with heq | hltQ
              · omega
              · rw [hmax] at hltQ
                rw [closedFormWeightedCost_eq_ratCast params hp heS heT hω,
                  closedFormWeightedCost_eq_ratCast params hp heS heT hω]
                exact_mod_cast hltQ
          · rw [hr_eq] at hr'ne ⊢
            rcases hθR₀_mem with hR | hR
            · have hmax : max θT₀ (c + 1) = c + 1 := max_eq_right (by omega)
              rcases hhi_opt with heq | hltQ
              · omega
              · rw [hmax] at hltQ
                rw [closedFormWeightedCost_eq_ratCast params hp heS heT hω,
                  closedFormWeightedCost_eq_ratCast params hp heS heT hω]
                exact_mod_cast hltQ
            · exact absurd hR.symm hr'ne
        rw [hteq]
        rcases lt_trichotomy r c with hr_lt_c | rfl | hr_gt_c
        · have hanti := closedFormWeightedCost_strictAnti_le_realOpt params hT₀1 hr1 hr_lt_c
            hc_lt'.le
          exact hcost_c.trans_lt hanti
        · exact hlt_other r (Or.inl rfl) hr_ne
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr_gt_c) with rfl | hr_gt_c1
          · exact hlt_other (c + 1) (Or.inr rfl) hr_ne
          · have hmono := closedFormWeightedCost_strictMono_ge_realOpt params hT₀1
              (by omega : 1 ≤ c + 1) (by push_cast; exact hlt_c1'.le) hr_gt_c1
            exact hcost_c1.trans_lt hmono
      · obtain ⟨hloQ', hhiQ'⟩ := hdiff hteq
        have hfl_eq : Nat.floor (realOptThetaR params t) = c := by
          rw [Nat.floor_eq_iff (realOptThetaR_pos params ht).le]
          exact ⟨hc_lt.le, hlt_c1⟩
        have hce_eq : Nat.ceil (realOptThetaR params t) = c + 1 := by
          rw [Nat.ceil_eq_iff (Nat.succ_ne_zero c)]
          exact ⟨by push_cast; exact hc_lt, by push_cast; exact hlt_c1.le⟩
        have hbest_eq : closedFormWeightedCost params θT₀ θR₀ <
            closedFormWeightedCost params t (bestThetaR params t) := by
          rw [bestThetaR_def, hfl_eq, hce_eq]; dsimp only
          split_ifs
          · rw [closedFormWeightedCost_eq_ratCast params hp heS heT hω,
              closedFormWeightedCost_eq_ratCast params hp heS heT hω]
            exact_mod_cast hhiQ'
          · rw [closedFormWeightedCost_eq_ratCast params hp heS heT hω,
              closedFormWeightedCost_eq_ratCast params hp heS heT hω]
            exact_mod_cast hloQ'
        exact hbest_eq.trans_le (closedFormWeightedCost_bestThetaR_le params ht htr).2
    · have ht_gt_C : C ≤ t := (Nat.lt_of_not_ge htC).le
      obtain ⟨_, _, _, hdiffC⟩ := hgrid_mem C hC1 le_rfl
      have hCne : C ≠ θT₀ := hT₀_lt_C.ne'
      have hloC := (hdiffC hCne).1
      rw [max_eq_left (by omega : c ≤ C)] at hloC
      have hlt_CC : closedFormWeightedCost params θT₀ θR₀ < closedFormWeightedCost params C C := by
        rw [closedFormWeightedCost_eq_ratCast params hp heS heT hω,
          closedFormWeightedCost_eq_ratCast params hp heS heT hω]
        exact_mod_cast hloC
      have hCC_le_tt := hdiag_mono t ht_gt_C
      have htt_le_tr := (hline t (hC_ge_cut.trans ht_gt_C)).2.2.1 r htr
      exact hlt_CC.trans_le (hCC_le_tt.trans htt_le_tr)
  have hle : ∀ t r : ℕ, 1 ≤ t → t ≤ r →
      closedFormWeightedCost params θT₀ θR₀ ≤ closedFormWeightedCost params t r := by
    intro t r ht htr
    by_cases h : (t, r) = (θT₀, θR₀)
    · cases h; exact le_rfl
    · exact (hstrict t r ht htr h).le
  have havg_this := hasAvgCost_twoThresholdPolicy params θT₀ θR₀ hT₀1 hTR₀
  refine ⟨hstrict, hle, havg_this, fun π x₀ ↦ ?_, fun π x₀ cost hc ↦ ?_⟩
  · obtain ⟨θT', θR', hT', hTR', _, hg', havg', hlim', _⟩ :=
      exists_twoThreshold_optimal_avgPolicy params
    have hcost_le := hle θT' θR' hT' hTR'
    rw [avgCostLimsup_eq_ofReal_of_hasAvgCost params (havg_this x₀)]
    have hlim_le : ENNReal.ofReal (closedFormWeightedCost params θT₀ θR₀ - 1 / 2) ≤
        avgCostLimsup params (twoThresholdPolicy θT' θR' hT' hTR').toPolicy.toMarkov x₀ := by
      rw [avgCostLimsup_eq_ofReal_of_hasAvgCost params (havg' x₀), hg']
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact hlim_le.trans (hlim' π x₀)
  · obtain ⟨θT', θR', hT', hTR', g', hg', _, _, hopt'⟩ :=
      exists_twoThreshold_optimal_avgPolicy params
    have hcost_le := hle θT' θR' hT' hTR'
    have hg_le := hopt' π x₀ hc
    rw [hg'] at hg_le
    linarith

/-! ### Exact Section VI Fig. 5(a)–(c) Optimal Policies and Tradeoff Witnesses -/

/-- System parameters for Fig. 5(a): `p = 0.2, E_s = 1, E_t = 1, ω = 2`. -/
noncomputable def fig5aParams : StatusUpdateParams :=
  ⟨1 / 5, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- System parameters for Fig. 5(b): `p = 0.2, E_s = 1, E_t = 1, ω = 15`. -/
noncomputable def fig5bParams : StatusUpdateParams :=
  ⟨1 / 5, 1, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- System parameters for Fig. 5(c): `p = 0.2, E_s = 1, E_t = 2, ω = 15`. -/
noncomputable def fig5cParams : StatusUpdateParams :=
  ⟨1 / 5, 1, 2, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Section VI Fig. 5(a): for `p = 0.2, E_s = 1, E_t = 1, ω = 2`, `(θ_t, θ_r) = (1, 3)` is the
unique strict global minimizer of `closedFormWeightedCost` (with value `219 / 52`, slot-start
`HasAvgCost = 193 / 52`) and is average-cost optimal over all Markov policies. -/
theorem fig5a_optimal_policy :
    closedFormWeightedCost fig5aParams 1 3 = 219 / 52 ∧
    (∀ (t r : ℕ), 1 ≤ t → t ≤ r → (t, r) ≠ (1, 3) →
      closedFormWeightedCost fig5aParams 1 3 < closedFormWeightedCost fig5aParams t r) ∧
    (∀ x₀ : AoIState,
      HasAvgCost fig5aParams (twoThresholdPolicy 1 3 (by omega) (by omega)).toPolicy.toMarkov x₀
        (193 / 52)) ∧
    (∀ (π : MarkovPolicy) (x₀ : AoIState),
      avgCostLimsup fig5aParams (twoThresholdPolicy 1 3 (by omega) (by omega)).toPolicy.toMarkov
        x₀ ≤ avgCostLimsup fig5aParams π x₀) ∧
    (∀ (π : MarkovPolicy) (x₀ : AoIState) {cost : ℝ},
      HasAvgCost fig5aParams π x₀ cost → (193 / 52 : ℝ) ≤ cost) := by
  have hp : fig5aParams.p = ((1 / 5 : ℚ) : ℝ) := by norm_num [fig5aParams]
  have heS : fig5aParams.eS = ((1 : ℚ) : ℝ) := by norm_num [fig5aParams]
  have heT : fig5aParams.eT = ((1 : ℚ) : ℝ) := by norm_num [fig5aParams]
  have hω : fig5aParams.ω = ((2 : ℚ) : ℝ) := by norm_num [fig5aParams]
  have hgrid : checkFig5Grid (1 / 5) 1 1 2 4 2 1 3 = true := by
    simp only [checkFig5Grid, List.range', List.all_cons, List.all_nil, Bool.and_true]
    norm_num [coeffAQ, coeffBQ, radQ, closedFormWeightedCostQ]
  have ⟨hstrict, _, havg, hlim, hopt⟩ :=
    fig5_global_min_of_rat fig5aParams hp heS heT hω 4 2 1 3 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (Or.inr rfl) (by norm_num) hgrid
  have hval : closedFormWeightedCost fig5aParams 1 3 = 219 / 52 := by
    rw [closedFormWeightedCost_eq_ratCast fig5aParams hp heS heT hω]
    norm_num [closedFormWeightedCostQ]
  have hval_sub : closedFormWeightedCost fig5aParams 1 3 - 1 / 2 = 193 / 52 := by linarith
  refine ⟨hval, hstrict, ?_, hlim, ?_⟩
  · intro x₀; simpa only [hval_sub] using havg x₀
  · intro π x₀ cost hc; simpa only [hval_sub] using hopt π x₀ hc

/-- Section VI Fig. 5(b): for `p = 0.2, E_s = 1, E_t = 1, ω = 15`, `(θ_t, θ_r) = (3, 8)` is the
unique strict global minimizer of `closedFormWeightedCost` (with value `7533 / 796`, slot-start
`HasAvgCost = 7135 / 796`) and is average-cost optimal over all Markov policies. -/
theorem fig5b_optimal_policy :
    closedFormWeightedCost fig5bParams 3 8 = 7533 / 796 ∧
    (∀ (t r : ℕ), 1 ≤ t → t ≤ r → (t, r) ≠ (3, 8) →
      closedFormWeightedCost fig5bParams 3 8 < closedFormWeightedCost fig5bParams t r) ∧
    (∀ x₀ : AoIState,
      HasAvgCost fig5bParams (twoThresholdPolicy 3 8 (by omega) (by omega)).toPolicy.toMarkov x₀
        (7135 / 796)) ∧
    (∀ (π : MarkovPolicy) (x₀ : AoIState),
      avgCostLimsup fig5bParams (twoThresholdPolicy 3 8 (by omega) (by omega)).toPolicy.toMarkov
        x₀ ≤ avgCostLimsup fig5bParams π x₀) ∧
    (∀ (π : MarkovPolicy) (x₀ : AoIState) {cost : ℝ},
      HasAvgCost fig5bParams π x₀ cost → (7135 / 796 : ℝ) ≤ cost) := by
  have hp : fig5bParams.p = ((1 / 5 : ℚ) : ℝ) := by norm_num [fig5bParams]
  have heS : fig5bParams.eS = ((1 : ℚ) : ℝ) := by norm_num [fig5bParams]
  have heT : fig5bParams.eT = ((1 : ℚ) : ℝ) := by norm_num [fig5bParams]
  have hω : fig5bParams.ω = ((15 : ℚ) : ℝ) := by norm_num [fig5bParams]
  have hgrid : checkFig5Grid (1 / 5) 1 1 15 9 8 3 8 = true := by
    simp only [checkFig5Grid, List.range', List.all_cons, List.all_nil, Bool.and_true]
    norm_num [coeffAQ, coeffBQ, radQ, closedFormWeightedCostQ]
  have ⟨hstrict, _, havg, hlim, hopt⟩ :=
    fig5_global_min_of_rat fig5bParams hp heS heT hω 9 8 3 8 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (by norm_num) hgrid
  have hval : closedFormWeightedCost fig5bParams 3 8 = 7533 / 796 := by
    rw [closedFormWeightedCost_eq_ratCast fig5bParams hp heS heT hω]
    norm_num [closedFormWeightedCostQ]
  have hval_sub : closedFormWeightedCost fig5bParams 3 8 - 1 / 2 = 7135 / 796 := by linarith
  refine ⟨hval, hstrict, ?_, hlim, ?_⟩
  · intro x₀; simpa only [hval_sub] using havg x₀
  · intro π x₀ cost hc; simpa only [hval_sub] using hopt π x₀ hc

/-- Section VI Fig. 5(c): for `p = 0.2, E_s = 1, E_t = 2, ω = 15`, `(θ_t, θ_r) = (2, 10)` is the
unique strict global minimizer of `closedFormWeightedCost` (with value `5559 / 484`, slot-start
`HasAvgCost = 5317 / 484`) and is average-cost optimal over all Markov policies. -/
theorem fig5c_optimal_policy :
    closedFormWeightedCost fig5cParams 2 10 = 5559 / 484 ∧
    (∀ (t r : ℕ), 1 ≤ t → t ≤ r → (t, r) ≠ (2, 10) →
      closedFormWeightedCost fig5cParams 2 10 < closedFormWeightedCost fig5cParams t r) ∧
    (∀ x₀ : AoIState,
      HasAvgCost fig5cParams (twoThresholdPolicy 2 10 (by omega) (by omega)).toPolicy.toMarkov x₀
        (5317 / 484)) ∧
    (∀ (π : MarkovPolicy) (x₀ : AoIState),
      avgCostLimsup fig5cParams (twoThresholdPolicy 2 10 (by omega) (by omega)).toPolicy.toMarkov
        x₀ ≤ avgCostLimsup fig5cParams π x₀) ∧
    (∀ (π : MarkovPolicy) (x₀ : AoIState) {cost : ℝ},
      HasAvgCost fig5cParams π x₀ cost → (5317 / 484 : ℝ) ≤ cost) := by
  have hp : fig5cParams.p = ((1 / 5 : ℚ) : ℝ) := by norm_num [fig5cParams]
  have heS : fig5cParams.eS = ((1 : ℚ) : ℝ) := by norm_num [fig5cParams]
  have heT : fig5cParams.eT = ((2 : ℚ) : ℝ) := by norm_num [fig5cParams]
  have hω : fig5cParams.ω = ((15 : ℚ) : ℝ) := by norm_num [fig5cParams]
  have hgrid : checkFig5Grid (1 / 5) 1 2 15 11 10 2 10 = true := by
    simp only [checkFig5Grid, List.range', List.all_cons, List.all_nil, Bool.and_true]
    norm_num [coeffAQ, coeffBQ, radQ, closedFormWeightedCostQ]
  have ⟨hstrict, _, havg, hlim, hopt⟩ :=
    fig5_global_min_of_rat fig5cParams hp heS heT hω 11 10 2 10 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (Or.inl rfl) (by norm_num) hgrid
  have hval : closedFormWeightedCost fig5cParams 2 10 = 5559 / 484 := by
    rw [closedFormWeightedCost_eq_ratCast fig5cParams hp heS heT hω]
    norm_num [closedFormWeightedCostQ]
  have hval_sub : closedFormWeightedCost fig5cParams 2 10 - 1 / 2 = 5317 / 484 := by linarith
  refine ⟨hval, hstrict, ?_, hlim, ?_⟩
  · intro x₀; simpa only [hval_sub] using havg x₀
  · intro π x₀ cost hc; simpa only [hval_sub] using hopt π x₀ hc

/-- Section VI Fig. 5(b) strict improvement over single-threshold policies (`θ_t = 1`): when
`E_s = 1 > 0`, the optimal two-thresholds policy `(3, 8)` strictly beats every single-threshold
policy `twoThresholdPolicy 1 r` (`AgeVSenergy.tex:547`). -/
theorem twoThreshold_dominates_singleThreshold_of_fig5b (r : ℕ) (hr : 1 ≤ r) :
    closedFormWeightedCost fig5bParams 3 8 < closedFormWeightedCost fig5bParams 1 r :=
  fig5b_optimal_policy.2.1 1 r le_rfl hr (by intro h; simp at h)

/-- Section VI Fig. 8 (`tradeoffe.eps`, `AgeVSenergy.tex:559`): with `p = 0.3, E_s = 0, E_t = 2`,
for any `ω > 0` there exists a single-threshold optimal stationary policy with `θ_t = 1`. -/
theorem fig8_zeroSensing_singleThreshold_witness {ω : ℝ} (hω : 0 < ω) :
    let params : StatusUpdateParams :=
      ⟨3 / 10, 0, 2, ω, by norm_num, by norm_num, le_rfl, by norm_num, hω⟩
    ∃ (θR : ℕ) (h1R : 1 ≤ θR) (gStar : ℝ),
      gStar = closedFormWeightedCost params 1 θR - 1 / 2 ∧
      (∀ x₀ : AoIState,
        HasAvgCost params (twoThresholdPolicy 1 θR le_rfl h1R).toPolicy.toMarkov x₀ gStar) ∧
      (∀ (π : MarkovPolicy) (x₀ : AoIState) {c : ℝ}, HasAvgCost params π x₀ c → gStar ≤ c) :=
  exists_singleThreshold_optimal_of_eS_eq_zero
    ⟨3 / 10, 0, 2, ω, by norm_num, by norm_num, le_rfl, by norm_num, hω⟩ rfl

/-- Section VI comparative threshold witness (`AgeVSenergy.tex:526`): if `(θT_a, θR_a)`,
`(θT_b, θR_b)`, and `(θT_c, θR_c)` are any average-cost optimal two-threshold pairs for Fig. 5(a),
5(b), and 5(c) respectively, then necessarily `(θT_a, θR_a) = (1, 3)`, `(θT_b, θR_b) = (3, 8)`,
`(θT_c, θR_c) = (2, 10)`, showing that increasing `ω` increases both thresholds while increasing
`E_t` decreases `θ_t` and increases `θ_r`. -/
theorem fig5_comparative_thresholds
    {θTa θRa θTb θRb θTc θRc : ℕ}
    (hTa : 1 ≤ θTa) (hTRa : θTa ≤ θRa)
    (hTb : 1 ≤ θTb) (hTRb : θTb ≤ θRb)
    (hTc : 1 ≤ θTc) (hTRc : θTc ≤ θRc)
    (hopta : ∀ (π : MarkovPolicy) {c : ℝ},
      HasAvgCost fig5aParams π AoIState.init c →
      closedFormWeightedCost fig5aParams θTa θRa - 1 / 2 ≤ c)
    (hoptb : ∀ (π : MarkovPolicy) {c : ℝ},
      HasAvgCost fig5bParams π AoIState.init c →
      closedFormWeightedCost fig5bParams θTb θRb - 1 / 2 ≤ c)
    (hoptc : ∀ (π : MarkovPolicy) {c : ℝ},
      HasAvgCost fig5cParams π AoIState.init c →
      closedFormWeightedCost fig5cParams θTc θRc - 1 / 2 ≤ c) :
    (θTa, θRa) = (1, 3) ∧ (θTb, θRb) = (3, 8) ∧ (θTc, θRc) = (2, 10) ∧
    θTa < θTb ∧ θRa < θRb ∧ θTc < θTb ∧ θRb < θRc := by
  have ha : (θTa, θRa) = (1, 3) := by
    by_contra hne
    have hlt := fig5a_optimal_policy.2.1 θTa θRa hTa hTRa hne
    have hle := twoThreshold_minimizes_closedFormWeightedCost fig5aParams hTa hTRa hopta
      (by omega : 1 ≤ 1) (by omega : 1 ≤ 3)
    linarith
  have hb : (θTb, θRb) = (3, 8) := by
    by_contra hne
    have hlt := fig5b_optimal_policy.2.1 θTb θRb hTb hTRb hne
    have hle := twoThreshold_minimizes_closedFormWeightedCost fig5bParams hTb hTRb hoptb
      (by omega : 1 ≤ 3) (by omega : 3 ≤ 8)
    linarith
  have hc : (θTc, θRc) = (2, 10) := by
    by_contra hne
    have hlt := fig5c_optimal_policy.2.1 θTc θRc hTc hTRc hne
    have hle := twoThreshold_minimizes_closedFormWeightedCost fig5cParams hTc hTRc hoptc
      (by omega : 1 ≤ 2) (by omega : 2 ≤ 10)
    linarith
  rcases Prod.ext_iff.mp ha with ⟨rfl, rfl⟩
  rcases Prod.ext_iff.mp hb with ⟨rfl, rfl⟩
  rcases Prod.ext_iff.mp hc with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩

end Papers.arxiv_2108_06007
