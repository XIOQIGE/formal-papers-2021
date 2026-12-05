module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalambos D. Charalambous, Christos
   Kourtellaris, Themistoklis Charalambous, "On the Fragile Rates of Linear Feedback Coding
   Schemes of Gaussian Channels with Memory", arXiv:2106.08610 (v1),
   https://arxiv.org/abs/2106.08610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08610.KalmanEntropy
public import Papers.arxiv_2106_08610.RateHierarchy
public import Papers.arxiv_2106_08610.RatioTest

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Causal Linear Feedback Optimality, Extremal Rates, and Probability-Space Counterexamples

This module establishes the reduction of arbitrary causal linear feedback coding strategies to
Butman's estimation-error feedback scheme (`butman1976` eq. (17)), derives the exact extremal
mutual information and rate characterizations of Theorem 1.2, Proposition 2.1, and Remark 1.1
on `maxMutualInfoLinear*` and `rateLinear*`, proves the measure-theoretic Theorem 2.1(b),
Corollary 2.1(b), Observation 1.1, and Proposition 2.2 on `IsARNoiseNoInit` and
`IsARNoiseWithInit` channels, and constructs genuine Gaussian probability-space counterexamples
for all compiled-source discrepancies under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_08610.exists_butman_dominating_causalLinearFeedback_noInit`,
  `exists_butman_dominating_causalLinearFeedback_withInit`: pointwise power dominance and exact
  mutual information preservation from any causal linear feedback strategy to Butman's Kalman
  estimation-error feedback scheme via a unit-lower-triangular affine equivalence.
* `Papers.arxiv_2106_08610.maxMutualInfoLinearTotal_eq_noInit`,
  `maxMutualInfoLinearTotal_eq_ratio_noInit`, `maxMutualInfoLinearPointwise_eq_noInit`,
  `maxMutualInfoLinearPointwise_eq_ratio_noInit`, `maxMutualInfoLinearTotalWithInit_eq`,
  `maxMutualInfoLinearTotalWithInit_eq_noInit`, `maxMutualInfoLinearPointwiseWithInit_eq`,
  `maxMutualInfoLinearPointwiseWithInit_eq_noInit`, `rateLinearTotalWithInit_eq_butmanP1Rate`,
  `rateLinearTotalWithInit_eq_butmanB1Rate`, `butmanP1Rate_c_zero_eq`,
  `rateLinearTotalWithInit_c_zero_eq`: Theorem 1.2(a)--(c), Proposition 2.1, Remark 1.1, and the
  memoryless pole reduction $c = 0$.
* `Papers.arxiv_2106_08610.theorem_2_1_b_noInit`, `corollary_2_1_b_withInit`,
  `observation_1_1_and_proposition_2_2_withInit`: measure-theoretic Theorem 2.1(b),
  Corollary 2.1(b), Observation 1.1, Proposition 2.2, and realization of Conclusion `(C)` and
  Theorem 1.3 on the actual channel.
* `Papers.arxiv_2106_08610.counterexample_inn_b_14a_prob`, `counterexample_inn_b_15_prob`,
  `counterexample_inn_b_16_17_prob`, `counterexample_ihara_8_chi2_prob`,
  `counterexample_observation_1_2_prob`: genuine Gaussian probability-space counterexamples for the
  compiled-source formula discrepancies and Observation 1.2.

## Source correspondence

* `arXiv:2106.08610v1`, Section I-A (`\label{butman_cs_1_new}`, Remark 1.1),
  Section I-B (Conclusion `(C)`, Theorem `\ref{thm_bg_1}`), Section I-C (Observation 1.1,
  Assumptions `\ref{ass:a1}`, `\label{ihara_8}`--`\label{ihara_8_aaa}`, Theorem `\ref{thm:ip}`),
  Section I-D (Figure `\ref{fig:comparison2}`, Observation 1.2), and Section II (Theorem
  `\ref{thm_batman_gen}` part (b), Corollary `\ref{cor_batman_gen_a}`, Proposition 2.1, and
  Proposition `\ref{prop_but}`).

## Formalization Notes

See `README.md#formalization-notes` for compiled-source formula discrepancies verified
measure-theoretically on genuine Gaussian probability spaces by `counterexample_inn_b_14a_prob`,
`counterexample_inn_b_15_prob`, `counterexample_inn_b_16_17_prob`,
`counterexample_ihara_8_chi2_prob`, and `counterexample_observation_1_2_prob`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_08610

/-! ### Causal Linear Feedback Reduction (`butman1976` eq. (17)) -/

private noncomputable def causalDiffPair {n : ℕ} (KΘ KV₁ : ℝ) (KW c : ℕ → ℝ)
    (α a : Fin n → ℝ) (β : (k : Fin n) → Fin k.val → ℝ) (d : ℕ → ℝ) :
    ℕ → ((Fin n → ℝ) →L[ℝ] ℝ) × ℝ
  | 0 => (0, if h0 : 0 < n then α ⟨0, h0⟩ else 0)
  | m + 1 =>
    if hm : m + 1 < n then
      let k' : Fin n := ⟨m + 1, hm⟩
      let g : ℕ → ℝ := fun idx ↦ if hidx : idx < n then a ⟨idx, hidx⟩ else 0
      let rest : (Fin n → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
        ContinuousLinearMap.pi fun j : Fin (m + 1) ↦
          ContinuousLinearMap.proj (R := ℝ) ⟨j.val, j.isLt.trans hm⟩
      let prevYLin : Fin (m + 1) → (Fin n → ℝ) →L[ℝ] ℝ := fun j ↦
        ContinuousLinearMap.proj (R := ℝ) ⟨j.val, j.isLt.trans hm⟩ +
          (causalDiffPair KΘ KV₁ KW c α a β d j.val).1
      let prevYShift : Fin (m + 1) → ℝ := fun j ↦
        (causalDiffPair KΘ KV₁ KW c α a β d j.val).2 + d j.val
      (a k' • (kalmanEstCLM KΘ KV₁ KW c g m).comp rest +
          ∑ j : Fin (m + 1), β k' j • prevYLin j,
        α k' + ∑ j : Fin (m + 1), β k' j * prevYShift j)
    else (0, 0)
termination_by k => k
decreasing_by all_goals exact j.isLt

private theorem causalDiffPair_zero {n : ℕ} (KΘ KV₁ : ℝ) (KW c : ℕ → ℝ)
    (α a : Fin n → ℝ) (β : (k : Fin n) → Fin k.val → ℝ) (d : ℕ → ℝ) :
    causalDiffPair KΘ KV₁ KW c α a β d 0 = (0, if h0 : 0 < n then α ⟨0, h0⟩ else 0) := by
  conv_lhs => rw [causalDiffPair]

private theorem causalDiffPair_succ {n : ℕ} (KΘ KV₁ : ℝ) (KW c : ℕ → ℝ)
    (α a : Fin n → ℝ) (β : (k : Fin n) → Fin k.val → ℝ) (d : ℕ → ℝ) (m : ℕ) :
    causalDiffPair KΘ KV₁ KW c α a β d (m + 1) =
      if hm : m + 1 < n then
        let k' : Fin n := ⟨m + 1, hm⟩
        let g : ℕ → ℝ := fun idx ↦ if hidx : idx < n then a ⟨idx, hidx⟩ else 0
        let rest : (Fin n → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
          ContinuousLinearMap.pi fun j : Fin (m + 1) ↦
            ContinuousLinearMap.proj (R := ℝ) ⟨j.val, j.isLt.trans hm⟩
        let prevYLin : Fin (m + 1) → (Fin n → ℝ) →L[ℝ] ℝ := fun j ↦
          ContinuousLinearMap.proj (R := ℝ) ⟨j.val, j.isLt.trans hm⟩ +
            (causalDiffPair KΘ KV₁ KW c α a β d j.val).1
        let prevYShift : Fin (m + 1) → ℝ := fun j ↦
          (causalDiffPair KΘ KV₁ KW c α a β d j.val).2 + d j.val
        (a k' • (kalmanEstCLM KΘ KV₁ KW c g m).comp rest +
            ∑ j : Fin (m + 1), β k' j • prevYLin j,
          α k' + ∑ j : Fin (m + 1), β k' j * prevYShift j)
      else (0, 0) := by
  conv_lhs => rw [causalDiffPair]

private theorem causalDiffPair_fst_eq_zero_of_lt {n : ℕ} (KΘ KV₁ : ℝ) (KW c : ℕ → ℝ)
    (α a : Fin n → ℝ) (β : (k : Fin n) → Fin k.val → ℝ) (d : ℕ → ℝ) :
    ∀ k : ℕ, ∀ y : Fin n → ℝ,
      (∀ j : Fin n, j.val < k → y j = 0) →
      (causalDiffPair KΘ KV₁ KW c α a β d k).1 y = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy
    cases k with
    | zero =>
      rw [causalDiffPair_zero]
      rfl
    | succ m =>
      rw [causalDiffPair_succ]
      split_ifs with hm
      · dsimp only
        have hrest : (ContinuousLinearMap.pi fun j : Fin (m + 1) ↦
            ContinuousLinearMap.proj (R := ℝ) ⟨j.val, j.isLt.trans hm⟩) y = 0 := by
          ext j
          simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply]
          exact hy ⟨j.val, j.isLt.trans hm⟩ j.isLt
        have hsum : ∀ j : Fin (m + 1),
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
              ⟨j.val, j.isLt.trans hm⟩ +
              (causalDiffPair KΘ KV₁ KW c α a β d j.val).1) y = 0 := by
          intro j
          have hyj : y ⟨j.val, j.isLt.trans hm⟩ = 0 := hy ⟨j.val, j.isLt.trans hm⟩ j.isLt
          have hih := ih j.val j.isLt y fun i hi ↦ hy i (hi.trans j.isLt)
          rw [add_apply, ContinuousLinearMap.proj_apply, hyj, hih, zero_add]
        rw [add_apply, smul_apply, ContinuousLinearMap.comp_apply, hrest, map_zero, smul_zero,
          zero_add, sum_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [smul_apply, hsum j, smul_zero]
      · rfl

private theorem causalDiffPair_fst_congr_lt {n : ℕ} (KΘ KV₁ : ℝ) (KW c : ℕ → ℝ)
    (α a : Fin n → ℝ) (β : (k : Fin n) → Fin k.val → ℝ) (d : ℕ → ℝ) {k : ℕ}
    {y₁ y₂ : Fin n → ℝ} (hEq : ∀ j : Fin n, j.val < k → y₁ j = y₂ j) :
    (causalDiffPair KΘ KV₁ KW c α a β d k).1 y₁ =
      (causalDiffPair KΘ KV₁ KW c α a β d k).1 y₂ := by
  have hsub : (causalDiffPair KΘ KV₁ KW c α a β d k).1 (y₁ - y₂) = 0 :=
    causalDiffPair_fst_eq_zero_of_lt KΘ KV₁ KW c α a β d k (y₁ - y₂) fun j hj ↦ by
      simp [hEq j hj]
  rwa [map_sub, sub_eq_zero] at hsub

private theorem causalDiffPair_eval {Ω : Type*} {n : ℕ} (KΘ KV₁ : ℝ) (KW c : ℕ → ℝ)
    (α a : Fin n → ℝ) (β : (k : Fin n) → Fin k.val → ℝ) (d : ℕ → ℝ)
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) {X Y : Fin n → Ω → ℝ}
    (hX : ∀ (k : Fin n) (ω : Ω),
      X k ω = α k + a k * Θ ω + ∑ j : Fin k.val, β k j * Y ⟨j.val, j.isLt.trans k.isLt⟩ ω)
    (hY : ∀ (k : Fin n) (ω : Ω), Y k ω = X k ω + arNoiseNoInitSeq c V_init W k.val ω + d k.val) :
    let g : ℕ → ℝ := fun idx ↦ if hidx : idx < n then a ⟨idx, hidx⟩ else 0
    ∀ (k : ℕ) (hk : k < n) (ω : Ω),
      let y_exp := prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) n ω
      X ⟨k, hk⟩ ω - kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k ω =
          (causalDiffPair KΘ KV₁ KW c α a β d k).1 y_exp +
            (causalDiffPair KΘ KV₁ KW c α a β d k).2 ∧
        Y ⟨k, hk⟩ ω = y_exp ⟨k, hk⟩ +
          (causalDiffPair KΘ KV₁ KW c α a β d k).1 y_exp +
          (causalDiffPair KΘ KV₁ KW c α a β d k).2 + d k := by
  intro g k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk ω
    let y_exp := prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) n ω
    have hg_eq : g k = a ⟨k, hk⟩ := by
      simp [g, hk]
    have hX_diff : X ⟨k, hk⟩ ω - kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k ω =
        (causalDiffPair KΘ KV₁ KW c α a β d k).1 y_exp +
          (causalDiffPair KΘ KV₁ KW c α a β d k).2 := by
      cases k with
      | zero =>
        rw [causalDiffPair_zero, hX ⟨0, hk⟩ ω, kalmanExplicitInput_zero, hg_eq]
        have hsum0 : ∑ j : Fin (⟨0, hk⟩ : Fin n).val,
            β ⟨0, hk⟩ j * Y ⟨j.val, j.isLt.trans hk⟩ ω = 0 := by
          simp
        have h0_eq : (if h0 : 0 < n then α ⟨0, h0⟩ else 0) = α ⟨0, hk⟩ := by simp [hk]
        rw [hsum0, h0_eq]
        simp only [zero_apply, zero_add]
        ring
      | succ m =>
        rw [causalDiffPair_succ, dite_eq_left_of_eq_true (eq_true hk)]
        dsimp only
        have hEst : kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W m ω =
            ((kalmanEstCLM KΘ KV₁ KW c g m).comp
              (ContinuousLinearMap.pi fun j : Fin (m + 1) ↦
                ContinuousLinearMap.proj (R := ℝ) ⟨j.val, j.isLt.trans hk⟩)) y_exp := by
          rw [ContinuousLinearMap.comp_apply, ← kalmanEstCLM_prefixTuple KΘ KV₁ KW c g Θ V_init W]
          congr 1
          ext j
          simp [y_exp]
        have hPrev : ∀ j : Fin (m + 1),
            Y ⟨j.val, j.isLt.trans hk⟩ ω =
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
                ⟨j.val, j.isLt.trans hk⟩ +
                (causalDiffPair KΘ KV₁ KW c α a β d j.val).1) y_exp +
                ((causalDiffPair KΘ KV₁ KW c α a β d j.val).2 + d j.val) := by
          intro j
          have hj := (ih j.val j.isLt (j.isLt.trans hk) ω).2
          rw [add_apply, ContinuousLinearMap.proj_apply]
          linarith
        rw [hX ⟨m + 1, hk⟩ ω, kalmanExplicitInput_succ, hg_eq, hEst]
        have hsum_eq : ∑ j : Fin (m + 1), β ⟨m + 1, hk⟩ j * Y ⟨j.val, j.isLt.trans hk⟩ ω =
            (∑ j : Fin (m + 1),
              β ⟨m + 1, hk⟩ j •
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
                  ⟨j.val, j.isLt.trans hk⟩ +
                  (causalDiffPair KΘ KV₁ KW c α a β d j.val).1)) y_exp +
              ∑ j : Fin (m + 1),
                β ⟨m + 1, hk⟩ j * ((causalDiffPair KΘ KV₁ KW c α a β d j.val).2 + d j.val) := by
          simp only [sum_apply, smul_apply, smul_eq_mul,
            ← Finset.sum_add_distrib, ← mul_add]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hPrev j]
        change α ⟨m + 1, hk⟩ + a ⟨m + 1, hk⟩ * Θ ω +
            (∑ j : Fin (m + 1), β ⟨m + 1, hk⟩ j * Y ⟨j.val, j.isLt.trans hk⟩ ω) -
            a ⟨m + 1, hk⟩ * (Θ ω - _) = _
        rw [hsum_eq]
        simp only [add_apply, smul_apply, smul_eq_mul]
        dsimp only [g]
        ring
    refine ⟨hX_diff, ?_⟩
    rw [hY ⟨k, hk⟩ ω]
    have hYexp : y_exp ⟨k, hk⟩ =
        kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k ω + arNoiseNoInitSeq c V_init W k ω := by
      simp [y_exp, kalmanExplicitOutput_apply]
    linarith

private theorem mutualInfoRV_comp_measurableEquiv_right {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (e : β ≃ᵐ γ) :
    mutualInfoRV X (e ∘ Y) P = mutualInfoRV X Y P := by
  refine le_antisymm ?_ ?_
  · simpa using mutualInfoRV_comp_le hX hY measurable_id e.measurable
  · have h := mutualInfoRV_comp_le (X := X) (Y := e ∘ Y) hX (e.measurable.comp_aemeasurable hY)
      measurable_id e.symm.measurable
    rw [Function.id_comp, ← Function.comp_assoc, e.symm_comp_self, Function.id_comp] at h
    exact h

private theorem integral_sq_le_integral_add_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F Z : Ω → ℝ} (hF : MemLp F 2 P) (hZ : MemLp Z 2 P)
    (hMean : ∫ ω, F ω ∂P = 0) (hInd : IndepFun F Z P) :
    ∫ ω, F ω ^ 2 ∂P ≤ ∫ ω, (F ω + Z ω) ^ 2 ∂P := by
  have hVF : Var[F; P] = ∫ ω, F ω ^ 2 ∂P :=
    variance_of_integral_eq_zero hF.aemeasurable hMean
  have hVadd : Var[F + Z; P] = Var[F; P] + Var[Z; P] := hInd.variance_add hF hZ
  have hVsub : Var[F + Z; P] =
      ∫ ω, (F ω + Z ω) ^ 2 ∂P - (∫ ω, (F ω + Z ω) ∂P) ^ 2 := by
    simpa [Pi.add_apply] using variance_eq_sub (hF.add hZ)
  have hVZ_nn : 0 ≤ Var[Z; P] := variance_nonneg Z P
  have hSq_nn : 0 ≤ (∫ ω, (F ω + Z ω) ∂P) ^ 2 := sq_nonneg _
  linarith

private theorem causalLinearFeedback_reduction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW c : ℕ → ℝ} {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) {n : ℕ} (α a : Fin n → ℝ)
    (β : (k : Fin n) → Fin k.val → ℝ) (d : ℕ → ℝ) {X Y : Fin n → Ω → ℝ}
    (hX : ∀ (k : Fin n) (ω : Ω),
      X k ω = α k + a k * Θ ω + ∑ j : Fin k.val, β k j * Y ⟨j.val, j.isLt.trans k.isLt⟩ ω)
    (hY : ∀ (k : Fin n) (ω : Ω), Y k ω = X k ω + arNoiseNoInitSeq c V_init W k.val ω + d k.val) :
    let g : ℕ → ℝ := fun k ↦ if hk : k < n then a ⟨k, hk⟩ else 0
    (∀ k : Fin n, stepPowerRec KΘ KV₁ KW c g k.val ≤ ∫ ω, (X k ω) ^ 2 ∂P) ∧
      (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ KV₁ KW c g k) ≤
        (1 / (n : ℝ)) * (∑ k : Fin n, ∫ ω, (X k ω) ^ 2 ∂P) ∧
      mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P =
        ENNReal.ofReal (butmanMutualInfoFormula KΘ KV₁ KW c g n) ∧
      (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal =
        butmanMutualInfoFormula KΘ KV₁ KW c g n := by
  intro g
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, hMΘ, _⟩
  let Y_exp := kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W
  let X_exp := kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W
  let ALin : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun k : Fin n ↦
      ContinuousLinearMap.proj (R := ℝ) k + (causalDiffPair KΘ KV₁ KW c α a β d k.val).1
  let b : Fin n → ℝ := fun k ↦ (causalDiffPair KΘ KV₁ KW c α a β d k.val).2 + d k.val
  have hInj : Function.Injective ALin.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have hy0 : ∀ k (hk : k < n), y ⟨k, hk⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        have hyk : ALin y ⟨k, hk⟩ = 0 := congr_fun hy ⟨k, hk⟩
        have hlt : ∀ j : Fin n, j.val < k → y j = 0 := fun j hj ↦ ih j.val hj j.isLt
        have hdiff0 : (causalDiffPair KΘ KV₁ KW c α a β d k).1 y = 0 :=
          causalDiffPair_fst_eq_zero_of_lt KΘ KV₁ KW c α a β d k y hlt
        simpa [ALin, hdiff0] using hyk
    ext k
    exact hy0 k.val k.isLt
  let eLin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofBijective ALin.toLinearMap ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩
  let A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := eLin.toContinuousLinearEquiv
  let Φ : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    A.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addRight b)
  have hΦ_eq : (fun ω (k : Fin n) ↦ Y k ω) = Φ ∘ prefixTuple Y_exp n := by
    ext ω k
    have hA_apply : A (prefixTuple Y_exp n ω) k = ALin (prefixTuple Y_exp n ω) k :=
      congr_fun (congr_arg (fun (f : (Fin n → ℝ) → (Fin n → ℝ)) ↦ f (prefixTuple Y_exp n ω))
        eLin.coe_toContinuousLinearEquiv') k
    change Y k ω = A (prefixTuple Y_exp n ω) k + b k
    rw [hA_apply]
    have hEv := (causalDiffPair_eval KΘ KV₁ KW c α a β d Θ V_init W hX hY k.val k.isLt ω).2
    simp only [ALin, b, ContinuousLinearMap.pi_apply, add_apply,
      ContinuousLinearMap.proj_apply]
    linarith [hEv]
  have hMeasTup : AEMeasurable (prefixTuple Y_exp n) P :=
    aemeasurable_pi_iff.mpr fun i ↦ by
      simpa only [prefixTuple_apply] using (kalmanExplicitOutput_memLp_two c g h i.val).aemeasurable
  have hMI : mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P =
      ENNReal.ofReal (butmanMutualInfoFormula KΘ KV₁ KW c g n) := by
    rw [hΦ_eq, mutualInfoRV_comp_measurableEquiv_right hMΘ.aemeasurable hMeasTup Φ]
    exact mutualInfoRV_kalmanExplicitOutput c g h n
  have hMI_real : (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal =
      butmanMutualInfoFormula KΘ KV₁ KW c g n := by
    rw [hMI, ENNReal.toReal_ofReal (butmanMutualInfoFormula_nonneg c g hKΘ hKV₁ hKW n)]
  have hPow : ∀ k : Fin n, stepPowerRec KΘ KV₁ KW c g k.val ≤ ∫ ω, (X k ω) ^ 2 ∂P := by
    intro k
    have hX_split : ∀ ω, X k ω = X_exp k.val ω +
        ((causalDiffPair KΘ KV₁ KW c α a β d k.val).1 (prefixTuple Y_exp n ω) +
          (causalDiffPair KΘ KV₁ KW c α a β d k.val).2) := fun ω ↦ by
      have hEv := (causalDiffPair_eval KΘ KV₁ KW c α a β d Θ V_init W hX hY k.val k.isLt ω).1
      linarith
    rcases hk : k.val with _ | m
    · rw [← kalmanExplicitStepPower_eq c g h 0]
      let Z : Ω → ℝ := fun _ ↦ (causalDiffPair KΘ KV₁ KW c α a β d 0).2
      have hX0 : (fun ω ↦ (X k ω) ^ 2) = fun ω ↦ (X_exp 0 ω + Z ω) ^ 2 := by
        ext ω
        have h0 : (causalDiffPair KΘ KV₁ KW c α a β d 0).1 = 0 := by
          rw [causalDiffPair_zero]
        rw [hX_split ω, hk, h0, zero_apply, zero_add]
      rw [hX0]
      exact integral_sq_le_integral_add_sq (kalmanExplicitInput_memLp_two c g h 0)
        (memLp_const _) (kalmanExplicitInput_integral_eq_zero c g h 0)
        (indepFun_const_right _ _)
    · rw [← kalmanExplicitStepPower_eq c g h (m + 1)]
      let pad : (Fin (m + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
        ContinuousLinearMap.pi fun i : Fin n ↦
          if hi : i.val < m + 1 then ContinuousLinearMap.proj (R := ℝ) ⟨i.val, hi⟩ else 0
      let L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
        (causalDiffPair KΘ KV₁ KW c α a β d (m + 1)).1.comp pad
      let c₀ : ℝ := (causalDiffPair KΘ KV₁ KW c α a β d (m + 1)).2
      let Z : Ω → ℝ := fun ω ↦ L (prefixTuple Y_exp (m + 1) ω) + c₀
      have hL_eq : ∀ ω, (causalDiffPair KΘ KV₁ KW c α a β d (m + 1)).1 (prefixTuple Y_exp n ω) =
          L (prefixTuple Y_exp (m + 1) ω) := by
        intro ω
        refine causalDiffPair_fst_congr_lt KΘ KV₁ KW c α a β d fun j hj ↦ ?_
        change prefixTuple Y_exp n ω j = pad (prefixTuple Y_exp (m + 1) ω) j
        dsimp only [pad]
        rw [ContinuousLinearMap.pi_apply]
        split_ifs
        simp
      have hXm : (fun ω ↦ (X k ω) ^ 2) = fun ω ↦ (X_exp (m + 1) ω + Z ω) ^ 2 := by
        ext ω
        rw [hX_split ω, hk, hL_eq ω]
      have hMemZ : MemLp Z 2 P := by
        have hdecomp : ∀ v : Fin (m + 1) → ℝ,
            L v = ∑ j : Fin (m + 1), L (Pi.single j 1) * v j := by
          intro v
          have hv : v = ∑ j : Fin (m + 1), v j • Pi.single j (1 : ℝ) := by
            ext i; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hv]
          simp only [map_sum, map_smul, smul_eq_mul]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        have hZ_eq : Z = fun ω ↦ (∑ j : Fin (m + 1), L (Pi.single j 1) * Y_exp j.val ω) + c₀ :=
          funext fun ω ↦ by
            dsimp only [Z]
            rw [hdecomp]
            simp [prefixTuple_apply]
        rw [hZ_eq]
        refine MemLp.add ?_ (memLp_const c₀)
        have hsum_fn : (fun ω ↦ ∑ j : Fin (m + 1), L (Pi.single j 1) * Y_exp j.val ω) =
            ∑ j : Fin (m + 1), fun ω ↦ L (Pi.single j 1) * Y_exp j.val ω := by
          ext ω; simp
        rw [hsum_fn]
        refine Finset.sum_induction (f := fun j : Fin (m + 1) ↦
            fun ω ↦ L (Pi.single j 1) * Y_exp j.val ω)
          (p := fun f ↦ MemLp f 2 P) (fun _ _ ha hb ↦ ha.add hb)
          (MemLp.zero) fun j _ ↦
            (kalmanExplicitOutput_memLp_two c g h j.val).const_mul _
      have hIndZ : IndepFun (X_exp (m + 1)) Z P := by
        have hX_comp : X_exp (m + 1) = (fun x ↦ g (m + 1) * x) ∘
            (fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W m ω) :=
          funext fun ω ↦ by simp [X_exp]
        have hZ_comp : Z = (fun v ↦ L v + c₀) ∘ prefixTuple Y_exp (m + 1) := rfl
        rw [hX_comp, hZ_comp]
        exact (indepFun_err_explicitOutputPrefix c g h m).comp
          (measurable_const.mul measurable_id) (L.continuous.measurable.add measurable_const)
      rw [hXm]
      exact integral_sq_le_integral_add_sq (kalmanExplicitInput_memLp_two c g h (m + 1)) hMemZ
        (kalmanExplicitInput_integral_eq_zero c g h (m + 1)) hIndZ
  have hAvg : (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ KV₁ KW c g k) ≤
      (1 / (n : ℝ)) * (∑ k : Fin n, ∫ ω, (X k ω) ^ 2 ∂P) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ stepPowerRec KΘ KV₁ KW c g k) n]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hPow k) (by positivity)
  exact ⟨hPow, hAvg, hMI, hMI_real⟩

/-- Every $n$-step causal linear feedback coding strategy without initial state is dominated in
per-step and average transmit power, with identical finite mutual information, by an explicit
Butman estimation-error feedback strategy (`butman1976` eq. (17)). -/
theorem exists_butman_dominating_causalLinearFeedback_noInit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ)
    {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ} (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W)
    {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hFB : IsCausalLinearFeedback Θ (arNoiseNoInitSeq c V_init W) n X Y) :
    ∃ g : ℕ → ℝ,
      (∀ k : Fin n, stepPowerRec KΘ KV₁ KW c g k.val ≤ ∫ ω, (X k ω) ^ 2 ∂P) ∧
      (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ KV₁ KW c g k) ≤
        (1 / (n : ℝ)) * (∑ k : Fin n, ∫ ω, (X k ω) ^ 2 ∂P) ∧
      mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P =
        ENNReal.ofReal (butmanMutualInfoFormula KΘ KV₁ KW c g n) ∧
      (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal =
        butmanMutualInfoFormula KΘ KV₁ KW c g n := by
  rw [isCausalLinearFeedback_iff] at hFB
  rcases hFB with ⟨a, β, hX, hY⟩
  refine ⟨_, causalLinearFeedback_reduction h 0 a β 0 ?_ ?_⟩
  · intro k ω; simpa using hX k ω
  · intro k ω; simpa using hY k ω

/-- Every $n$-step causal linear feedback coding strategy with known deterministic initial state
$v_0$ is dominated in per-step and average transmit power, with identical finite mutual
information, by an explicit Butman estimation-error feedback strategy (`butman1976` eq. (17) and
Remark 1.1). -/
theorem exists_butman_dominating_causalLinearFeedback_withInit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {KΘ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ)
    (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ} (h : IsARNoiseWithInit P KΘ KW Θ W)
    {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hFB : IsCausalLinearFeedbackWithInit v₀ Θ (arNoiseWithInitSeq c v₀ W) n X Y) :
    ∃ g : ℕ → ℝ,
      (∀ k : Fin n, stepPowerRec KΘ (KW 0) KW c g k.val ≤ ∫ ω, (X k ω) ^ 2 ∂P) ∧
      (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ (KW 0) KW c g k) ≤
        (1 / (n : ℝ)) * (∑ k : Fin n, ∫ ω, (X k ω) ^ 2 ∂P) ∧
      mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P =
        ENNReal.ofReal (butmanMutualInfoFormula KΘ (KW 0) KW c g n) ∧
      (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal =
        butmanMutualInfoFormula KΘ (KW 0) KW c g n := by
  rw [isCausalLinearFeedbackWithInit_iff] at hFB
  rcases hFB with ⟨α, a, β, hX, hY⟩
  refine ⟨_, causalLinearFeedback_reduction h.isARNoiseNoInit (fun k ↦ α k * v₀) a β
    (arDetDrift c v₀) hX ?_⟩
  intro k ω
  rw [hY k ω, arNoiseWithInitSeq_eq_add_drift, add_assoc]

/-! ### Theorem 1.2, Proposition 2.1, Remark 1.1, and Memoryless Reduction -/

private theorem kalmanExplicit_toReal_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    (mutualInfoRV Θ
      (fun ω (k : Fin n) ↦ kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W k.val ω) P).toReal =
      butmanMutualInfoFormula KΘ KV₁ KW c g n := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _⟩
  rw [← prefixTuple_def, mutualInfoRV_kalmanExplicitOutput c g h n,
    ENNReal.toReal_ofReal (butmanMutualInfoFormula_nonneg c g hKΘ hKV₁ hKW n)]

private theorem kalmanExplicit_toReal_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ) :
    (mutualInfoRV Θ (fun ω (k : Fin n) ↦
      kalmanExplicitOutput KΘ (KW 0) KW c g Θ (W 0) W k.val ω + arDetDrift c v₀ k.val) P).toReal =
      butmanMutualInfoFormula KΘ (KW 0) KW c g n := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hNo := h.isARNoiseNoInit
  have h1 := hNo; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨_, _, _, hMΘ, _⟩
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.addRight fun i : Fin n ↦ arDetDrift c v₀ i.val
  have hEq : (fun ω (k : Fin n) ↦
      kalmanExplicitOutput KΘ (KW 0) KW c g Θ (W 0) W k.val ω + arDetDrift c v₀ k.val) =
      e ∘ prefixTuple (kalmanExplicitOutput KΘ (KW 0) KW c g Θ (W 0) W) n := by
    ext ω k; simp [e]
  have hMeasTup : AEMeasurable
      (prefixTuple (kalmanExplicitOutput KΘ (KW 0) KW c g Θ (W 0) W) n) P :=
    aemeasurable_pi_iff.mpr fun i ↦ by
      simpa only [prefixTuple_apply] using
        (kalmanExplicitOutput_memLp_two c g hNo i.val).aemeasurable
  rw [hEq, mutualInfoRV_comp_measurableEquiv_right hMΘ.aemeasurable hMeasTup e, prefixTuple_def]
  exact kalmanExplicit_toReal_noInit c g hNo n

/-- Theorem 1.2(a) & Proposition 2.1(a): under `IsARNoiseNoInit` and total average power
budget $\kappa \ge 0$, `maxMutualInfoLinearTotal` equals the supremum of `butmanMutualInfoFormula`
over Butman gain sequences satisfying the average power constraint. -/
theorem maxMutualInfoLinearTotal_eq_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    maxMutualInfoLinearTotal P Θ (arNoiseNoInitSeq c V_init W) n κ =
      sSup {r : ℝ | ∃ g : ℕ → ℝ,
        (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ KV₁ KW c g k) ≤ κ ∧
        r = butmanMutualInfoFormula KΘ KV₁ KW c g n} := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _⟩
  let S_FB : Set ℝ := {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ),
    IsCausalLinearFeedback Θ (arNoiseNoInitSeq c V_init W) n X Y ∧
    (1 / (n : ℝ)) * (∑ k : Fin n, ∫ ω, (X k ω) ^ 2 ∂P) ≤ κ ∧
    r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal}
  let S_B : Set ℝ := {r : ℝ | ∃ g : ℕ → ℝ,
    (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ KV₁ KW c g k) ≤ κ ∧
    r = butmanMutualInfoFormula KΘ KV₁ KW c g n}
  have hBddB : BddAbove S_B := bddAbove_butmanMutualInfoFormula_total κ c hKΘ hKV₁ hKW n
  have hNeB : S_B.Nonempty := nonempty_butmanMutualInfoFormula_total KΘ c hKV₁ hKW hκ n
  have hSubB : ∀ r ∈ S_FB, r ≤ sSup S_B := by
    rintro r ⟨X, Y, hFB, hPow, rfl⟩
    obtain ⟨g, _, hAvg, _, hMI⟩ := exists_butman_dominating_causalLinearFeedback_noInit c h hFB
    rw [hMI]
    exact le_csSup hBddB ⟨g, hAvg.trans hPow, rfl⟩
  have hSubFB : S_B ⊆ S_FB := by
    rintro r ⟨g, hPow, rfl⟩
    refine ⟨fun k ↦ kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k.val,
      fun k ↦ kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W k.val,
      isCausalLinearFeedback_kalmanExplicit KΘ KV₁ KW c g Θ V_init W n, ?_,
      (kalmanExplicit_toReal_noInit c g h n).symm⟩
    simpa [kalmanExplicitStepPower_eq c g h, Fin.sum_univ_eq_sum_range] using hPow
  have hNeFB : S_FB.Nonempty := hNeB.mono hSubFB
  have hBddFB : BddAbove S_FB := ⟨sSup S_B, hSubB⟩
  rw [maxMutualInfoLinearTotal_def]
  exact le_antisymm (csSup_le hNeFB hSubB) (csSup_le_csSup hBddFB hNeB hSubFB)

/-- Ratio-form characterization of `maxMutualInfoLinearTotal` under `IsARNoiseNoInit` when the
total average power budget is strictly positive ($\kappa > 0$; Theorem 1.2(a)). -/
theorem maxMutualInfoLinearTotal_eq_ratio_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) {n : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    maxMutualInfoLinearTotal P Θ (arNoiseNoInitSeq c V_init W) n κ =
      sSup {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < n, g k ≠ 0) ∧
        (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ KV₁ KW c g k) ≤ κ ∧
        r = match n with
          | 0 => 0
          | m + 1 =>
              2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
                2⁻¹ * ∑ k ∈ range m,
                  Real.log (((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
                    g (k + 1) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1))} := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _⟩
  rw [maxMutualInfoLinearTotal_eq_noInit c h hκ.le,
    sSup_butmanMutualInfoFormula_total_eq_ne_zero c hKΘ hKV₁ hKW hκ n]
  cases n <;> rfl

/-- Theorem 1.2(b) & Proposition 2.1(b): under `IsARNoiseNoInit` and pointwise power budgets
$\kappa_k \ge 0$, `maxMutualInfoLinearPointwise` equals the supremum of `butmanMutualInfoFormula`
over Butman gain sequences satisfying `stepPowerRec ... k.val ≤ κ k`. -/
theorem maxMutualInfoLinearPointwise_eq_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) {n : ℕ} {κ : Fin n → ℝ}
    (hκ : ∀ k : Fin n, 0 ≤ κ k) :
    maxMutualInfoLinearPointwise P Θ (arNoiseNoInitSeq c V_init W) n κ =
      sSup {r : ℝ | ∃ g : ℕ → ℝ, (∀ k : Fin n, stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) ∧
        r = butmanMutualInfoFormula KΘ KV₁ KW c g n} := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _⟩
  let S_FB : Set ℝ := {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ),
    IsCausalLinearFeedback Θ (arNoiseNoInitSeq c V_init W) n X Y ∧
    (∀ k : Fin n, (∫ ω, (X k ω) ^ 2 ∂P) ≤ κ k) ∧
    r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal}
  let S_B : Set ℝ := {r : ℝ | ∃ g : ℕ → ℝ,
    (∀ k : Fin n, stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) ∧
    r = butmanMutualInfoFormula KΘ KV₁ KW c g n}
  have hBddB : BddAbove S_B := bddAbove_butmanMutualInfoFormula_pointwise c hKΘ hKV₁ hKW hκ
  have hNeB : S_B.Nonempty := nonempty_butmanMutualInfoFormula_pointwise KΘ c hKV₁ hKW hκ
  have hSubB : ∀ r ∈ S_FB, r ≤ sSup S_B := by
    rintro r ⟨X, Y, hFB, hPow, rfl⟩
    obtain ⟨g, hStep, _, _, hMI⟩ := exists_butman_dominating_causalLinearFeedback_noInit c h hFB
    rw [hMI]
    exact le_csSup hBddB ⟨g, fun k ↦ (hStep k).trans (hPow k), rfl⟩
  have hSubFB : S_B ⊆ S_FB := by
    rintro r ⟨g, hPow, rfl⟩
    refine ⟨fun k ↦ kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k.val,
      fun k ↦ kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W k.val,
      isCausalLinearFeedback_kalmanExplicit KΘ KV₁ KW c g Θ V_init W n, ?_,
      (kalmanExplicit_toReal_noInit c g h n).symm⟩
    intro k
    simpa [kalmanExplicitStepPower_eq c g h] using hPow k
  have hNeFB : S_FB.Nonempty := hNeB.mono hSubFB
  have hBddFB : BddAbove S_FB := ⟨sSup S_B, hSubB⟩
  rw [maxMutualInfoLinearPointwise_def]
  exact le_antisymm (csSup_le hNeFB hSubB) (csSup_le_csSup hBddFB hNeB hSubFB)

/-- Ratio-form characterization of `maxMutualInfoLinearPointwise` under `IsARNoiseNoInit` when
all pointwise power budgets are strictly positive ($\kappa_k > 0$; Theorem 1.2(b)). -/
theorem maxMutualInfoLinearPointwise_eq_ratio_noInit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) {n : ℕ} {κ : Fin n → ℝ}
    (hκ : ∀ k : Fin n, 0 < κ k) :
    maxMutualInfoLinearPointwise P Θ (arNoiseNoInitSeq c V_init W) n κ =
      sSup {r : ℝ | ∃ g : ℕ → ℝ, (∀ k < n, g k ≠ 0) ∧
        (∀ k : Fin n, stepPowerRec KΘ KV₁ KW c g k.val ≤ κ k) ∧
        r = match n with
          | 0 => 0
          | m + 1 =>
              2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
                2⁻¹ * ∑ k ∈ range m,
                  Real.log (((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
                    g (k + 1) ^ 2 * mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1))} := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _⟩
  rw [maxMutualInfoLinearPointwise_eq_noInit c h fun k ↦ (hκ k).le,
    sSup_butmanMutualInfoFormula_pointwise_eq_ne_zero c hKΘ hKV₁ hKW hκ]
  cases n <;> rfl

/-- Theorem 1.2(c) & Proposition 2.1(c): under `IsARNoiseWithInit` with known initial state
$v_0$ and $\kappa \ge 0$, `maxMutualInfoLinearTotalWithInit` equals the supremum of
`butmanMutualInfoFormula` with $K_{V_1} = K_{W_0}$. -/
theorem maxMutualInfoLinearTotalWithInit_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    maxMutualInfoLinearTotalWithInit P v₀ Θ (arNoiseWithInitSeq c v₀ W) n κ =
      sSup {r : ℝ | ∃ g : ℕ → ℝ,
        (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ (KW 0) KW c g k) ≤ κ ∧
        r = butmanMutualInfoFormula KΘ (KW 0) KW c g n} := by
  have hNo := h.isARNoiseNoInit
  have h1 := hNo; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _⟩
  let S_FB : Set ℝ := {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ),
    IsCausalLinearFeedbackWithInit v₀ Θ (arNoiseWithInitSeq c v₀ W) n X Y ∧
    (1 / (n : ℝ)) * (∑ k : Fin n, ∫ ω, (X k ω) ^ 2 ∂P) ≤ κ ∧
    r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal}
  let S_B : Set ℝ := {r : ℝ | ∃ g : ℕ → ℝ,
    (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec KΘ (KW 0) KW c g k) ≤ κ ∧
    r = butmanMutualInfoFormula KΘ (KW 0) KW c g n}
  have hBddB : BddAbove S_B := bddAbove_butmanMutualInfoFormula_total κ c hKΘ hKV₁ hKW n
  have hNeB : S_B.Nonempty := nonempty_butmanMutualInfoFormula_total KΘ c hKV₁ hKW hκ n
  have hSubB : ∀ r ∈ S_FB, r ≤ sSup S_B := by
    rintro r ⟨X, Y, hFB, hPow, rfl⟩
    obtain ⟨g, _, hAvg, _, hMI⟩ :=
      exists_butman_dominating_causalLinearFeedback_withInit c v₀ h hFB
    rw [hMI]
    exact le_csSup hBddB ⟨g, hAvg.trans hPow, rfl⟩
  have hSubFB : S_B ⊆ S_FB := by
    rintro r ⟨g, hPow, rfl⟩
    refine ⟨fun k ↦ kalmanExplicitInput KΘ (KW 0) KW c g Θ (W 0) W k.val,
      fun k ω ↦ kalmanExplicitOutput KΘ (KW 0) KW c g Θ (W 0) W k.val ω + arDetDrift c v₀ k.val,
      isCausalLinearFeedbackWithInit_kalmanExplicit KΘ KW c g v₀ Θ W n, ?_,
      (kalmanExplicit_toReal_withInit c g v₀ h n).symm⟩
    simpa [kalmanExplicitStepPower_eq c g hNo, Fin.sum_univ_eq_sum_range] using hPow
  have hNeFB : S_FB.Nonempty := hNeB.mono hSubFB
  have hBddFB : BddAbove S_FB := ⟨sSup S_B, hSubB⟩
  rw [maxMutualInfoLinearTotalWithInit_def]
  exact le_antisymm (csSup_le hNeFB hSubB) (csSup_le_csSup hBddFB hNeB hSubFB)

/-- Invariance under initial state (Theorem 1.2(c) & Remark 1.1): for every $v_0 \in \mathbb{R}$,
`maxMutualInfoLinearTotalWithInit` equals `maxMutualInfoLinearTotal` for the initial-state-free
channel with $V_{\mathrm{init}} = W_0$. -/
theorem maxMutualInfoLinearTotalWithInit_eq_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) :
    maxMutualInfoLinearTotalWithInit P v₀ Θ (arNoiseWithInitSeq c v₀ W) n κ =
      maxMutualInfoLinearTotal P Θ (arNoiseNoInitSeq c (W 0) W) n κ := by
  rw [maxMutualInfoLinearTotalWithInit_eq c v₀ h hκ,
    maxMutualInfoLinearTotal_eq_noInit c h.isARNoiseNoInit hκ]

/-- Theorem 1.2(c) & Proposition 2.1(c) for pointwise power constraints: under `IsARNoiseWithInit`
with known initial state $v_0$ and $\kappa_k \ge 0$, `maxMutualInfoLinearPointwiseWithInit` equals
the supremum of `butmanMutualInfoFormula` with $K_{V_1} = K_{W_0}$. -/
theorem maxMutualInfoLinearPointwiseWithInit_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) {n : ℕ} {κ : Fin n → ℝ}
    (hκ : ∀ k : Fin n, 0 ≤ κ k) :
    maxMutualInfoLinearPointwiseWithInit P v₀ Θ (arNoiseWithInitSeq c v₀ W) n κ =
      sSup {r : ℝ | ∃ g : ℕ → ℝ, (∀ k : Fin n, stepPowerRec KΘ (KW 0) KW c g k.val ≤ κ k) ∧
        r = butmanMutualInfoFormula KΘ (KW 0) KW c g n} := by
  have hNo := h.isARNoiseNoInit
  have h1 := hNo; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _⟩
  let S_FB : Set ℝ := {r : ℝ | ∃ (X Y : Fin n → Ω → ℝ),
    IsCausalLinearFeedbackWithInit v₀ Θ (arNoiseWithInitSeq c v₀ W) n X Y ∧
    (∀ k : Fin n, (∫ ω, (X k ω) ^ 2 ∂P) ≤ κ k) ∧
    r = (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal}
  let S_B : Set ℝ := {r : ℝ | ∃ g : ℕ → ℝ,
    (∀ k : Fin n, stepPowerRec KΘ (KW 0) KW c g k.val ≤ κ k) ∧
    r = butmanMutualInfoFormula KΘ (KW 0) KW c g n}
  have hBddB : BddAbove S_B := bddAbove_butmanMutualInfoFormula_pointwise c hKΘ hKV₁ hKW hκ
  have hNeB : S_B.Nonempty := nonempty_butmanMutualInfoFormula_pointwise KΘ c hKV₁ hKW hκ
  have hSubB : ∀ r ∈ S_FB, r ≤ sSup S_B := by
    rintro r ⟨X, Y, hFB, hPow, rfl⟩
    obtain ⟨g, hStep, _, _, hMI⟩ :=
      exists_butman_dominating_causalLinearFeedback_withInit c v₀ h hFB
    rw [hMI]
    exact le_csSup hBddB ⟨g, fun k ↦ (hStep k).trans (hPow k), rfl⟩
  have hSubFB : S_B ⊆ S_FB := by
    rintro r ⟨g, hPow, rfl⟩
    refine ⟨fun k ↦ kalmanExplicitInput KΘ (KW 0) KW c g Θ (W 0) W k.val,
      fun k ω ↦ kalmanExplicitOutput KΘ (KW 0) KW c g Θ (W 0) W k.val ω + arDetDrift c v₀ k.val,
      isCausalLinearFeedbackWithInit_kalmanExplicit KΘ KW c g v₀ Θ W n, ?_,
      (kalmanExplicit_toReal_withInit c g v₀ h n).symm⟩
    intro k
    simpa [kalmanExplicitStepPower_eq c g hNo] using hPow k
  have hNeFB : S_FB.Nonempty := hNeB.mono hSubFB
  have hBddFB : BddAbove S_FB := ⟨sSup S_B, hSubB⟩
  rw [maxMutualInfoLinearPointwiseWithInit_def]
  exact le_antisymm (csSup_le hNeFB hSubB) (csSup_le_csSup hBddFB hNeB hSubFB)

/-- Pointwise-constraint invariance under initial state (Theorem 1.2(c) & Remark 1.1): for every
$v_0 \in \mathbb{R}$, `maxMutualInfoLinearPointwiseWithInit` equals
`maxMutualInfoLinearPointwise` for the initial-state-free channel with $V_{\mathrm{init}} = W_0$. -/
theorem maxMutualInfoLinearPointwiseWithInit_eq_noInit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) {n : ℕ} {κ : Fin n → ℝ}
    (hκ : ∀ k : Fin n, 0 ≤ κ k) :
    maxMutualInfoLinearPointwiseWithInit P v₀ Θ (arNoiseWithInitSeq c v₀ W) n κ =
      maxMutualInfoLinearPointwise P Θ (arNoiseNoInitSeq c (W 0) W) n κ := by
  rw [maxMutualInfoLinearPointwiseWithInit_eq c v₀ h hκ,
    maxMutualInfoLinearPointwise_eq_noInit c h.isARNoiseNoInit hκ]

/-- In the stationary Butman regime ($K_\Theta = 1$, $K_{W_k} = K_{W_0}$, $c_k = c_0$), the
normalized extremal causal linear feedback rate `rateLinearTotalWithInit` equals `butmanP1Rate`. -/
theorem rateLinearTotalWithInit_eq_butmanP1Rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KW₀ : ℝ} (c₀ : ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P 1 (fun _ ↦ KW₀) Θ W) (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    rateLinearTotalWithInit P v₀ Θ (arNoiseWithInitSeq (fun _ ↦ c₀) v₀ W) n κ =
      butmanP1Rate KW₀ c₀ κ n := by
  have h1 := h; rw [isARNoiseWithInit_iff] at h1
  have hKW₀ : 0 < KW₀ := h1.2.1 0
  rw [rateLinearTotalWithInit_apply, maxMutualInfoLinearTotalWithInit_eq (fun _ ↦ c₀) v₀ h hκ,
    butmanP1Rate_def]
  have hNeM : {r : ℝ | ∃ g : ℕ → ℝ,
      (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec 1 KW₀ (fun _ ↦ KW₀) (fun _ ↦ c₀) g k) ≤ κ ∧
      r = butmanMutualInfoFormula 1 KW₀ (fun _ ↦ KW₀) (fun _ ↦ c₀) g n}.Nonempty :=
    nonempty_butmanMutualInfoFormula_total 1 (fun _ ↦ c₀) hKW₀ (fun _ ↦ hKW₀) hκ n
  have hBddM : BddAbove {r : ℝ | ∃ g : ℕ → ℝ,
      (1 / (n : ℝ)) * (∑ k ∈ range n, stepPowerRec 1 KW₀ (fun _ ↦ KW₀) (fun _ ↦ c₀) g k) ≤ κ ∧
      r = butmanMutualInfoFormula 1 KW₀ (fun _ ↦ KW₀) (fun _ ↦ c₀) g n} :=
    bddAbove_butmanMutualInfoFormula_total κ (fun _ ↦ c₀) zero_lt_one hKW₀ (fun _ ↦ hKW₀) n
  have hNeP1 := nonempty_butmanP1_feasible (KW := KW₀) c₀ hKW₀ hκ n
  have hBddP1 := bddAbove_butmanP1_feasible (KW := KW₀) c₀ κ hKW₀ n
  cases n with
  | zero =>
    have hset : {r : ℝ | ∃ g : ℕ → ℝ,
        (1 / ((0 : ℕ) : ℝ)) * (∑ k ∈ range 0, butmanStepPower KW₀ c₀ g k) ≤ κ ∧
        r = (1 / ((0 : ℕ) : ℝ)) *
          butmanMutualInfoFormula 1 KW₀ (fun _ ↦ KW₀) (fun _ ↦ c₀) g 0} = {0} := by
      ext r; simp [hκ]
    rw [hset, csSup_singleton]; simp
  | succ m =>
    have ha_pos : 0 < (1 / ((m + 1 : ℕ) : ℝ)) := by positivity
    refine le_antisymm ?_ ?_
    · rw [mul_comm, ← le_div_iff₀ ha_pos]
      refine csSup_le hNeM ?_
      rintro r ⟨g, hpow, rfl⟩
      rw [le_div_iff₀ ha_pos, mul_comm]
      exact le_csSup hBddP1 ⟨g, by simpa [butmanStepPower_apply] using hpow, rfl⟩
    · refine csSup_le hNeP1 ?_
      rintro r ⟨g, hpow, rfl⟩
      exact mul_le_mul_of_nonneg_left
        (le_csSup hBddM ⟨g, by simpa [butmanStepPower_apply] using hpow, rfl⟩) ha_pos.le

/-- In the stationary Butman regime with nonzero pole $c_0 \ne 0$, `rateLinearTotalWithInit` equals
Butman's sign-alternating average-power rate `butmanB1Rate`. -/
theorem rateLinearTotalWithInit_eq_butmanB1Rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KW₀ : ℝ} {c₀ : ℝ} (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P 1 (fun _ ↦ KW₀) Θ W) (hc : c₀ ≠ 0) (n : ℕ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    rateLinearTotalWithInit P v₀ Θ (arNoiseWithInitSeq (fun _ ↦ c₀) v₀ W) n κ =
      butmanB1Rate KW₀ c₀ κ n := by
  have h1 := h; rw [isARNoiseWithInit_iff] at h1
  rw [rateLinearTotalWithInit_eq_butmanP1Rate c₀ v₀ h n hκ,
    butmanP1Rate_eq_butmanB1Rate (h1.2.1 0) hκ hc n]

/-- At the memoryless pole $c_0 = 0$, `butmanP1Rate` reduces to the memoryless AWGN rate
`butmanB2Rate KW₀ 0 κ n` (which equals `0` for `n = 0` and `2⁻¹ * Real.log (1 + κ / KW₀)` for
`n ≥ 1`). -/
theorem butmanP1Rate_c_zero_eq {KW₀ κ : ℝ} (hKW₀ : 0 < KW₀) (hκ : 0 ≤ κ) (n : ℕ) :
    butmanP1Rate KW₀ 0 κ n = butmanB2Rate KW₀ 0 κ n ∧
      butmanP1Rate KW₀ 0 κ n = if n = 0 then 0 else 2⁻¹ * Real.log (1 + κ / KW₀) := by
  have hB2_eq : butmanB2Rate KW₀ 0 κ n = if n = 0 then 0 else 2⁻¹ * Real.log (1 + κ / KW₀) := by
    cases n with
    | zero => simp
    | succ m =>
      have hchi : ∀ k : ℕ, butmanB2Chi KW₀ 0 κ k = Real.sqrt (1 + κ / KW₀) := by
        rintro (_ | k) <;> simp [butmanB2Chi_zero, butmanB2Chi_succ]
      rw [butmanB2Rate_succ]
      simp_rw [hchi, abs_zero, zero_div, add_zero, one_pow, one_mul, sum_const, card_range,
        nsmul_eq_mul]
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero m)]
      have hKW₀_ne : KW₀ ≠ 0 := hKW₀.ne'
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp; push_cast; ring
  have hP1_eq : butmanP1Rate KW₀ 0 κ n = butmanB2Rate KW₀ 0 κ n := by
    cases n with
    | zero =>
      rw [butmanP1Rate_def, butmanB2Rate_zero]
      have hset : {r : ℝ | ∃ g : ℕ → ℝ,
          (1 / ((0 : ℕ) : ℝ)) * (∑ k ∈ range 0, butmanStepPower KW₀ 0 g k) ≤ κ ∧
          r = (1 / ((0 : ℕ) : ℝ)) *
            butmanMutualInfoFormula 1 KW₀ (fun _ ↦ KW₀) (fun _ ↦ 0) g 0} = {0} := by
        ext r; simp [hκ]
      rw [hset, csSup_singleton]
    | succ m =>
      refine le_antisymm ?_ ?_
      · rw [butmanP1Rate_def]
        refine csSup_le (nonempty_butmanP1_feasible 0 hKW₀ hκ (m + 1)) ?_
        rintro r ⟨g, hpow, rfl⟩
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hy0_pos : 0 < 1 + κ / KW₀ :=
          add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hκ hKW₀.le)
        have hstep_nn : ∀ k, 0 ≤ butmanStepPower KW₀ 0 g k := fun k ↦ by
          rw [butmanStepPower_apply]
          exact stepPowerRec_nonneg zero_lt_one hKW₀ (fun _ ↦ hKW₀) k
        have hterm_le : ∀ k : ℕ, Real.log (1 + butmanStepPower KW₀ 0 g k / KW₀) ≤
            Real.log (1 + κ / KW₀) + (butmanStepPower KW₀ 0 g k - κ) / (KW₀ + κ) := by
          intro k
          have hy_pos : 0 < 1 + butmanStepPower KW₀ 0 g k / KW₀ :=
            add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hstep_nn k) hKW₀.le)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hy_pos hy0_pos)
          rw [Real.log_div hy_pos.ne' hy0_pos.ne'] at hlog
          have hrat : (1 + butmanStepPower KW₀ 0 g k / KW₀) / (1 + κ / KW₀) - 1 =
              (butmanStepPower KW₀ 0 g k - κ) / (KW₀ + κ) := by
            have := hKW₀.ne'; have : KW₀ + κ ≠ 0 := by linarith
            field_simp; ring
          linarith
        have hMI_eq : butmanMutualInfoFormula 1 KW₀ (fun _ ↦ KW₀) (fun _ ↦ 0) g (m + 1) =
            2⁻¹ * ∑ k ∈ range (m + 1), Real.log (1 + butmanStepPower KW₀ 0 g k / KW₀) := by
          rw [butmanMutualInfoFormula_const_eq 0 g hKW₀ (Nat.le_add_left 1 m), Nat.add_sub_cancel]
          conv_rhs => rw [sum_range_succ', mul_add, add_comm]
          congr 2
          refine sum_congr rfl fun k _ ↦ ?_
          congr 2
          rw [butmanStepPower_apply, stepPowerRec_succ, ← butmanMse_apply]
          ring_nf
        have hsum_pow : ∑ k ∈ range (m + 1), butmanStepPower KW₀ 0 g k ≤
            ((m + 1 : ℕ) : ℝ) * κ := by
          have := mul_le_mul_of_nonneg_left hpow hm1_pos.le
          rwa [← mul_assoc, mul_one_div_cancel hm1_pos.ne', one_mul] at this
        have hsum_log : ∑ k ∈ range (m + 1), Real.log (1 + butmanStepPower KW₀ 0 g k / KW₀) ≤
            ((m + 1 : ℕ) : ℝ) * Real.log (1 + κ / KW₀) := by
          calc
            ∑ k ∈ range (m + 1), Real.log (1 + butmanStepPower KW₀ 0 g k / KW₀)
              ≤ ∑ k ∈ range (m + 1),
                  (Real.log (1 + κ / KW₀) + (butmanStepPower KW₀ 0 g k - κ) / (KW₀ + κ)) :=
                sum_le_sum fun k _ ↦ hterm_le k
            _ = ((m + 1 : ℕ) : ℝ) * Real.log (1 + κ / KW₀) +
                  ((∑ k ∈ range (m + 1), butmanStepPower KW₀ 0 g k) -
                    ((m + 1 : ℕ) : ℝ) * κ) / (KW₀ + κ) := by
                rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div,
                  sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
            _ ≤ ((m + 1 : ℕ) : ℝ) * Real.log (1 + κ / KW₀) := by
                have hdiff : ((∑ k ∈ range (m + 1), butmanStepPower KW₀ 0 g k) -
                    ((m + 1 : ℕ) : ℝ) * κ) / (KW₀ + κ) ≤ 0 :=
                  div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
                linarith
        rw [hMI_eq, hB2_eq, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero m)]
        have hbound : (1 / ((m + 1 : ℕ) : ℝ)) *
            (2⁻¹ * ∑ k ∈ range (m + 1), Real.log (1 + butmanStepPower KW₀ 0 g k / KW₀)) ≤
            (1 / ((m + 1 : ℕ) : ℝ)) * (2⁻¹ * (((m + 1 : ℕ) : ℝ) * Real.log (1 + κ / KW₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_log (by norm_num))
            (by positivity)
        have hsimp :
            (1 / ((m + 1 : ℕ) : ℝ)) * (2⁻¹ * (((m + 1 : ℕ) : ℝ) * Real.log (1 + κ / KW₀))) =
            2⁻¹ * Real.log (1 + κ / KW₀) := by
          have := hm1_pos.ne'; field_simp
        exact hbound.trans_eq hsimp
      · rw [← butmanP2Rate_eq_butmanB2Rate 0 hKW₀ hκ (m + 1)]
        exact butmanP2Rate_le_butmanP1Rate 0 hKW₀ hκ (m + 1)
  exact ⟨hP1_eq, hP1_eq.trans hB2_eq⟩

/-- At the memoryless pole $c_0 = 0$, the extremal linear feedback rate `rateLinearTotalWithInit`
reduces to `butmanB2Rate KW₀ 0 κ n` (and hence equals the memoryless AWGN rate). -/
theorem rateLinearTotalWithInit_c_zero_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KW₀ : ℝ} (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P 1 (fun _ ↦ KW₀) Θ W) (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    rateLinearTotalWithInit P v₀ Θ (arNoiseWithInitSeq (fun _ ↦ 0) v₀ W) n κ =
      butmanB2Rate KW₀ 0 κ n ∧
      rateLinearTotalWithInit P v₀ Θ (arNoiseWithInitSeq (fun _ ↦ 0) v₀ W) n κ =
        if n = 0 then 0 else 2⁻¹ * Real.log (1 + κ / KW₀) := by
  have h1 := h; rw [isARNoiseWithInit_iff] at h1
  rw [rateLinearTotalWithInit_eq_butmanP1Rate 0 v₀ h n hκ]
  exact butmanP1Rate_c_zero_eq (h1.2.1 0) hκ n

/-! ### Measure-Theoretic Theorem 2.1(b), Corollary 2.1(b), Observation 1.1, and Proposition 2.2 -/

/-- Measure-theoretic Theorem 2.1(b): on an `IsARNoiseNoInit` channel with stationary innovation
variance $K_{W_{k+1}} = K_{W_0}$, packages the closed-form MSE, per-step transmit powers, repaired
stationary mutual information formula, and repaired squared-ratio recursion. -/
theorem theorem_2_1_b_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ KW₀ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (hKW : ∀ k, KW (k + 1) = KW₀) (n : ℕ) :
    (∀ k : ℕ, ∫ ω, (Θ ω - butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g k ω) ^ 2 ∂P =
      (KW₀ * KΘ * KV₁) /
        (g 0 ^ 2 * KW₀ * KΘ +
          (∑ j ∈ range k, (g (j + 1) - c (j + 1) * g j) ^ 2 * KΘ * KV₁) +
          KW₀ * KV₁)) ∧
    (∫ ω, (butmanInput P Θ (arNoiseNoInitSeq c V_init W) g 0 ω) ^ 2 ∂P = g 0 ^ 2 * KΘ) ∧
    (∀ k : ℕ, ∫ ω, (butmanInput P Θ (arNoiseNoInitSeq c V_init W) g (k + 1) ω) ^ 2 ∂P =
      (g (k + 1) ^ 2 * KW₀ * KΘ * KV₁) /
        (g 0 ^ 2 * KW₀ * KΘ +
          (∑ j ∈ range k, (g (j + 1) - c (j + 1) * g j) ^ 2 * KΘ * KV₁) +
          KW₀ * KV₁)) ∧
    ((∀ k < n, g (k + 1) ≠ 0) →
      (mutualInfoRV Θ
        (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) (n + 1)) P).toReal =
        2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
          2⁻¹ * ∑ k ∈ range n,
            Real.log ((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
              ((∫ ω, (butmanInput P Θ (arNoiseNoInitSeq c V_init W) g (k + 1) ω) ^ 2 ∂P) /
                KW₀) + 1)) ∧
    ((∀ k ≤ n + 1, g k ≠ 0) →
      let χ : ℕ → ℝ := fun k ↦ g (k + 1) / g k
      let κ_meas : ℕ → ℝ :=
        fun k ↦ ∫ ω, (butmanInput P Θ (arNoiseNoInitSeq c V_init W) g k ω) ^ 2 ∂P
      (∀ k, 1 ≤ k → k ≤ n →
        (χ k) ^ 2 =
          (1 + (1 - c k / χ (k - 1)) ^ 2 * (κ_meas k / KW₀)) *
            (κ_meas (k + 1) / κ_meas k)) ∧
      (mutualInfoRV Θ
        (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) (n + 1)) P).toReal =
        2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) +
          2⁻¹ * ∑ k ∈ range n,
            Real.log ((χ (k + 1)) ^ 2 * (κ_meas (k + 1) / κ_meas (k + 2)))) := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW_pos, _⟩
  have hKW₀ : 0 < KW₀ := (hKW 0) ▸ hKW_pos 0
  refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_, fun hg ↦ ?_, fun hg ↦ ?_⟩
  · rw [butmanMse_eq_noInit c g h k, mseRec_stationary_eq hKΘ hKV₁ hKW₀ hKW k]
  · rw [butmanStepPower_eq_noInit c g h 0, stepPowerRec_zero_eq]
  · rw [butmanStepPower_eq_noInit c g h (k + 1),
      stepPowerRec_succ_stationary_eq hKΘ hKV₁ hKW₀ hKW k]
  · simp_rw [butmanStepPower_eq_noInit c g h]
    rw [toReal_mutualInfoRV_butmanOutput_noInit c g h (n + 1),
      butmanMutualInfoFormula_stationary_eq KΘ KV₁ hKW₀ hKW hg]
  · intro χ κ_meas
    have hEq_κ : ∀ j, κ_meas j = stepPowerRec KΘ KV₁ KW c g j :=
      fun j ↦ butmanStepPower_eq_noInit c g h j
    simp_rw [hEq_κ]
    have hChi := butmanMutualInfoFormula_stationary_eq_chi_sq (c := c) hKΘ hKV₁ hKW₀ hKW hg
    rw [toReal_mutualInfoRV_butmanOutput_noInit c g h (n + 1)]
    exact hChi

/-- Measure-theoretic Corollary 2.1(b): on an `IsARNoiseWithInit` channel with known initial state
$v_0$ and stationary innovation variance $K_{W_k} = K_{W_0}$, packages the closed-form MSE,
per-step transmit powers, repaired stationary mutual information formula, and repaired
squared-ratio recursion. -/
theorem corollary_2_1_b_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KW₀ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (hKW : ∀ k, KW k = KW₀) (n : ℕ) :
    (∀ k : ℕ, ∫ ω, (Θ ω - butmanEstMean P Θ (arNoiseWithInitSeq c v₀ W) g k ω) ^ 2 ∂P =
      (KW₀ * KΘ * KW₀) /
        (g 0 ^ 2 * KW₀ * KΘ +
          (∑ j ∈ range k, (g (j + 1) - c (j + 1) * g j) ^ 2 * KΘ * KW₀) +
          KW₀ * KW₀)) ∧
    (∫ ω, (butmanInput P Θ (arNoiseWithInitSeq c v₀ W) g 0 ω) ^ 2 ∂P = g 0 ^ 2 * KΘ) ∧
    (∀ k : ℕ, ∫ ω, (butmanInput P Θ (arNoiseWithInitSeq c v₀ W) g (k + 1) ω) ^ 2 ∂P =
      (g (k + 1) ^ 2 * KW₀ * KΘ * KW₀) /
        (g 0 ^ 2 * KW₀ * KΘ +
          (∑ j ∈ range k, (g (j + 1) - c (j + 1) * g j) ^ 2 * KΘ * KW₀) +
          KW₀ * KW₀)) ∧
    ((∀ k < n, g (k + 1) ≠ 0) →
      (mutualInfoRV Θ
        (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) (n + 1)) P).toReal =
        2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KW₀) / KW₀) +
          2⁻¹ * ∑ k ∈ range n,
            Real.log ((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
              ((∫ ω, (butmanInput P Θ (arNoiseWithInitSeq c v₀ W) g (k + 1) ω) ^ 2 ∂P) /
                KW₀) + 1)) ∧
    ((∀ k ≤ n + 1, g k ≠ 0) →
      let χ : ℕ → ℝ := fun k ↦ g (k + 1) / g k
      let κ_meas : ℕ → ℝ :=
        fun k ↦ ∫ ω, (butmanInput P Θ (arNoiseWithInitSeq c v₀ W) g k ω) ^ 2 ∂P
      (∀ k, 1 ≤ k → k ≤ n →
        (χ k) ^ 2 =
          (1 + (1 - c k / χ (k - 1)) ^ 2 * (κ_meas k / KW₀)) *
            (κ_meas (k + 1) / κ_meas k)) ∧
      (mutualInfoRV Θ
        (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) (n + 1)) P).toReal =
        2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KW₀) / KW₀) +
          2⁻¹ * ∑ k ∈ range n,
            Real.log ((χ (k + 1)) ^ 2 * (κ_meas (k + 1) / κ_meas (k + 2)))) := by
  have hBase := theorem_2_1_b_noInit c g h.isARNoiseNoInit (fun k ↦ hKW (k + 1)) n
  have hKW0 : KW 0 = KW₀ := hKW 0
  have hMI_eq :
      (mutualInfoRV Θ
        (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) (n + 1)) P).toReal =
      (mutualInfoRV Θ
        (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g) (n + 1)) P).toReal := by
    rw [mutualInfoRV_butmanOutput_withInit_eq_noInit c g v₀ h (n + 1)]
  rw [hKW0] at hBase
  simp_rw [butmanEstMean_withInit_eq, butmanInput_withInit_eq, hMI_eq]
  exact hBase

/-- Measure-theoretic Observation 1.1, Proposition 2.2, Conclusion `(C)`, and Theorem 1.3:
on an `IsARNoiseWithInit` channel in the stationary Butman regime ($K_\Theta = 1$,
$K_{W_k} = K_{W_0}$, $c_k = c_0$) with $\kappa \ge 0$ and arbitrary $v_0 \in \mathbb{R}$, (1) every
sign-alternating scheme with constant measured transmit power $\kappa$ realizes
`butmanB2Rate KW₀ c₀ κ n`, and
(2) `butmanB2Gains KW₀ c₀ κ` realizes exact constant step power $\kappa$, rate
`butmanB2Rate KW₀ c₀ κ (n + 1)`, asymptotic convergence to `butmanRateOfChi (butmanQuarticRoot
KW₀ c₀ κ)` for $|c_0| \le 1$, and diverging coding gains $|g_k| \to \infty$ when $\kappa > 0$. -/
theorem observation_1_1_and_proposition_2_2_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KW₀ : ℝ} {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ} (h : IsARNoiseWithInit P 1 (fun _ ↦ KW₀) Θ W)
    (c₀ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (v₀ : ℝ) :
    (∀ (n : ℕ) (g : ℕ → ℝ), (c₀ ≠ 0 ∨ κ = 0) →
      IsButmanSignStrategy c₀ n g →
      (∀ k < n, ∫ ω, (butmanInput P Θ (arNoiseWithInitSeq (fun _ ↦ c₀) v₀ W) g k ω) ^ 2 ∂P = κ) →
      (1 / (n : ℝ)) *
        (mutualInfoRV Θ
          (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq (fun _ ↦ c₀) v₀ W) g) n) P).toReal =
        butmanB2Rate KW₀ c₀ κ n) ∧
    (let g := butmanB2Gains KW₀ c₀ κ;
      (∀ k : ℕ, ∫ ω, (butmanInput P Θ (arNoiseWithInitSeq (fun _ ↦ c₀) v₀ W) g k ω) ^ 2 ∂P = κ) ∧
      (∀ n : ℕ, (1 / ((n + 1 : ℕ) : ℝ)) *
        (mutualInfoRV Θ
          (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq (fun _ ↦ c₀) v₀ W) g)
            (n + 1)) P).toReal =
        butmanB2Rate KW₀ c₀ κ (n + 1)) ∧
      (|c₀| ≤ 1 →
        Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
          (mutualInfoRV Θ
            (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq (fun _ ↦ c₀) v₀ W) g)
              n) P).toReal)
          atTop (𝓝 (butmanRateOfChi (butmanQuarticRoot KW₀ c₀ κ)))) ∧
      (0 < κ → Tendsto (fun k : ℕ ↦ |g k|) atTop atTop)) := by
  have h1 := h; rw [isARNoiseWithInit_iff] at h1
  have hKW₀ : 0 < KW₀ := h1.2.1 0
  refine ⟨?_, ?_⟩
  · intro n g _ hSign hPow
    cases n with
    | zero => simp
    | succ m =>
      rw [toReal_mutualInfoRV_butmanOutput_withInit (fun _ ↦ c₀) g v₀ h (m + 1)]
      refine hSign.rate_eq_butmanB2Rate_of_const_stepPower hKW₀ hκ fun k hk ↦ ?_
      rw [butmanStepPower_apply, ← butmanStepPower_eq_withInit (fun _ ↦ c₀) g v₀ h k]
      exact hPow k hk
  · dsimp only
    let g := butmanB2Gains KW₀ c₀ κ
    have hPow : ∀ k : ℕ,
        ∫ ω, (butmanInput P Θ (arNoiseWithInitSeq (fun _ ↦ c₀) v₀ W) g k ω) ^ 2 ∂P = κ :=
      fun k ↦ by
        rw [butmanStepPower_eq_withInit (fun _ ↦ c₀) g v₀ h k, ← butmanStepPower_apply]
        exact butmanStepPower_butmanB2Gains c₀ hKW₀ hκ k
    have hRateAll : ∀ n : ℕ, (1 / (n : ℝ)) *
        (mutualInfoRV Θ
          (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq (fun _ ↦ c₀) v₀ W) g) n) P).toReal =
        butmanB2Rate KW₀ c₀ κ n := by
      rintro (_ | m)
      · simp
      · rw [toReal_mutualInfoRV_butmanOutput_withInit (fun _ ↦ c₀) g v₀ h (m + 1)]
        exact butmanMutualInfoFormula_butmanB2Gains c₀ hKW₀ hκ m
    refine ⟨hPow, fun n ↦ hRateAll (n + 1), ?_, ?_⟩
    · intro hc
      exact (tendsto_butmanB2Rate hKW₀ hκ hc).congr fun n ↦ (hRateAll n).symm
    · intro hκ_pos
      let r : ℝ := Real.sqrt (1 + κ / KW₀)
      have hr1 : 1 < r := Real.lt_sqrt_of_sq_lt (by norm_num; exact div_pos hκ_pos hKW₀)
      have hg0_pos : 0 < |g 0| := by
        dsimp [g]; rw [butmanB2Gains_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_pos.mpr hκ_pos
      have hgeom : ∀ k : ℕ, |g 0| * r ^ k ≤ |g k| := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hrat := abs_div_butmanB2Gains_eq_butmanB2Chi c₀ hKW₀ hκ_pos k
          have hg_ne : g k ≠ 0 := by
            intro h0
            have hk_pos : 0 < |g 0| * r ^ k :=
              mul_pos hg0_pos (pow_pos (zero_lt_one.trans hr1) k)
            have := hk_pos.trans_le ih
            rw [h0, abs_zero] at this
            exact absurd this (lt_irrefl _)
          have hr_le : r ≤ |g (k + 1) / g k| := by
            rw [hrat]; exact sqrt_one_add_le_butmanB2Chi hKW₀ hκ c₀ k
          have habs_k : 0 < |g k| := abs_pos.mpr hg_ne
          rw [abs_div, le_div_iff₀ habs_k] at hr_le
          calc
            |g 0| * r ^ (k + 1) = r * (|g 0| * r ^ k) := by ring
            _ ≤ r * |g k| := mul_le_mul_of_nonneg_left ih (by positivity)
            _ ≤ |g (k + 1)| := hr_le
      exact tendsto_atTop_mono hgeom
        (Tendsto.const_mul_atTop hg0_pos (tendsto_pow_atTop_atTop_of_one_lt hr1))

/-! ### Genuine Probability-Space Errata Counterexamples -/

private theorem butmanMutualInfoFormula_le_butmanB2Rate {KW : ℝ} (c κ : ℝ) {g : ℕ → ℝ} {m : ℕ}
    (hKW : 0 < KW) (hκ : 0 ≤ κ) (hg : ∀ k < m + 1, butmanStepPower KW c g k ≤ κ) :
    (1 / ((m + 1 : ℕ) : ℝ)) * butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (m + 1) ≤
      butmanB2Rate KW c κ (m + 1) := by
  let gAlt := butmanB2Gains KW c κ
  have hKW_pos : ∀ j, 0 < (fun _ : ℕ ↦ KW) (j + 1) := fun _ ↦ hKW
  have hInv : ∀ k ≤ m,
      1 / butmanMse KW c g k ≤ 1 / butmanMse KW c gAlt k ∧ |g k| ≤ |gAlt k| := fun k ↦ by
    induction k with
    | zero =>
      intro _
      have hg0 : g 0 ^ 2 ≤ gAlt 0 ^ 2 := by
        have h0 := hg 0 (Nat.zero_lt_succ m)
        rw [butmanStepPower_apply, stepPowerRec_zero, mul_one] at h0
        have ha0 := butmanStepPower_butmanB2Gains (KW := KW) c hKW hκ 0
        rw [butmanStepPower_apply, stepPowerRec_zero, mul_one] at ha0
        linarith
      have hm0 : 1 / butmanMse KW c g 0 ≤ 1 / butmanMse KW c gAlt 0 := by
        rw [butmanMse_zero_eq, butmanMse_zero_eq, one_div_div, one_div_div]
        exact div_le_div_of_nonneg_right (by linarith) hKW.le
      have habs0 : |g 0| ≤ |gAlt 0| := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hg0
      exact ⟨hm0, habs0⟩
    | succ k ih =>
      intro hk1
      obtain ⟨hu_le, habs_le⟩ := ih (Nat.le_of_succ_le hk1)
      have hmg_pos : 0 < butmanMse KW c g k := by
        rw [butmanMse_apply]; exact mseRec_pos zero_lt_one hKW hKW_pos k
      have hma_pos : 0 < butmanMse KW c gAlt k := by
        rw [butmanMse_apply]; exact mseRec_pos zero_lt_one hKW hKW_pos k
      have hg_sq : g (k + 1) ^ 2 ≤ κ * (1 / butmanMse KW c g k) := by
        have hsp := hg (k + 1) (Nat.lt_succ_of_le hk1)
        rw [butmanStepPower_apply, stepPowerRec_succ, ← butmanMse_apply] at hsp
        have := hmg_pos.ne'
        rw [mul_one_div, le_div_iff₀ hmg_pos]
        exact hsp
      have ha_sq : gAlt (k + 1) ^ 2 = κ * (1 / butmanMse KW c gAlt k) := by
        have hsp := butmanStepPower_butmanB2Gains (KW := KW) c hKW hκ (k + 1)
        rw [butmanStepPower_apply, stepPowerRec_succ, ← butmanMse_apply] at hsp
        have := hma_pos.ne'
        field_simp at hsp ⊢; linarith
      have habs1 : |g (k + 1)| ≤ |gAlt (k + 1)| := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt (hg_sq.trans ?_)
        rw [ha_sq]
        exact mul_le_mul_of_nonneg_left hu_le hκ
      have hsub_le : (g (k + 1) - c * g k) ^ 2 ≤ (gAlt (k + 1) - c * gAlt k) ^ 2 := by
        rw [← sq_abs (g (k + 1) - c * g k), butmanB2Gains_sub_sq_eq KW c κ k]
        have htri : |g (k + 1) - c * g k| ≤ |gAlt (k + 1)| + |c| * |gAlt k| :=
          (abs_sub _ _).trans ((by rw [abs_mul] : _ = |g (k + 1)| + |c| * |g k|).le.trans
            (add_le_add habs1 (mul_le_mul_of_nonneg_left habs_le (abs_nonneg c))))
        exact pow_le_pow_left₀ (abs_nonneg _) htri 2
      have hu1 : 1 / butmanMse KW c g (k + 1) ≤ 1 / butmanMse KW c gAlt (k + 1) := by
        rw [butmanMse_apply, butmanMse_apply, one_div_mseRec_succ_eq zero_lt_one hKW hKW_pos k,
          one_div_mseRec_succ_eq zero_lt_one hKW hKW_pos k, ← butmanMse_apply, ← butmanMse_apply]
        exact add_le_add hu_le (div_le_div_of_nonneg_right hsub_le hKW.le)
      exact ⟨hu1, habs1⟩
  have hInfo : butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) g (m + 1) ≤
      butmanMutualInfoFormula 1 KW (fun _ ↦ KW) (fun _ ↦ c) gAlt (m + 1) := by
    rw [butmanMutualInfoFormula_eq_half_log_div_mseRec zero_lt_one hKW hKW_pos m,
      butmanMutualInfoFormula_eq_half_log_div_mseRec zero_lt_one hKW hKW_pos m,
      ← butmanMse_apply, ← butmanMse_apply]
    have hm_pos : 0 < 1 / butmanMse KW c g m := by
      rw [butmanMse_apply]; exact div_pos zero_lt_one (mseRec_pos zero_lt_one hKW hKW_pos m)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos (hInv m le_rfl).1) (by norm_num)
  rw [← butmanMutualInfoFormula_butmanB2Gains c hKW hκ m]
  exact mul_le_mul_of_nonneg_left hInfo (by positivity)

/-- Probability-space erratum witness for eq. `(inn_b_14a)`: on an actual `IsARNoiseNoInit`
channel with $K_\Theta = 1, K_{V_1} = 1, K_{W_t} = 1, c_t = 0, g_t = 1$, the measured initial
transmit power satisfies $\mathbb{E}[X_0^2] = 1 \ne 1/2 = \frac{g_0^2 K_\Theta K_{V_1}}
{g_0^2 K_\Theta + K_{V_1}}$. -/
theorem counterexample_inn_b_14a_prob :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ),
      IsARNoiseNoInit P 1 1 (fun _ ↦ 1) Θ V_init W ∧
      let c : ℕ → ℝ := fun _ ↦ 0
      let g : ℕ → ℝ := fun _ ↦ 1
      let X := butmanInput P Θ (arNoiseNoInitSeq c V_init W) g
      (∫ ω, (X 0 ω) ^ 2 ∂P) = 1 ∧
        (g 0 ^ 2 * 1 * 1) / (g 0 ^ 2 * 1 + 1) = (1 / 2 : ℝ) ∧
        (∫ ω, (X 0 ω) ^ 2 ∂P) ≠ (g 0 ^ 2 * 1 * 1) / (g 0 ^ 2 * 1 + 1) := by
  obtain ⟨Ω, mΩ, hNT, P, hP, Θ, V_init, W, h⟩ :=
    exists_arNoiseNoInit (KW := fun _ ↦ 1) zero_lt_one zero_lt_one fun _ ↦ zero_lt_one
  refine ⟨Ω, mΩ, hNT, P, hP, Θ, V_init, W, h, ?_⟩
  dsimp only
  rw [butmanStepPower_eq_noInit (fun _ ↦ 0) (fun _ ↦ 1) h 0]
  exact counterexample_inn_b_14a

/-- Probability-space erratum witness for eq. `(inn_b_15)`: on an actual `IsARNoiseNoInit`
channel with $K_\Theta = 2, K_{V_1} = 1, K_{W_t} = 1, c_t = 1/2, g_k = (-2)^k$, the actual
mutual information $I(\Theta; Y^2)$ differs from the expression carrying the spurious
$K_\Theta K_{V_1}$ denominator factor. -/
theorem counterexample_inn_b_15_prob :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ),
      IsARNoiseNoInit P 2 1 (fun _ ↦ 1) Θ V_init W ∧
      let c : ℕ → ℝ := fun _ ↦ 1 / 2
      let g : ℕ → ℝ := fun k ↦ (-2 : ℝ) ^ k
      let X := butmanInput P Θ (arNoiseNoInitSeq c V_init W) g
      let Y := butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g
      (mutualInfoRV Θ (prefixTuple Y 2) P).toReal ≠
        2⁻¹ * Real.log ((g 0 ^ 2 * 2 + 1) / 1) +
          2⁻¹ * ∑ k ∈ range 1,
            Real.log ((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
              ((∫ ω, (X (k + 1) ω) ^ 2 ∂P) / (1 * 2 * 1)) + 1) := by
  obtain ⟨Ω, mΩ, hNT, P, hP, Θ, V_init, W, h⟩ :=
    exists_arNoiseNoInit (KW := fun _ ↦ 1) (by norm_num : (0 : ℝ) < 2) zero_lt_one
      fun _ ↦ zero_lt_one
  refine ⟨Ω, mΩ, hNT, P, hP, Θ, V_init, W, h, ?_⟩
  dsimp only
  rw [toReal_mutualInfoRV_butmanOutput_noInit (fun _ ↦ 1 / 2) (fun k ↦ (-2 : ℝ) ^ k) h 2]
  simp_rw [butmanStepPower_eq_noInit (fun _ ↦ 1 / 2) (fun k ↦ (-2 : ℝ) ^ k) h]
  exact counterexample_inn_b_15

/-- Probability-space erratum witness for eqs. `(inn_b_16)` and `(inn_b_17)`: on an actual
`IsARNoiseNoInit` channel with $K_\Theta = 2, K_{V_1} = 1, K_{W_t} = 1, c_t = 1/2, g_k = (-2)^k$,
the signed ratio $\chi_1 = g_2 / g_1 = -2 < 0$ falsifies both the unsquared gain-ratio recursion
and the unsquared mutual-information logarithm on the measured channel quantities. -/
theorem counterexample_inn_b_16_17_prob :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ),
      IsARNoiseNoInit P 2 1 (fun _ ↦ 1) Θ V_init W ∧
      let c : ℕ → ℝ := fun _ ↦ 1 / 2
      let g : ℕ → ℝ := fun k ↦ (-2 : ℝ) ^ k
      let χ : ℕ → ℝ := fun k ↦ g (k + 1) / g k
      let X := butmanInput P Θ (arNoiseNoInitSeq c V_init W) g
      let Y := butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g
      let κ_meas : ℕ → ℝ := fun k ↦ ∫ ω, (X k ω) ^ 2 ∂P
      χ 1 < 0 ∧
        χ 1 ≠ (1 + (1 - c 1 / χ 0) ^ 2 * (κ_meas 1 / (1 * 2 * 1))) *
          (κ_meas 2 / κ_meas 1) ∧
        χ 1 ≠ (1 + (1 - c 1 / χ 0) ^ 2 * (κ_meas 1 / 1)) * (κ_meas 2 / κ_meas 1) ∧
        χ 1 * (κ_meas 1 / κ_meas 2) < 0 ∧
        (mutualInfoRV Θ (prefixTuple Y 2) P).toReal ≠
          2⁻¹ * Real.log ((g 0 ^ 2 * 2 + 1) / 1) +
            2⁻¹ * ∑ k ∈ range 1, Real.log (χ (k + 1) * (κ_meas (k + 1) / κ_meas (k + 2))) := by
  obtain ⟨Ω, mΩ, hNT, P, hP, Θ, V_init, W, h⟩ :=
    exists_arNoiseNoInit (KW := fun _ ↦ 1) (by norm_num : (0 : ℝ) < 2) zero_lt_one
      fun _ ↦ zero_lt_one
  refine ⟨Ω, mΩ, hNT, P, hP, Θ, V_init, W, h, ?_⟩
  dsimp only
  rw [toReal_mutualInfoRV_butmanOutput_noInit (fun _ ↦ 1 / 2) (fun k ↦ (-2 : ℝ) ^ k) h 2]
  simp_rw [butmanStepPower_eq_noInit (fun _ ↦ 1 / 2) (fun k ↦ (-2 : ℝ) ^ k) h]
  exact counterexample_inn_b_16_17

/-- Probability-space erratum witness for eqs. `(ihara_8)` and `(ihara_8_aaa)`: on an actual
`IsARNoiseWithInit` channel with $K_\Theta = 1, K_W = 1, c = 1/2, \kappa = 3$, Butman's scheme
$g = \mathrm{butmanB2Gains}\,1\,(1/2)\,3$ satisfies $\mathbb{E}[X_k^2] = 3$ for all $k$ and
$|g_1 / g_0| = 2 \ne 4 = 1 + \mathbb{E}[X_0^2] / K_W$. -/
theorem counterexample_ihara_8_chi2_prob :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ),
      IsARNoiseWithInit P 1 (fun _ ↦ 1) Θ W ∧
      ∀ v₀ : ℝ,
        let g := butmanB2Gains 1 (1 / 2) 3
        let X := butmanInput P Θ (arNoiseWithInitSeq (fun _ ↦ 1 / 2) v₀ W) g
        IsButmanSignStrategy (1 / 2) 2 g ∧
          (∀ k : ℕ, ∫ ω, (X k ω) ^ 2 ∂P = 3) ∧
          |g 1 / g 0| = 2 ∧
          1 + (∫ ω, (X 0 ω) ^ 2 ∂P) / 1 = 4 ∧
          |g 1 / g 0| ≠ 1 + (∫ ω, (X 0 ω) ^ 2 ∂P) / 1 := by
  obtain ⟨Ω, mΩ, hNT, P, hP, Θ, W, h⟩ :=
    exists_arNoiseWithInit (KW := fun _ ↦ 1) zero_lt_one fun _ ↦ zero_lt_one
  refine ⟨Ω, mΩ, hNT, P, hP, Θ, W, h, fun v₀ ↦ ?_⟩
  dsimp only
  simp_rw [butmanStepPower_eq_withInit (fun _ ↦ 1 / 2) (butmanB2Gains 1 (1 / 2) 3) v₀ h,
    ← butmanStepPower_apply]
  exact counterexample_ihara_8_chi2_unsquared

/-- Probability-space erratum witness for Observation 1.2 at Figure I.3 parameters
($K_\Theta = K_W = 1, c = 1/2$) on an actual `IsARNoiseWithInit` channel:
(i) for every $n \in \mathbb{N}$ and $\kappa \ge 0$, no causal linear feedback coding scheme with
constant per-step power $\mathbb{E}[X_k^2] = \kappa$ achieves per-unit-time mutual information
strictly exceeding `butmanB2Rate 1 (1/2) κ n` (refuting `(P2) > (B2)`), and
(ii) at $n = 2, \kappa = 1$, there exists a causal linear feedback coding scheme satisfying total
average power $\frac{1}{2}(\mathbb{E}[X_0^2] + \mathbb{E}[X_1^2]) \le 1$ whose per-unit-time mutual
information strictly exceeds `butmanB2Rate 1 (1/2) 1 2` (confirming `(B1) = (P1) > (B2)`). -/
theorem counterexample_observation_1_2_prob :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ),
      IsARNoiseWithInit P 1 (fun _ ↦ 1) Θ W ∧
      ∀ v₀ : ℝ,
        (∀ (n : ℕ) (κ : ℝ), 0 ≤ κ →
          ¬ ∃ (X Y : Fin n → Ω → ℝ),
            IsCausalLinearFeedbackWithInit v₀ Θ (arNoiseWithInitSeq (fun _ ↦ 1 / 2) v₀ W) n X Y ∧
            (∀ k : Fin n, ∫ ω, (X k ω) ^ 2 ∂P = κ) ∧
            butmanB2Rate 1 (1 / 2) κ n <
              (1 / (n : ℝ)) * (mutualInfoRV Θ (fun ω (k : Fin n) ↦ Y k ω) P).toReal) ∧
        (∃ (X Y : Fin 2 → Ω → ℝ),
          IsCausalLinearFeedbackWithInit v₀ Θ (arNoiseWithInitSeq (fun _ ↦ 1 / 2) v₀ W) 2 X Y ∧
          (1 / ((2 : ℕ) : ℝ)) * (∑ k : Fin 2, ∫ ω, (X k ω) ^ 2 ∂P) ≤ 1 ∧
          butmanB2Rate 1 (1 / 2) 1 2 <
            (1 / ((2 : ℕ) : ℝ)) * (mutualInfoRV Θ (fun ω (k : Fin 2) ↦ Y k ω) P).toReal) := by
  obtain ⟨Ω, mΩ, hNT, P, hP, Θ, W, h⟩ :=
    exists_arNoiseWithInit (KW := fun _ ↦ 1) zero_lt_one fun _ ↦ zero_lt_one
  refine ⟨Ω, mΩ, hNT, P, hP, Θ, W, h, fun v₀ ↦ ⟨?_, ?_⟩⟩
  · rintro n κ hκ ⟨X, Y, hFB, hPow, hgt⟩
    cases n with
    | zero => simp at hgt
    | succ m =>
      obtain ⟨g, hStep, _, _, hMI⟩ :=
        exists_butman_dominating_causalLinearFeedback_withInit (fun _ ↦ 1 / 2) v₀ h hFB
      have hg : ∀ k < m + 1, butmanStepPower 1 (1 / 2) g k ≤ κ := fun k hk ↦ by
        rw [butmanStepPower_apply]
        exact (hStep ⟨k, hk⟩).trans_eq (hPow ⟨k, hk⟩)
      have hle := butmanMutualInfoFormula_le_butmanB2Rate (1 / 2) κ zero_lt_one hκ hg
      rw [← hMI] at hle
      linarith
  · let g : ℕ → ℝ := fun k ↦ if k = 0 then 11 / 10 else -33 / 25
    let X : Fin 2 → Ω → ℝ :=
      fun k ↦ kalmanExplicitInput 1 1 (fun _ ↦ 1) (fun _ ↦ 1 / 2) g Θ (W 0) W k.val
    let Y : Fin 2 → Ω → ℝ := fun k ω ↦
      kalmanExplicitOutput 1 1 (fun _ ↦ 1) (fun _ ↦ 1 / 2) g Θ (W 0) W k.val ω +
        arDetDrift (fun _ ↦ 1 / 2) v₀ k.val
    refine ⟨X, Y,
      isCausalLinearFeedbackWithInit_kalmanExplicit 1 (fun _ ↦ 1) (fun _ ↦ 1 / 2) g v₀ Θ W 2,
      ?_, ?_⟩
    · have h0 : ∫ ω, (X 0 ω) ^ 2 ∂P = 121 / 100 := by
        dsimp [X]
        rw [kalmanExplicitStepPower_eq (fun _ ↦ 1 / 2) g h.isARNoiseNoInit 0, stepPowerRec_zero]
        dsimp [g]; norm_num
      have h1 : ∫ ω, (X 1 ω) ^ 2 ∂P = 4356 / 5525 := by
        dsimp [X]
        rw [kalmanExplicitStepPower_eq (fun _ ↦ 1 / 2) g h.isARNoiseNoInit 1, stepPowerRec_succ,
          mseRec_zero]
        dsimp [g]; norm_num
      rw [Fin.sum_univ_two, h0, h1]
      norm_num
    · have hMI : (1 / ((2 : ℕ) : ℝ)) *
          (mutualInfoRV Θ (fun ω (k : Fin 2) ↦ Y k ω) P).toReal =
          (1 / 4 : ℝ) * Real.log (57069 / 10000) := by
        dsimp [Y]
        rw [kalmanExplicit_toReal_withInit (fun _ ↦ 1 / 2) g v₀ h 2,
          butmanMutualInfoFormula_succ, sum_range_one, mseRec_zero]
        dsimp [g]
        have harg0 : ((11 / 10 : ℝ) ^ 2 * 1 + 1) / 1 = (221 / 100 : ℝ) := by norm_num
        have harg1 : ((-33 / 25 - (1 / 2 : ℝ) * (11 / 10)) ^ 2 *
            (1 * 1 / ((11 / 10 : ℝ) ^ 2 * 1 + 1)) + 1) / 1 =
            (100 / 221 : ℝ) * (57069 / 10000) := by norm_num
        rw [harg0, harg1]
        have hlog : Real.log (221 / 100 : ℝ) + Real.log ((100 / 221 : ℝ) * (57069 / 10000)) =
            Real.log (57069 / 10000 : ℝ) := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        linarith
      have hB2 : butmanB2Rate 1 (1 / 2) 1 2 = (1 / 4 : ℝ) * Real.log (17 / 4 + Real.sqrt 2) := by
        rw [butmanB2Rate_succ, sum_range_one, butmanB2Chi_zero]
        have hsq : (Real.sqrt (1 + (1 : ℝ) / 1)) ^ 2 = 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        have hne : Real.sqrt (1 + (1 : ℝ) / 1) ≠ 0 :=
          (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hexp : (1 + (1 : ℝ) / 1) *
            (1 + (1 + |(1 / 2 : ℝ)| / Real.sqrt (1 + (1 : ℝ) / 1)) ^ 2 * ((1 : ℝ) / 1)) =
            17 / 4 + Real.sqrt 2 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hs : Real.sqrt (1 + (1 : ℝ) / 1) = Real.sqrt 2 := by norm_num
          rw [hs]
          have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hsne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp; nlinarith [hs2]
        rw [← hexp, Real.log_mul (by norm_num) (by positivity)]
        norm_num; ring
      have hsqrt_lt : Real.sqrt 2 < 14569 / 10000 :=
        Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      have hlog_lt : Real.log (17 / 4 + Real.sqrt 2) < Real.log (57069 / 10000) :=
        Real.log_lt_log (by positivity) (by linarith)
      rw [hMI, hB2]
      linarith

end Papers.arxiv_2106_08610
