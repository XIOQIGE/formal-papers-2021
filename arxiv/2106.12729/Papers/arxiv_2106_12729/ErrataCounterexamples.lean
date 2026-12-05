module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "Finite-Sample Analysis of Off-Policy TD-Learning via
   Generalized Bellman Operators", arXiv:2106.12729 (v1), https://arxiv.org/abs/2106.12729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12729.BellmanContraction
public import Papers.arxiv_2106_12729.LinearSAHurwitz
public import Papers.arxiv_2106_12729.MarkovianSA
public import Papers.arxiv_2106_12729.Variants
public import Papers.arxiv_2106_12729.WindowChain

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Joint Non-Vacuity Witness and Errata Counterexamples

Explicit `Fin 2 × Fin 2` joint non-vacuity witness for the off-policy TD-learning assumptions and
concrete counterexamples establishing sharpness of the errata guards for `arXiv:2106.12729v1`
(*Finite-Sample Analysis of Off-Policy TD-Learning via Generalized Bellman Operators*) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_12729.exists_nontrivial_offPolicy_joint_witness`: nontrivial
  `Fin 2 × Fin 2` off-policy MDP `(P, R, π, πb, c, ρ, γ, n = 2, α)` satisfying all paper
  hypotheses (`c ≠ ρ`, `π ≠ πb`, `IsBehaviorErgodic P πb`, `γ * dMax πb ρ < 1`, `0 < ω < 1`, and
  the `thm:main` stepsize bound) on `TauCeti.Probability.markovChainLaw`.
* Counterexample 1:
`Papers.arxiv_2106_12729.exists_identityMDP_valueFunction_eq_bellmanTargetFixedPoint_of_single_ne`
  (`Fin 2 × Fin 2` counterexample to Appendix A.2 `\label{pf:prop:H_fixed-point}`).
* Counterexample 2: `Papers.arxiv_2106_12729.exists_chen_thm_2_1_counterexample_p_eq_one`
  (`Fin (10 ^ 12) × Bool` counterexample to unguarded `\label{thm:chen}` at `p = 1`).
* Counterexample 3: `Papers.arxiv_2106_12729.exists_chen_thm_2_1_counterexample_mixingTime_zero`
  (`Unit` counterexample to unguarded `\label{thm:chen}` when `t_α = 0`).
* Counterexample 4: `Papers.arxiv_2106_12729.exists_linearSA_counterexample_mixingTime_zero`
  (`Unit` counterexample to unguarded `\label{thm:linear_SA}` and both Appendix B corollaries
  when `t_α = 0`).
* Counterexample 5: `Papers.arxiv_2106_12729.exists_prop_properties_1a_counterexample_n_zero`
  (`Unit` counterexample to unguarded Proposition 5(1)(a) when `n = 0`).
* Counterexample 6: `Papers.arxiv_2106_12729.exists_windowStationary_targetPolicy_counterexample`
  (`Fin 2 × Fin 2` counterexample to using `π` instead of `πb` in `κ_Y` and `P^{k+n+1}`).
* Counterexample 7: `Papers.arxiv_2106_12729.exists_qTrace_ratioMax_strict_lt_counterexample`
  (`Fin 2 × Fin 2` witness with `ratioMax (qTraceC cbar π πb) < cbar` and `< rbar`).
* Counterexample 8: `Papers.arxiv_2106_12729.exists_biased_qTrace_omegaModulus_gt_vanillaIS`
  (`Fin 2 × Fin 2` witness where biased $Q$-trace attains `ω_{VanillaIS} < ω_{Q-trace}`).

## Source correspondence

Corresponds to `arXiv:2106.12729v1`:
* `main.tex`:
  `exists_nontrivial_offPolicy_joint_witness`.
* `appendix.tex` A.2 (`\label{pf:prop:H_fixed-point}`, lines 45–57):
  `exists_identityMDP_valueFunction_eq_bellmanTargetFixedPoint_of_single_ne`.
* `appendix.tex` A.6.1 (`\label{thm:chen}`, lines 238–259):
  `exists_chen_thm_2_1_counterexample_p_eq_one`,
  `exists_chen_thm_2_1_counterexample_mixingTime_zero`.
* `appendix.tex` B (`\label{thm:linear_SA}`, lines 316–345):
  `exists_linearSA_counterexample_mixingTime_zero`.
* `appendix.tex` A.6 (`\label{prop:properties}`, lines 213, 281, 290, 295):
  `exists_prop_properties_1a_counterexample_n_zero`,
  `exists_windowStationary_targetPolicy_counterexample`.
* `main.tex` (`\label{sec:variants_off_policy}`, lines 215, 260):
  `exists_qTrace_ratioMax_strict_lt_counterexample`,
  `exists_biased_qTrace_omegaModulus_gt_vanillaIS`.

## Formalization Notes

See `README.md#formalization-notes` for full details on all eight counterexamples.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix NNReal ENNReal
open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Joint Non-Vacuity Witness (`Fin 2 × Fin 2`) -/

section JointNonVacuityWitness

private noncomputable def nvP : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s a s' ↦
  if a = 0 then (if s' = s then 3 / 4 else 1 / 4) else (if s' = s then 1 / 4 else 3 / 4)

private noncomputable def nvR : Fin 2 → Fin 2 → ℝ := fun s a ↦ if s = 0 ∧ a = 0 then 1 else 0
private noncomputable def nvPi : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ a ↦ if a = 0 then 3 / 4 else 1 / 4
private noncomputable def nvPiB : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
private noncomputable def nvC : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
private noncomputable def nvRho : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

private lemma nvP_kernel : IsMDPTransitionKernel nvP :=
  isMDPTransitionKernel_iff.mpr fun a ↦
    ⟨fun s s' ↦ by fin_cases a <;> fin_cases s <;> fin_cases s' <;> norm_num [nvP],
     fun s ↦ by fin_cases a <;> fin_cases s <;> norm_num [nvP, Fin.sum_univ_two]⟩

private lemma nvPiB_stoch : IsStochasticMatrix nvPiB := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun _ _ ↦ by norm_num [nvPiB], fun _ ↦ by norm_num [nvPiB, Fin.sum_univ_two]⟩

private lemma nv_mdpPolicy_eq :
    mdpPolicyTransitionMatrix nvP nvPiB = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
  ext s s'; rw [mdpPolicyTransitionMatrix_apply, Fin.sum_univ_two]
  fin_cases s <;> fin_cases s' <;> norm_num [nvP, nvPiB]

private lemma nv_ergodic : IsBehaviorErgodic nvP nvPiB := by
  have hPrim : (mdpPolicyTransitionMatrix nvP nvPiB).IsPrimitive := by
    rw [nv_mdpPolicy_eq]
    exact ⟨fun _ _ ↦ by norm_num, ⟨1, one_pos, fun _ _ ↦ by simp⟩⟩
  have hIA := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hPrim
  exact isBehaviorErgodic_iff.mpr ⟨fun _ _ ↦ by norm_num [nvPiB], hIA.1, hIA.2⟩

private lemma nv_stateStationary : behaviorStateStationary nvP nvPiB = fun _ ↦ (1 / 2 : ℝ) :=
  (eq_behaviorStateStationary_of_isStationaryMeasure nvP_kernel nvPiB_stoch nv_ergodic
    (isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩)
    (by rw [isStationaryMeasure_iff, nv_mdpPolicy_eq]; ext
        simp [Matrix.vecMul, dotProduct])).symm

private lemma nvPi_stoch : IsStochasticMatrix nvPi := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun s a ↦ by fin_cases s <;> fin_cases a <;> norm_num [nvPi],
    fun s ↦ by fin_cases s <;> norm_num [nvPi, Fin.sum_univ_two]⟩

private lemma nvPi_ne_nvPiB : nvPi ≠ nvPiB := fun h ↦ by
  have h0 := congrFun (congrFun h 0) 0; norm_num [nvPi, nvPiB] at h0

private lemma nv_kSAMin : kSAMin nvP nvPiB = 1 / 4 := by
  have hsa : ∀ sa : Fin 2 × Fin 2, stateActionStationary nvP nvPiB sa = 1 / 4 := fun sa ↦ by
    rw [stateActionStationary_apply, nv_stateStationary]; norm_num [nvPiB]
  rw [kSAMin_def]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0, 0))).trans (hsa (0, 0)).le)
    (Finset.le_inf' _ _ fun sa _ ↦ (hsa sa).ge)

private lemma nv_omegaModulus : omegaModulus nvP nvPiB nvC nvRho (1 / 2) 2 = (5 / 32 : ℝ) := by
  have hkSA := nv_kSAMin
  have hdMax : dMax nvPiB nvRho = 1 := le_antisymm
    (dMax_le_iff.mpr fun _ ↦ by norm_num [dVec_apply, nvPiB, nvRho, Fin.sum_univ_two])
    ((show dVec nvPiB nvRho 0 = 1 by
      norm_num [dVec_apply, nvPiB, nvRho, Fin.sum_univ_two]) ▸ dVec_le_dMax nvPiB nvRho 0)
  have hdMin : dMin nvPiB nvC = 1 / 2 := le_antisymm
    ((show dVec nvPiB nvC 0 = 1 / 2 by
      norm_num [dVec_apply, nvPiB, nvC, Fin.sum_univ_two]) ▸ dMin_le_dVec nvPiB nvC 0)
    (le_dMin_iff.mpr fun _ ↦ by norm_num [dVec_apply, nvPiB, nvC, Fin.sum_univ_two])
  rw [omegaModulus_def, hkSA, hdMax, hdMin, fSum_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

private lemma nv_stateMixingTime {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / 2) :
    stateMixingTime nvP nvPiB α = 1 := by
  rw [stateMixingTime_def]
  have h1 : (mdpPolicyTransitionMatrix nvP nvPiB).maxTvDist
      (behaviorStateStationary nvP nvPiB) 1 ≤ α := by
    rw [Matrix.maxTvDist_eq_sup']; refine Finset.sup'_le _ _ fun _ _ ↦ ?_
    rw [tvDistVec_apply, pow_one, nv_mdpPolicy_eq, nv_stateStationary]
    simpa [sub_self] using hα_pos.le
  have h0 : α < (mdpPolicyTransitionMatrix nvP nvPiB).maxTvDist
      (behaviorStateStationary nvP nvPiB) 0 := by
    rw [Matrix.maxTvDist_eq_sup']
    have hs0 : tvDistVec (((mdpPolicyTransitionMatrix nvP nvPiB) ^ 0) 0)
        (behaviorStateStationary nvP nvPiB) = 1 / 2 := by
      rw [tvDistVec_apply, pow_zero, nv_stateStationary, Fin.sum_univ_two]
      simp only [Matrix.one_apply]; norm_num
    exact hα_lt.trans_le (hs0 ▸ Finset.le_sup' (fun s : Fin 2 ↦
      tvDistVec (((mdpPolicyTransitionMatrix nvP nvPiB) ^ 0) s)
        (behaviorStateStationary nvP nvPiB)) (Finset.mem_univ 0))
  have hle := Matrix.mixingTime_le_of_le h1
  have hne0 : (mdpPolicyTransitionMatrix nvP nvPiB).mixingTime
      (behaviorStateStationary nvP nvPiB) α ≠ 0 := fun hzero ↦ by
    have hmem := Matrix.maxTvDist_mixingTime_le ⟨1, h1⟩
      (P := mdpPolicyTransitionMatrix nvP nvPiB) (π := behaviorStateStationary nvP nvPiB) (ε := α)
    rw [hzero] at hmem; linarith
  omega

/-- Concrete nontrivial `Fin 2 × Fin 2` joint non-vacuity witness satisfying all off-policy
TD-learning hypotheses simultaneously on a `TauCeti.Probability.markovChainLaw` probability
space (`c ≠ ρ`, `π ≠ πb`, `IsBehaviorErgodic`, `γ * dMax πb ρ < 1`, `0 < ω < 1`, and the
`thm:main` stepsize constraint at `n = 2`). -/
theorem exists_nontrivial_offPolicy_joint_witness :
    ∃ (P : Fin 2 → Fin 2 → Fin 2 → ℝ) (R : Fin 2 → Fin 2 → ℝ)
      (π πb : Matrix (Fin 2) (Fin 2) ℝ) (c ρ : Fin 2 → Fin 2 → ℝ) (γ α : ℝ)
      (Prob : Measure (ℕ → Fin 2 × Fin 2))
      (hSA : IsStochasticMatrix (stateActionMatrix P πb))
      (hW : IsStochasticMatrix (windowChainMatrix P πb 2)),
      IsMDPTransitionKernel P ∧ IsRewardFunction R ∧
        IsStochasticMatrix π ∧ IsStochasticMatrix πb ∧
        IsBehaviorErgodic P πb ∧ IsImportanceRatios c ρ ∧
        (∀ s a, c s a ≤ ρ s a) ∧ c ≠ ρ ∧ π ≠ πb ∧
        γ ∈ Set.Ioo (0 : ℝ) 1 ∧ γ * dMax πb ρ < 1 ∧
        0 < omegaModulus P πb c ρ γ 2 ∧ omegaModulus P πb c ρ γ 2 < 1 ∧
        0 < α ∧
        α * (tauMix P πb α 2 : ℝ) ≤
          (1 / 32832 : ℝ) * omegaModulus P πb c ρ γ 2 /
            (Real.log (2 * (Fintype.card (Fin 2 × Fin 2) : ℝ) /
              omegaModulus P πb c ρ γ 2) *
              (fSum 2 (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2) ∧
        IsProbabilityMeasure Prob ∧
        TauCeti.Probability.IsMarkovChain Filtration.piLE (fun k ω ↦ ω k)
          (stochasticMatrixKernel (stateActionMatrix P πb) hSA.nonneg hSA.row_sum) Prob ∧
        TauCeti.Probability.IsMarkovChain (windowFiltration Filtration.piLE 2)
          (windowProcess (fun k ω ↦ ω k) 2)
          (stochasticMatrixKernel (windowChainMatrix P πb 2) hW.nonneg hW.row_sum) Prob := by
  let α : ℝ := 1 / 10 ^ 9
  let hSA := isStochasticMatrix_stateActionMatrix nvP_kernel nvPiB_stoch
  let hW := isStochasticMatrix_windowChainMatrix nvP_kernel nvPiB_stoch 2
  let KSA := stochasticMatrixKernel (stateActionMatrix nvP nvPiB) hSA.nonneg hSA.row_sum
  let hStat := isProbDist_stateActionStationary nvP_kernel nvPiB_stoch nv_ergodic
  let Prob : Measure (ℕ → Fin 2 × Fin 2) := TauCeti.Probability.markovChainLaw
    (probVecMeasure (stateActionStationary nvP nvPiB) hStat.nonneg hStat.sum_eq_one) KSA
  let _ : IsProbabilityMeasure Prob := inferInstance
  have hMC := TauCeti.Probability.isMarkovChain_markovChainLaw
    (probVecMeasure (stateActionStationary nvP nvPiB) hStat.nonneg hStat.sum_eq_one) KSA
  have hc_ne : nvC ≠ nvRho := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; norm_num [nvC, nvRho] at h0
  have hπ_ne : nvPi ≠ nvPiB := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; norm_num [nvPi, nvPiB] at h0
  have hD : (1 / 2 : ℝ) * dMax nvPiB nvRho < 1 := by
    have hd : dMax nvPiB nvRho = 1 := le_antisymm
      (dMax_le_iff.mpr fun _ ↦ by norm_num [dVec_apply, nvPiB, nvRho, Fin.sum_univ_two])
      ((show dVec nvPiB nvRho 0 = 1 by
        norm_num [dVec_apply, nvPiB, nvRho, Fin.sum_univ_two]) ▸ dVec_le_dMax nvPiB nvRho 0)
    rw [hd]; norm_num
  have htau : tauMix nvP nvPiB α 2 = 4 := by
    rw [tauMix_def, nv_stateMixingTime (by norm_num [α]) (by norm_num [α])]
  have hrc : ratioMax nvC = 1 / 2 := le_antisymm (ratioMax_le_iff.mpr fun _ _ ↦ by norm_num [nvC])
    ((show nvC 0 0 = 1 / 2 by norm_num [nvC]) ▸ le_ratioMax nvC 0 0)
  have hrr : ratioMax nvRho = 1 := le_antisymm (ratioMax_le_iff.mpr fun _ _ ↦ by norm_num [nvRho])
    ((show nvRho 0 0 = 1 by norm_num [nvRho]) ▸ le_ratioMax nvRho 0 0)
  have hstep : α * (tauMix nvP nvPiB α 2 : ℝ) ≤ (1 / 32832 : ℝ) *
      omegaModulus nvP nvPiB nvC nvRho (1 / 2) 2 /
        (Real.log (2 * (Fintype.card (Fin 2 × Fin 2) : ℝ) /
          omegaModulus nvP nvPiB nvC nvRho (1 / 2) 2) *
          (fSum 2 ((1 / 2) * ratioMax nvC)) ^ 2 * ((1 / 2) * ratioMax nvRho + 1) ^ 2) := by
    rw [htau, nv_omegaModulus, hrc, hrr, fSum_def, Finset.sum_range_succ, Finset.sum_range_one]
    have hcard : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by norm_num
    rw [hcard, show (2 * 4 / (5 / 32 : ℝ)) = 256 / 5 by norm_num]
    have hlog_pos : 0 < Real.log (256 / 5) := Real.log_pos (by norm_num)
    have hlog_le : Real.log (256 / 5) ≤ 251 / 5 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    rw [show ((1 / 2 * (1 / 2 : ℝ)) ^ 0 + ((1 / 2 : ℝ) * (1 / 2)) ^ 1) ^ 2 = (5 / 4) ^ 2 by
        norm_num,
      show ((1 / 2 : ℝ) * 1 + 1) ^ 2 = (3 / 2) ^ 2 by norm_num]
    have hden_le : Real.log (256 / 5) * (5 / 4) ^ 2 * (3 / 2) ^ 2 ≤
        (251 / 5) * (5 / 4) ^ 2 * (3 / 2) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (1 / 32832) * (5 / 32) by norm_num)
      (by positivity) hden_le
    exact (show α * 4 ≤ (1 / 32832 : ℝ) * (5 / 32) / ((251 / 5) * (5 / 4) ^ 2 * (3 / 2) ^ 2) by
      norm_num [α]).trans hdiv
  have hR : IsRewardFunction nvR := isRewardFunction_iff.mpr fun s a ↦ by
    fin_cases s <;> fin_cases a <;> norm_num [nvR]
  have hPi : IsStochasticMatrix nvPi := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun s a ↦ by fin_cases s <;> fin_cases a <;> norm_num [nvPi],
      fun s ↦ by fin_cases s <;> norm_num [nvPi, Fin.sum_univ_two]⟩
  refine ⟨nvP, nvR, nvPi, nvPiB, nvC, nvRho, 1 / 2, α, Prob, hSA, hW, nvP_kernel, hR, hPi,
    nvPiB_stoch, nv_ergodic, isImportanceRatios_iff.mpr
      ⟨fun _ _ ↦ by norm_num [nvC], fun _ _ ↦ by norm_num [nvRho]⟩,
    fun _ _ ↦ by norm_num [nvC, nvRho], hc_ne, hπ_ne, ⟨by norm_num, by norm_num⟩, hD,
    by rw [nv_omegaModulus]; norm_num, by rw [nv_omegaModulus]; norm_num, by norm_num [α], hstep,
    inferInstance, hMC, isMarkovChain_windowProcess nvP_kernel nvPiB_stoch hMC 2⟩

end JointNonVacuityWitness

/-! ### 2. Counterexample 1: Unguarded `pf:prop:H_fixed-point` (`appendix.tex:48-57`) -/

section CounterexampleHFixedPoint

/-- Concrete `Fin 2 × Fin 2` identity-transition MDP counterexample to the unguarded proof and
claim of Appendix A.2 (`pf:prop:H_fixed-point`, `appendix.tex:48-57`): with `P` the identity
matrix for each action, unit reward concentrated at `(0, 0)`, uniform policies `π = πb = 1 / 2`,
`γ = 1 / 2`, and `ρ 0 0 = 1 / 2`, `ρ 0 1 = 5 / 2`, `ρ 1 _ = 1`, we have `ρ 0 0 ≠ π 0 0 / πb 0 0`
and `γ * dMax πb ρ < 1`, yet `0 < valueFunction P R π γ (0, 1)` (refuting the claim
`Q^π(s, a) = 0` for `(s, a) ≠ (0, 0)`) and
`bellmanTargetFixedPoint P R πb ρ γ = valueFunction P R π γ` via cancellation across actions. -/
theorem exists_identityMDP_valueFunction_eq_bellmanTargetFixedPoint_of_single_ne :
    ∃ (π πb : Matrix (Fin 2) (Fin 2) ℝ) (ρ : Fin 2 → Fin 2 → ℝ) (γ : ℝ),
      let P : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s _ s' ↦ if s' = s then 1 else 0
      let R : Fin 2 → Fin 2 → ℝ := fun s a ↦ if s = 0 ∧ a = 0 then 1 else 0
      IsMDPTransitionKernel P ∧ IsRewardFunction R ∧ IsStochasticMatrix π ∧
        IsStochasticMatrix πb ∧ (∀ s a, 0 < πb s a) ∧ (∀ s a, 0 ≤ ρ s a) ∧
        γ ∈ Set.Ioo (0 : ℝ) 1 ∧ γ * dMax πb ρ < 1 ∧ ρ 0 0 ≠ π 0 0 / πb 0 0 ∧
        0 < valueFunction P R π γ (0, 1) ∧
        bellmanTargetFixedPoint P R πb ρ γ = valueFunction P R π γ := by
  let P : Fin 2 → Fin 2 → Fin 2 → ℝ := fun s _ s' ↦ if s' = s then 1 else 0
  let R : Fin 2 → Fin 2 → ℝ := fun s a ↦ if s = 0 ∧ a = 0 then 1 else 0
  let π : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  let ρ : Fin 2 → Fin 2 → ℝ := fun s a ↦ if s = 0 then (if a = 0 then 1 / 2 else 5 / 2) else 1
  let Q₀ : Fin 2 × Fin 2 → ℝ :=
    fun sa ↦ if sa.1 = 0 then (if sa.2 = 0 then 3 / 2 else 1 / 2) else 0
  have hP : IsMDPTransitionKernel P := isMDPTransitionKernel_iff.mpr fun _ ↦
    ⟨fun s s' ↦ by fin_cases s <;> fin_cases s' <;> norm_num [P],
     fun s ↦ by fin_cases s <;> norm_num [P, Fin.sum_univ_two]⟩
  have hR : IsRewardFunction R := isRewardFunction_iff.mpr fun s a ↦ by
    fin_cases s <;> fin_cases a <;> norm_num [R]
  have hπ : IsStochasticMatrix π := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun _ _ ↦ by norm_num [π], fun _ ↦ by norm_num [π, Fin.sum_univ_two]⟩
  have hρ : ∀ s a, 0 ≤ ρ s a := fun s a ↦ by fin_cases s <;> fin_cases a <;> norm_num [ρ]
  have hD : (1 / 2 : ℝ) * dMax π ρ < 1 := by
    have hd : dMax π ρ ≤ 3 / 2 := dMax_le_iff.mpr fun s ↦ by
      fin_cases s <;> norm_num [dVec_apply, π, ρ, Fin.sum_univ_two]
    nlinarith
  have hd_one : (1 / 2 : ℝ) * dMax π (fun _ _ ↦ 1) < 1 := by
    have hd : dMax π (fun _ _ ↦ 1) ≤ 1 := dMax_le_iff.mpr fun _ ↦ by
      norm_num [dVec_apply, π, Fin.sum_univ_two]
    nlinarith
  have hfp_pi : bellmanTargetOp P R π (fun _ _ ↦ 1) (1 / 2) Q₀ = Q₀ := by
    ext ⟨s, a⟩; fin_cases s <;> fin_cases a <;>
      simp only [bellmanTargetOp_apply, Fin.sum_univ_two, P, R, π, Q₀, Matrix.of_apply] <;>
      norm_num
  have hQ_pi : Q₀ = valueFunction P R π (1 / 2) := by
    rw [← bellmanTargetFixedPoint_eq_valueFunction P R π π (fun _ _ ↦ 1) (1 / 2)
      (fun _ _ ↦ mul_one _)]
    exact eq_bellmanTargetFixedPoint_of_fixedPt hP R hπ (fun _ _ ↦ zero_le_one)
      (by norm_num) hd_one hfp_pi
  have hfp_rho : bellmanTargetOp P R π ρ (1 / 2) Q₀ = Q₀ := by
    ext ⟨s, a⟩; fin_cases s <;> fin_cases a <;>
      simp only [bellmanTargetOp_apply, Fin.sum_univ_two, P, R, π, ρ, Q₀, Matrix.of_apply] <;>
      norm_num
  have hQ_rho := eq_bellmanTargetFixedPoint_of_fixedPt hP R hπ hρ (by norm_num) hD hfp_rho
  exact ⟨π, π, ρ, 1 / 2, hP, hR, hπ, hπ, fun _ _ ↦ by norm_num [π], hρ,
    ⟨by norm_num, by norm_num⟩, hD, by norm_num [ρ, π],
    by rw [← hQ_pi]; norm_num [Q₀], by rw [← hQ_rho, ← hQ_pi]⟩

end CounterexampleHFixedPoint

/-! ### 3. Counterexample 2: Unguarded `thm:chen` at `p = 1` (`appendix.tex:238-259`) -/

section CounterexamplePEqOne

private lemma one_sub_pow_le_inv_add_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    (1 - x) ^ k ≤ (1 + (k : ℝ) * x)⁻¹ := by
  have h1 : 1 - x ≤ (1 + x)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg x]
  have h2 : (1 - x) ^ k ≤ ((1 + x) ^ k)⁻¹ := by
    simpa [inv_pow] using pow_le_pow_left₀ (sub_nonneg.mpr hx1.le) h1 k
  exact h2.trans (inv_anti₀ (by positivity) (one_add_mul_le_pow (by linarith) k))

private noncomputable def c2Kappa (m : ℕ) : Fin m × Bool → ℝ := fun _ ↦ (2 * (m : ℝ))⁻¹
private noncomputable def c2Mat (m : ℕ) : Matrix (Fin m × Bool) (Fin m × Bool) ℝ :=
  Matrix.of fun _ y' ↦ c2Kappa m y'
private noncomputable def c2Mu (m : ℕ) : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹
private noncomputable def c2Sgn (m : ℕ) (b : Bool) : ℝ := if b then (m : ℝ) else -(m : ℝ)
private noncomputable def c2Op (m : ℕ) (x : Fin m → ℝ) (y : Fin m × Bool) (j : Fin m) : ℝ :=
  (1 / 2 : ℝ) * x j + if j = y.1 then c2Sgn m y.2 else 0

private lemma c2CardY (m : ℕ) : (Fintype.card (Fin m × Bool) : ℝ) = 2 * (m : ℝ) := by
  simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

private lemma c2Kappa_prob {m : ℕ} (hm : 0 < m) : IsProbDist (c2Kappa m) := by
  have hpos : (0 : ℝ) < 2 * (m : ℝ) := mul_pos two_pos (Nat.cast_pos.mpr hm)
  refine isProbDist_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr hpos.le, ?_⟩
  simp only [c2Kappa, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c2CardY]
  exact mul_inv_cancel₀ hpos.ne'

private lemma c2Mat_stoch {m : ℕ} (hm : 0 < m) : IsStochasticMatrix (c2Mat m) := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun _ y' ↦ (c2Kappa_prob hm).nonneg y',
    fun _ ↦ by simpa [c2Mat] using (c2Kappa_prob hm).sum_eq_one⟩

private lemma c2Mat_stationary {m : ℕ} (hm : 0 < m) :
    IsStationaryMeasure (c2Mat m) (c2Kappa m) := by
  rw [isStationaryMeasure_iff]; ext
  simp [Matrix.vecMul, dotProduct, c2Mat, ← Finset.sum_mul, (c2Kappa_prob hm).sum_eq_one]

private lemma c2Mat_stationary_unique {m : ℕ} {ν : Fin m × Bool → ℝ} (hν : IsProbDist ν)
    (hstat : IsStationaryMeasure (c2Mat m) ν) : ν = c2Kappa m := by
  rw [isStationaryMeasure_iff] at hstat; ext y'
  have h := congrFun hstat y'
  simp only [Matrix.vecMul, dotProduct, c2Mat, Matrix.of_apply, ← Finset.sum_mul, hν.sum_eq_one,
    one_mul] at h
  exact h.symm

private lemma c2Mat_pow_eq {m : ℕ} (hm : 0 < m) {t : ℕ} (ht : 1 ≤ t) (y y' : Fin m × Bool) :
    ((c2Mat m) ^ t) y y' = c2Kappa m y' := by
  induction t generalizing y with
  | zero => omega
  | succ n ih =>
    rcases n with _ | r
    · simp [c2Mat]
    · rw [pow_succ', Matrix.mul_apply]; simp_rw [fun z ↦ ih (by omega) z]
      change (∑ z : Fin m × Bool, c2Kappa m z * c2Kappa m y') = c2Kappa m y'
      rw [← Finset.sum_mul, (c2Kappa_prob hm).sum_eq_one, one_mul]

private lemma c2Mat_maxTvDist_eq_zero {m : ℕ} [NeZero m] (hm : 0 < m) {t : ℕ} (ht : 1 ≤ t) :
    (c2Mat m).maxTvDist (c2Kappa m) t = 0 := by
  rw [Matrix.maxTvDist_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) ((tvDistVec_nonneg _ _).trans
    (Finset.le_sup' (fun y ↦ tvDistVec (((c2Mat m) ^ t) y) (c2Kappa m))
      (Finset.mem_univ (0, false))))
  rw [tvDistVec_apply, Finset.sum_eq_zero fun y' _ ↦ by
    rw [c2Mat_pow_eq hm ht y y', sub_self, abs_zero], mul_zero]

private lemma c2Mat_mixingTime_eq_one {m : ℕ} [NeZero m] (hm_ge : 10000 ≤ m) :
    (c2Mat m).mixingTime (c2Kappa m) (1 / 10000) = 1 := by
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have h1 : (c2Mat m).maxTvDist (c2Kappa m) 1 ≤ 1 / 10000 := by
    rw [c2Mat_maxTvDist_eq_zero hm_pos le_rfl]; norm_num
  have h0 : (1 / 10000 : ℝ) < (c2Mat m).maxTvDist (c2Kappa m) 0 := by
    let y₀ : Fin m × Bool := (0, false)
    have h2m : (0 : ℝ) < 2 * m := by positivity
    have hsingle := Finset.single_le_sum (f := fun y' : Fin m × Bool ↦
        |(1 : Matrix (Fin m × Bool) (Fin m × Bool) ℝ) y₀ y' - c2Kappa m y'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y₀)
    have hdiag : |(1 : Matrix (Fin m × Bool) (Fin m × Bool) ℝ) y₀ y₀ - c2Kappa m y₀| =
        1 - (2 * (m : ℝ))⁻¹ := by
      simp only [Matrix.one_apply_eq, c2Kappa]
      exact abs_of_nonneg (sub_nonneg.mpr ((inv_le_one₀ h2m).mpr (by
        have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        linarith)))
    have htv : (1 / 2 : ℝ) * (1 - (2 * (m : ℝ))⁻¹) ≤
        tvDistVec (((c2Mat m) ^ 0) y₀) (c2Kappa m) := by
      rw [tvDistVec_apply, pow_zero]; linarith
    have hm10 : (10000 : ℝ) ≤ m := by exact_mod_cast hm_ge
    have hinv : (2 * (m : ℝ))⁻¹ ≤ (20000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    rw [Matrix.maxTvDist_eq_sup']
    exact (by linarith : (1 / 10000 : ℝ) < (1 / 2 : ℝ) * (1 - (2 * (m : ℝ))⁻¹)).trans_le
      (htv.trans (Finset.le_sup' (fun y ↦ tvDistVec (((c2Mat m) ^ 0) y) (c2Kappa m))
        (Finset.mem_univ y₀)))
  have hle := Matrix.mixingTime_le_of_le h1
  have hne0 : (c2Mat m).mixingTime (c2Kappa m) (1 / 10000) ≠ 0 := fun hzero ↦ by
    have hmem := Matrix.maxTvDist_mixingTime_le ⟨1, h1⟩ (P := c2Mat m) (π := c2Kappa m)
      (ε := 1 / 10000)
    rw [hzero] at hmem; linarith
  omega

private lemma c2_expectedSAOp {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) :
    expectedSAOp (c2Kappa m) (c2Op m) x = (1 / 2 : ℝ) • x := by
  ext j; rw [expectedSAOp_apply, Pi.smul_apply, smul_eq_mul]
  simp only [c2Op, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ y : Fin m × Bool, c2Kappa m y * ((1 / 2 : ℝ) * x j) = (1 / 2 : ℝ) * x j := by
    rw [← Finset.sum_mul, (c2Kappa_prob hm).sum_eq_one, one_mul]
  have h2 : ∑ y : Fin m × Bool, c2Kappa m y * (if j = y.1 then c2Sgn m y.2 else 0) = 0 := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Fintype.sum_bool]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte, c2Kappa, c2Sgn, Bool.false_eq_true]; ring
    · simp [hji]
  rw [h1, h2, add_zero]

private lemma c2_saIter_formula (m : ℕ) (α : ℝ) (Y : ℕ → Fin m × Bool) :
    ∀ (s : ℕ) (j : Fin m), saIter (c2Op m) α 0 Y s j = ∑ t ∈ Finset.range s,
      if (Y t).1 = j then α * c2Sgn m (Y t).2 * (1 - α / 2) ^ (s - 1 - t) else 0
  | 0, j => by simp
  | s + 1, j => by
    have ih := c2_saIter_formula m α Y s j
    rw [saIter_succ_apply]
    have hstep : saIter (c2Op m) α 0 Y s j +
        α * (c2Op m (saIter (c2Op m) α 0 Y s) (Y s) j - saIter (c2Op m) α 0 Y s j) =
        (1 - α / 2) * saIter (c2Op m) α 0 Y s j +
          (if (Y s).1 = j then α * c2Sgn m (Y s).2 else 0) := by
      simp only [c2Op]
      by_cases h : (Y s).1 = j
      · simp only [h, ↓reduceIte]; ring
      · simp only [Ne.symm h, h, ↓reduceIte]; ring
    rw [hstep, ih, Finset.sum_range_succ, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_; have hts := Finset.mem_range.mp ht
      by_cases hy : (Y t).1 = j
      · simp only [hy, ↓reduceIte, show s + 1 - 1 - t = (s - 1 - t) + 1 by omega, pow_succ']; ring
      · simp [hy]
    · simp

private lemma c2_norm_ge_of_injOn {m : ℕ} (hm : 0 < m) {Y : ℕ → Fin m × Bool} {k : ℕ}
    (hinj : Set.InjOn (fun t ↦ (Y t).1) (Finset.range k)) :
    (1 - (1 - (1 / 10000 : ℝ) / 2) ^ k) * 2 ≤
      weightedLpNorm (c2Mu m) (saIter (c2Op m) (1 / 10000) 0 Y k - 0) (ENNReal.ofReal 1) := by
  set α : ℝ := 1 / 10000; set r : ℝ := 1 - α / 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_nn : 0 ≤ r := by norm_num [r, α]
  have hnorm : weightedLpNorm (c2Mu m) (saIter (c2Op m) α 0 Y k - 0) (ENNReal.ofReal 1) =
      (m : ℝ)⁻¹ * ∑ j : Fin m, |saIter (c2Op m) α 0 Y k j| := by
    rw [sub_zero, ENNReal.ofReal_one, weightedLpNorm_one]
    change (∑ j : Fin m, (m : ℝ)⁻¹ * |saIter (c2Op m) α 0 Y k j|) = _
    rw [← Finset.mul_sum]
  have himg : ∑ j ∈ (Finset.range k).image (fun t ↦ (Y t).1), |saIter (c2Op m) α 0 Y k j| =
      ∑ t ∈ Finset.range k, |saIter (c2Op m) α 0 Y k (Y t).1| :=
    Finset.sum_image fun a ha b hb hab ↦ hinj ha hb hab
  have hterm : ∀ t ∈ Finset.range k,
      |saIter (c2Op m) α 0 Y k (Y t).1| = α * (m : ℝ) * r ^ (k - 1 - t) := fun t ht ↦ by
    rw [c2_saIter_formula]
    have hsingle : (∑ t' ∈ Finset.range k,
        if (Y t').1 = (Y t).1 then α * c2Sgn m (Y t').2 * r ^ (k - 1 - t') else 0) =
        α * c2Sgn m (Y t).2 * r ^ (k - 1 - t) := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' ht' hne
        have hne1 : (Y t').1 ≠ (Y t).1 := fun heq ↦ hne (hinj ht' ht heq)
        simp [hne1]
      · intro h; exact absurd ht h
    rw [hsingle, abs_mul, abs_mul, abs_of_nonneg (by norm_num [α]),
      abs_of_nonneg (pow_nonneg hr_nn _),
      show |c2Sgn m (Y t).2| = (m : ℝ) by cases (Y t).2 <;> simp [c2Sgn, abs_of_pos hm_pos]]
  have hsub : ∑ j ∈ (Finset.range k).image (fun t ↦ (Y t).1), |saIter (c2Op m) α 0 Y k j| ≤
      ∑ j : Fin m, |saIter (c2Op m) α 0 Y k j| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  rw [himg, Finset.sum_congr rfl hterm] at hsub
  have heq : (m : ℝ)⁻¹ * ∑ t ∈ Finset.range k, α * (m : ℝ) * r ^ (k - 1 - t) =
      (1 - r ^ k) * 2 := by
    have hf : ∑ t ∈ Finset.range k, α * (m : ℝ) * r ^ (k - 1 - t) =
        (m : ℝ) * α * ∑ t ∈ Finset.range k, r ^ (k - 1 - t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have href : ∑ t ∈ Finset.range k, r ^ (k - 1 - t) = ∑ j ∈ Finset.range k, r ^ j :=
      Finset.sum_range_reflect (fun j ↦ r ^ j) k
    have hne : r ≠ 1 := by norm_num [r, α]
    have hgeom : ∑ j ∈ Finset.range k, r ^ j = (1 - r ^ k) / (1 - r) := by
      rw [geom_sum_eq hne]
      have h1 : r - 1 ≠ 0 := sub_ne_zero.mpr hne
      have h2 : 1 - r ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp [h1, h2]; ring
    rw [hf, href, hgeom, show 1 - r = α / 2 by ring]
    field_simp [hm_pos.ne', show α ≠ 0 by norm_num [α]]
  rw [hnorm, ← heq]
  exact mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hm_pos.le)

private lemma c2_collision_pair_le {m : ℕ} (hm : 0 < m) {Prob : Measure (ℕ → Fin m × Bool)}
    [IsProbabilityMeasure Prob]
    (hMC : IsMarkovChain Filtration.piLE (fun t (ω : ℕ → Fin m × Bool) ↦ ω t)
      (stochasticMatrixKernel (c2Mat m) (c2Mat_stoch hm).nonneg (c2Mat_stoch hm).row_sum) Prob)
    {a b : ℕ} (hab : a < b) :
    Prob.real {ω : ℕ → Fin m × Bool | (ω a).1 = (ω b).1} ≤ (m : ℝ)⁻¹ := by
  let r : ℕ := b - a; have hr : 1 ≤ r := by omega
  have har : a + r = b := Nat.add_sub_cancel' hab.le
  let hM := c2Mat_stoch hm; let K := stochasticMatrixKernel (c2Mat m) hM.nonneg hM.row_sum
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pow (y : Fin m × Bool) (i : Fin m) :
      ((K ^ r) y).real {z : Fin m × Bool | z.1 = i} = (m : ℝ)⁻¹ := by
    have hmat : NNReal.toRealHom.mapMatrix K.toMatrix = c2Mat m := by
      ext u v
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, NNReal.coe_toRealHom,
        Kernel.toMatrix_apply, K, stochasticMatrixKernel_apply_singleton]
      rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (hM.nonneg u v)]
    have hpow : ∀ z, ((K ^ r) y).real {z} = ((c2Mat m) ^ r) y z := fun z ↦ by
      rw [Measure.real, ← Kernel.coe_toMatrix_apply, ENNReal.coe_toReal, Kernel.toMatrix_pow]
      have := congrArg (fun M : Matrix (Fin m × Bool) (Fin m × Bool) ℝ ↦ M y z)
        ((map_pow NNReal.toRealHom.mapMatrix K.toMatrix r).trans (by rw [hmat]))
      simpa [RingHom.mapMatrix_apply] using this
    have hset : {z : Fin m × Bool | z.1 = i} = {(i, false)} ∪ {(i, true)} := by
      ext ⟨j, b⟩; cases b <;> simp [eq_comm]
    rw [hset, measureReal_union (Set.disjoint_singleton.mpr (by simp)) MeasurableSet.of_discrete,
      hpow (i, false), hpow (i, true), c2Mat_pow_eq hm hr y (i, false),
      c2Mat_pow_eq hm hr y (i, true)]
    simp only [c2Kappa]
    field_simp [hm_pos.ne']; ring
  let A : Fin m → Set (ℕ → Fin m × Bool) := fun i ↦ {ω | (ω a).1 = i}
  let B : Fin m → Set (ℕ → Fin m × Bool) := fun i ↦ {ω | (ω b).1 = i}
  have hAm (i : Fin m) : MeasurableSet[Filtration.piLE a] (A i) :=
    (measurableSet_singleton i).preimage (measurable_fst.comp (hMC.adapted a))
  have hAt (i : Fin m) : MeasurableSet (A i) := Filtration.piLE.le a _ (hAm i)
  have hBt (i : Fin m) : MeasurableSet (B i) :=
    (measurableSet_singleton i).preimage (measurable_fst.comp (measurable_pi_apply b))
  have hunion : {ω : ℕ → Fin m × Bool | (ω a).1 = (ω b).1} =
      ⋃ i ∈ (Finset.univ : Finset (Fin m)), A i ∩ B i := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff,
      exists_true_left, A, B]
    exact ⟨fun h ↦ ⟨(ω a).1, rfl, h.symm⟩, fun ⟨_, ha, hb⟩ ↦ ha.trans hb.symm⟩
  have hle_sum : Prob.real {ω : ℕ → Fin m × Bool | (ω a).1 = (ω b).1} ≤
      ∑ i : Fin m, Prob.real (A i ∩ B i) := by
    rw [hunion]
    have hfin : ∑ i : Fin m, Prob (A i ∩ B i) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
    exact (ENNReal.toReal_mono hfin (measure_biUnion_finset_le _ _ (μ := Prob))).trans_eq
      (by rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl)
  have hpair (i : Fin m) : Prob.real (A i ∩ B i) = (m : ℝ)⁻¹ * Prob.real (A i) := by
    let indA := (A i).indicator (fun _ : ℕ → Fin m × Bool ↦ (1 : ℝ))
    let indB := (B i).indicator (fun _ : ℕ → Fin m × Bool ↦ (1 : ℝ))
    have hind : (A i ∩ B i).indicator (fun _ ↦ (1 : ℝ)) = indA * indB := by
      ext ω; rw [Pi.mul_apply]
      by_cases ha : ω ∈ A i <;> by_cases hb : ω ∈ B i <;> simp [indA, indB, ha, hb]
    have hce_pull := condExp_mul_of_stronglyMeasurable_left (μ := Prob)
      (stronglyMeasurable_const.indicator (hAm i))
      (hind ▸ (integrable_const (1 : ℝ)).indicator ((hAt i).inter (hBt i)))
      ((integrable_const (1 : ℝ)).indicator (hBt i))
    have hB_pre : indB = ((fun t (ω : ℕ → Fin m × Bool) ↦ ω t) (a + r) ⁻¹'
        {z : Fin m × Bool | z.1 = i}).indicator (fun _ ↦ 1) := by ext ω; simp [indB, B, har]
    have hce_B : Prob[indB | Filtration.piLE a] =ᵐ[Prob] fun _ ↦ (m : ℝ)⁻¹ := by
      rw [hB_pre]
      filter_upwards [hMC.condExp_indicator_add a r MeasurableSet.of_discrete] with ω hω
      exact hω.trans (hk_pow (ω a) i)
    calc Prob.real (A i ∩ B i)
        = ∫ ω, (A i ∩ B i).indicator (fun _ ↦ (1 : ℝ)) ω ∂Prob := by
          rw [integral_indicator_const _ ((hAt i).inter (hBt i)), smul_eq_mul, mul_one]
      _ = ∫ ω, Prob[indA * indB | Filtration.piLE a] ω ∂Prob := by
          rw [hind, ← integral_condExp (Filtration.piLE.le a)]
      _ = ∫ ω, indA ω * (m : ℝ)⁻¹ ∂Prob := by
          refine integral_congr_ae ?_
          filter_upwards [hce_pull, hce_B] with ω hp hb; rw [hp, Pi.mul_apply, hb]
      _ = (m : ℝ)⁻¹ * Prob.real (A i) := by
          simp_rw [mul_comm (indA _)]; rw [integral_const_mul, integral_indicator_const _ (hAt i)]
          simp [smul_eq_mul]
  have hsum_A : ∑ i : Fin m, Prob.real (A i) = 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) A := fun i _ j _ hij ↦ by
      rw [Function.onFun, Set.disjoint_left]; exact fun ω hi hj ↦ hij (hi.symm.trans hj)
    have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin m)), A i) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true, A]
      exact ⟨(ω a).1, rfl⟩
    rw [← measureReal_biUnion_finset hdisj (fun i _ ↦ hAt i), huniv]; simp [Measure.real]
  calc Prob.real {ω : ℕ → Fin m × Bool | (ω a).1 = (ω b).1}
      ≤ ∑ i : Fin m, Prob.real (A i ∩ B i) := hle_sum
    _ = ∑ i : Fin m, (m : ℝ)⁻¹ * Prob.real (A i) := Finset.sum_congr rfl fun i _ ↦ hpair i
    _ = (m : ℝ)⁻¹ := by rw [← Finset.mul_sum, hsum_A, mul_one]

private lemma exists_chen_p_eq_one_of_large (m k : ℕ) [NeZero m] (hm_ge : 10000 ≤ m)
    (hk_ge : 10 ^ 5 ≤ k) (hkm : ((k * k : ℕ) : ℝ) * (m : ℝ)⁻¹ ≤ 1 / 100) :
    ∃ (𝓨 : Type) (_ : Fintype 𝓨) (_ : DecidableEq 𝓨)
      (_ : MeasurableSpace 𝓨) (_ : MeasurableSingletonClass 𝓨)
      (d : Type) (_ : Fintype d) (Prob : Measure (ℕ → 𝓨)) (_ : IsProbabilityMeasure Prob)
      (M_Y : Matrix 𝓨 𝓨 ℝ) (hM : IsStochasticMatrix M_Y) (κ_Y : 𝓨 → ℝ) (μ : d → ℝ)
      (F : (d → ℝ) → 𝓨 → d → ℝ) (x₀ xStar : d → ℝ) (p γ_c a₁ b₁ α : ℝ) (k₀ : ℕ),
      IsMarkovChain Filtration.piLE (fun j (ω : ℕ → 𝓨) ↦ ω j)
        (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob ∧
        (IsProbDist κ_Y ∧ IsStationaryMeasure M_Y κ_Y ∧
          ∀ ν, IsProbDist ν → IsStationaryMeasure M_Y ν → ν = κ_Y) ∧
        (∃ C₁ > 0, ∃ σ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ, M_Y.maxTvDist κ_Y t ≤ C₁ * σ₁ ^ t) ∧
        (∀ i : d, 0 < μ i) ∧ p = 1 ∧ γ_c ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < a₁ ∧ 0 < b₁ ∧
        (∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
          a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p)) ∧
        (∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁) ∧
        expectedSAOp κ_Y F xStar = xStar ∧
        (∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ_Y F x₁ - expectedSAOp κ_Y F x₂)
          (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p)) ∧
        0 < α ∧ 1 ≤ M_Y.mixingTime κ_Y α ∧
        α * (M_Y.mixingTime κ_Y α : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2) ∧
        M_Y.mixingTime κ_Y α ≤ k₀ ∧
        (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
          weightedLpNorm μ x₀ (ENNReal.ofReal p) + b₁ / (a₁ + 1)) ^ 2 *
            (1 - (1 - γ_c) * α) ^ (k₀ - M_Y.mixingTime κ_Y α) +
          (228 * p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
            (1 - γ_c)) * α * (M_Y.mixingTime κ_Y α : ℝ) <
          ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ ω j) k₀ - xStar)
            (ENNReal.ofReal p)) ^ 2 ∂Prob := by
  have hm : 0 < m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let hM := c2Mat_stoch hm
  let K := stochasticMatrixKernel (c2Mat m) hM.nonneg hM.row_sum
  let Prob : Measure (ℕ → Fin m × Bool) :=
    TauCeti.Probability.markovChainLaw (Measure.dirac (0, false)) K
  let _ : IsProbabilityMeasure Prob := inferInstance
  have hMC := TauCeti.Probability.isMarkovChain_markovChainLaw (Measure.dirac (0, false)) K
  let α : ℝ := 1 / 10000
  have hμ_pos : ∀ i : Fin m, 0 < c2Mu m i := fun _ ↦ inv_pos.mpr hm_pos
  have hμ_nn : ∀ i : Fin m, 0 ≤ c2Mu m i := fun i ↦ (hμ_pos i).le
  have hLip : ∀ x₁ x₂ y, weightedLpNorm (c2Mu m) (c2Op m x₁ y - c2Op m x₂ y) (ENNReal.ofReal 1) ≤
      (1 / 2 : ℝ) * weightedLpNorm (c2Mu m) (x₁ - x₂) (ENNReal.ofReal 1) := fun x₁ x₂ y ↦ by
    have hd : c2Op m x₁ y - c2Op m x₂ y = (1 / 2 : ℝ) • (x₁ - x₂) := by ext j; simp [c2Op]; ring
    rw [hd, weightedLpNorm_smul hμ_nn, abs_of_nonneg (by norm_num)]
  have hb₁ : ∀ y, weightedLpNorm (c2Mu m) (c2Op m 0 y) (ENNReal.ofReal 1) ≤ 1 := fun y ↦ by
    rw [ENNReal.ofReal_one, weightedLpNorm_one]
    have ht : (∑ j : Fin m, c2Mu m j * |c2Op m 0 y j|) = (m : ℝ)⁻¹ * |c2Sgn m y.2| := by
      rw [Finset.sum_eq_single y.1]
      · simp [c2Op, c2Mu]
      · intro j _ hj; simp [c2Op, hj]
      · intro h; exact absurd (Finset.mem_univ y.1) h
    have hsgn : |c2Sgn m y.2| = m := by cases y.2 <;> simp [c2Sgn, abs_of_pos hm_pos]
    rw [ht, hsgn, inv_mul_cancel₀ hm_pos.ne']
  have hContr : ∀ x₁ x₂, weightedLpNorm (c2Mu m) (expectedSAOp (c2Kappa m) (c2Op m) x₁ -
      expectedSAOp (c2Kappa m) (c2Op m) x₂) (ENNReal.ofReal 1) ≤
      (1 / 2 : ℝ) * weightedLpNorm (c2Mu m) (x₁ - x₂) (ENNReal.ofReal 1) := fun x₁ x₂ ↦ by
    rw [c2_expectedSAOp hm, c2_expectedSAOp hm, ← smul_sub, weightedLpNorm_smul hμ_nn,
      abs_of_nonneg (by norm_num)]
  have hTv_geom : ∀ t : ℕ, (c2Mat m).maxTvDist (c2Kappa m) t ≤ 1 * (1 / 2 : ℝ) ^ t := fun t ↦ by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [pow_zero, mul_one, Matrix.maxTvDist_eq_sup']
      refine Finset.sup'_le _ _ fun y _ ↦ ?_; rw [pow_zero]
      have hrow : IsProbDist ((1 : Matrix (Fin m × Bool) (Fin m × Bool) ℝ) y) := by
        have h1 : ((1 : Matrix (Fin m × Bool) (Fin m × Bool) ℝ) y) = Pi.single y (1 : ℝ) := by
          ext z; rw [Matrix.one_apply, Pi.single_apply]; by_cases h : y = z <;> simp [h, eq_comm]
        exact h1 ▸ isProbDist_pi_single y
      exact tvDistVec_le_one hrow (c2Kappa_prob hm)
    · rw [c2Mat_maxTvDist_eq_zero hm ht]; positivity
  have hmix1 := c2Mat_mixingTime_eq_one hm_ge
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 < p.2
  let pairSet : Fin k × Fin k → Set (ℕ → Fin m × Bool) := fun p ↦ {ω | (ω p.1.1).1 = (ω p.2.1).1}
  have hpair_m (p : Fin k × Fin k) : MeasurableSet (pairSet p) :=
    ((measurable_fst.comp (measurable_pi_apply p.1.1)).prodMk
      (measurable_fst.comp (measurable_pi_apply p.2.1)))
      (MeasurableSet.of_discrete (s := {q : Fin m × Fin m | q.1 = q.2}))
  let coll : Set (ℕ → Fin m × Bool) := ⋃ p ∈ pairs, pairSet p
  have hcoll_m : MeasurableSet coll := Finset.measurableSet_biUnion pairs fun p _ ↦ hpair_m p
  have hcoll_le : Prob.real coll ≤ 1 / 100 := by
    have hfin : ∑ p ∈ pairs, Prob (pairSet p) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
    have hsum_le : Prob.real coll ≤ ∑ p ∈ pairs, Prob.real (pairSet p) :=
      (ENNReal.toReal_mono hfin (measure_biUnion_finset_le pairs pairSet (μ := Prob))).trans_eq
        (by rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl)
    have hcard_le : (pairs.card : ℝ) ≤ ((k * k : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq
        (by simp [Fintype.card_prod, Fintype.card_fin])
    calc Prob.real coll ≤ ∑ p ∈ pairs, Prob.real (pairSet p) := hsum_le
      _ ≤ ∑ _p ∈ pairs, (m : ℝ)⁻¹ := Finset.sum_le_sum fun p hp ↦
          c2_collision_pair_le hm hMC (Fin.lt_def.mp (Finset.mem_filter.mp hp).2)
      _ = (pairs.card : ℝ) * (m : ℝ)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k * k : ℕ) : ℝ) * (m : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_le (inv_nonneg.mpr hm_pos.le)
      _ ≤ 1 / 100 := hkm
  let f : (ℕ → Fin m × Bool) → ℝ := fun ω ↦
    (weightedLpNorm (c2Mu m) (saIter (c2Op m) α 0 (fun j ↦ ω j) k - 0) (ENNReal.ofReal 1)) ^ 2
  have hf_int : Integrable f Prob :=
    integrable_sq_weightedLpNorm_saIter_sub hMC.adapted (c2Op m) α 0 0 (c2Mu m) 1 k
  let g : (ℕ → Fin m × Bool) → ℝ := collᶜ.indicator (fun _ ↦ (25 / 9 : ℝ))
  have hle_pt : ∀ ω : ℕ → Fin m × Bool, g ω ≤ f ω := fun ω ↦ by
    by_cases hmem : ω ∈ coll
    · have hnot : ω ∉ collᶜ := fun h ↦ h hmem
      simp only [g, Set.indicator_of_notMem hnot]; exact sq_nonneg _
    · have hmemc : ω ∈ collᶜ := hmem
      simp only [g, Set.indicator_of_mem hmemc]
      have hinj : Set.InjOn (fun t ↦ (ω t).1) (Finset.range k) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
        rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
        · exact absurd (Set.mem_biUnion (Finset.mem_filter.mpr
            ⟨Finset.mem_univ (⟨t₁, Finset.mem_range.mp ht₁⟩, ⟨t₂, Finset.mem_range.mp ht₂⟩), hlt⟩)
            heq) hmem
        · rfl
        · exact absurd (Set.mem_biUnion (Finset.mem_filter.mpr
            ⟨Finset.mem_univ (⟨t₂, Finset.mem_range.mp ht₂⟩, ⟨t₁, Finset.mem_range.mp ht₁⟩), hgt⟩)
            heq.symm) hmem
      have hpow : (1 - α / 2) ^ k ≤ 1 / 6 := by
        have h1 := one_sub_pow_le_inv_add_mul (x := α / 2) (by norm_num [α]) (by norm_num [α]) k
        have hk_r : (10 ^ 5 : ℝ) ≤ k := by exact_mod_cast hk_ge
        refine h1.trans ?_; rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        dsimp only [α]; linarith
      have hnorm_ge : (5 / 3 : ℝ) ≤ weightedLpNorm (c2Mu m)
          (saIter (c2Op m) α 0 (fun j ↦ ω j) k - 0) (ENNReal.ofReal 1) := by
        have h1 := c2_norm_ge_of_injOn hm hinj; dsimp only [α] at hpow ⊢; linarith
      dsimp only [f]; nlinarith
  have hLHS : (11 / 4 : ℝ) ≤ ∫ ω, f ω ∂Prob := by
    have hcomp : Prob.real collᶜ = 1 - Prob.real coll := by
      rw [measureReal_compl hcoll_m]; simp [Measure.real]
    have hg_int : Integrable g Prob := (integrable_const (25 / 9 : ℝ)).indicator hcoll_m.compl
    have hg_val : ∫ ω, g ω ∂Prob = (25 / 9 : ℝ) * Prob.real collᶜ := by
      simp [g, integral_indicator_const _ hcoll_m.compl, mul_comm]
    have hmono := integral_mono hg_int hf_int hle_pt
    rw [hg_val, hcomp] at hmono; linarith
  refine ⟨Fin m × Bool, inferInstance, inferInstance, inferInstance, inferInstance, Fin m,
    inferInstance, Prob, inferInstance, c2Mat m, hM, c2Kappa m, c2Mu m, c2Op m, 0, 0,
    1, 1 / 2, 1 / 2, 1, α, k, hMC, ⟨c2Kappa_prob hm, c2Mat_stationary hm, fun ν hν hs ↦
      c2Mat_stationary_unique hν hs⟩, ⟨1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, hTv_geom⟩,
    hμ_pos, rfl, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hLip, hb₁,
    by rw [c2_expectedSAOp hm, smul_zero], hContr, by norm_num [α], by rw [hmix1],
    by rw [hmix1]; norm_num [α], by rw [hmix1]; omega, ?_⟩
  rw [hmix1]; simp only [sub_self, weightedLpNorm_zero, zero_add, mul_zero]
  have hpow_le : (1 - (1 - (1 / 2 : ℝ)) * α) ^ (k - 1) ≤ 1 :=
    pow_le_one₀ (by norm_num [α]) (by norm_num [α])
  have hrhs_le : ((1 : ℝ) / (1 / 2 + 1)) ^ 2 * (1 - (1 - (1 / 2 : ℝ)) * α) ^ (k - 1) +
      228 * 1 * 1 ^ 2 / (1 - 1 / 2) * α * (1 : ℝ) ≤ 4 / 9 + 456 * α := by
    rw [show ((1 : ℝ) / (1 / 2 + 1)) ^ 2 = 4 / 9 by norm_num,
      show 228 * (1 : ℝ) * 1 ^ 2 / (1 - 1 / 2) * α * 1 = 456 * α by ring]
    nlinarith
  have hgap : (4 / 9 : ℝ) + 456 * α < 11 / 4 := by norm_num [α]
  simpa only [Nat.cast_one] using hrhs_le.trans_lt (hgap.trans_le hLHS)

/-- Counterexample 2 to unguarded `thm:chen` (`appendix.tex:238-259`) at `p = 1`:
on `𝓨 = Fin (10 ^ 12) × Bool` with uniform transition matrix, `d = Fin (10 ^ 12)` with uniform
weight `μ`, `α = 1 / 10000`, `γ_c = 1 / 2`, `a₁ = 1 / 2`, `b₁ = 1`, `x₀ = 0`, `x^* = 0`,
`k = 10 ^ 5`, every hypothesis of `thm:chen` (including `t_α = 1`) holds except `2 ≤ p`, yet
the mean-square weighted-$\ell_1$ bound strictly fails. -/
theorem exists_chen_thm_2_1_counterexample_p_eq_one :
    ∃ (𝓨 : Type) (_ : Fintype 𝓨) (_ : DecidableEq 𝓨)
      (_ : MeasurableSpace 𝓨) (_ : MeasurableSingletonClass 𝓨)
      (d : Type) (_ : Fintype d) (Prob : Measure (ℕ → 𝓨)) (_ : IsProbabilityMeasure Prob)
      (M_Y : Matrix 𝓨 𝓨 ℝ) (hM : IsStochasticMatrix M_Y) (κ_Y : 𝓨 → ℝ) (μ : d → ℝ)
      (F : (d → ℝ) → 𝓨 → d → ℝ) (x₀ xStar : d → ℝ) (p γ_c a₁ b₁ α : ℝ) (k : ℕ),
      IsMarkovChain Filtration.piLE (fun j (ω : ℕ → 𝓨) ↦ ω j)
        (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob ∧
        (IsProbDist κ_Y ∧ IsStationaryMeasure M_Y κ_Y ∧
          ∀ ν, IsProbDist ν → IsStationaryMeasure M_Y ν → ν = κ_Y) ∧
        (∃ C₁ > 0, ∃ σ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ, M_Y.maxTvDist κ_Y t ≤ C₁ * σ₁ ^ t) ∧
        (∀ i : d, 0 < μ i) ∧ p = 1 ∧ γ_c ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < a₁ ∧ 0 < b₁ ∧
        (∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
          a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p)) ∧
        (∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁) ∧
        expectedSAOp κ_Y F xStar = xStar ∧
        (∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ_Y F x₁ - expectedSAOp κ_Y F x₂)
          (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p)) ∧
        0 < α ∧ 1 ≤ M_Y.mixingTime κ_Y α ∧
        α * (M_Y.mixingTime κ_Y α : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2) ∧
        M_Y.mixingTime κ_Y α ≤ k ∧
        (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
          weightedLpNorm μ x₀ (ENNReal.ofReal p) + b₁ / (a₁ + 1)) ^ 2 *
            (1 - (1 - γ_c) * α) ^ (k - M_Y.mixingTime κ_Y α) +
          (228 * p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
            (1 - γ_c)) * α * (M_Y.mixingTime κ_Y α : ℝ) <
          ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ ω j) k - xStar)
            (ENNReal.ofReal p)) ^ 2 ∂Prob :=
  let _ : NeZero (10 ^ 12 : ℕ) := ⟨(Nat.pow_pos (by norm_num)).ne'⟩
  exists_chen_p_eq_one_of_large (10 ^ 12) (10 ^ 5) (by norm_num) le_rfl (by norm_num)

end CounterexamplePEqOne

/-! ### 4. Counterexample 3: Unguarded `thm:chen` at `t_α = 0` (`appendix.tex:252-256`) -/

section CounterexampleMixingTimeZero

/-- Counterexample 3 to unguarded `thm:chen` (`appendix.tex:252-256`) when `t_α = 0`:
on the one-state Markov chain `𝓨 = Unit`, `d = Unit`, `p = 2`, `γ_c = 1 / 2`, `a₁ = 1 / 2`,
`b₁ = 1`, `α = 10`, `x₀ = 1`, `x^* = 0`, we have `M_Y.mixingTime κ_Y α = 0` so the stepsize
condition `α * t_α ≤ ...` holds vacuously (`0 ≤ ...`), yet for every `k ≥ 1` (e.g. `k = 1` or
`k = 2`) the mean-square bound fails strictly (`196 ^ k > (64 / 9) * (-4) ^ k`). -/
theorem exists_chen_thm_2_1_counterexample_mixingTime_zero :
    ∃ (𝓨 : Type) (_ : Fintype 𝓨) (_ : DecidableEq 𝓨)
      (_ : MeasurableSpace 𝓨) (_ : MeasurableSingletonClass 𝓨)
      (d : Type) (_ : Fintype d) (Prob : Measure (ℕ → 𝓨)) (_ : IsProbabilityMeasure Prob)
      (M_Y : Matrix 𝓨 𝓨 ℝ) (hM : IsStochasticMatrix M_Y) (κ_Y : 𝓨 → ℝ) (μ : d → ℝ)
      (F : (d → ℝ) → 𝓨 → d → ℝ) (x₀ xStar : d → ℝ) (p γ_c a₁ b₁ α : ℝ),
      IsMarkovChain Filtration.piLE (fun j (ω : ℕ → 𝓨) ↦ ω j)
        (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob ∧
        (IsProbDist κ_Y ∧ IsStationaryMeasure M_Y κ_Y ∧
          ∀ ν, IsProbDist ν → IsStationaryMeasure M_Y ν → ν = κ_Y) ∧
        (∃ C₁ > 0, ∃ σ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ, M_Y.maxTvDist κ_Y t ≤ C₁ * σ₁ ^ t) ∧
        (∀ i : d, 0 < μ i) ∧ 2 ≤ p ∧ γ_c ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < a₁ ∧ 0 < b₁ ∧
        (∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
          a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p)) ∧
        (∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁) ∧
        expectedSAOp κ_Y F xStar = xStar ∧
        (∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ_Y F x₁ - expectedSAOp κ_Y F x₂)
          (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p)) ∧
        0 < α ∧ M_Y.mixingTime κ_Y α = 0 ∧
        α * (M_Y.mixingTime κ_Y α : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2) ∧
        ∀ k : ℕ, 1 ≤ k → M_Y.mixingTime κ_Y α ≤ k ∧
          (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
            weightedLpNorm μ x₀ (ENNReal.ofReal p) + b₁ / (a₁ + 1)) ^ 2 *
              (1 - (1 - γ_c) * α) ^ (k - M_Y.mixingTime κ_Y α) +
            (228 * p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
              (1 - γ_c)) * α * (M_Y.mixingTime κ_Y α : ℝ) <
            ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ ω j) k - xStar)
              (ENNReal.ofReal p)) ^ 2 ∂Prob := by
  let M : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 1
  let κ : Unit → ℝ := fun _ ↦ 1; let μ : Unit → ℝ := fun _ ↦ 1
  let F : (Unit → ℝ) → Unit → Unit → ℝ := fun x _ () ↦ -(1 / 2 : ℝ) * x ()
  let x₀ : Unit → ℝ := fun _ ↦ 1
  have hM : IsStochasticMatrix M := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun _ _ ↦ by norm_num [M], fun _ ↦ by simp [M]⟩
  have hκ : IsProbDist κ := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [κ], by simp [κ]⟩
  have hstat : IsStationaryMeasure M κ := by
    rw [isStationaryMeasure_iff]; ext; simp [Matrix.vecMul, dotProduct, M, κ]
  have huniq : ∀ ν : Unit → ℝ, IsProbDist ν → IsStationaryMeasure M ν → ν = κ := fun ν hν _ ↦ by
    ext u; have h1 := hν.sum_eq_one; simp only [Fintype.sum_unique, PUnit.default_eq_unit] at h1
    rw [show u = () from rfl, h1]
  have htv0 : ∀ t : ℕ, M.maxTvDist κ t = 0 := fun t ↦ by
    rw [Matrix.maxTvDist_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ ?_) ((tvDistVec_nonneg _ _).trans
      (Finset.le_sup' (fun u : Unit ↦ tvDistVec ((M ^ t) u) κ) (Finset.mem_univ ())))
    have hp : (M ^ t) () () = 1 := by
      induction t with
      | zero => simp
      | succ n ih => rw [pow_succ', Matrix.mul_apply, Fintype.sum_unique]; simp [M, ih]
    rw [tvDistVec_apply]; simp [PUnit.default_eq_unit, hp, κ]
  have hmix0 : M.mixingTime κ 10 = 0 :=
    Nat.eq_zero_of_le_zero (Matrix.mixingTime_le_of_le (by rw [htv0 0]; norm_num))
  let K := stochasticMatrixKernel M hM.nonneg hM.row_sum
  let Prob : Measure (ℕ → Unit) := TauCeti.Probability.markovChainLaw (Measure.dirac ()) K
  let _ : IsProbabilityMeasure Prob := inferInstance
  have hMC := TauCeti.Probability.isMarkovChain_markovChainLaw (Measure.dirac ()) K
  have hFbar : ∀ x : Unit → ℝ, expectedSAOp κ F x = -(1 / 2 : ℝ) • x := fun x ↦ by
    ext; rw [expectedSAOp_apply, Fintype.sum_unique, Pi.smul_apply, smul_eq_mul]; simp [κ, F]
  have hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal 2) ≤
      (1 / 2 : ℝ) * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal 2) := fun x₁ x₂ y ↦ by
    have hd : F x₁ y - F x₂ y = -(1 / 2 : ℝ) • (x₁ - x₂) := by ext; simp [F]; ring
    rw [hd, weightedLpNorm_smul (fun _ ↦ zero_le_one), abs_neg, abs_of_nonneg (by norm_num)]
  have hb₁ : ∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal 2) ≤ 1 := fun y ↦ by
    rw [show F 0 y = 0 by ext; simp [F], weightedLpNorm_zero]; exact zero_le_one
  have hContr : ∀ x₁ x₂,
      weightedLpNorm μ (expectedSAOp κ F x₁ - expectedSAOp κ F x₂) (ENNReal.ofReal 2) ≤
        (1 / 2 : ℝ) * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal 2) := fun x₁ x₂ ↦ by
    rw [hFbar, hFbar, ← smul_sub, weightedLpNorm_smul (fun _ ↦ zero_le_one), abs_neg,
      abs_of_nonneg (by norm_num)]
  have hiter : ∀ (ω : ℕ → Unit) (k : ℕ), saIter F 10 x₀ (fun j ↦ ω j) k () = (-14 : ℝ) ^ k := by
    intro ω k; induction k with
    | zero => simp [x₀]
    | succ k ih =>
      rw [saIter_succ_apply, show F (saIter F 10 x₀ (fun j ↦ ω j) k) (ω k) () =
        -(1 / 2 : ℝ) * saIter F 10 x₀ (fun j ↦ ω j) k () from rfl, ih, pow_succ']; ring
  refine ⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance, Unit, inferInstance,
    Prob, inferInstance, M, hM, κ, μ, F, x₀, 0, 2, 1 / 2, 1 / 2, 1, 10, hMC,
    ⟨hκ, hstat, huniq⟩,
    ⟨1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, fun t ↦ by rw [htv0 t]; positivity⟩,
    fun _ ↦ by norm_num [μ], le_rfl, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hLip,
    hb₁, by simp [hFbar], hContr, by norm_num, hmix0, by rw [hmix0]; norm_num, fun k hk ↦ ?_⟩
  refine ⟨by omega, ?_⟩
  rw [hmix0, Nat.sub_zero, Nat.cast_zero, mul_zero, add_zero]
  have hconst : ∀ c : ℝ,
      weightedLpNorm μ (fun _ : Unit ↦ c) (ENNReal.ofReal 2) = |c| := fun c ↦ by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact weightedLpNorm_const hκ c (by norm_num)
  have hx0_norm : weightedLpNorm μ x₀ (ENNReal.ofReal 2) = 1 := by simpa [x₀] using hconst 1
  have hx0_sub : weightedLpNorm μ (x₀ - 0) (ENNReal.ofReal 2) = 1 := by
    rw [sub_zero]; exact hx0_norm
  have hLHS : ∫ ω, (weightedLpNorm μ (saIter F 10 x₀ (fun j ↦ ω j) k - 0)
      (ENNReal.ofReal 2)) ^ 2 ∂Prob = (196 : ℝ) ^ k := by
    have hpt : ∀ ω : ℕ → Unit, (weightedLpNorm μ (saIter F 10 x₀ (fun j ↦ ω j) k - 0)
        (ENNReal.ofReal 2)) ^ 2 = (196 : ℝ) ^ k := fun ω ↦ by
      rw [show saIter F 10 x₀ (fun j ↦ ω j) k - 0 = fun _ : Unit ↦ (-14 : ℝ) ^ k by
        ext; simp [hiter ω k], hconst ((-14 : ℝ) ^ k), sq_abs, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    simp_rw [hpt]; simp
  rw [hx0_sub, hx0_norm, hLHS, show (1 + 1 + (1 : ℝ) / (1 / 2 + 1)) ^ 2 = 64 / 9 by norm_num,
    show 1 - (1 - (1 / 2 : ℝ)) * 10 = -4 by norm_num]
  have hpow_abs : (-4 : ℝ) ^ k ≤ 4 ^ k := by
    have h1 := le_abs_self ((-4 : ℝ) ^ k); rwa [abs_pow, show |(-4 : ℝ)| = 4 by norm_num] at h1
  have h4k : (4 : ℝ) ^ k = 4 * 4 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h196k : (196 : ℝ) ^ k = 196 * 196 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  calc (64 / 9 : ℝ) * (-4) ^ k
      ≤ (64 / 9 : ℝ) * 4 ^ k := mul_le_mul_of_nonneg_left hpow_abs (by norm_num)
    _ = (256 / 9 : ℝ) * 4 ^ (k - 1) := by rw [h4k]; ring
    _ < (196 : ℝ) * 4 ^ (k - 1) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ (196 : ℝ) * 196 ^ (k - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) (k - 1))
          (by norm_num)
    _ = (196 : ℝ) ^ k := h196k.symm

end CounterexampleMixingTimeZero

/-! ### 5. Counterexample 4: Unguarded Linear SA (`thm:linear_SA` & Corollaries) at `t_α = 0` -/

section CounterexampleLinearSAMixingTimeZero

open scoped Matrix.Norms.Operator

/-- Counterexample 4 to unguarded `thm:linear_SA` and both Appendix B corollaries
(`appendix.tex:316-345`) when `t_α = 0`: on the one-state Markov chain `𝓨 = Unit`, `d = Unit`,
`c4A _ = (1 / 2) • 1`, `b_tilde = 0`, `Amax = 1`, `bmax = 1`, `ω' = 1 / 2`, `θ = 1 / 2`,
`p = 2`, `α = 4`, `x₀ = 1`, `xStar = 0`, we have `M_Y.mixingTime κ_Y α = 0` so all stepsize
conditions hold trivially (`0 ≤ ...`), yet `linearSAAlg c4A 0 (fun _ ↦ 4) x₀ Y k () = (-1) ^ k`
and `1 - θ * ω' * α = 1 - ω' * α / 2 = 0`, so all three bounds (weighted $\ell_p$, unweighted
$\ell_p$, and $\ell_\infty$) equal `0 < 1` for every `k ≥ 1`. -/
theorem exists_linearSA_counterexample_mixingTime_zero :
    ∃ (𝓨 : Type) (_ : Fintype 𝓨) (_ : DecidableEq 𝓨)
      (_ : MeasurableSpace 𝓨) (_ : MeasurableSingletonClass 𝓨)
      (d : Type) (_ : Fintype d) (_ : DecidableEq d) (_ : Nonempty d)
      (Prob : Measure (ℕ → 𝓨)) (_ : IsProbabilityMeasure Prob)
      (M_Y : Matrix 𝓨 𝓨 ℝ) (hM : IsStochasticMatrix M_Y) (κ_Y : 𝓨 → ℝ)
      (A_tilde : 𝓨 → Matrix d d ℝ) (b_tilde : 𝓨 → d → ℝ)
      (x₀ xStar : d → ℝ) (Amax bmax ω' θ p α : ℝ),
      IsMarkovChain Filtration.piLE (fun j (ω : ℕ → 𝓨) ↦ ω j)
        (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob ∧
        (IsProbDist κ_Y ∧ IsStationaryMeasure M_Y κ_Y ∧
          ∀ ν, IsProbDist ν → IsStationaryMeasure M_Y ν → ν = κ_Y) ∧
        (∃ C' > 0, ∃ σ' ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ, M_Y.maxTvDist κ_Y t ≤ C' * σ' ^ t) ∧
        0 < Amax ∧ 0 < bmax ∧ (∀ y, ‖A_tilde y‖ ≤ Amax) ∧ (∀ y, ‖b_tilde y‖ ≤ bmax) ∧
        ω' ∈ Set.Ioo (0 : ℝ) 1 ∧ IsSubstochasticWithModulus (expectedMatrix κ_Y A_tilde) ω' ∧
        (expectedMatrix κ_Y A_tilde - 1) *ᵥ xStar + expectedVec κ_Y b_tilde = 0 ∧
        θ ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 ≤ p ∧ 0 < α ∧ M_Y.mixingTime κ_Y α = 0 ∧
        α * (M_Y.mixingTime κ_Y α : ℝ) ≤
          ω' / (1824 * Real.sqrt (Real.exp 1) * Real.log (2 * (Fintype.card d : ℝ) / ω') *
            (Amax + 1) ^ 2) ∧
        ∀ μ : d → ℝ, IsProbDist μ →
          ω' * (1 - θ) / ((1 - θ * ω') * (Fintype.card d : ℝ)) ≤
            Finset.univ.inf' Finset.univ_nonempty μ →
          let μmin := Finset.univ.inf' Finset.univ_nonempty μ
          α * (M_Y.mixingTime κ_Y α : ℝ) ≤
            θ * ω' * μmin ^ (2 / p) / (228 * p * (Amax + 1) ^ 2) ∧
          ∀ k : ℕ, 1 ≤ k → M_Y.mixingTime κ_Y α ≤ k ∧
            (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
              weightedLpNorm μ x₀ (ENNReal.ofReal p) +
              bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 *
                (1 - θ * ω' * α) ^ (k - M_Y.mixingTime κ_Y α) +
              (228 * p * (weightedLpNorm μ xStar (ENNReal.ofReal p) +
                bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 /
                (μmin ^ (2 / p) * θ * ω')) * α * (M_Y.mixingTime κ_Y α : ℝ) <
              ∫ ω, (weightedLpNorm μ
                (linearSAAlg A_tilde b_tilde (fun _ ↦ α) x₀ (fun j ↦ ω j) k - xStar)
                (ENNReal.ofReal p)) ^ 2 ∂Prob ∧
            ((weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
              weightedLpNorm μ x₀ (ENNReal.ofReal p) +
              bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 / μmin ^ (2 / p)) *
                (1 - θ * ω' * α) ^ (k - M_Y.mixingTime κ_Y α) +
              (228 * p * (weightedLpNorm μ xStar (ENNReal.ofReal p) +
                bmax * μmin ^ (1 / p) / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 /
                (μmin ^ (4 / p) * θ * ω')) * α * (M_Y.mixingTime κ_Y α : ℝ) <
              ∫ ω, (weightedLpNorm (fun _ : d ↦ (1 : ℝ))
                (linearSAAlg A_tilde b_tilde (fun _ ↦ α) x₀ (fun j ↦ ω j) k - xStar)
                (ENNReal.ofReal p)) ^ 2 ∂Prob ∧
            (‖x₀ - xStar‖ + ‖x₀‖ + bmax / (Amax + 1)) ^ 2 * Real.sqrt (Real.exp 1) *
                (1 - ω' * α / 2) ^ (k - M_Y.mixingTime κ_Y α) +
              (1824 * Real.exp 1 * Real.log (2 * (Fintype.card d : ℝ) / ω') *
                (‖xStar‖ + bmax / (Amax + 1)) ^ 2 * (Amax + 1) ^ 2 / ω') *
                α * (M_Y.mixingTime κ_Y α : ℝ) <
              ∫ ω, ‖linearSAAlg A_tilde b_tilde (fun _ ↦ α) x₀ (fun j ↦ ω j) k - xStar‖ ^ 2
                ∂Prob := by
  let M : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 1
  let κ : Unit → ℝ := fun _ ↦ 1
  let c4A : Unit → Matrix Unit Unit ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let c4b : Unit → Unit → ℝ := 0
  let x₀ : Unit → ℝ := fun _ ↦ 1
  have hM : IsStochasticMatrix M := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun _ _ ↦ by norm_num [M], fun _ ↦ by simp [M]⟩
  have hκ : IsProbDist κ := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [κ], by simp [κ]⟩
  have hstat : IsStationaryMeasure M κ := by
    rw [isStationaryMeasure_iff]; ext; simp [Matrix.vecMul, dotProduct, M, κ]
  have huniq : ∀ ν : Unit → ℝ, IsProbDist ν → IsStationaryMeasure M ν → ν = κ := fun ν hν _ ↦ by
    ext u; have h1 := hν.sum_eq_one; simp only [Fintype.sum_unique, PUnit.default_eq_unit] at h1
    rw [show u = () from rfl, h1]
  have htv0 : ∀ t : ℕ, M.maxTvDist κ t = 0 := fun t ↦ by
    rw [Matrix.maxTvDist_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ ?_) ((tvDistVec_nonneg _ _).trans
      (Finset.le_sup' (fun u : Unit ↦ tvDistVec ((M ^ t) u) κ) (Finset.mem_univ ())))
    have hp : (M ^ t) () () = 1 := by
      induction t with
      | zero => simp
      | succ n ih => rw [pow_succ', Matrix.mul_apply, Fintype.sum_unique]; simp [M, ih]
    rw [tvDistVec_apply]; simp [PUnit.default_eq_unit, hp, κ]
  have hmix0 : M.mixingTime κ 4 = 0 :=
    Nat.eq_zero_of_le_zero (Matrix.mixingTime_le_of_le (by rw [htv0 0]; norm_num))
  let K := stochasticMatrixKernel M hM.nonneg hM.row_sum
  let Prob : Measure (ℕ → Unit) := TauCeti.Probability.markovChainLaw (Measure.dirac ()) K
  let _ : IsProbabilityMeasure Prob := inferInstance
  have hMC := TauCeti.Probability.isMarkovChain_markovChainLaw (Measure.dirac ()) K
  have hAbar_eq : expectedMatrix κ c4A = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    ext; simp [expectedMatrix_apply, c4A, κ]
  have hSub : IsSubstochasticWithModulus (Matrix.of fun _ _ : Unit ↦ (1 / 2 : ℝ)) (1 / 2) :=
    isSubstochasticWithModulus_iff.mpr
      ⟨by norm_num, by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by simp; norm_num⟩
  have hAmax : ∀ y : Unit, ‖c4A y‖ ≤ 1 := fun y ↦
    (linfty_opNorm_le_of_isSubstochasticWithModulus hSub).trans (by norm_num)
  have hAbar_sub : IsSubstochasticWithModulus (expectedMatrix κ c4A) (1 / 2) := by
    rwa [hAbar_eq]
  have hiter : ∀ (ω : ℕ → Unit) (k : ℕ),
      linearSAAlg c4A c4b (fun _ ↦ 4) x₀ (fun j ↦ ω j) k () = (-1 : ℝ) ^ k := by
    intro ω k; induction k with
    | zero => simp [x₀]
    | succ k ih =>
      rw [linearSAAlg_succ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fintype.sum_unique, Matrix.sub_apply, Matrix.one_apply, c4A, c4b, Matrix.of_apply,
        Pi.zero_apply, add_zero, PUnit.default_eq_unit, ↓reduceIte]
      rw [ih, pow_succ']; ring
  have hlog4_pos : 0 ≤ Real.log (2 * (Fintype.card Unit : ℝ) / (1 / 2)) :=
    Real.log_nonneg (by simp; norm_num)
  refine ⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance, Unit, inferInstance,
    inferInstance, inferInstance, Prob, inferInstance, M, hM, κ, c4A, c4b, x₀, 0, 1, 1,
    1 / 2, 1 / 2, 2, 4, hMC, ⟨hκ, hstat, huniq⟩,
    ⟨1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩, fun t ↦ by rw [htv0 t]; positivity⟩,
    one_pos, one_pos, hAmax, fun _ ↦ by simp [c4b], ⟨by norm_num, by norm_num⟩, hAbar_sub,
    by simp [c4b, expectedVec_def], ⟨by norm_num, by norm_num⟩, le_rfl, by norm_num, hmix0,
    by rw [hmix0, Nat.cast_zero, mul_zero]; positivity, fun μ hμ _ ↦ ?_⟩
  have hμ1 : μ = fun _ ↦ 1 := by
    ext u; have h1 := hμ.sum_eq_one; simp only [Fintype.sum_unique, PUnit.default_eq_unit] at h1
    rw [show u = () from rfl, h1]
  subst hμ1
  have hmin1 : Finset.univ.inf' Finset.univ_nonempty (fun _ : Unit ↦ (1 : ℝ)) = 1 :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ ()))
      (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  refine ⟨by rw [hmix0, Nat.cast_zero, mul_zero, hmin1]; positivity, fun k hk ↦ ?_⟩
  have hLHS_lp :
      ∫ ω, (weightedLpNorm (fun _ : Unit ↦ (1 : ℝ))
        (linearSAAlg c4A c4b (fun _ ↦ 4) x₀ (fun j ↦ ω j) k - 0) (ENNReal.ofReal 2)) ^ 2 ∂Prob =
        1 := by
    have hpt : ∀ ω : ℕ → Unit, (weightedLpNorm (fun _ : Unit ↦ (1 : ℝ))
        (linearSAAlg c4A c4b (fun _ ↦ 4) x₀ (fun j ↦ ω j) k - 0) (ENNReal.ofReal 2)) ^ 2 =
        1 := fun ω ↦ by
      rw [sub_zero, show linearSAAlg c4A c4b (fun _ ↦ 4) x₀ (fun j ↦ ω j) k =
        fun _ : Unit ↦ (-1 : ℝ) ^ k by ext u; rw [show u = () from rfl, hiter ω k],
        show ENNReal.ofReal 2 = 2 by norm_num, weightedLpNorm_const hκ _ (by norm_num),
        abs_pow, abs_neg, abs_one, one_pow, one_pow]
    simp_rw [hpt]; simp
  have hLHS_inf :
      ∫ ω, ‖linearSAAlg c4A c4b (fun _ ↦ 4) x₀ (fun j ↦ ω j) k - 0‖ ^ 2 ∂Prob = 1 := by
    have hpt : ∀ ω : ℕ → Unit,
        ‖linearSAAlg c4A c4b (fun _ ↦ 4) x₀ (fun j ↦ ω j) k - 0‖ ^ 2 = 1 := fun ω ↦ by
      rw [sub_zero, show linearSAAlg c4A c4b (fun _ ↦ 4) x₀ (fun j ↦ ω j) k =
        fun _ : Unit ↦ (-1 : ℝ) ^ k by ext u; rw [show u = () from rfl, hiter ω k],
        pi_norm_const ((-1 : ℝ) ^ k), Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
        one_pow]
    simp_rw [hpt]; simp
  have hpow0 : (0 : ℝ) ^ (k - 0) = 0 := zero_pow (by omega)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hmix0, Nat.cast_zero, mul_zero, show 1 - (1 / 2 : ℝ) * (1 / 2) * 4 = 0 by ring, hpow0,
      mul_zero, add_zero, hLHS_lp]
    exact zero_lt_one
  · rw [hmix0, Nat.cast_zero, mul_zero, show 1 - (1 / 2 : ℝ) * (1 / 2) * 4 = 0 by ring, hpow0,
      mul_zero, add_zero, hLHS_lp]
    exact zero_lt_one
  · rw [hmix0, Nat.cast_zero, mul_zero, show 1 - (1 / 2 : ℝ) * 4 / 2 = 0 by ring, hpow0,
      mul_zero, add_zero, hLHS_inf]
    exact zero_lt_one

end CounterexampleLinearSAMixingTimeZero

/-! ### 6. Counterexample 5: Unguarded Proposition 5(1)(a) (`appendix.tex:213, 281`) at `n = 0` -/

section CounterexamplePropPropertiesNZero

/-- Counterexample 5 to unguarded Proposition 5(1)(a) (`appendix.tex:213, 281`) when `n = 0`:
on the one-state, one-action MDP `S = Unit, A = Unit` (`c = ρ = 1`, `γ = 1 / 2`, `μ = 1`, `p = 2`),
at `n = 0` we have `fSum 0 (γ * ratioMax c) = 0`, so the RHS of Proposition 5(1)(a) collapses to
`0`, while `saUpdateOp R c ρ γ 0 Q y = Q` makes the LHS equal `1` for `Q₁ = 1, Q₂ = 0`. -/
theorem exists_prop_properties_1a_counterexample_n_zero :
    ∃ (S A : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Nonempty S)
      (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (P : S → A → S → ℝ) (R : S → A → ℝ) (π πb : Matrix S A ℝ) (c ρ : S → A → ℝ)
      (γ : ℝ) (n : ℕ) (μ : S × A → ℝ) (μmin p : ℝ)
      (Q₁ Q₂ : S × A → ℝ) (y : Fin (n + 1) → S × A),
      IsMDPTransitionKernel P ∧ IsRewardFunction R ∧ IsStochasticMatrix π ∧
        IsStochasticMatrix πb ∧ IsBehaviorErgodic P πb ∧ IsImportanceRatios c ρ ∧
        (∀ s a, c s a ≤ ρ s a) ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧ γ * dMax πb ρ < 1 ∧
        IsProbDist μ ∧ 0 < μmin ∧ (∀ sa, μmin ≤ μ sa) ∧ 2 ≤ p ∧ n = 0 ∧
        (2 / μmin ^ (1 / p)) * fSum n (γ * ratioMax c) * (γ * ratioMax ρ + 1) *
            weightedLpNorm μ (Q₁ - Q₂) (ENNReal.ofReal p) <
          weightedLpNorm μ (saUpdateOp R c ρ γ n Q₁ y - saUpdateOp R c ρ γ n Q₂ y)
            (ENNReal.ofReal p) := by
  let P : Unit → Unit → Unit → ℝ := fun _ _ _ ↦ 1
  let R : Unit → Unit → ℝ := fun _ _ ↦ 0
  let π : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 1
  let c : Unit → Unit → ℝ := fun _ _ ↦ 1
  let μ : Unit × Unit → ℝ := fun _ ↦ 1
  let Q₁ : Unit × Unit → ℝ := fun _ ↦ 1
  let y : Fin (0 + 1) → Unit × Unit := fun _ ↦ ((), ())
  have hP : IsMDPTransitionKernel P :=
    isMDPTransitionKernel_iff.mpr fun _ ↦ ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [P]⟩
  have hR : IsRewardFunction R := isRewardFunction_iff.mpr fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hπ : IsStochasticMatrix π := by
    rw [isStochasticMatrix_iff]; exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [π]⟩
  have hErg : IsBehaviorErgodic P π := by
    have hM : mdpPolicyTransitionMatrix P π = Matrix.of fun _ _ ↦ (1 : ℝ) := by
      ext; simp [mdpPolicyTransitionMatrix_apply, P, π]
    have hPrim : (mdpPolicyTransitionMatrix P π).IsPrimitive := by
      rw [hM]; exact ⟨fun _ _ ↦ zero_le_one, ⟨1, one_pos, fun _ _ ↦ by simp⟩⟩
    have hIA := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp hPrim
    exact isBehaviorErgodic_iff.mpr ⟨fun _ _ ↦ by norm_num [π], hIA.1, hIA.2⟩
  have hD : (1 / 2 : ℝ) * dMax π c < 1 := by
    have hd : dMax π c ≤ 1 := dMax_le_iff.mpr fun _ ↦ by simp [dVec_apply, π, c]
    nlinarith
  have hμ : IsProbDist μ := isProbDist_iff.mpr ⟨fun _ ↦ zero_le_one, by simp [μ]⟩
  have hF : ∀ Q : Unit × Unit → ℝ, saUpdateOp R c c (1 / 2) 0 Q y = Q := fun Q ↦ by
    ext sa; rw [saUpdateOp_apply]; simp
  refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, P, R, π, π, c, c, 1 / 2, 0, μ, 1, 2, Q₁, 0, y,
    hP, hR, hπ, hπ, hErg, isImportanceRatios_iff.mpr ⟨fun _ _ ↦ zero_le_one, fun _ _ ↦ zero_le_one⟩,
    fun _ _ ↦ le_rfl, ⟨by norm_num, by norm_num⟩, hD, hμ, one_pos, fun _ ↦ le_rfl, le_rfl, rfl, ?_⟩
  rw [fSum_zero, hF Q₁, hF 0, sub_zero, show ENNReal.ofReal 2 = 2 by norm_num,
    weightedLpNorm_const hμ (1 : ℝ) (by norm_num), abs_one]
  norm_num

end CounterexamplePropPropertiesNZero

/-! ### 7. Counterexample 6: `π` vs `π_b` in Appendix A.6.2 (`appendix.tex:290, 295`) -/

section CounterexampleWindowStationaryTargetPolicy

/-- Counterexample 6 to the unguarded `π`-formula in Appendix A.6.2 (`appendix.tex:290, 295`):
on the ergodic `Fin 2 × Fin 2` off-policy MDP `(nvP, nvPi, nvPiB)` at `n = 1`, replacing `πb`
by `π` in `κ_Y` (`appendix.tex:290`) fails to match `windowStationary nvP nvPiB 1` (`1 / 128 ≠
1 / 32`), fails to be a stationary distribution of `windowChainMatrix nvP nvPiB 1` (`1 / 64 ≠
1 / 128`), and using `π` in the `(k + n + 1)`-step window-transition formula
(`appendix.tex:295`, `k = 0`) disagrees with `((windowChainMatrix nvP nvPiB 1) ^ 2)` (`1 / 256 ≠
1 / 64`). -/
theorem exists_windowStationary_targetPolicy_counterexample :
    ∃ (S A : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Nonempty S)
      (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (P : S → A → S → ℝ) (π πb : Matrix S A ℝ) (n k : ℕ) (y y' : Fin (n + 1) → S × A),
      IsMDPTransitionKernel P ∧ IsStochasticMatrix π ∧ IsStochasticMatrix πb ∧
        IsBehaviorErgodic P πb ∧ π ≠ πb ∧
        let κ_paper : (Fin (n + 1) → S × A) → ℝ := fun z ↦
          behaviorStateStationary P πb (z 0).1 *
            (∏ i : Fin n, π (z i.castSucc).1 (z i.castSucc).2 *
              P (z i.castSucc).1 (z i.castSucc).2 (z i.succ).1) *
            π (z (Fin.last n)).1 (z (Fin.last n)).2
        let P_paper : ℝ :=
          (∑ s : S, P (y (Fin.last n)).1 (y (Fin.last n)).2 s *
            ((mdpPolicyTransitionMatrix P πb) ^ k) s (y' 0).1) *
            ((∏ i : Fin n, π (y' i.castSucc).1 (y' i.castSucc).2 *
              P (y' i.castSucc).1 (y' i.castSucc).2 (y' i.succ).1) *
              π (y' (Fin.last n)).1 (y' (Fin.last n)).2)
        κ_paper ≠ windowStationary P πb n ∧
          ¬ IsStationaryMeasure (windowChainMatrix P πb n) κ_paper ∧
          P_paper ≠ ((windowChainMatrix P πb n) ^ (k + n + 1)) y y' := by
  let y₀ : Fin 2 → Fin 2 × Fin 2 := fun _ ↦ ((0 : Fin 2), (1 : Fin 2))
  let κ_paper : (Fin 2 → Fin 2 × Fin 2) → ℝ := fun z ↦
    behaviorStateStationary nvP nvPiB (z 0).1 *
      (∏ i : Fin 1, nvPi (z i.castSucc).1 (z i.castSucc).2 *
        nvP (z i.castSucc).1 (z i.castSucc).2 (z i.succ).1) *
      nvPi (z (Fin.last 1)).1 (z (Fin.last 1)).2
  let P_paper : ℝ :=
    (∑ s : Fin 2, nvP (y₀ (Fin.last 1)).1 (y₀ (Fin.last 1)).2 s *
      ((mdpPolicyTransitionMatrix nvP nvPiB) ^ 0) s (y₀ 0).1) *
      ((∏ i : Fin 1, nvPi (y₀ i.castSucc).1 (y₀ i.castSucc).2 *
        nvP (y₀ i.castSucc).1 (y₀ i.castSucc).2 (y₀ i.succ).1) *
        nvPi (y₀ (Fin.last 1)).1 (y₀ (Fin.last 1)).2)
  have hκ_y0 : κ_paper y₀ = 1 / 128 := by
    dsimp only [κ_paper]
    simp only [Fin.prod_univ_one, nv_stateStationary, y₀]
    norm_num [nvPi, nvP]
  have hW_y0 : windowStationary nvP nvPiB 1 y₀ = 1 / 32 := by
    rw [windowStationary_apply]
    simp only [Fin.prod_univ_one, nv_stateStationary, y₀]
    norm_num [nvPiB, nvP]
  have hsum :
      (∑ y : Fin 2 → Fin 2 × Fin 2, κ_paper y * windowChainMatrix nvP nvPiB 1 y y₀) = 1 / 64 := by
    rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 2 ↦ Fin 2 × Fin 2)).symm _
      (fun xp : (Fin 2 × Fin 2) × (Fin 1 → Fin 2 × Fin 2) ↦
        if xp.2 0 = (0, 1) then κ_paper (Fin.cons xp.1 xp.2) * (1 / 8 : ℝ) else 0)
      (fun y ↦ by
        simp only [Fin.consEquiv_symm_apply, windowChainMatrix_apply, Fin.cons_self_tail]
        have hy1 : y (Fin.last 1) = (Fin.tail y) 0 := rfl
        have hy1' : y (0 : Fin 1).succ = (Fin.tail y) 0 := rfl
        by_cases h : (Fin.tail y) 0 = (0, 1)
        · have hfor : ∀ i : Fin 1, y₀ i.castSucc = y i.succ := fun i ↦ by
            rw [Fin.eq_zero i, hy1']; exact h.symm
          rw [ite_eq_left_iff.mpr fun hm ↦ absurd hfor hm,
            ite_eq_left_iff.mpr fun hm ↦ absurd h hm]
          congr 1
          rw [stateActionMatrix_apply, hy1, h]
          norm_num [nvP, nvPiB, y₀]
        · have hnot : ¬ ∀ i : Fin 1, y₀ i.castSucc = y i.succ := fun hm ↦
            h ((hm 0).symm.trans rfl)
          rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot,
            ite_eq_right_iff.mpr fun hm ↦ absurd hm h, mul_zero]),
      Fintype.sum_prod_type]
    have hp0 : ∀ x : Fin 2 × Fin 2,
        (∑ p : Fin 1 → Fin 2 × Fin 2,
          if p 0 = (0, 1) then κ_paper (Fin.cons x p) * (1 / 8 : ℝ) else 0) =
          κ_paper (Fin.cons x (fun _ ↦ ((0 : Fin 2), (1 : Fin 2)))) * (1 / 8 : ℝ) := fun x ↦ by
      rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : Fin 2)))]
      · simp
      · intro p _ hp
        exact ite_eq_right_iff.mpr fun h ↦ absurd (funext fun i ↦ (Fin.eq_zero i).symm ▸ h) hp
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hp0, Fintype.sum_prod_type, Fin.sum_univ_two]
    dsimp only [κ_paper]
    have hc0 (s a : Fin 2) :
        (Fin.cons (s, a) (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : Fin 2))) : Fin 2 → Fin 2 × Fin 2)
          ((0 : Fin 1).castSucc) = (s, a) := rfl
    have hc1 (s a : Fin 2) :
        (Fin.cons (s, a) (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : Fin 2))) : Fin 2 → Fin 2 × Fin 2)
          ((0 : Fin 1).succ) = (0, 1) := rfl
    have hcLast (s a : Fin 2) :
        (Fin.cons (s, a) (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : Fin 2))) : Fin 2 → Fin 2 × Fin 2)
          (Fin.last 1) = (0, 1) := rfl
    simp only [Fin.prod_univ_one, Fin.cons_zero, nv_stateStationary, hc0, hc1, hcLast]
    norm_num [nvPi, nvP]
  have hP_pap : P_paper = 1 / 256 := by
    dsimp only [P_paper]
    simp only [pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Fin.prod_univ_one, y₀]
    norm_num [nvP, nvPi]
  have hP_act : ((windowChainMatrix nvP nvPiB 1) ^ (0 + 1 + 1)) y₀ y₀ = 1 / 64 := by
    rw [windowChainMatrix_pow_add_add_one]
    simp only [pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Fin.prod_univ_one, y₀]
    norm_num [nvP, nvPiB]
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, nvP, nvPi, nvPiB, 1, 0, y₀, y₀, nvP_kernel, nvPi_stoch, nvPiB_stoch, nv_ergodic,
    nvPi_ne_nvPiB, fun h ↦ by have h0 := congrFun h y₀; linarith [hκ_y0, hW_y0],
    fun h ↦ by
      have h0 := congrFun ((isStationaryMeasure_iff _ _).mp h) y₀
      simp only [Matrix.vecMul, dotProduct] at h0
      linarith [h0, hsum, hκ_y0],
    by linarith [hP_pap, hP_act]⟩

end CounterexampleWindowStationaryTargetPolicy

/-! ### 8. Counterexample 7: `c_max < cbar` and `ρ_max < rbar` in `Q`-Trace (`main.tex:260`) -/

section CounterexampleQTraceRatioMax

/-- Counterexample 7 to the equality claim `c_max = cbar` and `ρ_max = rbar` in `main.tex:260`:
on `(nvP, nvPi, nvPiB)` (`π ≠ πb`, `r_max = 3 / 2`), choosing `cbar = 2` and `rbar = 3` yields
`ratioMax (qTraceC 2 nvPi nvPiB) = 3 / 2 < 2` and `ratioMax (qTraceC 3 nvPi nvPiB) = 3 / 2 < 3`.
-/
theorem exists_qTrace_ratioMax_strict_lt_counterexample :
    ∃ (S A : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Nonempty S)
      (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (P : S → A → S → ℝ) (π πb : Matrix S A ℝ) (cbar rbar : ℝ),
      IsMDPTransitionKernel P ∧ IsStochasticMatrix π ∧ IsStochasticMatrix πb ∧
        IsBehaviorErgodic P πb ∧ π ≠ πb ∧ 0 ≤ cbar ∧ cbar ≤ rbar ∧
        ratioMax (qTraceC cbar π πb) < cbar ∧ ratioMax (qTraceC rbar π πb) < rbar := by
  have hrm : ratioMax (vanillaISC nvPi nvPiB) = 3 / 2 := le_antisymm
    (ratioMax_le_iff.mpr fun s a ↦ by
      fin_cases s <;> fin_cases a <;> norm_num [vanillaISC_apply, nvPi, nvPiB])
    ((show vanillaISC nvPi nvPiB 0 0 = 3 / 2 by norm_num [vanillaISC_apply, nvPi, nvPiB]) ▸
      le_ratioMax (vanillaISC nvPi nvPiB) 0 0)
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, nvP, nvPi, nvPiB, 2, 3, nvP_kernel, nvPi_stoch, nvPiB_stoch, nv_ergodic,
    nvPi_ne_nvPiB, by norm_num, by norm_num, ?_, ?_⟩
  · rw [ratioMax_qTraceC, hrm]; norm_num
  · rw [ratioMax_qTraceC, hrm]; norm_num

end CounterexampleQTraceRatioMax

/-! ### 9. Counterexample 8: Biased `Q`-Trace Can Exceed `ω_{VanillaIS}` (`main.tex:215`) -/

section CounterexampleBiasedQTraceOmega

/-- Counterexample 8 to the unqualified claim at `main.tex:215` that Vanilla IS has the largest
contraction modulus `ω` among all variants studied: on the ergodic `Fin 2 × Fin 2` off-policy MDP
`(nvP, nvPi, nvPiB)` at `γ = 1 / 2`, `n = 2`, biased $Q$-trace with `cbar = 1, rbar = 1` attains
`D_c = D_ρ = 3 / 4 < 1` and `ω_{VanillaIS} = 3 / 16 < 55 / 256 = ω_{Q-trace}`. -/
theorem exists_biased_qTrace_omegaModulus_gt_vanillaIS :
    ∃ (S A : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Nonempty S)
      (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (P : S → A → S → ℝ) (π πb : Matrix S A ℝ) (γ : ℝ) (n : ℕ) (cbar rbar : ℝ),
      IsMDPTransitionKernel P ∧ IsStochasticMatrix π ∧ IsStochasticMatrix πb ∧
        IsBehaviorErgodic P πb ∧ π ≠ πb ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ n ∧
        0 ≤ cbar ∧ cbar ≤ rbar ∧ γ * dMax πb (qTraceC rbar π πb) < 1 ∧
        omegaModulus P πb (vanillaISC π πb) (vanillaISC π πb) γ n <
          omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n := by
  have hdVec : ∀ s : Fin 2, dVec nvPiB (qTraceC 1 nvPi nvPiB) s = 3 / 4 := fun s ↦ by
    rw [dVec_qTraceC 1 nvPi nv_ergodic.pi_pos s, Fin.sum_univ_two]
    fin_cases s <;> norm_num [nvPi, nvPiB]
  have hdMax : dMax nvPiB (qTraceC 1 nvPi nvPiB) = 3 / 4 := le_antisymm
    (dMax_le_iff.mpr fun s ↦ (hdVec s).le) ((hdVec 0) ▸ dVec_le_dMax _ _ 0)
  have hdMin : dMin nvPiB (qTraceC 1 nvPi nvPiB) = 3 / 4 := le_antisymm
    ((hdVec 0) ▸ dMin_le_dVec _ _ 0) (le_dMin_iff.mpr fun s ↦ (hdVec s).ge)
  have hvan :
      omegaModulus nvP nvPiB (vanillaISC nvPi nvPiB) (vanillaISC nvPi nvPiB) (1 / 2) 2 =
        3 / 16 := by
    rw [omegaModulus_def, dMin_vanillaISC nvPi_stoch nv_ergodic.pi_pos,
      dMax_vanillaISC nvPi_stoch nv_ergodic.pi_pos, nv_kSAMin, fSum_def, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  have hqt :
      omegaModulus nvP nvPiB (qTraceC 1 nvPi nvPiB) (qTraceC 1 nvPi nvPiB) (1 / 2) 2 =
        55 / 256 := by
    rw [omegaModulus_def, hdMin, hdMax, nv_kSAMin, fSum_def, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, nvP, nvPi, nvPiB, 1 / 2, 2, 1, 1, nvP_kernel, nvPi_stoch, nvPiB_stoch,
    nv_ergodic, nvPi_ne_nvPiB, ⟨by norm_num, by norm_num⟩, by omega, zero_le_one, le_rfl,
    by rw [hdMax]; norm_num, ?_⟩
  rw [hvan, hqt]; norm_num

end CounterexampleBiasedQTraceOmega

end Papers.arxiv_2106_12729

end
