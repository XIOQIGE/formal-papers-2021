module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Koppel, Amrit Singh Bedi, Bhargav
   Ganguly, Vaneet Aggarwal, "Convergence Rates of Average-Reward Multi-agent Reinforcement
   Learning via Randomized Linear Programming", arXiv:2110.12929,
   https://arxiv.org/abs/2110.12929. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainLP
public import PaperLib.Probability.MarkovChain.MixingMcDiarmid

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Multi-Agent Average-Reward MDP Formulation, Saddle Point, and KL Projection

Formalization of the cooperative tabular multi-agent average-reward MDP formulation of Alec
Koppel, Amrit Singh Bedi, Bhargav Ganguly, and Vaneet Aggarwal (`arXiv:2110.12929`, CC0 1.0 public
domain), built on finite unichain MDP linear programming duality (`UnichainLP`), Markov-chain
total-variation mixing (`MixingMcDiarmid`), discrete KL divergence
(`InformationTheory.discreteKLDiv`), and finite KL Pinsker bounds
(`TauCeti.InformationTheory.KullbackLeibler.{Finite,Pinsker}`).

## Main declarations

- **Multi-agent MDP and rewards**: `JointAction`, `IsLocalStepRewards`, `localReward`,
  `teamReward`, `localReward_mem_Icc`, `teamReward_mem_Icc`, `card_mul_teamReward`,
  `policyAvgReward`, `policyAvgReward_eq_dotProduct`,
  `tendsto_cesaro_pow_mulVec_policyAvgReward`, `policyAvgReward_mem_Icc`.
- **Factorized policies and marginalization**: `IsFactorizedPolicy`,
  `IsFactorizedPolicy.isStochasticMatrix`, `jointPolicyOfOccupancy`,
  `isStochasticMatrix_jointPolicyOfOccupancy`, `sum_action_mul_jointPolicyOfOccupancy`,
  `marginalizePolicy`, `isProbDist_marginalizePolicy`, `factorizedPolicyOfOccupancy`,
  `isFactorizedPolicy_factorizedPolicyOfOccupancy`,
  `isStochasticMatrix_factorizedPolicyOfOccupancy`, `isFactorizedPolicy_deterministicPolicyMatrix`.
- **Ergodic and fast-mixing assumptions**: `IsErgodicMDP`, `IsFastMixingMDP`,
  `IsFastMixingMDP.mixingDist_le_quarter`.
- **Saddle point and differential bias bound**: `optAvgReward`, `optGreedyRule`, `optBias`,
  `optOccupancy`, `optAvgReward_isMax`, `optAvgReward_mem_Icc`, `isAvgBellmanSol_opt`,
  `optBias_poisson`, `optStationary_dotProduct_optBias`,
  `isGreatest_teamReward_unichainOccupancyLP`, `isGreatest_multiAgent_unichainOccupancyLP`,
  `optOccupancy_primalFeasible`, `optOccupancy_mem_occupancySet`,
  `optOccupancy_complementary_slackness`, `optBias_dual_ineq`, `norm_optBias_le_two_mul_tMix`.
- **Restricted sets, projections, KL, Pinsker, and Lagrangians**: `valueBoundSet`, `projValueSet`,
  `projValueSet_mem`, `projValueSet_eq_self`, `sum_sq_projValueSet_sub_le`,
  `sum_sq_projValueSet_sub_projValueSet_le`, `occupancySet`, `uniformOccupancy`,
  `uniformOccupancy_pos`, `uniformOccupancy_mem_occupancySet`, `sum_mul_mem_occupancySet`,
  `discreteKLDiv_eq_zero_iff`, `sum_abs_sub_sq_le_two_mul_discreteKLDiv`,
  `waterFillTheta`, `projKLOccupancy`, `projKLOccupancy_pos`, `projKLOccupancy_mem`,
  `discreteKLDiv_add_discreteKLDiv_projKLOccupancy_le`, `discreteKLDiv_projKLOccupancy_le`,
  `isLeast_discreteKLDiv_projKLOccupancy`, `localLagrangian`, `globalLagrangian`,
  `globalLagrangian_eq_sum_localLagrangian`, `saddle_point_opt`.

## Source correspondence

- `prob_formulation.tex` (``):
  ``, ``, ``, ``,
  ``.
- `algo.tex` (``): ``,
  ``, ``, ``,
  ``, ``.
- `conv_analysis.tex` (``):
  ``, ``.

## Formalization Notes

- In `algo.tex` (``), the local
  Lagrangian is printed with $(I - P_a) v + r^i(a)$ instead of $(P_a - I) v + r^i(a)$, whereas
  `` and `` use $(P_a - I) v + r^i(a)$
  so that $L(\mu, v) = \sum_{i=1}^n L_i(\mu, v)$. `localLagrangian` uses the sign-consistent term
  $(P_a - I) v + r^i(a)$ so `globalLagrangian_eq_sum_localLagrangian` holds.
-/

@[expose] public section

open Filter Finset ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2110_12929

/-! ### 1. Multi-Agent MDP, Rewards, and Average-Reward Objective -/

/-- Joint action profile `a = (a_i)_{i ∈ ι}` across agents `ι`. -/
abbrev JointAction {ι : Type*} (A : ι → Type*) : Type _ := ∀ i : ι, A i

section StepRewards
variable {ι S : Type*} {A : ι → Type*}

/-- Predicate asserting that every agent's step reward `rStep i s a s'` lies in `[0, 1]`. -/
def IsLocalStepRewards (rStep : ι → S → JointAction A → S → ℝ) : Prop :=
  ∀ i s a s', rStep i s a s' ∈ Set.Icc (0 : ℝ) 1
lemma isLocalStepRewards_def (rStep : ι → S → JointAction A → S → ℝ) :
    IsLocalStepRewards rStep = ∀ i s a s', rStep i s a s' ∈ Set.Icc (0 : ℝ) 1 := rfl
@[simp, grind =] lemma isLocalStepRewards_iff (rStep : ι → S → JointAction A → S → ℝ) :
    IsLocalStepRewards rStep ↔ ∀ i s a s', rStep i s a s' ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl
lemma IsLocalStepRewards.mem_Icc {rStep : ι → S → JointAction A → S → ℝ}
    (hr : IsLocalStepRewards rStep) (i : ι) (s : S) (a : JointAction A) (s' : S) :
    rStep i s a s' ∈ Set.Icc (0 : ℝ) 1 := hr i s a s'
lemma IsLocalStepRewards.nonneg {rStep : ι → S → JointAction A → S → ℝ}
    (hr : IsLocalStepRewards rStep) (i : ι) (s : S) (a : JointAction A) (s' : S) :
    0 ≤ rStep i s a s' := (hr i s a s').1
lemma IsLocalStepRewards.le_one {rStep : ι → S → JointAction A → S → ℝ}
    (hr : IsLocalStepRewards rStep) (i : ι) (s : S) (a : JointAction A) (s' : S) :
    rStep i s a s' ≤ 1 := (hr i s a s').2
end StepRewards

section LocalAndTeamRewards
variable {ι S : Type*} {A : ι → Type*} [Fintype S]

/-- Expected one-step reward `r^i(s, a) = ∑ s', P(s, a, s') * rStep(i, s, a, s')` of agent `i`.
-/
def localReward (P : S → JointAction A → S → ℝ) (rStep : ι → S → JointAction A → S → ℝ)
    (i : ι) (s : S) (a : JointAction A) : ℝ := ∑ s' : S, P s a s' * rStep i s a s'
lemma localReward_def (P : S → JointAction A → S → ℝ) (rStep : ι → S → JointAction A → S → ℝ) :
    localReward P rStep = fun i s a ↦ ∑ s' : S, P s a s' * rStep i s a s' := rfl
@[simp, grind =] lemma localReward_apply (P : S → JointAction A → S → ℝ)
    (rStep : ι → S → JointAction A → S → ℝ) (i : ι) (s : S) (a : JointAction A) :
    localReward P rStep i s a = ∑ s' : S, P s a s' * rStep i s a s' := rfl

/-- Expected one-step local rewards lie in `[0, 1]`. -/
theorem localReward_mem_Icc {P : S → JointAction A → S → ℝ}
    {rStep : ι → S → JointAction A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (hr : IsLocalStepRewards rStep) (i : ι) (s : S) (a : JointAction A) :
    localReward P rStep i s a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun s' _ ↦ mul_nonneg (hP.nonneg s a s') (hr.nonneg i s a s'),
    (Finset.sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (hr.le_one i s a s') (hP.nonneg s a s')).trans_eq
      (by simpa only [mul_one] using hP.sum_eq_one s a)⟩

variable [Fintype ι]

/-- Team-averaged one-step reward `r(s, a) = |ι|⁻¹ * ∑ i, localReward P rStep i s a`. -/
noncomputable def teamReward (P : S → JointAction A → S → ℝ)
    (rStep : ι → S → JointAction A → S → ℝ) (s : S) (a : JointAction A) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, localReward P rStep i s a
lemma teamReward_def (P : S → JointAction A → S → ℝ) (rStep : ι → S → JointAction A → S → ℝ) :
    teamReward P rStep = fun s a ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, localReward P rStep i s a :=
  rfl
@[simp, grind =] lemma teamReward_apply (P : S → JointAction A → S → ℝ)
    (rStep : ι → S → JointAction A → S → ℝ) (s : S) (a : JointAction A) :
    teamReward P rStep s a = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, localReward P rStep i s a := rfl

/-- Team-averaged one-step rewards lie in `[0, 1]`. -/
theorem teamReward_mem_Icc {P : S → JointAction A → S → ℝ} {rStep : ι → S → JointAction A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (hr : IsLocalStepRewards rStep) (s : S) (a : JointAction A) :
    teamReward P rStep s a ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ (localReward_mem_Icc hP hr i s a).1), ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [teamReward_apply, h0]
  · have hsum : ∑ i : ι, localReward P rStep i s a ≤ (Fintype.card ι : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ (localReward_mem_Icc hP hr i s a).2).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne'))

/-- Clearing the `|ι|⁻¹` factor in `teamReward` when `ι` is nonempty. -/
theorem card_mul_teamReward [Nonempty ι] (P : S → JointAction A → S → ℝ)
    (rStep : ι → S → JointAction A → S → ℝ) (s : S) (a : JointAction A) :
    (Fintype.card ι : ℝ) * teamReward P rStep s a = ∑ i : ι, localReward P rStep i s a := by
  rw [teamReward_apply, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
end LocalAndTeamRewards

section PolicyAvgReward
variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [∀ i, Fintype (A i)]

/-- Long-run average team reward `λ_π = policyAverageCost (teamReward P rStep) hPπ`. -/
noncomputable def policyAvgReward {P : S → JointAction A → S → ℝ}
    (rStep : ι → S → JointAction A → S → ℝ) {π : Matrix S (JointAction A) ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  policyAverageCost (teamReward P rStep) hPπ
lemma policyAvgReward_def {P : S → JointAction A → S → ℝ} (rStep : ι → S → JointAction A → S → ℝ)
    {π : Matrix S (JointAction A) ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAvgReward rStep hPπ = policyAverageCost (teamReward P rStep) hPπ := rfl

/-- Stationary inner-product formula `policyAvgReward rStep hPπ = ξ^π ⬝ᵥ r_π`. -/
theorem policyAvgReward_eq_dotProduct {P : S → JointAction A → S → ℝ}
    (rStep : ι → S → JointAction A → S → ℝ) {π : Matrix S (JointAction A) ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAvgReward rStep hPπ = policyStationary hPπ ⬝ᵥ mdpPolicyCost (teamReward P rStep) π :=
  policyAverageCost_eq_dotProduct (teamReward P rStep) hPπ

/-- Reward-cost negation identity relating `policyAvgReward` to `policyAverageCost (-teamReward)`.
-/
theorem policyAvgReward_eq_neg_policyAverageCost_neg {P : S → JointAction A → S → ℝ}
    (rStep : ι → S → JointAction A → S → ℝ) {π : Matrix S (JointAction A) ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAvgReward rStep hPπ = -policyAverageCost (-teamReward P rStep) hPπ := by
  rw [policyAvgReward_def, policyAverageCost_def, policyAverageCost_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [mdpPolicyCost_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring

/-- State-independent Cesàro ergodic theorem for the long-run average team reward. -/
theorem tendsto_cesaro_pow_mulVec_policyAvgReward {P : S → JointAction A → S → ℝ}
    (rStep : ι → S → JointAction A → S → ℝ) {π : Matrix S (JointAction A) ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N,
        (((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ mdpPolicyCost (teamReward P rStep) π) s)
      atTop (𝓝 (policyAvgReward rStep hPπ)) :=
  tendsto_cesaro_pow_mulVec_policyAverageCost (teamReward P rStep) hPπ s

/-- Long-run average team reward lies in `[0, 1]`. -/
theorem policyAvgReward_mem_Icc {P : S → JointAction A → S → ℝ}
    {rStep : ι → S → JointAction A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (hr : IsLocalStepRewards rStep) {π : Matrix S (JointAction A) ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAvgReward rStep hPπ ∈ Set.Icc (0 : ℝ) 1 := by
  have hcost (s : S) : mdpPolicyCost (teamReward P rStep) π s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [mdpPolicyCost_apply]
    exact ⟨Finset.sum_nonneg fun a _ ↦
        mul_nonneg (teamReward_mem_Icc hP hr s a).1 (hπ.nonneg s a),
      (Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_right (teamReward_mem_Icc hP hr s a).2 (hπ.nonneg s a)).trans_eq
        (by simpa only [one_mul] using hπ.row_sum s)⟩
  rw [policyAvgReward_eq_dotProduct, dotProduct]
  have hstat := isProbDist_policyStationary hPπ
  exact ⟨Finset.sum_nonneg fun s _ ↦ mul_nonneg (hstat.nonneg s) (hcost s).1,
    (Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (hcost s).2 (hstat.nonneg s)).trans_eq
      (by simpa only [mul_one] using hstat.sum_eq_one)⟩
end PolicyAvgReward

/-! ### 2. Factorized Policies and Marginalization -/

section FactorizedBase
variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]

/-- A joint policy `π` factorizes over local policies `πLoc` if each `πLoc i s` is a probability
distribution on `A i` and `π s a = ∏ i, πLoc i s (a i)`. -/
def IsFactorizedPolicy (π : Matrix S (JointAction A) ℝ) (πLoc : ∀ i : ι, S → A i → ℝ) : Prop :=
  (∀ i s, IsProbDist (πLoc i s)) ∧ ∀ s a, π s a = ∏ i, πLoc i s (a i)
lemma isFactorizedPolicy_def (π : Matrix S (JointAction A) ℝ) (πLoc : ∀ i : ι, S → A i → ℝ) :
    IsFactorizedPolicy π πLoc =
      ((∀ i s, IsProbDist (πLoc i s)) ∧ ∀ s a, π s a = ∏ i, πLoc i s (a i)) := rfl
@[simp, grind =] lemma isFactorizedPolicy_iff (π : Matrix S (JointAction A) ℝ)
    (πLoc : ∀ i : ι, S → A i → ℝ) :
    IsFactorizedPolicy π πLoc ↔
      (∀ i s, IsProbDist (πLoc i s)) ∧ ∀ s a, π s a = ∏ i, πLoc i s (a i) := Iff.rfl
lemma IsFactorizedPolicy.isProbDist_loc {π : Matrix S (JointAction A) ℝ}
    {πLoc : ∀ i : ι, S → A i → ℝ} (h : IsFactorizedPolicy π πLoc) (i : ι) (s : S) :
    IsProbDist (πLoc i s) := h.1 i s
lemma IsFactorizedPolicy.apply_eq_prod {π : Matrix S (JointAction A) ℝ}
    {πLoc : ∀ i : ι, S → A i → ℝ} (h : IsFactorizedPolicy π πLoc) (s : S) (a : JointAction A) :
    π s a = ∏ i, πLoc i s (a i) := h.2 s a

/-- Every factorized joint policy is row-stochastic. -/
theorem IsFactorizedPolicy.isStochasticMatrix [DecidableEq ι] {π : Matrix S (JointAction A) ℝ}
    {πLoc : ∀ i : ι, S → A i → ℝ} (h : IsFactorizedPolicy π πLoc) : IsStochasticMatrix π := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rw [h.apply_eq_prod]; exact Finset.prod_nonneg fun i _ ↦ (h.isProbDist_loc i s).nonneg (a i)
  · simp_rw [h.apply_eq_prod]; rw [← Fintype.prod_sum (fun i ai ↦ πLoc i s ai)]
    exact Finset.prod_eq_one fun i _ ↦ (h.isProbDist_loc i s).sum_eq_one

/-- Every deterministic joint policy `d` factorizes into coordinatewise deterministic policies. -/
theorem isFactorizedPolicy_deterministicPolicyMatrix (d : S → JointAction A) :
    IsFactorizedPolicy (deterministicPolicyMatrix d)
      (fun i ↦ deterministicPolicyMatrix (fun s ↦ d s i)) := by
  classical
  refine ⟨fun i s ↦ ⟨fun ai ↦ (isStochasticMatrix_deterministicPolicyMatrix _).nonneg s ai,
    (isStochasticMatrix_deterministicPolicyMatrix _).row_sum s⟩, fun s a ↦ ?_⟩
  rw [deterministicPolicyMatrix_apply]
  by_cases hsa : d s = a
  · subst hsa; simp only [↓reduceIte, deterministicPolicyMatrix_apply_self, Finset.prod_const_one]
  · obtain ⟨i₀, hi₀⟩ : ∃ i : ι, d s i ≠ a i := by
      by_contra hAll; push Not at hAll; exact hsa (funext hAll)
    simp only [hsa, ↓reduceIte]; symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (deterministicPolicyMatrix_apply_of_ne (fun u ↦ d u i₀) hi₀)
end FactorizedBase

section JointAndMarginalize
variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-- Normalized joint policy matrix extracted from an occupancy measure `μ`, defaulting to uniform
at states of zero marginal occupancy. -/
noncomputable def jointPolicyOfOccupancy (μ : S × JointAction A → ℝ) :
    Matrix S (JointAction A) ℝ :=
  Matrix.of fun s a ↦
    if ∑ a', μ (s, a') = 0 then (Fintype.card (JointAction A) : ℝ)⁻¹
    else μ (s, a) / ∑ a', μ (s, a')
lemma jointPolicyOfOccupancy_def (μ : S × JointAction A → ℝ) :
    jointPolicyOfOccupancy μ = Matrix.of fun s a ↦
      if ∑ a', μ (s, a') = 0 then (Fintype.card (JointAction A) : ℝ)⁻¹
      else μ (s, a) / ∑ a', μ (s, a') := rfl
@[simp, grind =] lemma jointPolicyOfOccupancy_apply (μ : S × JointAction A → ℝ) (s : S)
    (a : JointAction A) :
    jointPolicyOfOccupancy μ s a =
      if ∑ a', μ (s, a') = 0 then (Fintype.card (JointAction A) : ℝ)⁻¹
      else μ (s, a) / ∑ a', μ (s, a') := rfl

/-- `jointPolicyOfOccupancy μ` is row-stochastic for nonnegative `μ`. -/
theorem isStochasticMatrix_jointPolicyOfOccupancy [∀ i, Nonempty (A i)]
    {μ : S × JointAction A → ℝ} (hμ : ∀ sa, 0 ≤ μ sa) :
    IsStochasticMatrix (jointPolicyOfOccupancy μ) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rw [jointPolicyOfOccupancy_apply]; split_ifs
    · positivity
    · exact div_nonneg (hμ (s, a)) (Finset.sum_nonneg fun a' _ ↦ hμ (s, a'))
  · simp_rw [jointPolicyOfOccupancy_apply]
    by_cases hs : ∑ a', μ (s, a') = 0
    · have hcard : (Fintype.card (JointAction A) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [hs, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard]
    · simp only [hs, ↓reduceIte, ← Finset.sum_div, div_self hs]

/-- Recovering `μ (s, a)` from `jointPolicyOfOccupancy μ s a` and state marginal `∑ a', μ (s, a')`.
-/
theorem sum_action_mul_jointPolicyOfOccupancy {μ : S × JointAction A → ℝ} (hμ : ∀ sa, 0 ≤ μ sa)
    (s : S) (a : JointAction A) :
    (∑ a', μ (s, a')) * jointPolicyOfOccupancy μ s a = μ (s, a) := by
  rw [jointPolicyOfOccupancy_apply]
  by_cases hs : ∑ a', μ (s, a') = 0
  · have h0 : μ (s, a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ hμ (s, a')).mp hs a (Finset.mem_univ a)
    simp [hs, h0]
  · simp only [hs, ↓reduceIte, mul_div_cancel₀ _ hs]

variable [∀ i, DecidableEq (A i)]

/-- Marginalized local policy for agent `i` extracted from a joint occupancy vector `μ`. -/
noncomputable def marginalizePolicy (μ : S × JointAction A → ℝ) (i : ι) (s : S) (ai : A i) : ℝ :=
  if ∑ a', μ (s, a') = 0 then (Fintype.card (A i) : ℝ)⁻¹
  else (∑ a : JointAction A, if a i = ai then μ (s, a) else 0) / ∑ a', μ (s, a')
lemma marginalizePolicy_def (μ : S × JointAction A → ℝ) :
    marginalizePolicy μ = fun i s ai ↦
      if ∑ a', μ (s, a') = 0 then (Fintype.card (A i) : ℝ)⁻¹
      else (∑ a : JointAction A, if a i = ai then μ (s, a) else 0) / ∑ a', μ (s, a') := rfl
@[simp, grind =] lemma marginalizePolicy_apply (μ : S × JointAction A → ℝ) (i : ι) (s : S)
    (ai : A i) :
    marginalizePolicy μ i s ai =
      if ∑ a', μ (s, a') = 0 then (Fintype.card (A i) : ℝ)⁻¹
      else (∑ a : JointAction A, if a i = ai then μ (s, a) else 0) / ∑ a', μ (s, a') := rfl

/-- `marginalizePolicy μ i s` is a probability distribution on `A i` for nonnegative `μ`. -/
theorem isProbDist_marginalizePolicy {μ : S × JointAction A → ℝ} (hμ : ∀ sa, 0 ≤ μ sa) (i : ι)
    [Nonempty (A i)] (s : S) : IsProbDist (marginalizePolicy μ i s) := by
  rw [isProbDist_iff]
  refine ⟨fun ai ↦ ?_, ?_⟩
  · rw [marginalizePolicy_apply]; split_ifs
    · positivity
    · exact div_nonneg
        (Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact hμ (s, a); exact le_rfl])
        (Finset.sum_nonneg fun a' _ ↦ hμ (s, a'))
  · simp_rw [marginalizePolicy_apply]
    by_cases hs : ∑ a', μ (s, a') = 0
    · simp [hs, Fintype.card_ne_zero]
    · simp only [hs, ↓reduceIte, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have hsum : ∑ a : JointAction A, ∑ ai : A i, (if a i = ai then μ (s, a) else 0) =
          ∑ a : JointAction A, μ (s, a) := Finset.sum_congr rfl fun a _ ↦ by simp
      rw [hsum, div_self hs]

/-- Factorized joint policy formed by multiplying marginalized local policies across agents. -/
noncomputable def factorizedPolicyOfOccupancy (μ : S × JointAction A → ℝ) :
    Matrix S (JointAction A) ℝ := Matrix.of fun s a ↦ ∏ i, marginalizePolicy μ i s (a i)
lemma factorizedPolicyOfOccupancy_def (μ : S × JointAction A → ℝ) :
    factorizedPolicyOfOccupancy μ = Matrix.of fun s a ↦ ∏ i, marginalizePolicy μ i s (a i) := rfl
@[simp, grind =] lemma factorizedPolicyOfOccupancy_apply (μ : S × JointAction A → ℝ) (s : S)
    (a : JointAction A) :
    factorizedPolicyOfOccupancy μ s a = ∏ i, marginalizePolicy μ i s (a i) := rfl

/-- `factorizedPolicyOfOccupancy μ` factorizes into `marginalizePolicy μ`. -/
theorem isFactorizedPolicy_factorizedPolicyOfOccupancy [∀ i, Nonempty (A i)]
    {μ : S × JointAction A → ℝ} (hμ : ∀ sa, 0 ≤ μ sa) :
    IsFactorizedPolicy (factorizedPolicyOfOccupancy μ) (marginalizePolicy μ) :=
  ⟨fun i s ↦ isProbDist_marginalizePolicy hμ i s, fun s a ↦ factorizedPolicyOfOccupancy_apply μ s a⟩

/-- `factorizedPolicyOfOccupancy μ` is a row-stochastic joint policy matrix. -/
theorem isStochasticMatrix_factorizedPolicyOfOccupancy [∀ i, Nonempty (A i)]
    {μ : S × JointAction A → ℝ} (hμ : ∀ sa, 0 ≤ μ sa) :
    IsStochasticMatrix (factorizedPolicyOfOccupancy μ) :=
  (isFactorizedPolicy_factorizedPolicyOfOccupancy hμ).isStochasticMatrix
end JointAndMarginalize

/-! ### 3. Ergodic and Fast-Mixing MDP Assumptions -/

section ErgMixingAssumptions
variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [∀ i, Fintype (A i)]

/-- `τ`-ergodic decision process (`τ > 1`): `P` is a unichain MDP and every stochastic policy's
stationary distribution satisfies `(√τ * |S|)⁻¹ ≤ ξ^π s ≤ √τ / |S|`. -/
def IsErgodicMDP (P : S → JointAction A → S → ℝ) (τ : ℝ) : Prop :=
  ∃ hU : IsUnichainMDP P, 1 < τ ∧
    ∀ (π : Matrix S (JointAction A) ℝ) (hπ : IsStochasticMatrix π) (s : S),
      1 / (√τ * (Fintype.card S : ℝ)) ≤
          policyStationary (hU.isUnichain_stochastic hπ) s ∧
        policyStationary (hU.isUnichain_stochastic hπ) s ≤ √τ / (Fintype.card S : ℝ)
lemma isErgodicMDP_def (P : S → JointAction A → S → ℝ) (τ : ℝ) :
    IsErgodicMDP P τ = (∃ hU : IsUnichainMDP P, 1 < τ ∧
      ∀ (π : Matrix S (JointAction A) ℝ) (hπ : IsStochasticMatrix π) (s : S),
        1 / (√τ * (Fintype.card S : ℝ)) ≤
            policyStationary (hU.isUnichain_stochastic hπ) s ∧
          policyStationary (hU.isUnichain_stochastic hπ) s ≤ √τ / (Fintype.card S : ℝ)) := rfl
@[simp, grind =] lemma isErgodicMDP_iff (P : S → JointAction A → S → ℝ) (τ : ℝ) :
    IsErgodicMDP P τ ↔ ∃ hU : IsUnichainMDP P, 1 < τ ∧
      ∀ (π : Matrix S (JointAction A) ℝ) (hπ : IsStochasticMatrix π) (s : S),
        1 / (√τ * (Fintype.card S : ℝ)) ≤
            policyStationary (hU.isUnichain_stochastic hπ) s ∧
          policyStationary (hU.isUnichain_stochastic hπ) s ≤ √τ / (Fintype.card S : ℝ) := Iff.rfl
lemma IsErgodicMDP.isUnichain {P : S → JointAction A → S → ℝ} {τ : ℝ} (hE : IsErgodicMDP P τ) :
    IsUnichainMDP P := hE.1
lemma IsErgodicMDP.one_lt_tau {P : S → JointAction A → S → ℝ} {τ : ℝ} (hE : IsErgodicMDP P τ) :
    1 < τ := hE.2.1
lemma IsErgodicMDP.stationary_lower {P : S → JointAction A → S → ℝ} {τ : ℝ}
    (hE : IsErgodicMDP P τ) {π : Matrix S (JointAction A) ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    1 / (√τ * (Fintype.card S : ℝ)) ≤
      policyStationary (hE.isUnichain.isUnichain_stochastic hπ) s := (hE.2.2 π hπ s).1
lemma IsErgodicMDP.stationary_upper {P : S → JointAction A → S → ℝ} {τ : ℝ}
    (hE : IsErgodicMDP P τ) {π : Matrix S (JointAction A) ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    policyStationary (hE.isUnichain.isUnichain_stochastic hπ) s ≤ √τ / (Fintype.card S : ℝ) :=
  (hE.2.2 π hπ s).2

/-- `tMix`-fast-mixing unichain MDP (`1 ≤ tMix`): for every stochastic policy `π`, some step
`t ∈ [1, tMix]` achieves `tvDistVec ((P^π)^t s) ξ^π ≤ 1 / 4` from every initial state `s`. -/
def IsFastMixingMDP (P : S → JointAction A → S → ℝ) (tMix : ℕ) : Prop :=
  ∃ hU : IsUnichainMDP P, 1 ≤ tMix ∧
    ∀ (π : Matrix S (JointAction A) ℝ) (hπ : IsStochasticMatrix π),
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ tMix ∧
        ∀ s : S,
          tvDistVec (((mdpPolicyTransitionMatrix P π) ^ t) s)
            (policyStationary (hU.isUnichain_stochastic hπ)) ≤ 1 / 4
lemma isFastMixingMDP_def (P : S → JointAction A → S → ℝ) (tMix : ℕ) :
    IsFastMixingMDP P tMix = (∃ hU : IsUnichainMDP P, 1 ≤ tMix ∧
      ∀ (π : Matrix S (JointAction A) ℝ) (hπ : IsStochasticMatrix π),
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ tMix ∧
          ∀ s : S,
            tvDistVec (((mdpPolicyTransitionMatrix P π) ^ t) s)
              (policyStationary (hU.isUnichain_stochastic hπ)) ≤ 1 / 4) := rfl
@[simp, grind =] lemma isFastMixingMDP_iff (P : S → JointAction A → S → ℝ) (tMix : ℕ) :
    IsFastMixingMDP P tMix ↔ ∃ hU : IsUnichainMDP P, 1 ≤ tMix ∧
      ∀ (π : Matrix S (JointAction A) ℝ) (hπ : IsStochasticMatrix π),
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ tMix ∧
          ∀ s : S,
            tvDistVec (((mdpPolicyTransitionMatrix P π) ^ t) s)
              (policyStationary (hU.isUnichain_stochastic hπ)) ≤ 1 / 4 := Iff.rfl
lemma IsFastMixingMDP.isUnichain {P : S → JointAction A → S → ℝ} {tMix : ℕ}
    (hFM : IsFastMixingMDP P tMix) : IsUnichainMDP P := hFM.1
lemma IsFastMixingMDP.one_le_tMix {P : S → JointAction A → S → ℝ} {tMix : ℕ}
    (hFM : IsFastMixingMDP P tMix) : 1 ≤ tMix := hFM.2.1

/-- Monotonicity of total-variation mixing yields `mixingDist (P^π) (ξ^π) tMix ≤ 1 / 4`. -/
theorem IsFastMixingMDP.mixingDist_le_quarter {P : S → JointAction A → S → ℝ} {tMix : ℕ}
    (hFM : IsFastMixingMDP P tMix) {π : Matrix S (JointAction A) ℝ} (hπ : IsStochasticMatrix π) :
    mixingDist (mdpPolicyTransitionMatrix P π)
      (policyStationary (hFM.isUnichain.isUnichain_stochastic hπ)) tMix ≤ 1 / 4 := by
  classical
  let hPπ := hFM.isUnichain.isUnichain_stochastic hπ
  let M := mdpPolicyTransitionMatrix P π
  have hM : IsStochasticMatrix M :=
    isStochasticMatrix_mdpPolicyTransitionMatrix hFM.isUnichain.isMDPTransitionKernel hπ
  obtain ⟨t, _, htMix, htv⟩ := hFM.2.2 π hπ
  rw [mixingDist_le_iff (by norm_num)]
  intro s
  have hrow (k : ℕ) : (M ^ k) s = Pi.single s (1 : ℝ) ᵥ* M ^ k := by
    ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hant : tvDistVec ((M ^ tMix) s) (policyStationary hPπ) ≤
      tvDistVec ((M ^ t) s) (policyStationary hPπ) := by
    rw [hrow tMix, hrow t]
    exact hM.tvDistVec_vecMul_pow_antitone (isStationaryMeasure_policyStationary hPπ)
      (Pi.single s (1 : ℝ)) htMix
  exact hant.trans (htv s)
end ErgMixingAssumptions

/-! ### 4. Optimal Saddle Point `(λ*, v*, μ*)` and Exact `‖v*‖_∞ ≤ 2 t_mix` -/

section OptimalSaddlePoint
variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Optimal long-run average team reward `λ* = -optimalAverageCost hU (-teamReward P rStep)`. -/
noncomputable def optAvgReward {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) : ℝ := -optimalAverageCost hU (-teamReward P rStep)
lemma optAvgReward_def {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) :
    optAvgReward hU rStep = -optimalAverageCost hU (-teamReward P rStep) := rfl

/-- Canonical greedy optimal deterministic policy `d* : S → JointAction A`. -/
noncomputable def optGreedyRule {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) : S → JointAction A :=
  optimalAvgGreedyRule hU (-teamReward P rStep)
lemma optGreedyRule_def {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) :
    optGreedyRule hU rStep = optimalAvgGreedyRule hU (-teamReward P rStep) := rfl

/-- Optimal centered differential reward vector `v*` satisfying `(ξ*)ᵀ v* = 0` and ACOE. -/
noncomputable def optBias {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) : S → ℝ :=
  -policyBias (-teamReward P rStep) (hU.isUnichain_deterministic (optGreedyRule hU rStep))
lemma optBias_def {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) :
    optBias hU rStep =
      -policyBias (-teamReward P rStep) (hU.isUnichain_deterministic (optGreedyRule hU rStep)) :=
  rfl
@[simp, grind =] lemma optBias_apply {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) (s : S) :
    optBias hU rStep s =
      -policyBias (-teamReward P rStep) (hU.isUnichain_deterministic (optGreedyRule hU rStep)) s :=
  rfl

/-- Optimal state-action occupancy measure `μ*` induced by `optGreedyRule hU rStep`. -/
noncomputable def optOccupancy {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) : S × JointAction A → ℝ :=
  policyStateActionOccupancy (hU.isUnichain_deterministic (optGreedyRule hU rStep))
lemma optOccupancy_def {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) :
    optOccupancy hU rStep =
      policyStateActionOccupancy (hU.isUnichain_deterministic (optGreedyRule hU rStep)) := rfl
@[simp, grind =] lemma optOccupancy_apply {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) (sa : S × JointAction A) :
    optOccupancy hU rStep sa =
      policyStateActionOccupancy (hU.isUnichain_deterministic (optGreedyRule hU rStep)) sa := rfl

/-- The canonical greedy rule `optGreedyRule hU rStep` attains `optAvgReward hU rStep`. -/
theorem policyAvgReward_optGreedyRule {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) :
    policyAvgReward rStep (hU.isUnichain_deterministic (optGreedyRule hU rStep)) =
      optAvgReward hU rStep := by
  rw [policyAvgReward_eq_neg_policyAverageCost_neg, optGreedyRule_def,
    policyAverageCost_optimalAvgGreedyRule, optAvgReward_def]

/-- Every stochastic joint policy `π` has average reward at most `optAvgReward hU rStep`. -/
theorem policyAvgReward_le_optAvgReward {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) {π : Matrix S (JointAction A) ℝ}
    (hπ : IsStochasticMatrix π) :
    policyAvgReward rStep (hU.isUnichain_stochastic hπ) ≤ optAvgReward hU rStep := by
  rw [policyAvgReward_eq_neg_policyAverageCost_neg, optAvgReward_def]
  exact neg_le_neg (optimalAverageCost_le_policyAverageCost hU (-teamReward P rStep) hπ)

/-- `optAvgReward hU rStep` maximizes `policyAvgReward` over all stochastic stationary policies. -/
theorem optAvgReward_isMax {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) :
    IsGreatest
      {g : ℝ | ∃ (π : Matrix S (JointAction A) ℝ) (hπ : IsStochasticMatrix π),
        g = policyAvgReward rStep (hU.isUnichain_stochastic hπ)}
      (optAvgReward hU rStep) :=
  ⟨⟨deterministicPolicyMatrix (optGreedyRule hU rStep),
      isStochasticMatrix_deterministicPolicyMatrix _,
      (policyAvgReward_optGreedyRule hU rStep).symm⟩,
    fun _ ⟨_, hπ, hg⟩ ↦ hg ▸ policyAvgReward_le_optAvgReward hU rStep hπ⟩

/-- Under `[0, 1]`-bounded step rewards, `optAvgReward hU rStep` lies in `[0, 1]`. -/
theorem optAvgReward_mem_Icc {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    {rStep : ι → S → JointAction A → S → ℝ} (hr : IsLocalStepRewards rStep) :
    optAvgReward hU rStep ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← policyAvgReward_optGreedyRule hU rStep]
  exact policyAvgReward_mem_Icc hU.isMDPTransitionKernel hr
    (isStochasticMatrix_deterministicPolicyMatrix _) (hU.isUnichain_deterministic _)

/-- Policy Poisson equation for `(optAvgReward, optBias)` along `optGreedyRule`. -/
theorem optBias_poisson {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) (s : S) :
    optAvgReward hU rStep + optBias hU rStep s =
      teamReward P rStep s (optGreedyRule hU rStep s) +
        ∑ s' : S, P s (optGreedyRule hU rStep s) s' * optBias hU rStep s' := by
  have hcost : policyAverageCost (-teamReward P rStep)
      (hU.isUnichain_deterministic (optGreedyRule hU rStep)) = -optAvgReward hU rStep := by
    rw [optAvgReward_def, optGreedyRule_def, policyAverageCost_optimalAvgGreedyRule, neg_neg]
  let dstar := optGreedyRule hU rStep
  let hPd := hU.isUnichain_deterministic dstar
  have hPoiss := isPolicyPoisson_policyAverageCost_policyBias (-teamReward P rStep) hPd s
  rw [mdpPolicyCost_deterministicPolicyMatrix] at hPoiss
  have hP : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix dstar) *ᵥ
      policyBias (-teamReward P rStep) hPd) s =
      ∑ s' : S, P s (dstar s) s' * policyBias (-teamReward P rStep) hPd s' := by
    simp_rw [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  have hbias (u : S) : policyBias (-teamReward P rStep) hPd u = -optBias hU rStep u := by
    rw [optBias_apply, neg_neg]
  rw [hP, hcost, hbias s] at hPoiss
  simp_rw [hbias, mul_neg, Finset.sum_neg_distrib, Pi.neg_apply] at hPoiss
  linarith

/-- Reward-maximization ACOE for `(optAvgReward hU rStep, optBias hU rStep)`. -/
theorem isAvgBellmanSol_opt {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) (s : S) :
    optAvgReward hU rStep + optBias hU rStep s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ teamReward P rStep s a + ∑ s' : S, P s a s' * optBias hU rStep s') := by
  let c := -teamReward P rStep
  let dstar := optGreedyRule hU rStep
  let hPd := hU.isUnichain_deterministic dstar
  obtain ⟨_, α, hα⟩ := sub_eq_const_of_isPolicyPoisson hPd
    (isPolicyPoisson_policyAverageCost_policyBias c hPd)
    (isPolicyPoisson_avgGreedyRule_of_isAvgBellmanSol (isAvgBellmanSol_optimalAverageCost hU c))
  have halpha_sum (a : JointAction A) :
      ∑ s' : S, P s a s' * (policyBias c hPd s' - α) =
        (∑ s' : S, P s a s' * policyBias c hPd s') - α := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hU.isMDPTransitionKernel.sum_eq_one s a, one_mul]
  have hopt_bias (u : S) : optimalAverageBias hU c u = policyBias c hPd u - α := by linarith [hα u]
  have hle (a : JointAction A) :
      teamReward P rStep s a + ∑ s' : S, P s a s' * optBias hU rStep s' ≤
        optAvgReward hU rStep + optBias hU rStep s := by
    have ha := (isAvgBellmanSol_optimalAverageCost hU c).le_action s a
    rw [hopt_bias s] at ha; simp_rw [hopt_bias, halpha_sum] at ha
    have hbias (u : S) : policyBias c hPd u = -optBias hU rStep u := by
      rw [optBias_apply, neg_neg]
    simp_rw [hbias, mul_neg, Finset.sum_neg_distrib, c, Pi.neg_apply] at ha
    rw [show optimalAverageCost hU c = -optAvgReward hU rStep by
      rw [optAvgReward_def, neg_neg]] at ha
    linarith
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ hle a)
  rw [optBias_poisson hU rStep s]
  exact Finset.le_sup'
    (fun a ↦ teamReward P rStep s a + ∑ s' : S, P s a s' * optBias hU rStep s')
    (Finset.mem_univ (dstar s))

/-- Centering property `(ξ*)ᵀ v* = 0` of the optimal differential bias vector. -/
theorem optStationary_dotProduct_optBias {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) :
    policyStationary (hU.isUnichain_deterministic (optGreedyRule hU rStep)) ⬝ᵥ
      optBias hU rStep = 0 := by
  rw [optBias_def, dotProduct_neg, policyStationary_dotProduct_policyBias, neg_zero]

/-- Team-reward occupancy LP duality: maximizing `∑ s, ∑ a, μ (s, a) * teamReward P rStep s a`
over primal-feasible occupancies attains `optAvgReward hU rStep`. -/
theorem isGreatest_teamReward_unichainOccupancyLP {P : S → JointAction A → S → ℝ}
    (hU : IsUnichainMDP P) (rStep : ι → S → JointAction A → S → ℝ) :
    IsGreatest
      ((fun μ : S × JointAction A → ℝ ↦ ∑ s : S, ∑ a : JointAction A,
          μ (s, a) * teamReward P rStep s a) ''
        {μ : S × JointAction A → ℝ |
          LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) μ})
      (optAvgReward hU rStep) := by
  have hdot (μ : S × JointAction A → ℝ) :
      Function.uncurry (-teamReward P rStep) ⬝ᵥ μ =
        -(∑ s : S, ∑ a : JointAction A, μ (s, a) * teamReward P rStep s a) := by
    rw [dotProduct, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [Function.uncurry_apply_pair, mul_comm]
  obtain ⟨⟨μ0, hμ0, hobj0⟩, hmin⟩ := isLeast_dotProduct_unichainOccupancyLP hU (-teamReward P rStep)
  dsimp only at hobj0 hmin
  refine ⟨⟨μ0, hμ0, by dsimp only; rw [optAvgReward_def, ← hobj0, hdot, neg_neg]⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have hle : optimalAverageCost hU (-teamReward P rStep) ≤
      Function.uncurry (-teamReward P rStep) ⬝ᵥ μ := hmin ⟨μ, hμ, rfl⟩
  dsimp only; rw [hdot] at hle; rw [optAvgReward_def]; linarith

/-- Multi-agent occupancy LP duality: maximizing
`∑ i, ∑ a, ∑ s, μ (s, a) * localReward P rStep i s a` over primal-feasible occupancies attains
`|ι| * optAvgReward hU rStep`. -/
theorem isGreatest_multiAgent_unichainOccupancyLP [Nonempty ι] {P : S → JointAction A → S → ℝ}
    (hU : IsUnichainMDP P) (rStep : ι → S → JointAction A → S → ℝ) :
    IsGreatest
      ((fun μ : S × JointAction A → ℝ ↦ ∑ i : ι, ∑ a : JointAction A, ∑ s : S,
          μ (s, a) * localReward P rStep i s a) ''
        {μ : S × JointAction A → ℝ |
          LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) μ})
      ((Fintype.card ι : ℝ) * optAvgReward hU rStep) := by
  have hobj (μ : S × JointAction A → ℝ) :
      ∑ i : ι, ∑ a : JointAction A, ∑ s : S, μ (s, a) * localReward P rStep i s a =
        (Fintype.card ι : ℝ) *
          ∑ s : S, ∑ a : JointAction A, μ (s, a) * teamReward P rStep s a := by
    calc ∑ i : ι, ∑ a : JointAction A, ∑ s : S, μ (s, a) * localReward P rStep i s a
        = ∑ i : ι, ∑ s : S, ∑ a : JointAction A, μ (s, a) * localReward P rStep i s a :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ s : S, ∑ i : ι, ∑ a : JointAction A, μ (s, a) * localReward P rStep i s a :=
          Finset.sum_comm
      _ = ∑ s : S, ∑ a : JointAction A, ∑ i : ι, μ (s, a) * localReward P rStep i s a :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = (Fintype.card ι : ℝ) *
            ∑ s : S, ∑ a : JointAction A, μ (s, a) * teamReward P rStep s a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum, ← card_mul_teamReward P rStep s a]; ring
  obtain ⟨⟨μ0, hμ0, hval0⟩, hmax⟩ := isGreatest_teamReward_unichainOccupancyLP hU rStep
  dsimp only at hval0
  refine ⟨⟨μ0, hμ0, by dsimp only; rw [hobj, hval0]⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  dsimp only; rw [hobj]
  exact mul_le_mul_of_nonneg_left (hmax ⟨μ, hμ, rfl⟩) (Nat.cast_nonneg _)

/-- `optOccupancy hU rStep` is primal feasible for the unichain occupancy LP. -/
theorem optOccupancy_primalFeasible {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) :
    LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ)
      (optOccupancy hU rStep) :=
  isPrimalFeasible_policyStateActionOccupancy hU.isMDPTransitionKernel
    (isStochasticMatrix_deterministicPolicyMatrix _) (hU.isUnichain_deterministic _)

/-- Explicit flow conservation, nonnegativity, and unit mass of `optOccupancy hU rStep`. -/
theorem optOccupancy_flow_conservation {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) :
    (∀ sa, 0 ≤ optOccupancy hU rStep sa) ∧
      (∀ s, ∑ a, optOccupancy hU rStep (s, a) =
        ∑ j, ∑ a, P j a s * optOccupancy hU rStep (j, a)) ∧
      ∑ sa, optOccupancy hU rStep sa = 1 :=
  have : Nonempty S := hU.nonempty_state
  (isPrimalFeasible_unichainOccupancyLPMatrix_iff hU.isMDPTransitionKernel
    (optOccupancy hU rStep)).mp (optOccupancy_primalFeasible hU rStep)

/-- `optOccupancy hU rStep` attains the multi-agent LP optimal value
`|ι| * optAvgReward hU rStep`. -/
theorem sum_optOccupancy_mul_localReward [Nonempty ι] {P : S → JointAction A → S → ℝ}
    (hU : IsUnichainMDP P) (rStep : ι → S → JointAction A → S → ℝ) :
    ∑ i : ι, ∑ a : JointAction A, ∑ s : S,
        optOccupancy hU rStep (s, a) * localReward P rStep i s a =
      (Fintype.card ι : ℝ) * optAvgReward hU rStep := by
  have hobj := dotProduct_policyStateActionOccupancy (teamReward P rStep)
    (hU.isUnichain_deterministic (optGreedyRule hU rStep))
  rw [← policyAvgReward_def, policyAvgReward_optGreedyRule hU rStep, dotProduct,
    Fintype.sum_prod_type] at hobj
  have hsum (s : S) (a : JointAction A) :
      ∑ i : ι, localReward P rStep i s a = (Fintype.card ι : ℝ) * teamReward P rStep s a :=
    (card_mul_teamReward P rStep s a).symm
  calc ∑ i : ι, ∑ a : JointAction A, ∑ s : S,
        optOccupancy hU rStep (s, a) * localReward P rStep i s a
      = ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          optOccupancy hU rStep (s, a) * localReward P rStep i s a :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ s : S, ∑ i : ι, ∑ a : JointAction A,
          optOccupancy hU rStep (s, a) * localReward P rStep i s a := Finset.sum_comm
    _ = ∑ s : S, ∑ a : JointAction A,
          optOccupancy hU rStep (s, a) * ∑ i : ι, localReward P rStep i s a :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm))
    _ = (Fintype.card ι : ℝ) * optAvgReward hU rStep := by
        simp_rw [hsum, mul_left_comm (optOccupancy hU rStep _), ← Finset.mul_sum]
        rw [← hobj]
        exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by
          rw [Function.uncurry_apply_pair, optOccupancy_apply, mul_comm])

/-- Complementary slackness between `optOccupancy` and `optBias`. -/
theorem optOccupancy_complementary_slackness {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) (s : S) (a : JointAction A) :
    optOccupancy hU rStep (s, a) *
        (∑ s' : S, P s a s' * optBias hU rStep s' - optBias hU rStep s +
          teamReward P rStep s a - optAvgReward hU rStep) = 0 := by
  rcases eq_or_ne (optGreedyRule hU rStep s) a with rfl | hne
  · rw [show ∑ s' : S, P s (optGreedyRule hU rStep s) s' * optBias hU rStep s' -
        optBias hU rStep s + teamReward P rStep s (optGreedyRule hU rStep s) -
        optAvgReward hU rStep = 0 by linarith [optBias_poisson hU rStep s], mul_zero]
  · rw [optOccupancy_apply,
      policyStateActionOccupancy_deterministic_of_ne
        (hU.isUnichain_deterministic (optGreedyRule hU rStep)) hne, zero_mul]

/-- Dual feasibility inequality of `(optAvgReward, optBias)` across every state-action pair. -/
theorem optBias_dual_ineq {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) (s : S) (a : JointAction A) :
    0 ≤ optAvgReward hU rStep + optBias hU rStep s -
      ∑ s' : S, P s a s' * optBias hU rStep s' - teamReward P rStep s a := by
  have hle : teamReward P rStep s a + ∑ s' : S, P s a s' * optBias hU rStep s' ≤
      optAvgReward hU rStep + optBias hU rStep s :=
    (isAvgBellmanSol_opt hU rStep s).symm ▸ Finset.le_sup'
      (fun b ↦ teamReward P rStep s b + ∑ s' : S, P s b s' * optBias hU rStep s')
      (Finset.mem_univ a)
  linarith

/-- Under `IsLocalStepRewards rStep` and `IsFastMixingMDP P tMix`, the optimal differential bias
satisfies `|optBias hU rStep s| ≤ 2 * tMix` at every state `s`. -/
theorem norm_optBias_le_two_mul_tMix {P : S → JointAction A → S → ℝ}
    {rStep : ι → S → JointAction A → S → ℝ} {tMix : ℕ} (hr : IsLocalStepRewards rStep)
    (hFM : IsFastMixingMDP P tMix) (s : S) :
    |optBias hFM.isUnichain rStep s| ≤ 2 * (tMix : ℝ) := by
  classical
  let hU := hFM.isUnichain
  let dstar := optGreedyRule hU rStep
  let πstar := deterministicPolicyMatrix dstar
  let hPstar := hU.isUnichain_deterministic dstar
  let Pstar := mdpPolicyTransitionMatrix P πstar
  let ξstar := policyStationary hPstar
  let vstar := optBias hU rStep
  let gstar := optAvgReward hU rStep
  let rstar := mdpPolicyCost (teamReward P rStep) πstar
  have hPstar_stoch : IsStochasticMatrix Pstar := hPstar.isStochasticMatrix
  have hr_mem (u : S) : rstar u ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [rstar, πstar, mdpPolicyCost_deterministicPolicyMatrix] using
      teamReward_mem_Icc hU.isMDPTransitionKernel hr u (dstar u)
  have hg_eq : ξstar ⬝ᵥ rstar = gstar := by
    rw [← policyAvgReward_eq_dotProduct rStep hPstar, policyAvgReward_optGreedyRule hU rStep]
  have hv_dot : ξstar ⬝ᵥ vstar = 0 := optStationary_dotProduct_optBias hU rStep
  have hv_rec (u : S) : vstar u = (rstar u - gstar) + (Pstar *ᵥ vstar) u := by
    have hp := optBias_poisson hU rStep u
    have hru : rstar u = teamReward P rStep u (dstar u) :=
      mdpPolicyCost_deterministicPolicyMatrix _ dstar u
    have hPv : (Pstar *ᵥ vstar) u = ∑ s' : S, P u (dstar u) s' * vstar s' := by
      simp_rw [Pstar, πstar, Matrix.mulVec, dotProduct,
        mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    linarith
  let diffRow : ℕ → S → S → ℝ := fun k u s' ↦ (Pstar ^ k) u s' - ξstar s'
  have hdiff_sum (k : ℕ) (u : S) : ∑ s' : S, diffRow k u s' = 0 := by
    simp only [diffRow, Finset.sum_sub_distrib, (hPstar_stoch.pow k).row_sum u]
    exact sub_eq_zero.mpr (isProbDist_policyStationary hPstar).sum_eq_one.symm
  have hdiff_r (k : ℕ) (u : S) :
      ((Pstar ^ k) *ᵥ (rstar - gstar • (1 : S → ℝ))) u = ∑ s' : S, diffRow k u s' * rstar s' := by
    have hP1 : ((Pstar ^ k) *ᵥ (1 : S → ℝ)) u = 1 := by
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      exact (hPstar_stoch.pow k).row_sum u
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hP1,
      mul_one, ← hg_eq]
    simp only [Matrix.mulVec, dotProduct, diffRow, sub_mul, Finset.sum_sub_distrib]
  have htel (N : ℕ) (u : S) :
      vstar u = (∑ k ∈ Finset.range N, ∑ s' : S, diffRow k u s' * rstar s') +
        ((Pstar ^ N) *ᵥ vstar) u := by
    induction N generalizing u with
    | zero => simp [Matrix.one_mulVec]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih u, add_assoc]
      congr 1
      have hpow : ((Pstar ^ N) *ᵥ vstar) u =
          ((Pstar ^ N) *ᵥ ((rstar - gstar • (1 : S → ℝ)) + Pstar *ᵥ vstar)) u := by
        congr 1; ext w; simp [hv_rec w]
      rw [hpow, Matrix.mulVec_add, Pi.add_apply, hdiff_r N u, Matrix.mulVec_mulVec, ← pow_succ]
  have hterm_le (k : ℕ) (u : S) :
      |∑ s' : S, diffRow k u s' * rstar s'| ≤ tvDistVec ((Pstar ^ k) u) ξstar := by
    have hshift : ∑ s' : S, diffRow k u s' * rstar s' =
        ∑ s' : S, diffRow k u s' * (rstar s' - 1 / 2) := by
      have hhalf : ∑ s' : S, diffRow k u s' * (1 / 2 : ℝ) = 0 := by
        rw [← Finset.sum_mul, hdiff_sum k u, zero_mul]
      rw [← sub_zero (∑ s' : S, diffRow k u s' * rstar s'), ← hhalf, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hshift, tvDistVec_apply]
    calc |∑ s' : S, diffRow k u s' * (rstar s' - 1 / 2)|
        ≤ ∑ s' : S, |diffRow k u s'| * |rstar s' - 1 / 2| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      _ ≤ ∑ s' : S, |diffRow k u s'| * (1 / 2 : ℝ) := Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [(hr_mem s').1], by linarith [(hr_mem s').2]⟩)
            (abs_nonneg _)
      _ = (1 / 2 : ℝ) * ∑ s' : S, |(Pstar ^ k) u s' - ξstar s'| := by
          rw [← Finset.sum_mul, mul_comm]
  have hpair_base : pairwiseMixingDist Pstar tMix ≤ 1 / 2 :=
    (pairwiseMixingDist_le_two_mul_mixingDist Pstar ξstar tMix).trans
      (by linarith [hFM.mixingDist_le_quarter (isStochasticMatrix_deterministicPolicyMatrix dstar)])
  have htv_block (m r : ℕ) (u : S) :
      tvDistVec ((Pstar ^ (m * tMix + r)) u) ξstar ≤ (1 / 2 : ℝ) ^ m := by
    have hrow (k : ℕ) : (Pstar ^ k) u = Pi.single u (1 : ℝ) ᵥ* Pstar ^ k := by
      ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    have hant : tvDistVec ((Pstar ^ (m * tMix + r)) u) ξstar ≤
        tvDistVec ((Pstar ^ (m * tMix)) u) ξstar := by
      rw [hrow (m * tMix + r), hrow (m * tMix)]
      exact hPstar_stoch.tvDistVec_vecMul_pow_antitone (isStationaryMeasure_policyStationary hPstar)
        (Pi.single u (1 : ℝ)) (Nat.le_add_right _ _)
    exact hant.trans <| (tvDistVec_pow_le_mixingDist Pstar ξstar (m * tMix) u).trans <|
      (mixingDist_le_pairwiseMixingDist (isProbDist_policyStationary hPstar).nonneg
        (isProbDist_policyStationary hPstar).sum_eq_one
        (fun v ↦ congrFun (isStationaryMeasure_policyStationary hPstar) v) (m * tMix)).trans <|
      (pairwiseMixingDist_mul_le_pow hPstar_stoch.nonneg hPstar_stoch.row_sum m tMix).trans <|
      pow_le_pow_left₀ (pairwiseMixingDist_nonneg Pstar tMix) hpair_base m
  have hsum_blocks (m₀ : ℕ) :
      ∑ k ∈ Finset.range (m₀ * tMix), |∑ s' : S, diffRow k s s' * rstar s'| ≤
        ∑ m ∈ Finset.range m₀, (tMix : ℝ) * (1 / 2 : ℝ) ^ m := by
    induction m₀ with
    | zero => simp
    | succ m₀ ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ]
      exact add_le_add ih ((Finset.sum_le_sum fun r _ ↦
        (hterm_le (m₀ * tMix + r) s).trans (htv_block m₀ r s)).trans_eq (by simp))
  have hgeom (m₀ : ℕ) : ∑ m ∈ Finset.range m₀, (1 / 2 : ℝ) ^ m ≤ 2 := by
    induction m₀ with
    | zero => norm_num
    | succ m₀ ih =>
      have hsucc : ∑ m ∈ Finset.range (m₀ + 1), (1 / 2 : ℝ) ^ m =
          1 + (1 / 2 : ℝ) * ∑ m ∈ Finset.range m₀, (1 / 2 : ℝ) ^ m := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1; simp_rw [pow_succ', ← Finset.mul_sum]
      linarith
  let M : ℝ := Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ (fun u ↦ |vstar u|)
  have hM (u : S) : |vstar u| ≤ M := Finset.le_sup' (fun u ↦ |vstar u|) (Finset.mem_univ u)
  have hbound (m₀ : ℕ) : |vstar s| ≤ 2 * (tMix : ℝ) + 2 * M * (1 / 2 : ℝ) ^ m₀ := by
    have hhead : |∑ k ∈ Finset.range (m₀ * tMix), ∑ s' : S, diffRow k s s' * rstar s'| ≤
        2 * (tMix : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((hsum_blocks m₀).trans ?_)
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hgeom m₀) (Nat.cast_nonneg _)).trans_eq (by ring)
    have htail_eq : ((Pstar ^ (m₀ * tMix)) *ᵥ vstar) s =
        ∑ s' : S, diffRow (m₀ * tMix) s s' * vstar s' := by
      simp only [diffRow, sub_mul, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct]
      rw [show ∑ x : S, ξstar x * vstar x = 0 from hv_dot, sub_zero]
    have htail : |((Pstar ^ (m₀ * tMix)) *ᵥ vstar) s| ≤ 2 * M * (1 / 2 : ℝ) ^ m₀ := by
      rw [htail_eq]
      have h0 : tvDistVec ((Pstar ^ (m₀ * tMix)) s) ξstar ≤ (1 / 2 : ℝ) ^ m₀ := by
        simpa only [Nat.add_zero] using htv_block m₀ 0 s
      calc |∑ s' : S, diffRow (m₀ * tMix) s s' * vstar s'|
          ≤ ∑ s' : S, |diffRow (m₀ * tMix) s s'| * |vstar s'| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
        _ ≤ ∑ s' : S, |diffRow (m₀ * tMix) s s'| * M :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hM s') (abs_nonneg _)
        _ = 2 * M * tvDistVec ((Pstar ^ (m₀ * tMix)) s) ξstar := by
            rw [← Finset.sum_mul, tvDistVec_apply]; ring
        _ ≤ 2 * M * (1 / 2 : ℝ) ^ m₀ :=
            mul_le_mul_of_nonneg_left h0 (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hM s)))
    rw [htel (m₀ * tMix) s]
    exact (abs_add_le _ _).trans (add_le_add hhead htail)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hlim : Tendsto (fun m₀ : ℕ ↦ 2 * (tMix : ℝ) + 2 * M * (1 / 2 : ℝ) ^ m₀)
      atTop (𝓝 (2 * (tMix : ℝ))) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := 2 * (tMix : ℝ))).add ((tendsto_const_nhds (x := 2 * M)).mul hpow)
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)
end OptimalSaddlePoint

/-! ### 5. Restricted Sets, Projections, KL Divergence, Pinsker, and Lagrangians -/

section ValueSetAndProjection
variable {S : Type*}

/-- Restricted value-vector hypercube `𝒱 = {v | ∀ s, |v s| ≤ 2 * tMix}`. -/
def valueBoundSet (tMix : ℕ) : Set (S → ℝ) := {v | ∀ s, |v s| ≤ 2 * (tMix : ℝ)}
lemma valueBoundSet_def (tMix : ℕ) :
    (valueBoundSet tMix : Set (S → ℝ)) = {v | ∀ s, |v s| ≤ 2 * (tMix : ℝ)} := rfl
@[simp, grind =] lemma mem_valueBoundSet_iff (tMix : ℕ) (v : S → ℝ) :
    v ∈ valueBoundSet tMix ↔ ∀ s, |v s| ≤ 2 * (tMix : ℝ) := Iff.rfl

/-- Coordinatewise Euclidean projection `Π_𝒱` onto `valueBoundSet tMix`. -/
def projValueSet (tMix : ℕ) (v : S → ℝ) (s : S) : ℝ :=
  max (-(2 * (tMix : ℝ))) (min (2 * (tMix : ℝ)) (v s))
lemma projValueSet_def (tMix : ℕ) (v : S → ℝ) :
    projValueSet tMix v = fun s ↦ max (-(2 * (tMix : ℝ))) (min (2 * (tMix : ℝ)) (v s)) := rfl
@[simp, grind =] lemma projValueSet_apply (tMix : ℕ) (v : S → ℝ) (s : S) :
    projValueSet tMix v s = max (-(2 * (tMix : ℝ))) (min (2 * (tMix : ℝ)) (v s)) := rfl

/-- `projValueSet tMix v` always lies in `valueBoundSet tMix`. -/
theorem projValueSet_mem (tMix : ℕ) (v : S → ℝ) : projValueSet tMix v ∈ valueBoundSet tMix := by
  intro s; have hB : 0 ≤ 2 * (tMix : ℝ) := by positivity
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- `projValueSet tMix` fixes every vector already in `valueBoundSet tMix`. -/
theorem projValueSet_eq_self {tMix : ℕ} {v : S → ℝ} (hv : v ∈ valueBoundSet tMix) :
    projValueSet tMix v = v := by
  ext s; obtain ⟨hlo, hhi⟩ := abs_le.mp (hv s)
  rw [projValueSet_apply, min_eq_right hhi, max_eq_right hlo]

/-- Nonexpansiveness of `projValueSet tMix` relative to any `w ∈ valueBoundSet tMix`. -/
theorem sum_sq_projValueSet_sub_le [Fintype S] (tMix : ℕ) (v : S → ℝ) {w : S → ℝ}
    (hw : w ∈ valueBoundSet tMix) :
    ∑ s : S, (projValueSet tMix v s - w s) ^ 2 ≤ ∑ s : S, (v s - w s) ^ 2 := by
  refine Finset.sum_le_sum fun s _ ↦ ?_
  obtain ⟨hwlo, hwhi⟩ := abs_le.mp (hw s)
  let B := 2 * (tMix : ℝ)
  have hB : 0 ≤ B := by positivity
  change (max (-B) (min B (v s)) - w s) ^ 2 ≤ (v s - w s) ^ 2
  rcases le_total (v s) (-B) with hlo | hlo
  · rw [min_eq_right (by linarith), max_eq_left hlo]; nlinarith
  · rcases le_total (v s) B with hhi | hhi
    · rw [min_eq_right hhi, max_eq_right hlo]
    · rw [min_eq_left hhi, max_eq_right (by linarith)]; nlinarith

/-- Pairwise Euclidean contraction of `projValueSet tMix`. -/
theorem sum_sq_projValueSet_sub_projValueSet_le [Fintype S] (tMix : ℕ) (u v : S → ℝ) :
    ∑ s : S, (projValueSet tMix u s - projValueSet tMix v s) ^ 2 ≤ ∑ s : S, (u s - v s) ^ 2 := by
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let B := 2 * (tMix : ℝ)
  have hmin : |min B (u s) - min B (v s)| ≤ |u s - v s| := by
    rcases le_total B (u s) with hu | hu <;> rcases le_total B (v s) with hv | hv
    · simp [min_eq_left hu, min_eq_left hv]
    · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · simp [min_eq_right hu, min_eq_right hv]
  have hmax : |max (-B) (min B (u s)) - max (-B) (min B (v s))| ≤ |min B (u s) - min B (v s)| := by
    rcases le_total (-B) (min B (u s)) with hu | hu <;>
      rcases le_total (-B) (min B (v s)) with hv | hv
    · simp [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · simp [max_eq_left hu, max_eq_left hv]
  simpa only [projValueSet_apply, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (hmax.trans hmin) 2

/-- Under `IsLocalStepRewards rStep` and `IsFastMixingMDP P tMix`, `optBias` belongs to
`valueBoundSet tMix`. -/
theorem optBias_mem_valueBoundSet {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {P : S → JointAction A → S → ℝ} {rStep : ι → S → JointAction A → S → ℝ} {tMix : ℕ}
    (hr : IsLocalStepRewards rStep) (hFM : IsFastMixingMDP P tMix) :
    optBias hFM.isUnichain rStep ∈ valueBoundSet tMix := norm_optBias_le_two_mul_tMix hr hFM
end ValueSetAndProjection

section OccupancySetAndKL
variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
  [∀ i, Fintype (A i)]

/-- Restricted occupancy set `𝒰(τ)` with uniform lower bound `(√τ * |S|)⁻¹` on state marginals.
-/
noncomputable def occupancySet (τ : ℝ) : Set (S × JointAction A → ℝ) :=
  {μ | (∀ sa, 0 ≤ μ sa) ∧ (∑ sa, μ sa = 1) ∧
    ∀ s, (√τ * (Fintype.card S : ℝ))⁻¹ ≤ ∑ a, μ (s, a)}
lemma occupancySet_def (τ : ℝ) :
    (occupancySet (S := S) (A := A) τ) =
      {μ | (∀ sa, 0 ≤ μ sa) ∧ (∑ sa, μ sa = 1) ∧
        ∀ s, (√τ * (Fintype.card S : ℝ))⁻¹ ≤ ∑ a, μ (s, a)} := rfl
@[simp, grind =] lemma mem_occupancySet_iff (τ : ℝ) (μ : S × JointAction A → ℝ) :
    μ ∈ occupancySet τ ↔ (∀ sa, 0 ≤ μ sa) ∧ (∑ sa, μ sa = 1) ∧
      ∀ s, (√τ * (Fintype.card S : ℝ))⁻¹ ≤ ∑ a, μ (s, a) := Iff.rfl
lemma isProbDist_of_mem_occupancySet {τ : ℝ} {μ : S × JointAction A → ℝ}
    (hμ : μ ∈ occupancySet τ) : IsProbDist μ := isProbDist_iff.mpr ⟨hμ.1, hμ.2.1⟩
lemma sum_action_pos_of_mem_occupancySet [Nonempty S] {τ : ℝ} (hτ : 0 < τ)
    {μ : S × JointAction A → ℝ} (hμ : μ ∈ occupancySet τ) (s : S) :
    0 < ∑ a : JointAction A, μ (s, a) :=
  (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr hτ)
    (Nat.cast_pos.mpr Fintype.card_pos))).trans_le (hμ.2.2 s)

/-- Under `IsErgodicMDP P τ`, `optOccupancy` belongs to `occupancySet τ`. -/
theorem optOccupancy_mem_occupancySet [DecidableEq S] [∀ i, Nonempty (A i)]
    {P : S → JointAction A → S → ℝ} {τ : ℝ} (hE : IsErgodicMDP P τ)
    (rStep : ι → S → JointAction A → S → ℝ) :
    optOccupancy hE.isUnichain rStep ∈ occupancySet τ := by
  let dstar := optGreedyRule hE.isUnichain rStep
  let hPd := hE.isUnichain.isUnichain_deterministic dstar
  have hd_stoch := isStochasticMatrix_deterministicPolicyMatrix dstar
  have hflow := optOccupancy_flow_conservation hE.isUnichain rStep
  refine ⟨hflow.1, hflow.2.2, fun s ↦ ?_⟩
  simp_rw [optOccupancy_apply]
  rw [sum_policyStateActionOccupancy_action hd_stoch hPd s, ← one_div]
  exact hE.stationary_lower hd_stoch s

/-- Uniform state-action occupancy distribution `(|S| * |A|)⁻¹`. -/
noncomputable def uniformOccupancy : S × JointAction A → ℝ :=
  fun _ ↦ (Fintype.card (S × JointAction A) : ℝ)⁻¹
lemma uniformOccupancy_def :
    (uniformOccupancy : S × JointAction A → ℝ) =
      fun _ ↦ (Fintype.card (S × JointAction A) : ℝ)⁻¹ := rfl
@[simp, grind =] lemma uniformOccupancy_apply (sa : S × JointAction A) :
    (uniformOccupancy : S × JointAction A → ℝ) sa = (Fintype.card (S × JointAction A) : ℝ)⁻¹ := rfl
lemma uniformOccupancy_pos [Nonempty S] [∀ i, Nonempty (A i)] (sa : S × JointAction A) :
    0 < (uniformOccupancy : S × JointAction A → ℝ) sa := by rw [uniformOccupancy_apply]; positivity

/-- `uniformOccupancy` belongs to `occupancySet τ` when `1 < τ` and spaces are nonempty. -/
theorem uniformOccupancy_mem_occupancySet [Nonempty S] [∀ i, Nonempty (A i)] {τ : ℝ} (hτ : 1 < τ) :
    (uniformOccupancy : S × JointAction A → ℝ) ∈ occupancySet τ := by
  have hcardSA : (Fintype.card (S × JointAction A) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcardS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardA_ne : (Fintype.card (JointAction A) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun _ ↦ (uniformOccupancy_pos _).le, ?_, fun s ↦ ?_⟩
  · simp_rw [uniformOccupancy_apply]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcardSA]
  · have hmarg : ∑ a : JointAction A, (uniformOccupancy : S × JointAction A → ℝ) (s, a) =
        (Fintype.card S : ℝ)⁻¹ := by
      simp_rw [uniformOccupancy_apply]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      field_simp [hcardS_pos.ne', hcardA_ne]
    rw [hmarg]
    have hsqrt : 1 < √τ := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ τ), Real.sqrt_nonneg τ]
    exact inv_anti₀ hcardS_pos (le_mul_of_one_le_left hcardS_pos.le hsqrt.le)

/-- Convex combinations with nonnegative weights summing to `1` preserve `occupancySet τ`. -/
theorem sum_mul_mem_occupancySet {κ : Type*} [Fintype κ] {w : κ → ℝ}
    {μ : κ → S × JointAction A → ℝ} {τ : ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    (hμ : ∀ j, μ j ∈ occupancySet τ) :
    (fun sa ↦ ∑ j : κ, w j * μ j sa) ∈ occupancySet τ := by
  refine ⟨fun sa ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn j) ((hμ j).1 sa), ?_, fun s ↦ ?_⟩
  · rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, fun j ↦ (hμ j).2.1, mul_one, hw_sum]
  · rw [Finset.sum_comm]
    calc (√τ * (Fintype.card S : ℝ))⁻¹
        = ∑ j : κ, w j * (√τ * (Fintype.card S : ℝ))⁻¹ := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ j : κ, w j * ∑ a : JointAction A, μ j (s, a) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ((hμ j).2.2 s) (hw_nn j)
      _ = ∑ j : κ, ∑ a : JointAction A, w j * μ j (s, a) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _

private lemma discreteKLDiv_eq_klDiv [MeasurableSpace (S × JointAction A)]
    [MeasurableSingletonClass (S × JointAction A)] {μ ν : S × JointAction A → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (hν_pos : ∀ sa, 0 < ν sa) :
    InformationTheory.klDiv hμ.toPMF.toMeasure hν.toPMF.toMeasure =
      ENNReal.ofReal (InformationTheory.discreteKLDiv μ ν) := by
  have hν_ne : ∀ sa, hν.toPMF.toMeasure {sa} ≠ 0 := fun sa ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton sa), IsProbDist.toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr (hν_pos sa)).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne]
  have hreal {p : S × JointAction A → ℝ} (hp : IsProbDist p) (sa : S × JointAction A) :
      hp.toPMF.toMeasure.real {sa} = p sa := by
    rw [MeasureTheory.Measure.real_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton sa),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg sa)]
  have hu1 : hμ.toPMF.toMeasure.real Set.univ = 1 := by simp
  have hu2 : hν.toPMF.toMeasure.real Set.univ = 1 := by simp
  rw [hu1, hu2, add_sub_cancel_right]; congr 1; rw [InformationTheory.discreteKLDiv_def]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  rw [hreal hμ sa, hreal hν sa]; by_cases h0 : μ sa = 0 <;> simp [h0]

/-- Definiteness of `InformationTheory.discreteKLDiv`: for probability distributions with `0 < ν`,
`discreteKLDiv μ ν = 0` iff `μ = ν`. -/
theorem discreteKLDiv_eq_zero_iff {μ ν : S × JointAction A → ℝ} (hμ : IsProbDist μ)
    (hν : IsProbDist ν) (hν_pos : ∀ sa, 0 < ν sa) :
    InformationTheory.discreteKLDiv μ ν = 0 ↔ μ = ν := by
  refine ⟨fun hkl ↦ ?_, fun h ↦ h ▸ InformationTheory.discreteKLDiv_self μ⟩
  let _ : MeasurableSpace (S × JointAction A) := ⊤
  have _ : DiscreteMeasurableSpace (S × JointAction A) := ⟨fun _ ↦ by trivial⟩
  have hkl_meas : InformationTheory.klDiv hμ.toPMF.toMeasure hν.toPMF.toMeasure = 0 := by
    rw [discreteKLDiv_eq_klDiv hμ hν hν_pos, hkl, ENNReal.ofReal_zero]
  ext sa
  simpa [MeasureTheory.Measure.real_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton sa), IsProbDist.toPMF_apply,
    ENNReal.toReal_ofReal (hμ.nonneg sa), ENNReal.toReal_ofReal (hν.nonneg sa)] using
    congrArg (fun m : MeasureTheory.Measure (S × JointAction A) ↦ m.real {sa})
      ((InformationTheory.klDiv_eq_zero_iff).mp hkl_meas)

/-- **Pinsker's inequality** in `ℓ¹` norm:
`(∑ sa, |μ sa - ν sa|) ^ 2 ≤ 2 * InformationTheory.discreteKLDiv μ ν`. -/
theorem sum_abs_sub_sq_le_two_mul_discreteKLDiv {μ ν : S × JointAction A → ℝ} (hμ : IsProbDist μ)
    (hν : IsProbDist ν) (hν_pos : ∀ sa, 0 < ν sa) :
    (∑ sa, |μ sa - ν sa|) ^ 2 ≤ 2 * InformationTheory.discreteKLDiv μ ν := by
  let _ : MeasurableSpace (S × JointAction A) := ⊤
  have _ : DiscreteMeasurableSpace (S × JointAction A) := ⟨fun _ ↦ by trivial⟩
  have hpinsker :=
    TauCeti.etvDist_sq_le_two_mul_klDiv (μ := hμ.toPMF.toMeasure) (ν := hν.toPMF.toMeasure)
  have hetv : MeasureTheory.etvDist hμ.toPMF.toMeasure hν.toPMF.toMeasure =
      ENNReal.ofReal (∑ sa, |μ sa - ν sa|) := by
    have h2 : 2 * tvDistVec μ ν = ∑ sa, |μ sa - ν sa| := by rw [tvDistVec_apply]; ring
    rw [← h2, two_mul_tvDistVec_eq_tvDist hμ hν, MeasureTheory.tvDist,
      ENNReal.ofReal_toReal (MeasureTheory.etvDist_ne_top _ _)]
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv μ ν :=
    InformationTheory.discreteKLDiv_nonneg hμ.nonneg hν.nonneg hμ.sum_eq_one hν.sum_eq_one
      fun sa h0 ↦ absurd h0 (hν_pos sa).ne'
  rw [hetv, discreteKLDiv_eq_klDiv hμ hν hν_pos,
    ← ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)] at hpinsker
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hkl_nn)).mp hpinsker

private lemma exists_waterFillTheta [Nonempty S] {τ : ℝ} (hτ : 1 < τ)
    {ν : S × JointAction A → ℝ} (hν_sum : ∑ sa, ν sa = 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      ∑ s : S, max ((√τ * (Fintype.card S : ℝ))⁻¹) (θ * ∑ a : JointAction A, ν (s, a)) = 1 := by
  classical
  let c := (√τ * (Fintype.card S : ℝ))⁻¹
  let m : S → ℝ := fun s ↦ ∑ a : JointAction A, ν (s, a)
  let φ : ℝ → ℝ := fun θ ↦ ∑ s : S, max c (θ * m s)
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : 1 < √τ := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ τ), Real.sqrt_nonneg τ]
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hcont_sub (T : Finset S) : Continuous (fun θ : ℝ ↦ ∑ s ∈ T, max c (θ * m s)) := by
    induction T using Finset.induction with
    | empty => simpa using continuous_const
    | insert s T hs ih =>
      have hstep : Continuous (fun θ : ℝ ↦ max c (θ * m s) + ∑ s' ∈ T, max c (θ * m s')) :=
        ((continuous_const (y := c)).max (continuous_id.mul (continuous_const (y := m s)))).add ih
      simpa only [Finset.sum_insert hs] using hstep
  have hφ0 : φ 0 ≤ 1 := by
    calc φ 0 = ∑ _s : S, c := Finset.sum_congr rfl fun s _ ↦ by
            simp only [zero_mul]; exact max_eq_left hc_pos.le
      _ = (√τ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [c]
          field_simp [hcardS.ne']
      _ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr hsqrt.le)
  have hm_sum : ∑ s : S, m s = 1 := by simpa only [m, ← Fintype.sum_prod_type] using hν_sum
  have hφ1 : 1 ≤ φ 1 :=
    hm_sum.symm.le.trans (Finset.sum_le_sum fun s _ ↦ by rw [one_mul]; exact le_max_right _ _)
  exact intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) (hcont_sub Finset.univ).continuousOn
    ⟨hφ0, hφ1⟩

/-- Water-filling Lagrange multiplier `θ ∈ (0, 1]` normalizing `projKLOccupancy τ ν`. -/
noncomputable def waterFillTheta (τ : ℝ) (ν : S × JointAction A → ℝ) : ℝ := by
  classical
  exact if h : ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      ∑ s : S, max ((√τ * (Fintype.card S : ℝ))⁻¹) (θ * ∑ a : JointAction A, ν (s, a)) = 1
    then h.choose else 1
lemma waterFillTheta_def (τ : ℝ) (ν : S × JointAction A → ℝ) :
    waterFillTheta τ ν = by
      classical
      exact if h : ∃ θ ∈ Set.Icc (0 : ℝ) 1,
          ∑ s : S, max ((√τ * (Fintype.card S : ℝ))⁻¹) (θ * ∑ a : JointAction A, ν (s, a)) = 1
        then h.choose else 1 := rfl

/-- Specification of `waterFillTheta`: `θ ∈ [0, 1]` and total projected state mass equals `1`. -/
theorem waterFillTheta_spec [Nonempty S] {τ : ℝ} (hτ : 1 < τ) {ν : S × JointAction A → ℝ}
    (hν_sum : ∑ sa, ν sa = 1) :
    waterFillTheta τ ν ∈ Set.Icc (0 : ℝ) 1 ∧
      ∑ s : S, max ((√τ * (Fintype.card S : ℝ))⁻¹)
        (waterFillTheta τ ν * ∑ a : JointAction A, ν (s, a)) = 1 := by
  classical
  have hex := exists_waterFillTheta hτ hν_sum
  simp only [waterFillTheta_def, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Strict positivity `0 < waterFillTheta τ ν` when `1 < τ`. -/
theorem waterFillTheta_pos [Nonempty S] {τ : ℝ} (hτ : 1 < τ) {ν : S × JointAction A → ℝ}
    (hν_sum : ∑ sa, ν sa = 1) : 0 < waterFillTheta τ ν := by
  obtain ⟨⟨h0, _⟩, hsum⟩ := waterFillTheta_spec hτ hν_sum
  refine lt_of_le_of_ne h0 (Ne.symm fun hzero ↦ ?_)
  have hcardS : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : 1 < √τ := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ τ), Real.sqrt_nonneg τ]
  have hc_pos : 0 ≤ (√τ * (Fintype.card S : ℝ))⁻¹ := by positivity
  rw [hzero] at hsum
  simp only [zero_mul, max_eq_left hc_pos, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hEq : (√τ)⁻¹ = 1 := by
    have : (Fintype.card S : ℝ) * (√τ * (Fintype.card S : ℝ))⁻¹ = (√τ)⁻¹ := by
      field_simp [hcardS.ne']
    linarith
  exact absurd (hEq ▸ inv_lt_one_of_one_lt₀ hsqrt : (1 : ℝ) < 1) (lt_irrefl 1)

/-- Water-filling KL projection `Π_𝒰^{KL}(ν)` onto `occupancySet τ`. -/
noncomputable def projKLOccupancy (τ : ℝ) (ν : S × JointAction A → ℝ)
    (sa : S × JointAction A) : ℝ :=
  max ((√τ * (Fintype.card S : ℝ))⁻¹) (waterFillTheta τ ν * ∑ a', ν (sa.1, a')) *
    (ν sa / ∑ a', ν (sa.1, a'))
lemma projKLOccupancy_def (τ : ℝ) (ν : S × JointAction A → ℝ) :
    projKLOccupancy τ ν = fun sa ↦
      max ((√τ * (Fintype.card S : ℝ))⁻¹) (waterFillTheta τ ν * ∑ a', ν (sa.1, a')) *
        (ν sa / ∑ a', ν (sa.1, a')) := rfl
@[simp, grind =] lemma projKLOccupancy_apply (τ : ℝ) (ν : S × JointAction A → ℝ)
    (sa : S × JointAction A) :
    projKLOccupancy τ ν sa =
      max ((√τ * (Fintype.card S : ℝ))⁻¹) (waterFillTheta τ ν * ∑ a', ν (sa.1, a')) *
        (ν sa / ∑ a', ν (sa.1, a')) := rfl

/-- Strict coordinatewise positivity of `projKLOccupancy τ ν` when `0 < ν` and `1 < τ`. -/
theorem projKLOccupancy_pos [Nonempty S] [∀ i, Nonempty (A i)] {τ : ℝ} (hτ : 1 < τ)
    {ν : S × JointAction A → ℝ} (hν_pos : ∀ sa, 0 < ν sa) (sa : S × JointAction A) :
    0 < projKLOccupancy τ ν sa :=
  mul_pos (lt_of_lt_of_le (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (zero_lt_one.trans hτ))
      (Nat.cast_pos.mpr Fintype.card_pos))) (le_max_left _ _))
    (div_pos (hν_pos sa) (Finset.sum_pos (fun a' _ ↦ hν_pos (sa.1, a')) Finset.univ_nonempty))

/-- `projKLOccupancy τ ν` belongs to `occupancySet τ`. -/
theorem projKLOccupancy_mem [Nonempty S] [∀ i, Nonempty (A i)] {τ : ℝ} (hτ : 1 < τ)
    {ν : S × JointAction A → ℝ} (hν_pos : ∀ sa, 0 < ν sa) (hν_sum : ∑ sa, ν sa = 1) :
    projKLOccupancy τ ν ∈ occupancySet τ := by
  have hmarg (s : S) : ∑ a : JointAction A, projKLOccupancy τ ν (s, a) =
      max ((√τ * (Fintype.card S : ℝ))⁻¹) (waterFillTheta τ ν * ∑ a', ν (s, a')) := by
    have hm_pos : 0 < ∑ a', ν (s, a') :=
      Finset.sum_pos (fun a' _ ↦ hν_pos (s, a')) Finset.univ_nonempty
    simp only [projKLOccupancy_apply, ← Finset.mul_sum, ← Finset.sum_div,
      div_self hm_pos.ne', mul_one]
  refine ⟨fun sa ↦ (projKLOccupancy_pos hτ hν_pos sa).le, ?_,
    fun s ↦ by rw [hmarg s]; exact le_max_left _ _⟩
  rw [Fintype.sum_prod_type]; simp_rw [hmarg]; exact (waterFillTheta_spec hτ hν_sum).2

/-- **Generalized Pythagorean KL inequality** for `projKLOccupancy τ ν`. -/
theorem discreteKLDiv_add_discreteKLDiv_projKLOccupancy_le [Nonempty S] [∀ i, Nonempty (A i)]
    {τ : ℝ} (hτ : 1 < τ) {ν : S × JointAction A → ℝ} (hν_pos : ∀ sa, 0 < ν sa)
    (hν_sum : ∑ sa, ν sa = 1) {μ : S × JointAction A → ℝ} (hμ : μ ∈ occupancySet τ) :
    InformationTheory.discreteKLDiv μ (projKLOccupancy τ ν) +
        InformationTheory.discreteKLDiv (projKLOccupancy τ ν) ν ≤
      InformationTheory.discreteKLDiv μ ν := by
  let μhat := projKLOccupancy τ ν
  let θ := waterFillTheta τ ν
  let c := (√τ * (Fintype.card S : ℝ))⁻¹
  have hθ_pos : 0 < θ := waterFillTheta_pos hτ hν_sum
  have hμhat_mem : μhat ∈ occupancySet τ := projKLOccupancy_mem hτ hν_pos hν_sum
  have hμhat_pos (sa : S × JointAction A) : 0 < μhat sa := projKLOccupancy_pos hτ hν_pos sa
  have hm_pos (s : S) : 0 < ∑ a', ν (s, a') :=
    Finset.sum_pos (fun a' _ ↦ hν_pos (s, a')) Finset.univ_nonempty
  let q : S → ℝ := fun s ↦ max c (θ * ∑ a', ν (s, a')) / ∑ a', ν (s, a')
  have hratio (s : S) (a : JointAction A) : μhat (s, a) / ν (s, a) = q s := by
    change projKLOccupancy τ ν (s, a) / ν (s, a) = q s
    rw [projKLOccupancy_apply]; dsimp only [q, c, θ]
    field_simp [(hν_pos (s, a)).ne', (hm_pos s).ne']
  have hterm_μ (s : S) (a : JointAction A) :
      (if μ (s, a) = 0 then 0 else μ (s, a) * Real.log (μ (s, a) / ν (s, a))) -
        (if μ (s, a) = 0 then 0 else μ (s, a) * Real.log (μ (s, a) / μhat (s, a))) =
      μ (s, a) * Real.log (q s) := by
    by_cases h0 : μ (s, a) = 0
    · simp [h0]
    · have hμ_pos : 0 < μ (s, a) := lt_of_le_of_ne (hμ.1 (s, a)) (Ne.symm h0)
      simp only [h0, ↓reduceIte, ← mul_sub, ← Real.log_div (div_pos hμ_pos (hν_pos _)).ne'
        (div_pos hμ_pos (hμhat_pos _)).ne']
      congr 2; rw [← hratio s a]; field_simp [h0, (hν_pos (s, a)).ne', (hμhat_pos (s, a)).ne']
  have hdiff_eq :
      InformationTheory.discreteKLDiv μ ν - InformationTheory.discreteKLDiv μ μhat -
          InformationTheory.discreteKLDiv μhat ν =
        ∑ s : S, (∑ a : JointAction A, μ (s, a) - ∑ a : JointAction A, μhat (s, a)) *
          Real.log (q s) := by
    simp only [InformationTheory.discreteKLDiv_def, Fintype.sum_prod_type,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    calc ∑ a : JointAction A,
          ((if μ (s, a) = 0 then 0 else μ (s, a) * Real.log (μ (s, a) / ν (s, a))) -
            (if μ (s, a) = 0 then 0 else μ (s, a) * Real.log (μ (s, a) / μhat (s, a))) -
            (if μhat (s, a) = 0 then 0 else μhat (s, a) * Real.log (μhat (s, a) / ν (s, a))))
        = ∑ a : JointAction A, (μ (s, a) - μhat (s, a)) * Real.log (q s) :=
          Finset.sum_congr rfl fun a _ ↦ by
            simp only [hterm_μ s a, (hμhat_pos (s, a)).ne', ↓reduceIte, hratio s a, sub_mul]
      _ = (∑ a : JointAction A, (μ (s, a) - μhat (s, a))) * Real.log (q s) := by
          rw [← Finset.sum_mul]
  have hstate_le (s : S) :
      (∑ a : JointAction A, μ (s, a) - ∑ a : JointAction A, μhat (s, a)) * Real.log θ ≤
        (∑ a : JointAction A, μ (s, a) - ∑ a : JointAction A, μhat (s, a)) * Real.log (q s) := by
    have hμhat_marg : ∑ a : JointAction A, μhat (s, a) = max c (θ * ∑ a', ν (s, a')) := by
      dsimp only [μhat, c, θ]
      simp only [projKLOccupancy_apply, ← Finset.mul_sum, ← Finset.sum_div,
        div_self (hm_pos s).ne', mul_one]
    by_cases hle : θ * ∑ a', ν (s, a') ≤ c
    · have hθ_le_q : θ ≤ q s := by
        dsimp only [q]; rw [max_eq_left hle, le_div_iff₀ (hm_pos s)]; exact hle
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hθ_pos hθ_le_q)
        (by rw [hμhat_marg, max_eq_left hle]; exact sub_nonneg.mpr (hμ.2.2 s))
    · have hq_eq : q s = θ := by
        dsimp only [q]
        rw [max_eq_right (lt_of_not_ge hle).le, mul_div_cancel_right₀ _ (hm_pos s).ne']
      rw [hq_eq]
  have hsum_zero : ∑ s : S,
      (∑ a : JointAction A, μ (s, a) - ∑ a : JointAction A, μhat (s, a)) * Real.log θ = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Fintype.sum_prod_type, hμ.2.1,
      ← Fintype.sum_prod_type, hμhat_mem.2.1, sub_self, zero_mul]
  have hnonneg :
      0 ≤ InformationTheory.discreteKLDiv μ ν - InformationTheory.discreteKLDiv μ μhat -
        InformationTheory.discreteKLDiv μhat ν := by
    rw [hdiff_eq, ← hsum_zero]; exact Finset.sum_le_sum fun s _ ↦ hstate_le s
  linarith

/-- Contraction of KL divergence under projection onto `occupancySet τ`. -/
theorem discreteKLDiv_projKLOccupancy_le [Nonempty S] [∀ i, Nonempty (A i)] {τ : ℝ} (hτ : 1 < τ)
    {ν : S × JointAction A → ℝ} (hν_pos : ∀ sa, 0 < ν sa) (hν_sum : ∑ sa, ν sa = 1)
    {μ : S × JointAction A → ℝ} (hμ : μ ∈ occupancySet τ) :
    InformationTheory.discreteKLDiv μ (projKLOccupancy τ ν) ≤
      InformationTheory.discreteKLDiv μ ν := by
  have hν_prob : IsProbDist ν := isProbDist_iff.mpr ⟨fun sa ↦ (hν_pos sa).le, hν_sum⟩
  have hproj_prob := isProbDist_of_mem_occupancySet (projKLOccupancy_mem hτ hν_pos hν_sum)
  have hproj_nn : 0 ≤ InformationTheory.discreteKLDiv (projKLOccupancy τ ν) ν :=
    InformationTheory.discreteKLDiv_nonneg hproj_prob.nonneg hν_prob.nonneg hproj_prob.sum_eq_one
      hν_prob.sum_eq_one fun sa h0 ↦ absurd h0 (hν_pos sa).ne'
  linarith [hproj_nn,
    discreteKLDiv_add_discreteKLDiv_projKLOccupancy_le hτ hν_pos hν_sum hμ]

/-- Optimality of `projKLOccupancy τ ν`: it minimizes `μ ↦ InformationTheory.discreteKLDiv μ ν`
over `occupancySet τ`. -/
theorem isLeast_discreteKLDiv_projKLOccupancy [Nonempty S] [∀ i, Nonempty (A i)] {τ : ℝ}
    (hτ : 1 < τ) {ν : S × JointAction A → ℝ} (hν_pos : ∀ sa, 0 < ν sa)
    (hν_sum : ∑ sa, ν sa = 1) :
    IsLeast
      ((fun μ : S × JointAction A → ℝ ↦ InformationTheory.discreteKLDiv μ ν) '' occupancySet τ)
      (InformationTheory.discreteKLDiv (projKLOccupancy τ ν) ν) := by
  refine ⟨⟨projKLOccupancy τ ν, projKLOccupancy_mem hτ hν_pos hν_sum, rfl⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have hμ_prob := isProbDist_of_mem_occupancySet hμ
  have hproj_prob := isProbDist_of_mem_occupancySet (projKLOccupancy_mem hτ hν_pos hν_sum)
  have hproj_pos := projKLOccupancy_pos hτ hν_pos
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv μ (projKLOccupancy τ ν) :=
    InformationTheory.discreteKLDiv_nonneg hμ_prob.nonneg hproj_prob.nonneg hμ_prob.sum_eq_one
      hproj_prob.sum_eq_one fun sa h0 ↦ absurd h0 (hproj_pos sa).ne'
  linarith [hkl_nn,
    discreteKLDiv_add_discreteKLDiv_projKLOccupancy_le hτ hν_pos hν_sum hμ]
end OccupancySetAndKL

section LagrangiansAndSaddlePoint
variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
  [∀ i, Fintype (A i)]

/-- Local Lagrangian `L_i(μ, v) = ∑ s, ∑ a, μ(s, a) * ((P_a - I) v + r^i(a))_s` for agent `i`.
-/
def localLagrangian (P : S → JointAction A → S → ℝ) (rStep : ι → S → JointAction A → S → ℝ)
    (i : ι) (μ : S × JointAction A → ℝ) (v : S → ℝ) : ℝ :=
  ∑ s : S, ∑ a : JointAction A,
    μ (s, a) * (∑ s' : S, P s a s' * v s' - v s + localReward P rStep i s a)
lemma localLagrangian_def (P : S → JointAction A → S → ℝ) (rStep : ι → S → JointAction A → S → ℝ)
    (i : ι) (μ : S × JointAction A → ℝ) (v : S → ℝ) :
    localLagrangian P rStep i μ v = ∑ s : S, ∑ a : JointAction A,
      μ (s, a) * (∑ s' : S, P s a s' * v s' - v s + localReward P rStep i s a) := rfl

/-- Global multi-agent Lagrangian `L(μ, v) = ∑ i, ∑ s, ∑ a, μ(s, a) * ((P_a - I) v + r^i(a))_s`.
-/
def globalLagrangian (P : S → JointAction A → S → ℝ) (rStep : ι → S → JointAction A → S → ℝ)
    (μ : S × JointAction A → ℝ) (v : S → ℝ) : ℝ :=
  ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
    μ (s, a) * (∑ s' : S, P s a s' * v s' - v s + localReward P rStep i s a)
lemma globalLagrangian_def (P : S → JointAction A → S → ℝ)
    (rStep : ι → S → JointAction A → S → ℝ) (μ : S × JointAction A → ℝ) (v : S → ℝ) :
    globalLagrangian P rStep μ v = ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
      μ (s, a) * (∑ s' : S, P s a s' * v s' - v s + localReward P rStep i s a) := rfl

/-- Node-separability decomposition `L(μ, v) = ∑ i, L_i(μ, v)`. -/
theorem globalLagrangian_eq_sum_localLagrangian (P : S → JointAction A → S → ℝ)
    (rStep : ι → S → JointAction A → S → ℝ) (μ : S × JointAction A → ℝ) (v : S → ℝ) :
    globalLagrangian P rStep μ v = ∑ i : ι, localLagrangian P rStep i μ v := rfl

/-- Team-reward form `L(μ, v) = |ι| * ∑ s, ∑ a, μ(s, a) * ((P_a - I) v + r(a))_s`. -/
theorem globalLagrangian_eq_card_mul [Nonempty ι] (P : S → JointAction A → S → ℝ)
    (rStep : ι → S → JointAction A → S → ℝ) (μ : S × JointAction A → ℝ) (v : S → ℝ) :
    globalLagrangian P rStep μ v = (Fintype.card ι : ℝ) * ∑ s : S, ∑ a : JointAction A,
      μ (s, a) * (∑ s' : S, P s a s' * v s' - v s + teamReward P rStep s a) := by
  rw [globalLagrangian_def, Finset.sum_comm]
  have h1 : ∑ s : S, ∑ i : ι, ∑ a : JointAction A,
        μ (s, a) * (∑ s' : S, P s a s' * v s' - v s + localReward P rStep i s a) =
      ∑ s : S, ∑ a : JointAction A, ∑ i : ι,
        μ (s, a) * (∑ s' : S, P s a s' * v s' - v s + localReward P rStep i s a) :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
  rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← card_mul_teamReward P rStep s a]; ring

/-- **Saddle-point optimality of `(optOccupancy, optBias)`** on
`occupancySet τ × valueBoundSet tMix`. -/
theorem saddle_point_opt [DecidableEq S] [Nonempty ι] [∀ i, Nonempty (A i)]
    {P : S → JointAction A → S → ℝ} {rStep : ι → S → JointAction A → S → ℝ} {τ : ℝ} {tMix : ℕ}
    (hr : IsLocalStepRewards rStep) (hE : IsErgodicMDP P τ) (hFM : IsFastMixingMDP P tMix) :
    optOccupancy hE.isUnichain rStep ∈ occupancySet τ ∧
      optBias hE.isUnichain rStep ∈ valueBoundSet tMix ∧
      globalLagrangian P rStep (optOccupancy hE.isUnichain rStep) (optBias hE.isUnichain rStep) =
        (Fintype.card ι : ℝ) * optAvgReward hE.isUnichain rStep ∧
      (∀ μ ∈ occupancySet τ,
        globalLagrangian P rStep μ (optBias hE.isUnichain rStep) ≤
          globalLagrangian P rStep (optOccupancy hE.isUnichain rStep)
            (optBias hE.isUnichain rStep)) ∧
      (∀ v ∈ valueBoundSet tMix,
        globalLagrangian P rStep (optOccupancy hE.isUnichain rStep) (optBias hE.isUnichain rStep) ≤
          globalLagrangian P rStep (optOccupancy hE.isUnichain rStep) v) := by
  let hU := hE.isUnichain
  let μstar := optOccupancy hU rStep
  let vstar := optBias hU rStep
  have hflow := optOccupancy_flow_conservation hU rStep
  have hval (v : S → ℝ) :
      globalLagrangian P rStep μstar v = (Fintype.card ι : ℝ) * optAvgReward hU rStep := by
    rw [globalLagrangian_eq_card_mul]
    have hvanish : ∑ s : S, ∑ a : JointAction A,
        μstar (s, a) * (∑ s' : S, P s a s' * v s' - v s) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have hleft : ∑ s : S, ∑ a : JointAction A, ∑ s' : S, μstar (s, a) * (P s a s' * v s') =
          ∑ s' : S, (∑ s : S, ∑ a : JointAction A, P s a s' * μstar (s, a)) * v s' := by
        rw [Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      have hright : ∑ s : S, ∑ a : JointAction A, μstar (s, a) * v s =
          ∑ s' : S, (∑ a : JointAction A, μstar (s', a)) * v s' :=
        Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hleft, hright]
      exact sub_eq_zero.mpr (Finset.sum_congr rfl fun s' _ ↦ by rw [← hflow.2.1 s'])
    have hdot := dotProduct_policyStateActionOccupancy (teamReward P rStep)
      (hU.isUnichain_deterministic (optGreedyRule hU rStep))
    rw [← policyAvgReward_def, policyAvgReward_optGreedyRule hU rStep, dotProduct,
      Fintype.sum_prod_type] at hdot
    have hrew : ∑ s : S, ∑ a : JointAction A, μstar (s, a) * teamReward P rStep s a =
        optAvgReward hU rStep := by
      rw [← hdot]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [μstar]; simp_rw [optOccupancy_apply]
      rw [Function.uncurry_apply_pair, mul_comm]
    simp_rw [mul_add, Finset.sum_add_distrib, hvanish, zero_add, hrew]
  refine ⟨optOccupancy_mem_occupancySet hE rStep, optBias_mem_valueBoundSet hr hFM, hval vstar,
    fun μ hμ ↦ ?_, fun v _ ↦ by rw [hval vstar, hval v]⟩
  rw [hval vstar, globalLagrangian_eq_card_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∑ s : S, ∑ a : JointAction A,
        μ (s, a) * (∑ s' : S, P s a s' * vstar s' - vstar s + teamReward P rStep s a)
      ≤ ∑ s : S, ∑ a : JointAction A, μ (s, a) * optAvgReward hU rStep :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (by linarith [optBias_dual_ineq hU rStep s a]) (hμ.1 (s, a))
    _ = optAvgReward hU rStep := by
        simp_rw [← Finset.sum_mul, ← Fintype.sum_prod_type, hμ.2.1, one_mul]
end LagrangiansAndSaddlePoint

end Papers.arxiv_2110_12929
