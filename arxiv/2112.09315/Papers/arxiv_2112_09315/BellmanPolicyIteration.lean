module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lejarza, Jacob Calvert, Misty M
   Attwood, Daniel Evans, Qingqing Mao, "Optimal discharge of patients from intensive care via a
   data-driven policy learning framework", arXiv:2112.09315 (v1),
   https://arxiv.org/abs/2112.09315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.CostLinearProgramming
public import Papers.arxiv_2112_09315.DischargeMDP

/-!
# Bellman Optimality Equations, Policy Characterization, and Policy Iteration

This module formalizes Sections 3.2.5, 5.1, and 5.2 of Fernando Lejarza, Jacob Calvert, Misty M
Attwood, Daniel Evans, and Qingqing Mao, *"Optimal discharge of patients from intensive care via a
data-driven policy learning framework"* (`arXiv:2112.09315v1`):

1. **Infinite-horizon expected discounted cost and optimal value**: finite-horizon and
   infinite-horizon expected discounted costs $J_\pi(x_0)$ for general nonstationary Markov
   strategies, randomized stationary policies, and deterministic ICU discharge rules
   $d : \mathrm{Fin}\,H \to \mathrm{IcuAction}$, convergence of finite-horizon expected discounted
   costs as $N \to \infty$ (`tendsto_finiteHorizonStrategyCost`, `tendsto_finiteHorizonPolicyCost`),
   and the optimal cost $J^*(x_0) = \min_{\pi \in \Pi} J_\pi(x_0)$
   (`optimalCost_eq_sInf_strategyCost`, `optimalCost_eq_sInf_randomizedPolicyCost`,
   `optimalCost_eq_inf'_policyCost`).
2. **Bellman operators, Proposition 1, and Equations (4)–(7)**:
   the dynamic programming operator $\mathcal{T}$ (`bellmanOp`) and stationary policy evaluation
   operator $\mathcal{T}_\mu$ (`policyBellmanOp`), $\alpha$-contraction and unique fixed-point
   characterization of $J^*$ (`contractingWith_bellmanOp`, `bellmanOp_optimalCost`,
   `eq_optimalCost_of_bellmanOp_fixedPt`), explicit specialization of Bellman's optimality equation
   to ICU health states $x \in \{1, \dots, H\}$ (`bellmanOp_icu`, `optimalCost_icu`) and closed-form
   geometric series values $J^*(SD) = \frac{g(SD)}{1 - \alpha}$ and
   $J^*(UD) = \frac{g(UD)}{1 - \alpha}$ at the post-discharge absorbing states (`optimalCost_sd`,
   `optimalCost_ud`, `policyCost_sd`, `policyCost_ud`).
3. **Policy optimality and existence (Proposition 2 and Theorem 1)**: necessary and sufficient
condition for a stationary policy to be optimal
   via Bellman's equation $\mathcal{T} J^* = \mathcal{T}_\mu J^*$
   (`isOptimalStationaryPolicy_iff_bellmanOp_eq`) and existence of an optimal
   deterministic stationary discharge policy (`exists_isOptimalStationaryPolicy`).
4. **Policy iteration algorithm (Section 5.2, Algorithm 1)**: policy evaluation as the unique
solution to the linear system
   $(I - \alpha P_\mu) J_\mu = g_\mu$ (`one_sub_smul_policyTransitionMatrix_mulVec`,
   `policyCost_eq_inv_one_sub_smul_mulVec`), greedy policy improvement (`policyImprovementStep`,
   `policyBellmanOp_policyImprovementStep_eq_bellmanOp`), Howard's monotone policy improvement
   inequality $J_{\mu^{k+1}} \le \mathcal{T} J_{\mu^k} \le J_{\mu^k}$
   (`policyCost_policyImprovementStep_le`), strict total-cost decrease prior to convergence
   (`sum_policyCost_policyImprovementStep_lt_of_ne`), optimality at termination
   $J_{\mu^k} = \mathcal{T} J_{\mu^k}$ (`policyCost_eq_bellmanOp_iff_isOptimalStationaryPolicy`),
   and finite termination of Algorithm 1 in at most $2^H$ iterations
   (`exists_policyIterationSeq_terminates`).

## Main declarations

- `Papers.arxiv_2112_09315.DischargeMDPModel.strategyCost`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.randomizedPolicyCost`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.policyCost`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.optimalCost`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.tendsto_finiteHorizonPolicyCost`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.optimalCost_eq_sInf_strategyCost`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.optimalCost_eq_inf'_policyCost`
- `Papers.arxiv_2112_09315.DischargeMDPModel.bellmanOp`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.policyBellmanOp`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.bellmanOp_optimalCost`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.eq_optimalCost_of_bellmanOp_fixedPt`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.optimalCost_icu`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.optimalCost_sd`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.optimalCost_ud`
- `Papers.arxiv_2112_09315.DischargeMDPModel.IsOptimalStationaryPolicy`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.isOptimalStationaryPolicy_iff_bellmanOp_eq`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.exists_isOptimalStationaryPolicy`
- `Papers.arxiv_2112_09315.DischargeMDPModel.one_sub_smul_policyTransitionMatrix_mulVec`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.policyImprovementStep`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.policyCost_policyImprovementStep_le`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.policyIterationSeq`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.exists_policyIterationSeq_terminates`

## Source correspondence

- `discharge_paper_arxiv.tex`:
  - Section 3.2.5, Equation (1) and Equation (2),
  - Section 5.1, Proposition 1, Equation (4),
    Equation (5), Equation (6),
    Equation (7), Proposition 2, and Theorem 1,
  - Section 5.2, Algorithm 1.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter Matrix Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2112_09315

variable {H : ℕ} (M : DischargeMDPModel H)

/-! ### 1. Lifting ICU Decision Rules and Infinite-Horizon Discounted Costs -/

section DiscountedCosts

/-- Canonical extension of an ICU decision rule $d : \mathrm{Fin}\,H \to \mathrm{IcuAction}$ to
$\mathcal{S} \to \mathrm{IcuAction}$ (assigning `.keep` as the dummy label at the absorbing states
`sd` and `ud`, where `icuTransitionKernel` and `icuStageCost` are independent of the action). -/
def liftIcuDecisionRule (d : Fin H → IcuAction) : DischargeState H → IcuAction
  | .icu i => d i
  | .sd => .keep
  | .ud => .keep

/-- At an ICU state `icu i`, `liftIcuDecisionRule d` evaluates to `d i`. -/
@[simp, grind =]
lemma liftIcuDecisionRule_icu (d : Fin H → IcuAction) (i : Fin H) :
    liftIcuDecisionRule d (.icu i) = d i := rfl

/-- At `sd`, `liftIcuDecisionRule d` evaluates to `.keep`. -/
@[simp, grind =]
lemma liftIcuDecisionRule_sd (d : Fin H → IcuAction) :
    liftIcuDecisionRule d .sd = .keep := rfl

/-- At `ud`, `liftIcuDecisionRule d` evaluates to `.keep`. -/
@[simp, grind =]
lemma liftIcuDecisionRule_ud (d : Fin H → IcuAction) :
    liftIcuDecisionRule d .ud = .keep := rfl

/-- Any two decision rules `d₁, d₂ : DischargeState H → IcuAction` agreeing on all ICU states
`icu i` induce the exact same transition matrix under `M.icuTransitionKernel`. -/
lemma DischargeMDPModel.mdpPolicyTransitionMatrix_congr_icu
    {d₁ d₂ : DischargeState H → IcuAction} (h : ∀ i : Fin H, d₁ (.icu i) = d₂ (.icu i)) :
    ProbabilityTheory.mdpPolicyTransitionMatrix M.icuTransitionKernel
        (ProbabilityTheory.deterministicPolicyMatrix d₁) =
      ProbabilityTheory.mdpPolicyTransitionMatrix M.icuTransitionKernel
        (ProbabilityTheory.deterministicPolicyMatrix d₂) := by
  ext x x'
  rw [ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
    ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  cases x with
  | icu i => simp [h i]
  | sd => rfl
  | ud => rfl

/-- Any two decision rules `d₁, d₂ : DischargeState H → IcuAction` agreeing on all ICU states
`icu i` induce the exact same one-step stage cost vector under `M.icuStageCost`. -/
lemma DischargeMDPModel.mdpPolicyCost_congr_icu
    {d₁ d₂ : DischargeState H → IcuAction} (h : ∀ i : Fin H, d₁ (.icu i) = d₂ (.icu i)) :
    ProbabilityTheory.mdpPolicyCost M.icuStageCost
        (ProbabilityTheory.deterministicPolicyMatrix d₁) =
      ProbabilityTheory.mdpPolicyCost M.icuStageCost
        (ProbabilityTheory.deterministicPolicyMatrix d₂) := by
  ext x
  rw [ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix,
    ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix]
  cases x with
  | icu i => simp [h i]
  | sd => rfl
  | ud => rfl

/-- Any decision rule `dFull : DischargeState H → IcuAction` has the same discounted value vector
as `liftIcuDecisionRule (fun i ↦ dFull (.icu i))`. -/
lemma DischargeMDPModel.mdpPolicyValue_eq_liftIcuDecisionRule
    (dFull : DischargeState H → IcuAction) :
    ProbabilityTheory.mdpPolicyValue M.icuTransitionKernel M.icuStageCost M.discount
        (ProbabilityTheory.deterministicPolicyMatrix dFull) =
      ProbabilityTheory.mdpPolicyValue M.icuTransitionKernel M.icuStageCost M.discount
        (ProbabilityTheory.deterministicPolicyMatrix
          (liftIcuDecisionRule (fun i ↦ dFull (.icu i)))) := by
  have hP := M.mdpPolicyTransitionMatrix_congr_icu (d₁ := dFull)
    (d₂ := liftIcuDecisionRule (fun i ↦ dFull (.icu i))) (fun _ ↦ rfl)
  have hc := M.mdpPolicyCost_congr_icu (d₁ := dFull)
    (d₂ := liftIcuDecisionRule (fun i ↦ dFull (.icu i))) (fun _ ↦ rfl)
  ext x
  simp only [ProbabilityTheory.mdpPolicyValue_apply, hP, hc]

/-- Induced state-transition matrix $P_\mu \in \mathbb{R}^{\mathcal{S} \times \mathcal{S}}$ of an
admissible stationary ICU policy $d : \mathrm{Fin}\,H \to \mathrm{IcuAction}$ (Section 5.2). -/
noncomputable def DischargeMDPModel.policyTransitionMatrix (d : Fin H → IcuAction) :
    Matrix (DischargeState H) (DischargeState H) ℝ :=
  ProbabilityTheory.mdpPolicyTransitionMatrix M.icuTransitionKernel
    (ProbabilityTheory.deterministicPolicyMatrix (liftIcuDecisionRule d))

/-- Entrywise evaluation of `policyTransitionMatrix d` as $P(\tilde{x} \mid x, \mu(x))$. -/
@[simp, grind =]
lemma DischargeMDPModel.policyTransitionMatrix_apply (d : Fin H → IcuAction)
    (x x' : DischargeState H) :
    M.policyTransitionMatrix d x x' = M.transitionProb x (extendIcuPolicy d x) x' := by
  rw [DischargeMDPModel.policyTransitionMatrix,
    ProbabilityTheory.mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
    M.icuTransitionKernel_eq_transitionProb]
  cases x <;> rfl

/-- `M.policyTransitionMatrix d` is row-stochastic. -/
theorem DischargeMDPModel.isStochasticMatrix_policyTransitionMatrix (d : Fin H → IcuAction) :
    ProbabilityTheory.IsStochasticMatrix (M.policyTransitionMatrix d) :=
  ProbabilityTheory.isStochasticMatrix_mdpPolicyTransitionMatrix
    M.isMDPTransitionKernel_icuTransitionKernel
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix (liftIcuDecisionRule d))

/-- Induced stage-cost vector $g_\mu \in \mathbb{R}^{\mathcal{S}}$ of an admissible stationary ICU
policy $d : \mathrm{Fin}\,H \to \mathrm{IcuAction}$ (Section 5.2). -/
noncomputable def DischargeMDPModel.policyStageCostVec (d : Fin H → IcuAction) :
    DischargeState H → ℝ :=
  ProbabilityTheory.mdpPolicyCost M.icuStageCost
    (ProbabilityTheory.deterministicPolicyMatrix (liftIcuDecisionRule d))

/-- Pointwise evaluation of `policyStageCostVec d` as $g(x, \mu(x))$. -/
@[simp, grind =]
lemma DischargeMDPModel.policyStageCostVec_apply (d : Fin H → IcuAction) (x : DischargeState H) :
    M.policyStageCostVec d x = M.stageCost x (extendIcuPolicy d x) := by
  rw [DischargeMDPModel.policyStageCostVec,
    ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix, DischargeMDPModel.icuStageCost_def]
  cases x <;> rfl

/-- Finite-horizon $N$-step expected discounted cost
$\sum_{t=0}^{N-1} \alpha^t \mathbb{E}[g(x_t, \sigma_t(x_t))]$ of a nonstationary Markov strategy
$\sigma$ starting from initial state $x_0 \in \mathcal{S}$ (partial sum in Equation (1)). -/
noncomputable def DischargeMDPModel.finiteHorizonStrategyCost
    (σ : ℕ → Matrix (DischargeState H) IcuAction ℝ) (N : ℕ) (x₀ : DischargeState H) : ℝ :=
  ∑ t ∈ Finset.range N, M.discount ^ t *
    ProbabilityTheory.mdpStrategyTransitionOp M.icuTransitionKernel σ t
      (ProbabilityTheory.mdpPolicyCost M.icuStageCost (σ t)) x₀

/-- Finite-horizon $N$-step expected discounted cost
$\sum_{t=0}^{N-1} \alpha^t ((P_\mu)^t g_\mu)(x_0)$ of a deterministic stationary policy
$d : \mathrm{Fin}\,H \to \mathrm{IcuAction}$ starting from $x_0 \in \mathcal{S}$. -/
noncomputable def DischargeMDPModel.finiteHorizonPolicyCost
    (d : Fin H → IcuAction) (N : ℕ) (x₀ : DischargeState H) : ℝ :=
  ∑ t ∈ Finset.range N, M.discount ^ t *
    ((fun v ↦ M.policyTransitionMatrix d *ᵥ v)^[t] (M.policyStageCostVec d)) x₀

/-- Infinite-horizon expected discounted cost $J_\sigma(x_0)$ of a nonstationary Markov strategy
$\sigma = (\sigma_t)_{t \in \mathbb{N}}$ (Equation (1)). -/
noncomputable def DischargeMDPModel.strategyCost
    (σ : ℕ → Matrix (DischargeState H) IcuAction ℝ) (x₀ : DischargeState H) : ℝ :=
  ProbabilityTheory.mdpStrategyValue M.icuTransitionKernel M.icuStageCost M.discount σ x₀

/-- Definitional formula for `DischargeMDPModel.strategyCost`. -/
lemma DischargeMDPModel.strategyCost_def
    (σ : ℕ → Matrix (DischargeState H) IcuAction ℝ) (x₀ : DischargeState H) :
    M.strategyCost σ x₀ =
      ProbabilityTheory.mdpStrategyValue M.icuTransitionKernel M.icuStageCost M.discount σ x₀ := rfl

/-- Infinite-horizon expected discounted cost $J_\pi(x_0)$ of a stationary randomized policy
$\pi \in \mathbb{R}^{\mathcal{S} \times \mathcal{A}}$. -/
noncomputable def DischargeMDPModel.randomizedPolicyCost
    (π : Matrix (DischargeState H) IcuAction ℝ) (x₀ : DischargeState H) : ℝ :=
  ProbabilityTheory.mdpPolicyValue M.icuTransitionKernel M.icuStageCost M.discount π x₀

/-- Definitional formula for `DischargeMDPModel.randomizedPolicyCost`. -/
lemma DischargeMDPModel.randomizedPolicyCost_def
    (π : Matrix (DischargeState H) IcuAction ℝ) (x₀ : DischargeState H) :
    M.randomizedPolicyCost π x₀ =
      ProbabilityTheory.mdpPolicyValue M.icuTransitionKernel M.icuStageCost M.discount π x₀ := rfl

/-- Infinite-horizon expected discounted cost $J_\mu(x_0)$ of a deterministic stationary discharge
policy $d : \mathrm{Fin}\,H \to \mathrm{IcuAction}$ (Equation (1)). -/
noncomputable def DischargeMDPModel.policyCost (d : Fin H → IcuAction) (x₀ : DischargeState H) :
    ℝ :=
  M.randomizedPolicyCost (ProbabilityTheory.deterministicPolicyMatrix (liftIcuDecisionRule d)) x₀

/-- Definitional formula for `DischargeMDPModel.policyCost`. -/
lemma DischargeMDPModel.policyCost_def (d : Fin H → IcuAction) (x₀ : DischargeState H) :
    M.policyCost d x₀ =
      M.randomizedPolicyCost
        (ProbabilityTheory.deterministicPolicyMatrix (liftIcuDecisionRule d)) x₀ := rfl

/-- **Equation (1) convergence for Markov strategies**:
under Assumption 2 ($\alpha \in (0, 1)$ and finite state/action spaces), the finite-horizon expected
discounted cost converges as $N \to \infty$ to $J_\sigma(x_0)$:
$J_\sigma(x_0) = \lim_{N \to \infty} \sum_{t=0}^{N-1} \alpha^t \mathbb{E}[g(x_t, \sigma_t(x_t))]$.
-/
theorem DischargeMDPModel.tendsto_finiteHorizonStrategyCost
    {σ : ℕ → Matrix (DischargeState H) IcuAction ℝ}
    (hσ : ProbabilityTheory.IsMarkovStrategy σ) (x₀ : DischargeState H) :
    Tendsto (fun N : ℕ ↦ M.finiteHorizonStrategyCost σ N x₀) atTop (𝓝 (M.strategyCost σ x₀)) :=
  (ProbabilityTheory.summable_mdpStrategyValue M.isMDPTransitionKernel_icuTransitionKernel
    M.icuStageCost M.discount_nonneg M.discount_lt_one hσ x₀).hasSum.tendsto_sum_nat

/-- **Equation (1) convergence for stationary policies**:
for every stationary discharge policy $d : \mathrm{Fin}\,H \to \mathrm{IcuAction}$,
$J_d(x_0) = \lim_{N \to \infty} \sum_{t=0}^{N-1} \alpha^t \mathbb{E}[g(x_t, d(x_t))]$. -/
theorem DischargeMDPModel.tendsto_finiteHorizonPolicyCost
    (d : Fin H → IcuAction) (x₀ : DischargeState H) :
    Tendsto (fun N : ℕ ↦ M.finiteHorizonPolicyCost d N x₀) atTop (𝓝 (M.policyCost d x₀)) :=
  (ProbabilityTheory.summable_mdpPolicyValue M.isMDPTransitionKernel_icuTransitionKernel
    M.icuStageCost M.discount_nonneg M.discount_lt_one
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix (liftIcuDecisionRule d))
    x₀).hasSum.tendsto_sum_nat

/-- Optimal infinite-horizon expected discounted cost $J^*(x_0)$ on $\mathcal{S}$
(Equation (2)). -/
noncomputable def DischargeMDPModel.optimalCost (x₀ : DischargeState H) : ℝ :=
  ProbabilityTheory.mdpOptimalValue M.icuTransitionKernel M.icuStageCost M.discount x₀

/-- Definitional formula for `DischargeMDPModel.optimalCost`. -/
lemma DischargeMDPModel.optimalCost_def (x₀ : DischargeState H) :
    M.optimalCost x₀ =
      ProbabilityTheory.mdpOptimalValue M.icuTransitionKernel M.icuStageCost M.discount x₀ := rfl

/-- Every Markov strategy $\sigma$ satisfies $J^*(x_0) \le J_\sigma(x_0)$. -/
theorem DischargeMDPModel.optimalCost_le_strategyCost
    {σ : ℕ → Matrix (DischargeState H) IcuAction ℝ}
    (hσ : ProbabilityTheory.IsMarkovStrategy σ) (x₀ : DischargeState H) :
    M.optimalCost x₀ ≤ M.strategyCost σ x₀ :=
  ProbabilityTheory.mdpOptimalValue_le_mdpStrategyValue M.isMDPTransitionKernel_icuTransitionKernel
    M.icuStageCost M.discount_nonneg M.discount_lt_one hσ x₀

/-- Every stationary randomized policy $\pi$ satisfies $J^*(x_0) \le J_\pi(x_0)$. -/
theorem DischargeMDPModel.optimalCost_le_randomizedPolicyCost
    {π : Matrix (DischargeState H) IcuAction ℝ}
    (hπ : ProbabilityTheory.IsStochasticMatrix π) (x₀ : DischargeState H) :
    M.optimalCost x₀ ≤ M.randomizedPolicyCost π x₀ :=
  ProbabilityTheory.mdpOptimalValue_le_mdpPolicyValue M.isMDPTransitionKernel_icuTransitionKernel
    M.icuStageCost M.discount_nonneg M.discount_lt_one hπ x₀

/-- Every deterministic stationary policy $d : \mathrm{Fin}\,H \to \mathrm{IcuAction}$ satisfies
$J^*(x_0) \le J_d(x_0)$ for all $x_0 \in \mathcal{S}$. -/
theorem DischargeMDPModel.optimalCost_le_policyCost
    (d : Fin H → IcuAction) (x₀ : DischargeState H) :
    M.optimalCost x₀ ≤ M.policyCost d x₀ :=
  ProbabilityTheory.mdpOptimalValue_le_mdpPolicyValue_deterministic
    M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one
    (liftIcuDecisionRule d) x₀

/-- **Equation (2) over all nonstationary Markov strategies**:
$J^*(x_0) = \inf_{\sigma \in \Sigma} J_\sigma(x_0)$ for all $x_0 \in \mathcal{S}$. -/
theorem DischargeMDPModel.optimalCost_eq_sInf_strategyCost (x₀ : DischargeState H) :
    M.optimalCost x₀ =
      sInf ((fun σ ↦ M.strategyCost σ x₀) ''
        {σ : ℕ → Matrix (DischargeState H) IcuAction ℝ | ProbabilityTheory.IsMarkovStrategy σ}) :=
  ProbabilityTheory.mdpOptimalValue_eq_sInf_mdpStrategyValue
    M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one
    x₀

/-- **Equation (2) over all stationary randomized policies**:
$J^*(x_0) = \inf_{\pi \in \Pi} J_\pi(x_0)$ for all $x_0 \in \mathcal{S}$. -/
theorem DischargeMDPModel.optimalCost_eq_sInf_randomizedPolicyCost (x₀ : DischargeState H) :
    M.optimalCost x₀ =
      sInf ((fun π ↦ M.randomizedPolicyCost π x₀) ''
        {π : Matrix (DischargeState H) IcuAction ℝ | ProbabilityTheory.IsStochasticMatrix π}) :=
  ProbabilityTheory.mdpOptimalValue_eq_sInf_mdpPolicyValue
    M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one
    x₀

/-- **Equation (2) over all deterministic stationary ICU discharge policies**:
$J^*(x_0) = \min_{d : \mathrm{Fin}\,H \to \mathrm{IcuAction}} J_d(x_0)$ for all
$x_0 \in \mathcal{S}$. -/
theorem DischargeMDPModel.optimalCost_eq_inf'_policyCost (x₀ : DischargeState H) :
    M.optimalCost x₀ =
      Finset.univ.inf' Finset.univ_nonempty (fun d : Fin H → IcuAction ↦ M.policyCost d x₀) := by
  rw [DischargeMDPModel.optimalCost_def,
    ProbabilityTheory.mdpOptimalValue_eq_inf'_deterministic
      M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg
      M.discount_lt_one x₀]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun d _ ↦ ?_
    exact Finset.inf'_le _ (Finset.mem_univ (liftIcuDecisionRule d))
  · refine Finset.le_inf' Finset.univ_nonempty _ fun dFull _ ↦ ?_
    have hEq := congr_fun (M.mdpPolicyValue_eq_liftIcuDecisionRule dFull) x₀
    rw [hEq]
    exact Finset.inf'_le (fun d : Fin H → IcuAction ↦ M.policyCost d x₀)
      (Finset.mem_univ (fun i ↦ dFull (.icu i)))

end DiscountedCosts

/-! ### 2. Bellman Operators, Proposition 1, and Equations (4)–(7) -/

section BellmanEquations

/-- One-step expected discounted cost $\mathbb{E}[g(x, u) + \alpha J(\tilde{x})] =
g(x, u) + \alpha \sum_{\tilde{x} \in \mathcal{S}} P(\tilde{x} \mid x, u)\,J(\tilde{x})$ inside
Equations (4) and (7). -/
def DischargeMDPModel.actionExpectedCost (J : DischargeState H → ℝ) (x : DischargeState H)
    (u : DischargeAction) : ℝ :=
  M.stageCost x u + M.discount * ∑ x' : DischargeState H, M.transitionProb x u x' * J x'

/-- Definitional formula for `DischargeMDPModel.actionExpectedCost`. -/
lemma DischargeMDPModel.actionExpectedCost_def (J : DischargeState H → ℝ) (x : DischargeState H)
    (u : DischargeAction) :
    M.actionExpectedCost J x u =
      M.stageCost x u + M.discount * ∑ x' : DischargeState H, M.transitionProb x u x' * J x' := rfl

/-- Expected cost of taking the keep action $K$ at ICU state $i \in \{1, \dots, H\}$:
$g(i, K) + \alpha \sum_{j=1}^H P(j \mid i, K)\,J(\mathrm{icu}(j))$ (first branch of Equation
(5)). -/
def DischargeMDPModel.keepActionExpectedCost (J : DischargeState H → ℝ) (i : Fin H) : ℝ :=
  M.keepCost i + M.discount * ∑ j : Fin H, M.keepProb i j * J (.icu j)

/-- Definitional formula for `DischargeMDPModel.keepActionExpectedCost`. -/
lemma DischargeMDPModel.keepActionExpectedCost_def (J : DischargeState H → ℝ) (i : Fin H) :
    M.keepActionExpectedCost J i =
      M.keepCost i + M.discount * ∑ j : Fin H, M.keepProb i j * J (.icu j) := rfl

/-- Expected cost of taking the discharge action $D$ at ICU state $i \in \{1, \dots, H\}$:
$g(i, D) + \alpha (P(SD \mid i, D)\,J(SD) + P(UD \mid i, D)\,J(UD))$ (second branch of
Equation (5)). -/
def DischargeMDPModel.dischargeActionExpectedCost (J : DischargeState H → ℝ) (i : Fin H) : ℝ :=
  M.dischargeCost i + M.discount * (M.sdProb i * J .sd + M.udProb i * J .ud)

/-- Definitional formula for `DischargeMDPModel.dischargeActionExpectedCost`. -/
lemma DischargeMDPModel.dischargeActionExpectedCost_def (J : DischargeState H → ℝ) (i : Fin H) :
    M.dischargeActionExpectedCost J i =
      M.dischargeCost i + M.discount * (M.sdProb i * J .sd + M.udProb i * J .ud) := rfl

/-- At `icu i` under `.keep`, `actionExpectedCost` simplifies to `keepActionExpectedCost`. -/
@[simp, grind =]
lemma DischargeMDPModel.actionExpectedCost_icu_keep (J : DischargeState H → ℝ) (i : Fin H) :
    M.actionExpectedCost J (.icu i) .keep = M.keepActionExpectedCost J i := by
  simp [DischargeMDPModel.actionExpectedCost_def, DischargeMDPModel.keepActionExpectedCost_def,
    sum_dischargeState]

/-- At `icu i` under `.discharge`, `actionExpectedCost` simplifies to `dischargeActionExpectedCost`.
-/
@[simp, grind =]
lemma DischargeMDPModel.actionExpectedCost_icu_discharge (J : DischargeState H → ℝ) (i : Fin H) :
    M.actionExpectedCost J (.icu i) .discharge = M.dischargeActionExpectedCost J i := by
  simp [DischargeMDPModel.actionExpectedCost_def, DischargeMDPModel.dischargeActionExpectedCost_def,
    sum_dischargeState]

/-- At absorbing state `sd`, `actionExpectedCost` simplifies to $g(SD) + \alpha J(SD)$. -/
@[simp, grind =]
lemma DischargeMDPModel.actionExpectedCost_sd (J : DischargeState H → ℝ) (u : DischargeAction) :
    M.actionExpectedCost J .sd u = M.sdCost + M.discount * J .sd := by
  simp [DischargeMDPModel.actionExpectedCost_def]

/-- At absorbing state `ud`, `actionExpectedCost` simplifies to $g(UD) + \alpha J(UD)$. -/
@[simp, grind =]
lemma DischargeMDPModel.actionExpectedCost_ud (J : DischargeState H → ℝ) (u : DischargeAction) :
    M.actionExpectedCost J .ud u = M.udCost + M.discount * J .ud := by
  simp [DischargeMDPModel.actionExpectedCost_def]

/-- Dynamic programming Bellman operator $\mathcal{T}$ (Equation (4)):
$(\mathcal{T} J)(x) = \min_{u \in \mathcal{U}(x)} \mathbb{E}[g(x, u) + \alpha J(\tilde{x})]$. -/
noncomputable def DischargeMDPModel.bellmanOp (J : DischargeState H → ℝ) (x : DischargeState H) :
    ℝ :=
  (admissibleActions x).inf' (admissibleActions_nonempty x) (fun u ↦ M.actionExpectedCost J x u)

/-- Definitional formula for `DischargeMDPModel.bellmanOp`. -/
lemma DischargeMDPModel.bellmanOp_def (J : DischargeState H → ℝ) (x : DischargeState H) :
    M.bellmanOp J x =
      (admissibleActions x).inf' (admissibleActions_nonempty x)
        (fun u ↦ M.actionExpectedCost J x u) := rfl

/-- Exact bridge equating `M.bellmanOp` (Equation (4), minimizing over $u \in \mathcal{U}(x)$) with
`ProbabilityTheory.mdpBellmanValueOp M.icuTransitionKernel M.icuStageCost M.discount`. -/
theorem DischargeMDPModel.bellmanOp_eq_mdpBellmanValueOp (J : DischargeState H → ℝ) :
    M.bellmanOp J =
      ProbabilityTheory.mdpBellmanValueOp M.icuTransitionKernel M.icuStageCost M.discount J := by
  ext x
  rw [DischargeMDPModel.bellmanOp_def, ProbabilityTheory.mdpBellmanValueOp_apply]
  have hact : ∀ a : IcuAction,
      M.icuStageCost x a + M.discount * ∑ x', M.icuTransitionKernel x a x' * J x' =
        M.actionExpectedCost J x a.toDischargeAction := fun a ↦ by
    simp only [DischargeMDPModel.icuStageCost_def, M.icuTransitionKernel_eq_transitionProb,
      DischargeMDPModel.actionExpectedCost_def]
  simp_rw [hact]
  cases x with
  | icu i =>
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_
      exact Finset.inf'_le _ (toDischargeAction_mem_admissibleActions_icu i a)
    · refine Finset.le_inf' (admissibleActions_nonempty (.icu i)) _ fun u hu ↦ ?_
      obtain ⟨a, rfl⟩ := (mem_admissibleActions_icu_iff_exists_icuAction i u).mp hu
      exact Finset.inf'_le (fun b : IcuAction ↦ M.actionExpectedCost J (.icu i) b.toDischargeAction)
        (Finset.mem_univ a)
  | sd =>
    simp
  | ud =>
    simp

/-- **Equation (5)** for the Bellman operator $\mathcal{T}$ at any
ICU health state $x = \mathrm{icu}(i) \in \{1, \dots, H\}$:
$(\mathcal{T} J)(\mathrm{icu}(i)) = \min \{ g(i, K) + \alpha \sum_{j=1}^H P(j \mid i, K)\,J(j), \;
g(i, D) + \alpha (P(SD \mid i, D)\,J(SD) + P(UD \mid i, D)\,J(UD)) \}$. -/
@[simp, grind =]
theorem DischargeMDPModel.bellmanOp_icu (J : DischargeState H → ℝ) (i : Fin H) :
    M.bellmanOp J (.icu i) =
      min (M.keepActionExpectedCost J i) (M.dischargeActionExpectedCost J i) := by
  simp [DischargeMDPModel.bellmanOp_def]

/-- Evaluation of $\mathcal{T} J$ at absorbing state $SD$:
$(\mathcal{T} J)(SD) = g(SD) + \alpha J(SD)$. -/
@[simp, grind =]
theorem DischargeMDPModel.bellmanOp_sd (J : DischargeState H → ℝ) :
    M.bellmanOp J .sd = M.sdCost + M.discount * J .sd := by
  simp [DischargeMDPModel.bellmanOp_def]

/-- Evaluation of $\mathcal{T} J$ at absorbing state $UD$:
$(\mathcal{T} J)(UD) = g(UD) + \alpha J(UD)$. -/
@[simp, grind =]
theorem DischargeMDPModel.bellmanOp_ud (J : DischargeState H → ℝ) :
    M.bellmanOp J .ud = M.udCost + M.discount * J .ud := by
  simp [DischargeMDPModel.bellmanOp_def]

/-- The Bellman operator $\mathcal{T}$ is an $\alpha$-contraction on $\mathcal{S} \to \mathbb{R}$
under the supremum metric. -/
theorem DischargeMDPModel.contractingWith_bellmanOp :
    ContractingWith ⟨M.discount, M.discount_nonneg⟩ M.bellmanOp := by
  have hEq : M.bellmanOp =
      ProbabilityTheory.mdpBellmanValueOp M.icuTransitionKernel M.icuStageCost M.discount :=
    funext M.bellmanOp_eq_mdpBellmanValueOp
  rw [hEq]
  exact ProbabilityTheory.contractingWith_mdpBellmanValueOp
    M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one

/-- **Proposition 1, Part 1**: the optimal cost function $J^*$ satisfies
Bellman's optimality equation $J^* = \mathcal{T} J^*$. -/
theorem DischargeMDPModel.bellmanOp_optimalCost :
    M.bellmanOp M.optimalCost = M.optimalCost := by
  rw [M.bellmanOp_eq_mdpBellmanValueOp]
  exact ProbabilityTheory.mdpBellmanValueOp_mdpOptimalValue
    M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one

/-- **Proposition 1, Part 2**: $J^*$ is the unique solution to Bellman's
optimality equation $J = \mathcal{T} J$. -/
theorem DischargeMDPModel.eq_optimalCost_of_bellmanOp_fixedPt {J : DischargeState H → ℝ}
    (hJ : M.bellmanOp J = J) :
    J = M.optimalCost := by
  rw [M.bellmanOp_eq_mdpBellmanValueOp] at hJ
  exact ProbabilityTheory.eq_mdpOptimalValue_of_fixedPt
    M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one
    hJ

/-- **Bellman's optimality equation for ICU health states (Equation (5))**: for every $i \in
\{1, \dots, H\}$,
$J^*(\mathrm{icu}(i)) = \min \{ g(i, K) + \alpha \sum_{j=1}^H P(j \mid i, K)\,J^*(\mathrm{icu}(j)),
\; g(i, D) + \alpha (P(SD \mid i, D)\,J^*(SD) + P(UD \mid i, D)\,J^*(UD)) \}$. -/
theorem DischargeMDPModel.optimalCost_icu (i : Fin H) :
    M.optimalCost (.icu i) =
      min (M.keepActionExpectedCost M.optimalCost i)
        (M.dischargeActionExpectedCost M.optimalCost i) := by
  rw [← congr_fun M.bellmanOp_optimalCost (.icu i), M.bellmanOp_icu]

/-- **Bellman's equation for absorbing state $SD$ (Equation (6))**: $J^*(SD) = \frac{g(SD)}{1 -
\alpha}$. -/
@[simp, grind =]
theorem DischargeMDPModel.optimalCost_sd :
    M.optimalCost .sd = M.sdCost / (1 - M.discount) := by
  have hfp := congr_fun M.bellmanOp_optimalCost .sd
  rw [M.bellmanOp_sd] at hfp
  rw [eq_div_iff M.one_sub_discount_ne_zero]
  linarith

/-- **Bellman's equation for absorbing state $UD$ (Equation (6))**: $J^*(UD) = \frac{g(UD)}{1 -
\alpha}$. -/
@[simp, grind =]
theorem DischargeMDPModel.optimalCost_ud :
    M.optimalCost .ud = M.udCost / (1 - M.discount) := by
  have hfp := congr_fun M.bellmanOp_optimalCost .ud
  rw [M.bellmanOp_ud] at hfp
  rw [eq_div_iff M.one_sub_discount_ne_zero]
  linarith

/-- Stationary policy Bellman operator $\mathcal{T}_\mu$ (Equation (7), Section 5.1):
$(\mathcal{T}_\mu J)(x) = \mathbb{E}[g(x, \mu(x)) + \alpha J(\tilde{x})]$. -/
def DischargeMDPModel.policyBellmanOp (d : Fin H → IcuAction) (J : DischargeState H → ℝ)
    (x : DischargeState H) : ℝ :=
  M.actionExpectedCost J x (extendIcuPolicy d x)

/-- Definitional formula for `DischargeMDPModel.policyBellmanOp`. -/
lemma DischargeMDPModel.policyBellmanOp_def (d : Fin H → IcuAction) (J : DischargeState H → ℝ)
    (x : DischargeState H) :
    M.policyBellmanOp d J x = M.actionExpectedCost J x (extendIcuPolicy d x) := rfl

/-- Exact bridge equating `M.policyBellmanOp d` with `ProbabilityTheory.mdpPolicyBellmanOp`. -/
theorem DischargeMDPModel.policyBellmanOp_eq_mdpPolicyBellmanOp
    (d : Fin H → IcuAction) (J : DischargeState H → ℝ) :
    M.policyBellmanOp d J =
      ProbabilityTheory.mdpPolicyBellmanOp M.icuTransitionKernel M.icuStageCost M.discount
        (ProbabilityTheory.deterministicPolicyMatrix (liftIcuDecisionRule d)) J := by
  ext x
  rw [DischargeMDPModel.policyBellmanOp_def, ProbabilityTheory.mdpPolicyBellmanOp_apply]
  change M.actionExpectedCost J x (extendIcuPolicy d x) =
    M.policyStageCostVec d x + M.discount * ∑ x', M.policyTransitionMatrix d x x' * J x'
  simp [DischargeMDPModel.actionExpectedCost_def]

/-- Pointwise bound $\mathcal{T} J \le \mathcal{T}_d J$ for every policy $d$ and function $J$. -/
theorem DischargeMDPModel.bellmanOp_le_policyBellmanOp (d : Fin H → IcuAction)
    (J : DischargeState H → ℝ) (x : DischargeState H) :
    M.bellmanOp J x ≤ M.policyBellmanOp d J x :=
  Finset.inf'_le (fun u ↦ M.actionExpectedCost J x u)
    (isAdmissibleStationaryPolicy_extendIcuPolicy d x)

/-- **Equation (7) fixed-point identity (Section 5.1)**: for every stationary policy $d$, the
associated cost function satisfies $J_d = \mathcal{T}_d J_d$. -/
theorem DischargeMDPModel.policyBellmanOp_policyCost (d : Fin H → IcuAction) :
    M.policyBellmanOp d (M.policyCost d) = M.policyCost d := by
  rw [M.policyBellmanOp_eq_mdpPolicyBellmanOp]
  exact ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue
    M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix (liftIcuDecisionRule d))

/-- Uniqueness of the policy evaluation fixed point: any $J$ satisfying $\mathcal{T}_d J = J$
equals $J_d$. -/
theorem DischargeMDPModel.eq_policyCost_of_policyBellmanOp_fixedPt (d : Fin H → IcuAction)
    {J : DischargeState H → ℝ} (hJ : M.policyBellmanOp d J = J) :
    J = M.policyCost d := by
  rw [M.policyBellmanOp_eq_mdpPolicyBellmanOp] at hJ
  exact ProbabilityTheory.eq_mdpPolicyValue_of_fixedPt
    M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix (liftIcuDecisionRule d)) hJ

/-- For every stationary policy $d$, $J_d(SD) = \frac{g(SD)}{1 - \alpha}$ (Equation (6)). -/
@[simp, grind =]
theorem DischargeMDPModel.policyCost_sd (d : Fin H → IcuAction) :
    M.policyCost d .sd = M.sdCost / (1 - M.discount) := by
  have hfp := congr_fun (M.policyBellmanOp_policyCost d) .sd
  simp only [DischargeMDPModel.policyBellmanOp_def, extendIcuPolicy_sd,
    M.actionExpectedCost_sd] at hfp
  rw [eq_div_iff M.one_sub_discount_ne_zero]
  linarith

/-- For every stationary policy $d$, $J_d(UD) = \frac{g(UD)}{1 - \alpha}$ (Equation (6)). -/
@[simp, grind =]
theorem DischargeMDPModel.policyCost_ud (d : Fin H → IcuAction) :
    M.policyCost d .ud = M.udCost / (1 - M.discount) := by
  have hfp := congr_fun (M.policyBellmanOp_policyCost d) .ud
  simp only [DischargeMDPModel.policyBellmanOp_def, extendIcuPolicy_ud,
    M.actionExpectedCost_ud] at hfp
  rw [eq_div_iff M.one_sub_discount_ne_zero]
  linarith

/-- Closed-form discharge branch formula: for any value vector $J$ satisfying Equation (6) at
$SD$ and $UD$, the expected cost of discharging at ICU state $i$ is
$g(i, D) + \frac{\alpha}{1 - \alpha}\bigl(P(SD \mid i, D)\,g(SD) + P(UD \mid i, D)\,g(UD)\bigr)$.
-/
theorem DischargeMDPModel.dischargeActionExpectedCost_optimalCost (i : Fin H) :
    M.dischargeActionExpectedCost M.optimalCost i =
      M.dischargeCost i +
        (M.discount / (1 - M.discount)) * (M.sdProb i * M.sdCost + M.udProb i * M.udCost) := by
  rw [DischargeMDPModel.dischargeActionExpectedCost_def, M.optimalCost_sd, M.optimalCost_ud]
  ring

end BellmanEquations

/-! ### 3. Policy Optimality Characterization (Proposition 2) and Existence (Theorem 1) -/

section OptimalityAndExistence

/-- A deterministic stationary ICU discharge policy $d : \mathrm{Fin}\,H \to \mathrm{IcuAction}$ is
optimal if its infinite-horizon expected discounted cost achieves $J^*$ at every state
$x \in \mathcal{S}$ (Section 5.1). -/
def DischargeMDPModel.IsOptimalStationaryPolicy (d : Fin H → IcuAction) : Prop :=
  M.policyCost d = M.optimalCost

/-- Definitional formula for `DischargeMDPModel.IsOptimalStationaryPolicy`. -/
lemma DischargeMDPModel.isOptimalStationaryPolicy_def (d : Fin H → IcuAction) :
    M.IsOptimalStationaryPolicy d = (M.policyCost d = M.optimalCost) := rfl

/-- Characterization of `IsOptimalStationaryPolicy` as universal cost minimization over all
nonstationary Markov strategies $\sigma$. -/
theorem DischargeMDPModel.isOptimalStationaryPolicy_iff_forall_le_strategyCost
    (d : Fin H → IcuAction) :
    M.IsOptimalStationaryPolicy d ↔
      ∀ (σ : ℕ → Matrix (DischargeState H) IcuAction ℝ),
        ProbabilityTheory.IsMarkovStrategy σ → ∀ x : DischargeState H,
          M.policyCost d x ≤ M.strategyCost σ x := by
  rw [DischargeMDPModel.IsOptimalStationaryPolicy, funext_iff]
  constructor
  · intro h σ hσ x
    rw [h x]
    exact M.optimalCost_le_strategyCost hσ x
  · intro h x
    refine le_antisymm ?_ (M.optimalCost_le_policyCost d x)
    rw [M.optimalCost_eq_sInf_strategyCost x]
    exact le_csInf
      (ProbabilityTheory.nonempty_image_mdpStrategyValue M.icuTransitionKernel M.icuStageCost
        M.discount x)
      fun _ ⟨σ, hσ, hEq⟩ ↦ hEq ▸ h σ hσ x

/-- **Proposition 2**: a stationary policy $d$ is optimal if and only if
$d(x)$ attains the minimum in Bellman's optimality equation $J^* = \mathcal{T} J^*$ for each
$x \in \mathcal{S}$, i.e., $\mathcal{T} J^* = \mathcal{T}_d J^*$. -/
theorem DischargeMDPModel.isOptimalStationaryPolicy_iff_bellmanOp_eq
    (d : Fin H → IcuAction) :
    M.IsOptimalStationaryPolicy d ↔
      M.bellmanOp M.optimalCost = M.policyBellmanOp d M.optimalCost := by
  rw [DischargeMDPModel.IsOptimalStationaryPolicy]
  constructor
  · intro hd
    rw [M.bellmanOp_optimalCost, ← hd, M.policyBellmanOp_policyCost]
  · intro hbell
    have hfp : M.policyBellmanOp d M.optimalCost = M.optimalCost := by
      rw [← hbell, M.bellmanOp_optimalCost]
    exact (M.eq_policyCost_of_policyBellmanOp_fixedPt d hfp).symm

/-- Canonical optimal deterministic stationary discharge policy $\mu_{OP} : \mathrm{Fin}\,H \to
\mathrm{IcuAction}$, selecting `.discharge` at ICU state $i$ whenever the discharge branch attains
the minimum in Equation (5) and `.keep` otherwise. -/
noncomputable def DischargeMDPModel.optimalDischargePolicy (i : Fin H) : IcuAction :=
  if M.dischargeActionExpectedCost M.optimalCost i ≤ M.keepActionExpectedCost M.optimalCost i then
    .discharge
  else
    .keep

/-- Definitional formula for `DischargeMDPModel.optimalDischargePolicy`. -/
lemma DischargeMDPModel.optimalDischargePolicy_def (i : Fin H) :
    M.optimalDischargePolicy i =
      if M.dischargeActionExpectedCost M.optimalCost i ≤
          M.keepActionExpectedCost M.optimalCost i then
        .discharge
      else
        .keep := rfl

/-- `M.optimalDischargePolicy` attains the Bellman optimality minimum
$\mathcal{T} J^* = \mathcal{T}_{\mu_{OP}} J^*$. -/
theorem DischargeMDPModel.bellmanOp_eq_policyBellmanOp_optimalDischargePolicy :
    M.bellmanOp M.optimalCost = M.policyBellmanOp M.optimalDischargePolicy M.optimalCost := by
  ext x
  cases x with
  | icu i =>
    rw [M.bellmanOp_icu, DischargeMDPModel.policyBellmanOp_def, extendIcuPolicy_icu,
      DischargeMDPModel.optimalDischargePolicy_def]
    split_ifs with hle
    · rw [IcuAction.toDischargeAction_discharge, M.actionExpectedCost_icu_discharge,
        min_eq_right hle]
    · push Not at hle
      rw [IcuAction.toDischargeAction_keep, M.actionExpectedCost_icu_keep, min_eq_left hle.le]
  | sd =>
    simp [DischargeMDPModel.policyBellmanOp_def]
  | ud =>
    simp [DischargeMDPModel.policyBellmanOp_def]

/-- `M.optimalDischargePolicy` is an optimal stationary policy ($J_{\mu_{OP}} = J^*$). -/
theorem DischargeMDPModel.isOptimalStationaryPolicy_optimalDischargePolicy :
    M.IsOptimalStationaryPolicy M.optimalDischargePolicy :=
  (M.isOptimalStationaryPolicy_iff_bellmanOp_eq M.optimalDischargePolicy).mpr
    M.bellmanOp_eq_policyBellmanOp_optimalDischargePolicy

/-- **Theorem 1**: because $\mathcal{S}$ is discrete and finite and
$\mathcal{U}(x)$ is finite and nonempty for each $x \in \mathcal{S}$, there exists an optimal
deterministic stationary policy $d^*$ solving Bellman's optimality equation
$J^* = \mathcal{T} J^* = \mathcal{T}_{d^*} J^*$. -/
theorem DischargeMDPModel.exists_isOptimalStationaryPolicy :
    ∃ d : Fin H → IcuAction,
      M.IsOptimalStationaryPolicy d ∧
        M.policyBellmanOp d M.optimalCost = M.optimalCost :=
  ⟨M.optimalDischargePolicy, M.isOptimalStationaryPolicy_optimalDischargePolicy,
    M.bellmanOp_eq_policyBellmanOp_optimalDischargePolicy.symm.trans M.bellmanOp_optimalCost⟩

end OptimalityAndExistence

/-! ### 4. Policy Iteration Algorithm (Section 5.2, Algorithm 1) -/

section PolicyIteration

/-- **Algorithm 1 Policy Evaluation Linear System (`\label{alg:policy_iter}`, line 470)**:
for every stationary policy $d$, the value vector $J_d$ satisfies the linear system
$(I - \alpha P_d) J_d = g_d$. -/
theorem DischargeMDPModel.one_sub_smul_policyTransitionMatrix_mulVec
    (d : Fin H → IcuAction) :
    (1 - M.discount • M.policyTransitionMatrix d) *ᵥ M.policyCost d = M.policyStageCostVec d := by
  ext x
  have hfp := congr_fun (M.policyBellmanOp_policyCost d) x
  rw [M.policyBellmanOp_eq_mdpPolicyBellmanOp, ProbabilityTheory.mdpPolicyBellmanOp_apply] at hfp
  change M.policyStageCostVec d x + M.discount * ∑ x', M.policyTransitionMatrix d x x' *
      M.policyCost d x' = M.policyCost d x at hfp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  linarith

/-- **Algorithm 1 Policy Evaluation Matrix Resolvent (`\label{alg:policy_iter}`, line 470)**:
$J_d = (I - \alpha P_d)^{-1} g_d$. -/
theorem DischargeMDPModel.policyCost_eq_inv_one_sub_smul_mulVec (d : Fin H → IcuAction) :
    M.policyCost d = (1 - M.discount • M.policyTransitionMatrix d)⁻¹ *ᵥ M.policyStageCostVec d := by
  have hc : M.policyStageCostVec d = fun s ↦ M.icuStageCost s (liftIcuDecisionRule d s) := by
    ext s
    exact ProbabilityTheory.mdpPolicyCost_deterministicPolicyMatrix M.icuStageCost
      (liftIcuDecisionRule d) s
  rw [hc]
  exact ProbabilityTheory.mdpPolicyValue_deterministic_eq_inv_mulVec
    M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one
    (liftIcuDecisionRule d)

/-- Uniqueness of solutions to the Algorithm 1 policy evaluation linear system
$(I - \alpha P_d) J = g_d$. -/
theorem DischargeMDPModel.eq_policyCost_of_linear_system (d : Fin H → IcuAction)
    {J : DischargeState H → ℝ}
    (hJ : (1 - M.discount • M.policyTransitionMatrix d) *ᵥ J = M.policyStageCostVec d) :
    J = M.policyCost d := by
  refine M.eq_policyCost_of_policyBellmanOp_fixedPt d ?_
  ext x
  have hx := congr_fun hJ x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct] at hx
  rw [M.policyBellmanOp_eq_mdpPolicyBellmanOp, ProbabilityTheory.mdpPolicyBellmanOp_apply]
  change M.policyStageCostVec d x + M.discount * ∑ x', M.policyTransitionMatrix d x x' * J x' = J x
  linarith

/-- **Algorithm 1 Policy Improvement Step (`\label{alg:policy_iter}`, line 471)**:
given current policy $\mu^k = d$ with value function $J_d$, compute $\mu^{k+1}$ achieving
$\mathcal{T}_{\mu^{k+1}} J_d = \mathcal{T} J_d$ (retaining $d(i)$ on ties). -/
noncomputable def DischargeMDPModel.policyImprovementStep (d : Fin H → IcuAction) (i : Fin H) :
    IcuAction :=
  if M.dischargeActionExpectedCost (M.policyCost d) i <
      M.keepActionExpectedCost (M.policyCost d) i then
    .discharge
  else if M.keepActionExpectedCost (M.policyCost d) i <
      M.dischargeActionExpectedCost (M.policyCost d) i then
    .keep
  else
    d i

/-- **Algorithm 1 Policy Improvement Identity (`\label{alg:policy_iter}`, line 471)**:
$\mathcal{T}_{\mu^{k+1}} J_{\mu^k} = \mathcal{T} J_{\mu^k}$. -/
theorem DischargeMDPModel.policyBellmanOp_policyImprovementStep_eq_bellmanOp
    (d : Fin H → IcuAction) :
    M.policyBellmanOp (M.policyImprovementStep d) (M.policyCost d) =
      M.bellmanOp (M.policyCost d) := by
  ext x
  cases x with
  | icu i =>
    rw [M.bellmanOp_icu, DischargeMDPModel.policyBellmanOp_def, extendIcuPolicy_icu,
      DischargeMDPModel.policyImprovementStep]
    split_ifs with h1 h2
    · rw [IcuAction.toDischargeAction_discharge, M.actionExpectedCost_icu_discharge,
        min_eq_right h1.le]
    · rw [IcuAction.toDischargeAction_keep, M.actionExpectedCost_icu_keep, min_eq_left h2.le]
    · push Not at h1 h2
      have hEq : M.keepActionExpectedCost (M.policyCost d) i =
          M.dischargeActionExpectedCost (M.policyCost d) i := le_antisymm h1 h2
      cases d i <;> simp [hEq]
  | sd =>
    simp [DischargeMDPModel.policyBellmanOp_def]
  | ud =>
    simp [DischargeMDPModel.policyBellmanOp_def]

/-- For every policy $d$, $\mathcal{T} J_d \le J_d$ pointwise on $\mathcal{S}$. -/
theorem DischargeMDPModel.bellmanOp_policyCost_le_policyCost (d : Fin H → IcuAction)
    (x : DischargeState H) :
    M.bellmanOp (M.policyCost d) x ≤ M.policyCost d x := by
  calc
    M.bellmanOp (M.policyCost d) x ≤ M.policyBellmanOp d (M.policyCost d) x :=
      M.bellmanOp_le_policyBellmanOp d (M.policyCost d) x
    _ = M.policyCost d x := congr_fun (M.policyBellmanOp_policyCost d) x

/-- Monotonicity of the stationary policy Bellman operator $\mathcal{T}_d$. -/
theorem DischargeMDPModel.policyBellmanOp_mono (d : Fin H → IcuAction)
    {J₁ J₂ : DischargeState H → ℝ} (hJ : J₁ ≤ J₂) :
    M.policyBellmanOp d J₁ ≤ M.policyBellmanOp d J₂ := by
  intro x
  rw [DischargeMDPModel.policyBellmanOp_def, DischargeMDPModel.policyBellmanOp_def,
    DischargeMDPModel.actionExpectedCost_def, DischargeMDPModel.actionExpectedCost_def]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ M.discount_nonneg)
  exact Finset.sum_le_sum fun x' _ ↦
    mul_le_mul_of_nonneg_left (hJ x') (M.transitionProb_nonneg x _ x')

/-- Sub-solution comparison for $\mathcal{T}_d$: if $\mathcal{T}_d J \le J$, then $J_d \le J$. -/
theorem DischargeMDPModel.policyCost_le_of_policyBellmanOp_le (d : Fin H → IcuAction)
    {J : DischargeState H → ℝ} (hJ : M.policyBellmanOp d J ≤ J) :
    M.policyCost d ≤ J := by
  have hcontr := ProbabilityTheory.contractingWith_mdpPolicyBellmanOp
    M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one
    (ProbabilityTheory.isStochasticMatrix_deterministicPolicyMatrix (liftIcuDecisionRule d))
  have hEq : M.policyBellmanOp d =
      ProbabilityTheory.mdpPolicyBellmanOp M.icuTransitionKernel M.icuStageCost M.discount
        (ProbabilityTheory.deterministicPolicyMatrix (liftIcuDecisionRule d)) :=
    funext (M.policyBellmanOp_eq_mdpPolicyBellmanOp d)
  have hiter : ∀ n : ℕ, (M.policyBellmanOp d)^[n] J ≤ J := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (M.policyBellmanOp_mono d ih).trans hJ
  have hfp' : ProbabilityTheory.mdpPolicyBellmanOp M.icuTransitionKernel M.icuStageCost M.discount
      (ProbabilityTheory.deterministicPolicyMatrix (liftIcuDecisionRule d)) (M.policyCost d) =
        M.policyCost d := by
    rw [← hEq]
    exact M.policyBellmanOp_policyCost d
  have htend : Tendsto (fun n : ℕ ↦ (M.policyBellmanOp d)^[n] J) atTop (𝓝 (M.policyCost d)) := by
    rw [hcontr.fixedPoint_unique hfp', hEq]
    exact hcontr.tendsto_iterate_fixedPoint J
  intro x
  exact le_of_tendsto' (((continuous_apply x).tendsto _).comp htend) fun n ↦ hiter n x

/-- **Howard's Policy Improvement Theorem**: the improved policy $\mu^{k+1}$ satisfies
$J_{\mu^{k+1}}(x) \le (\mathcal{T} J_{\mu^k})(x) \le J_{\mu^k}(x)$ at every state
$x \in \mathcal{S}$. -/
theorem DischargeMDPModel.policyCost_policyImprovementStep_le_bellmanOp
    (d : Fin H → IcuAction) (x : DischargeState H) :
    M.policyCost (M.policyImprovementStep d) x ≤ M.bellmanOp (M.policyCost d) x := by
  let d' := M.policyImprovementStep d
  have hstep : M.policyBellmanOp d' (M.policyCost d) ≤ M.policyCost d := by
    rw [M.policyBellmanOp_policyImprovementStep_eq_bellmanOp d]
    exact M.bellmanOp_policyCost_le_policyCost d
  have hle : M.policyCost d' ≤ M.policyCost d :=
    M.policyCost_le_of_policyBellmanOp_le d' hstep
  have hmono := M.policyBellmanOp_mono d' hle x
  rw [M.policyBellmanOp_policyCost d',
    M.policyBellmanOp_policyImprovementStep_eq_bellmanOp d] at hmono
  exact hmono

/-- Monotone decrease of policy cost across policy iteration:
$J_{\mathrm{improve}(d)}(x) \le J_d(x)$ for all $x \in \mathcal{S}$. -/
theorem DischargeMDPModel.policyCost_policyImprovementStep_le
    (d : Fin H → IcuAction) (x : DischargeState H) :
    M.policyCost (M.policyImprovementStep d) x ≤ M.policyCost d x :=
  (M.policyCost_policyImprovementStep_le_bellmanOp d x).trans
    (M.bellmanOp_policyCost_le_policyCost d x)

/-- **Algorithm 1 Stopping Criterion (`\label{alg:policy_iter}`, lines 472–474)**:
a stationary policy $d$ satisfies the stopping condition $J_d = \mathcal{T} J_d$ if and only if $d$
is optimal ($J_d = J^*$). -/
theorem DischargeMDPModel.policyCost_eq_bellmanOp_iff_isOptimalStationaryPolicy
    (d : Fin H → IcuAction) :
    M.policyCost d = M.bellmanOp (M.policyCost d) ↔ M.IsOptimalStationaryPolicy d := by
  rw [DischargeMDPModel.IsOptimalStationaryPolicy]
  constructor
  · intro h
    exact M.eq_optimalCost_of_bellmanOp_fixedPt h.symm
  · intro h
    rw [h, M.bellmanOp_optimalCost]

/-- If $J_d \ne \mathcal{T} J_d$ (so Algorithm 1 does not terminate at $d$), then the improved
policy $\mu' = \mathrm{policyImprovementStep}\,M\,d$ has strictly smaller total cost
$\sum_{x \in \mathcal{S}} J_{\mu'}(x) < \sum_{x \in \mathcal{S}} J_d(x)$. -/
theorem DischargeMDPModel.sum_policyCost_policyImprovementStep_lt_of_ne
    {d : Fin H → IcuAction} (hne : M.policyCost d ≠ M.bellmanOp (M.policyCost d)) :
    ∑ x : DischargeState H, M.policyCost (M.policyImprovementStep d) x <
      ∑ x : DischargeState H, M.policyCost d x := by
  have hex : ∃ x : DischargeState H, M.bellmanOp (M.policyCost d) x < M.policyCost d x := by
    by_contra hnot
    push Not at hnot
    apply hne
    ext x
    exact le_antisymm (hnot x) (M.bellmanOp_policyCost_le_policyCost d x)
  obtain ⟨x₀, hx₀⟩ := hex
  refine Finset.sum_lt_sum (fun x _ ↦ M.policyCost_policyImprovementStep_le d x)
    ⟨x₀, Finset.mem_univ x₀, ?_⟩
  exact (M.policyCost_policyImprovementStep_le_bellmanOp d x₀).trans_lt hx₀

/-- **Algorithm 1 Policy Iteration Sequence**:
$\mu^0 = d_0$ and $\mu^{k+1} = \mathrm{policyImprovementStep}\,M\,\mu^k$. -/
noncomputable def DischargeMDPModel.policyIterationSeq (M : DischargeMDPModel H)
    (d₀ : Fin H → IcuAction) : ℕ → Fin H → IcuAction
  | 0 => d₀
  | k + 1 => M.policyImprovementStep (DischargeMDPModel.policyIterationSeq M d₀ k)

/-- Initial iterate $\mu^0 = d_0$ of policy iteration. -/
@[simp, grind =]
lemma DischargeMDPModel.policyIterationSeq_zero (d₀ : Fin H → IcuAction) :
    M.policyIterationSeq d₀ 0 = d₀ := rfl

/-- Recursive step $\mu^{k+1} = \mathrm{policyImprovementStep}\,M\,\mu^k$ of policy iteration. -/
@[simp, grind =]
lemma DischargeMDPModel.policyIterationSeq_succ (d₀ : Fin H → IcuAction) (k : ℕ) :
    M.policyIterationSeq d₀ (k + 1) = M.policyImprovementStep (M.policyIterationSeq d₀ k) := rfl

/-- Pointwise antitonicity of the policy iteration value sequence:
for all $k_1 \le k_2$ and $x \in \mathcal{S}$, $J_{\mu^{k_2}}(x) \le J_{\mu^{k_1}}(x)$. -/
theorem DischargeMDPModel.policyCost_policyIterationSeq_antitone (d₀ : Fin H → IcuAction)
    (x : DischargeState H) :
    Antitone (fun k : ℕ ↦ M.policyCost (M.policyIterationSeq d₀ k) x) :=
  antitone_nat_of_succ_le fun k ↦
    M.policyCost_policyImprovementStep_le (M.policyIterationSeq d₀ k) x

/-- Once Algorithm 1 reaches $J_{\mu^k} = \mathcal{T} J_{\mu^k}$, the policy sequence stabilizes
($\mu^{k+1} = \mu^k$). -/
theorem DischargeMDPModel.policyImprovementStep_eq_self_of_policyCost_eq_bellmanOp
    {d : Fin H → IcuAction} (h : M.policyCost d = M.bellmanOp (M.policyCost d)) :
    M.policyImprovementStep d = d := by
  ext i
  have hi := congr_fun h (.icu i)
  rw [M.bellmanOp_icu] at hi
  rw [DischargeMDPModel.policyImprovementStep]
  have hd_eq : M.policyCost d (.icu i) =
      M.actionExpectedCost (M.policyCost d) (.icu i) (d i).toDischargeAction := by
    rw [← congr_fun (M.policyBellmanOp_policyCost d) (.icu i),
      DischargeMDPModel.policyBellmanOp_def, extendIcuPolicy_icu]
  cases hd : d i
  · rw [hd, IcuAction.toDischargeAction_keep, M.actionExpectedCost_icu_keep] at hd_eq
    have hle : M.keepActionExpectedCost (M.policyCost d) i ≤
        M.dischargeActionExpectedCost (M.policyCost d) i := by
      have hmin : min (M.keepActionExpectedCost (M.policyCost d) i)
          (M.dischargeActionExpectedCost (M.policyCost d) i) ≤
            M.dischargeActionExpectedCost (M.policyCost d) i := min_le_right _ _
      linarith
    split_ifs with h1 h2
    · exfalso; linarith
    · rfl
    · rfl
  · rw [hd, IcuAction.toDischargeAction_discharge, M.actionExpectedCost_icu_discharge] at hd_eq
    have hle : M.dischargeActionExpectedCost (M.policyCost d) i ≤
        M.keepActionExpectedCost (M.policyCost d) i := by
      have hmin : min (M.keepActionExpectedCost (M.policyCost d) i)
          (M.dischargeActionExpectedCost (M.policyCost d) i) ≤
            M.keepActionExpectedCost (M.policyCost d) i := min_le_left _ _
      linarith
    split_ifs with h1 h2
    · rfl
    · exfalso; linarith
    · rfl

/-- **Finite Termination and Correctness of Policy Iteration (Section 5.2, Algorithm 1)**: for
any initial policy guess $d_0 : \mathrm{Fin}\,H \to
\mathrm{IcuAction}$, Algorithm 1 terminates at an iteration $k < 2^H$ where
$J_{\mu^k} = \mathcal{T} J_{\mu^k}$ and $\mu^k$ is an optimal stationary discharge policy. -/
theorem DischargeMDPModel.exists_policyIterationSeq_terminates (d₀ : Fin H → IcuAction) :
    ∃ k < 2 ^ H,
      M.policyCost (M.policyIterationSeq d₀ k) =
        M.bellmanOp (M.policyCost (M.policyIterationSeq d₀ k)) ∧
      M.IsOptimalStationaryPolicy (M.policyIterationSeq d₀ k) := by
  by_contra hnot
  push Not at hnot
  have hstep_lt : ∀ k < 2 ^ H,
      ∑ x : DischargeState H, M.policyCost (M.policyIterationSeq d₀ (k + 1)) x <
        ∑ x : DischargeState H, M.policyCost (M.policyIterationSeq d₀ k) x := by
    intro k hk
    have hne : M.policyCost (M.policyIterationSeq d₀ k) ≠
        M.bellmanOp (M.policyCost (M.policyIterationSeq d₀ k)) := by
      intro hEq
      exact hnot k hk hEq ((M.policyCost_eq_bellmanOp_iff_isOptimalStationaryPolicy _).mp hEq)
    exact M.sum_policyCost_policyImprovementStep_lt_of_ne hne
  have hlt_add : ∀ d a : ℕ, 0 < d → a + d ≤ 2 ^ H →
      ∑ x : DischargeState H, M.policyCost (M.policyIterationSeq d₀ (a + d)) x <
        ∑ x : DischargeState H, M.policyCost (M.policyIterationSeq d₀ a) x := by
    intro d
    induction d with
    | zero => intro _ hd; exact (lt_irrefl 0 hd).elim
    | succ d ih =>
      intro a _ had
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
      · simpa using hstep_lt a (by omega)
      · calc
          ∑ x : DischargeState H, M.policyCost (M.policyIterationSeq d₀ (a + (d + 1))) x =
              ∑ x : DischargeState H, M.policyCost (M.policyIterationSeq d₀ ((a + d) + 1)) x := by
            rw [Nat.add_assoc]
          _ < ∑ x : DischargeState H, M.policyCost (M.policyIterationSeq d₀ (a + d)) x :=
            hstep_lt (a + d) (by omega)
          _ < ∑ x : DischargeState H, M.policyCost (M.policyIterationSeq d₀ a) x :=
            ih a hd_pos (by omega)
  let f : Fin (2 ^ H + 1) → ℝ :=
    fun j ↦ ∑ x : DischargeState H, M.policyCost (M.policyIterationSeq d₀ j.1) x
  have hf_strictAnti : StrictAnti f := by
    intro j₁ j₂ hj
    have hd : j₁.1 + (j₂.1 - j₁.1) = j₂.1 := Nat.add_sub_of_le hj.le
    simpa [f, hd] using hlt_add (j₂.1 - j₁.1) j₁.1 (Nat.sub_pos_of_lt hj) (by omega)
  let g : Fin (2 ^ H + 1) → (Fin H → IcuAction) :=
    fun j ↦ M.policyIterationSeq d₀ j.1
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ hj
    have hfj : f j₁ = f j₂ := congr_arg (fun d ↦ ∑ x : DischargeState H, M.policyCost d x) hj
    exact hf_strictAnti.injective hfj
  have hcard_le := Fintype.card_le_of_injective g hg_inj
  rw [Fintype.card_fin, Fintype.card_fun, card_icuAction, Fintype.card_fin] at hcard_le
  omega

end PolicyIteration

end Papers.arxiv_2112_09315
