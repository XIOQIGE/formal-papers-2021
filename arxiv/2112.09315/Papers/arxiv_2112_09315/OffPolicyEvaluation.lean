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

public import PaperLib.Statistics.Classification.RocAuc
public import PaperLib.Statistics.Resampling.Bootstrap
public import Papers.arxiv_2112_09315.BellmanPolicyIteration

/-!
# Off-Policy Evaluation, Random Benchmark Policies, Parametric Trade-Offs, and Interpretability

This module formalizes Sections 5.3, 5.4, and 6 of Fernando Lejarza, Jacob Calvert, Misty M
Attwood, Daniel Evans, and Qingqing Mao, *"Optimal discharge of patients from intensive care via a
data-driven policy learning framework"* (`arXiv:2112.09315v1`):

1. **Model-based off-policy evaluation and bootstrap confidence bounds (Section 5.3, Algorithm
2)**: discounted
   cost of a finite state-action trajectory $\mathcal{H} = ((x_0, u_0), \dots, (x_{L-1}, u_{L-1}))$
   (`trajectoryDiscountedCost`), test-set empirical mean policy cost (`datasetMeanCost`), bootstrap
   resample estimator $\hat{J}^j = \frac{1}{n} \sum_{l=1}^n g(\mathcal{H}_l^j)$
   (`bootstrapResampleCost`), exact bootstrap unbiasedness and conditional variance under
   `ProbabilityTheory.bootstrapSampleLaw` (`integral_bootstrapResampleCost_eq_datasetMeanCost`,
   `variance_bootstrapResampleCost`), and worst-case confidence interval separation when the 95%
   upper bound of $\mu_{OP}$ lies below the 95% lower bound of $\mu_{CP}$
   (`strict_dominance_of_ub_lt_lb`).
2. **Random discharge policies $\mu_{RP_1}$ and $\mu_{RP_2}$ for benchmarking (Section 5.4,
   Table 1)**: the uniform random discharge policy
   $\mu_{RP_1}(x) = \mathcal{U}(\{K, D\})$ (`randomPolicyRP1`, `randomPolicyRP1Cost`), its Bellman
   averaging equation (`randomPolicyRP1Cost_icu`), optimality dominance
   $J_{\mu_{OP}}(x) \le J_{\mu_{RP_1}}(x)$ (`optimalDischargePolicy_cost_le_randomPolicyRP1Cost`),
   and the calibrated pseudo-random policy $\mu_{RP_2}$ (`rp2KeepProb`, `rp2ExpectedDischarges`)
   matching the net discharges of $\mu_{OP}$ (`rp2ExpectedDischarges_eq_opDischarges`) while
   leaving the expected unsuccessful-discharge fraction equal to the clinician policy
   (`rp2ExpectedUDFraction_eq_clinicianUDRate`) and weakly increasing expected length of stay
   (`clinicianMeanLOS_le_rp2ExpectedMeanLOS`).
3. **Parametric cost trade-offs on unsuccessful discharges and length of stay (Section 6.2)**:
the parametric MDP family with $g(x, K) = 1$, $g(x, D) = 0$,
   $g(SD) = 0$, and $g(UD) = c_{UD}$ (`parametricDischargeMDP`), exact values of the always-keep
   ($\frac{1}{1 - \alpha}$) and always-discharge
   ($\frac{\alpha c_{UD}}{1 - \alpha} P(UD \mid i, D)$) policies, immediate discharge optimality
   for small penalty $0 \le c_{UD} < \frac{1 - \alpha}{\alpha}$
   (`parametricDischargeMDP_optimalDischargePolicy_eq_discharge_of_lt`), keep-in-care optimality for
   high-risk states when $c_{UD} > \frac{1}{\alpha P(UD \mid i, D)}$
   (`parametricDischargeMDP_optimalDischargePolicy_eq_keep_of_gt`), and monotonicity and concavity
   of $J^*(x; c_{UD})$ in $c_{UD}$ (`parametricDischargeMDP_optimalCost_mono`,
   `concaveOn_parametricDischargeMDP_optimalCost`).
4. **Policy interpretability via Gini impurity / MDI and ROC-AUC (Section 6.3)**: binary Gini
impurity $G(p) = 2p(1 - p)$ (`binaryGiniImpurity`),
   mean decrease in impurity at a decision tree split (`giniImpurityDecrease`), exact quadratic
   decomposition $\Delta G = 2 w_L w_R (p_L - p_R)^2 \ge 0$ (`giniImpurityDecrease_eq_two_mul_sq`,
   `giniImpurityDecrease_nonneg`), normalized feature importances (`normalizedFeatureImportance`),
   and policy-prediction ROC-AUC via `ProbabilityTheory.empiricalAuc`.
5. **Intended-domain ICU discharge witnesses**: the 400-cluster MIMIC-III parameter benchmark with
   $H = 400$ and $\alpha = 0.95$ (`mimicBenchmarkMDP400`) and a concrete two-cluster ICU recovery
   model (`twoClusterRecoveryMDP`) proving that at $g(UD) = 3$ the optimal policy keeps critical
   patients ($P(UD \mid 0, D) = 0.80$) until they transition to the low-risk cluster
   ($P(UD \mid 1, D) = 0.05$) and then discharges them, whereas at $g(UD) = 0$ it discharges all
   patients immediately.

## Main declarations

- `Papers.arxiv_2112_09315.DischargeMDPModel.trajectoryDiscountedCost`,
  `Papers.arxiv_2112_09315.datasetMeanCost`, `Papers.arxiv_2112_09315.bootstrapResampleCost`,
  `Papers.arxiv_2112_09315.integral_bootstrapResampleCost_eq_datasetMeanCost`,
  `Papers.arxiv_2112_09315.variance_bootstrapResampleCost`,
  `Papers.arxiv_2112_09315.strict_dominance_of_ub_lt_lb`
- `Papers.arxiv_2112_09315.randomPolicyRP1`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.randomPolicyRP1Cost`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.optimalDischargePolicy_cost_le_randomPolicyRP1Cost`,
  `Papers.arxiv_2112_09315.rp2KeepProb`, `Papers.arxiv_2112_09315.rp2ExpectedDischarges`,
  `Papers.arxiv_2112_09315.rp2ExpectedDischarges_eq_opDischarges`,
  `Papers.arxiv_2112_09315.rp2ExpectedUDFraction_eq_clinicianUDRate`,
  `Papers.arxiv_2112_09315.clinicianMeanLOS_le_rp2ExpectedMeanLOS`
- `Papers.arxiv_2112_09315.parametricDischargeMDP`,
  `Papers.arxiv_2112_09315.parametricDischargeMDP_optimalDischargePolicy_eq_discharge_of_lt`,
  `Papers.arxiv_2112_09315.parametricDischargeMDP_optimalDischargePolicy_eq_keep_of_gt`,
  `Papers.arxiv_2112_09315.parametricDischargeMDP_optimalCost_mono`,
  `Papers.arxiv_2112_09315.concaveOn_parametricDischargeMDP_optimalCost`
- `Papers.arxiv_2112_09315.binaryGiniImpurity`, `Papers.arxiv_2112_09315.giniImpurityDecrease`,
  `Papers.arxiv_2112_09315.giniImpurityDecrease_eq_two_mul_sq`,
  `Papers.arxiv_2112_09315.normalizedFeatureImportance`,
  `Papers.arxiv_2112_09315.mimicBenchmarkMDP400`,
  `Papers.arxiv_2112_09315.twoClusterRecoveryMDP`

## Source correspondence

- `discharge_paper_arxiv.tex`:
  - Section 5.3, Algorithm 2,
  - Section 5.4, Equation (8) and Table 1,
  - Section 6.1,
  - Section 6.2,
  - Section 6.3.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2112_09315

/-! ### 1. Model-Based Off-Policy Evaluation and Bootstrap Confidence Bounds (Algorithm 2) -/

section OffPolicyBootstrap

variable {H : ℕ} (M : DischargeMDPModel H)

/-- Realized discounted cost $\sum_{t=0}^{L-1} \alpha^t g(x_t, u_t)$ of a finite state-action
trajectory $\mathcal{H} = ((x_0, u_0), \dots, (x_{L-1}, u_{L-1}))$ of length $L$ (Section 5.3). -/
def DischargeMDPModel.trajectoryDiscountedCost (M : DischargeMDPModel H) :
    List (DischargeState H × DischargeAction) → ℝ
  | [] => 0
  | (x, u) :: rest =>
      M.stageCost x u + M.discount * DischargeMDPModel.trajectoryDiscountedCost M rest

/-- Empty trajectory has zero discounted cost. -/
@[simp, grind =]
lemma DischargeMDPModel.trajectoryDiscountedCost_nil :
    M.trajectoryDiscountedCost [] = 0 := rfl

/-- Recursive unfolding of `trajectoryDiscountedCost` on a non-empty trajectory `(x, u) :: rest`. -/
@[simp, grind =]
lemma DischargeMDPModel.trajectoryDiscountedCost_cons (x : DischargeState H) (u : DischargeAction)
    (rest : List (DischargeState H × DischargeAction)) :
    M.trajectoryDiscountedCost ((x, u) :: rest) =
      M.stageCost x u + M.discount * M.trajectoryDiscountedCost rest := rfl

/-- Empirical average policy cost
$\hat{J}(\mathcal{D}_i) = \frac{1}{n} \sum_{l=1}^n g(\mathcal{H}_l)$ across $n$ test trajectories in
$\mathcal{D}_i$ (Section 5.3, Algorithm 2 line 505). -/
noncomputable def datasetMeanCost {n : ℕ} (trajCosts : Fin n → ℝ) : ℝ :=
  ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ l : Fin n, trajCosts l

/-- Definitional formula for `datasetMeanCost`. -/
lemma datasetMeanCost_def {n : ℕ} (trajCosts : Fin n → ℝ) :
    datasetMeanCost trajCosts =
      ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ l : Fin n, trajCosts l := rfl

/-- Bootstrap resample policy cost estimator
$\hat{J}^j = \frac{1}{n} \sum_{l=1}^n g(\mathcal{H}_l^j)$ for a resampled trajectory cost vector
$y : \mathrm{Fin}\,n \to \mathbb{R}$ (Algorithm 2 line 505). -/
noncomputable def bootstrapResampleCost {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ l : Fin n, y l

/-- Definitional formula for `bootstrapResampleCost`. -/
lemma bootstrapResampleCost_def {n : ℕ} (y : Fin n → ℝ) :
    bootstrapResampleCost y =
      ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ l : Fin n, y l := rfl

/-- **Algorithm 2 Bootstrap Unbiasedness**: under uniform bootstrap
resampling with replacement $\mathcal{H}_k^j \sim \mathcal{U}(\mathcal{D}_i)$
(`ProbabilityTheory.bootstrapSampleLaw`), the expected value of the bootstrap policy cost estimator
$\hat{J}^j$ equals the test dataset mean cost $\hat{J}(\mathcal{D}_i)$. -/
theorem integral_bootstrapResampleCost_eq_datasetMeanCost {n : ℕ} [NeZero n]
    (trajCosts : Fin n → ℝ) :
    ∫ y : Fin n → ℝ, bootstrapResampleCost y ∂bootstrapSampleLaw (Fin n) trajCosts =
      datasetMeanCost trajCosts :=
  ProbabilityTheory.integral_sampleMean_bootstrapSampleLaw (ι := Fin n) measurable_id trajCosts

/-- **Algorithm 2 Conditional Bootstrap Variance**: under uniform
bootstrap resampling with replacement $\mathcal{H}_k^j \sim \mathcal{U}(\mathcal{D}_i)$, the
conditional variance of $\hat{J}^j$ equals $\frac{1}{n^2} \sum_{k=1}^n
(g(\mathcal{H}_k) - \hat{J}(\mathcal{D}_i))^2$. -/
theorem variance_bootstrapResampleCost {n : ℕ} [NeZero n] (trajCosts : Fin n → ℝ) :
    Var[bootstrapResampleCost; bootstrapSampleLaw (Fin n) trajCosts] =
      ((Fintype.card (Fin n) : ℝ) * (Fintype.card (Fin n) : ℝ))⁻¹ *
        ∑ k : Fin n, (trajCosts k - datasetMeanCost trajCosts) ^ 2 :=
  ProbabilityTheory.variance_sampleMean_bootstrapSampleLaw (ι := Fin n) measurable_id trajCosts

/-- Every bootstrap resample policy cost estimate for $\tilde{\mathcal{D}}_i^j =
(\mathcal{H}_{\mathrm{idx}(1)}, \dots, \mathcal{H}_{\mathrm{idx}(n)})$ lies between the minimum and
maximum trajectory costs in $\mathcal{D}_i$. -/
theorem bootstrapResampleCost_comp_mem_Icc {n : ℕ} [NeZero n] (trajCosts : Fin n → ℝ)
    (idx : Fin n → Fin n) :
    bootstrapResampleCost (trajCosts ∘ idx) ∈
      Set.Icc (Finset.univ.inf' Finset.univ_nonempty trajCosts)
        (Finset.univ.sup' Finset.univ_nonempty trajCosts) := by
  have hpos : (0 : ℝ) < (Fintype.card (Fin n) : ℕ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : ((Fintype.card (Fin n) : ℕ) : ℝ) ≠ 0 := hpos.ne'
  rw [bootstrapResampleCost_def, Set.mem_Icc]
  constructor
  · calc
      Finset.univ.inf' Finset.univ_nonempty trajCosts =
          ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ *
            ∑ _l : Fin n, Finset.univ.inf' Finset.univ_nonempty trajCosts := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hne]
      _ ≤ ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ l : Fin n, trajCosts (idx l) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (inv_nonneg.mpr hpos.le)
        exact Finset.inf'_le trajCosts (Finset.mem_univ (idx l))
  · calc
      ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ l : Fin n, trajCosts (idx l) ≤
          ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ *
            ∑ _l : Fin n, Finset.univ.sup' Finset.univ_nonempty trajCosts := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (inv_nonneg.mpr hpos.le)
        exact Finset.le_sup' trajCosts (Finset.mem_univ (idx l))
      _ = Finset.univ.sup' Finset.univ_nonempty trajCosts := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hne]

/-- **Worst-Case Bootstrap Confidence Bound Dominance (Section 5.3 line 493 & Section 6.1,
Figure 5)**: if the 95% confidence upper bound $U_{OP}$ ($\mathcal{Q}_{97.5}$) of the optimal
policy $\mu_{OP}$ is strictly less than the 95% confidence lower bound $L_{CP}$
($\mathcal{Q}_{2.5}$) of the clinician policy $\mu_{CP}$, then every cost realization
$c_{OP} \in [L_{OP}, U_{OP}]$ of $\mu_{OP}$ is strictly lower than every cost realization
$c_{CP} \in [L_{CP}, U_{CP}]$ of $\mu_{CP}$. -/
theorem strict_dominance_of_ub_lt_lb {lOP uOP lCP uCP cOP cCP : ℝ}
    (hub_lt_lb : uOP < lCP) (hcOP : cOP ∈ Set.Icc lOP uOP) (hcCP : cCP ∈ Set.Icc lCP uCP) :
    cOP < cCP :=
  lt_of_le_of_lt hcOP.2 (lt_of_lt_of_le hub_lt_lb hcCP.1)

end OffPolicyBootstrap

/-! ### 2. Random Discharge Policies $\mu_{RP_1}$ and $\mu_{RP_2}$ for Benchmarking (Section 5.4) -/

section RandomBenchmarkPolicies

variable {H : ℕ} (M : DischargeMDPModel H)

/-- Purely random stationary policy $\mu_{RP_1}(x) = \mathcal{U}(\{K, D\})$ flipping a fair coin
between keep ($K$) and discharge ($D$) at every state (Section 5.4, Equation (8), Table 1). -/
noncomputable def randomPolicyRP1 (H : ℕ) : Matrix (DischargeState H) IcuAction ℝ :=
  ProbabilityTheory.uniformPolicyMatrix

/-- Definitional formula for `randomPolicyRP1`. -/
lemma randomPolicyRP1_def (H : ℕ) :
    randomPolicyRP1 H = ProbabilityTheory.uniformPolicyMatrix := rfl

/-- At every state $x$ and ICU action $a \in \{K, D\}$, $\mu_{RP_1}$ assigns probability $1 / 2$. -/
@[simp, grind =]
theorem randomPolicyRP1_apply (x : DischargeState H) (a : IcuAction) :
    randomPolicyRP1 H x a = 1 / 2 := by
  rw [randomPolicyRP1_def, ProbabilityTheory.uniformPolicyMatrix_apply, card_icuAction]
  norm_num

/-- $\mu_{RP_1}$ is a row-stochastic policy matrix. -/
theorem isStochasticMatrix_randomPolicyRP1 (H : ℕ) :
    ProbabilityTheory.IsStochasticMatrix (randomPolicyRP1 H) :=
  ProbabilityTheory.isStochasticMatrix_uniformPolicyMatrix

/-- Expected discounted cost $J_{\mu_{RP_1}}(x_0)$ of the purely random benchmark policy
$\mu_{RP_1}$ (Section 5.4). -/
noncomputable def DischargeMDPModel.randomPolicyRP1Cost (x₀ : DischargeState H) : ℝ :=
  M.randomizedPolicyCost (randomPolicyRP1 H) x₀

/-- Definitional formula for `DischargeMDPModel.randomPolicyRP1Cost`. -/
lemma DischargeMDPModel.randomPolicyRP1Cost_def (x₀ : DischargeState H) :
    M.randomPolicyRP1Cost x₀ = M.randomizedPolicyCost (randomPolicyRP1 H) x₀ := rfl

/-- Bellman averaging equation for $J_{\mu_{RP_1}}$ at any ICU health state $i \in \{1, \dots, H\}$:
$J_{\mu_{RP_1}}(\mathrm{icu}(i)) = \frac{1}{2} Q_{\mu_{RP_1}}(\mathrm{icu}(i), K) +
\frac{1}{2} Q_{\mu_{RP_1}}(\mathrm{icu}(i), D)$. -/
theorem DischargeMDPModel.randomPolicyRP1Cost_icu (i : Fin H) :
    M.randomPolicyRP1Cost (.icu i) =
      (1 / 2 : ℝ) * M.keepActionExpectedCost M.randomPolicyRP1Cost i +
        (1 / 2 : ℝ) * M.dischargeActionExpectedCost M.randomPolicyRP1Cost i := by
  have hfp := congr_fun
    (ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue
      M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one
      (isStochasticMatrix_randomPolicyRP1 H)) (.icu i)
  change ProbabilityTheory.mdpPolicyBellmanOp M.icuTransitionKernel M.icuStageCost M.discount
      (randomPolicyRP1 H) M.randomPolicyRP1Cost (.icu i) = M.randomPolicyRP1Cost (.icu i) at hfp
  rw [← hfp, ProbabilityTheory.mdpPolicyBellmanOp_apply, ProbabilityTheory.mdpPolicyCost_apply]
  simp only [ProbabilityTheory.mdpPolicyTransitionMatrix_apply, sum_icuAction,
    randomPolicyRP1_apply, DischargeMDPModel.icuStageCost_icu_keep,
    DischargeMDPModel.icuStageCost_icu_discharge, DischargeMDPModel.keepActionExpectedCost_def,
    DischargeMDPModel.dischargeActionExpectedCost_def, sum_dischargeState,
    DischargeMDPModel.icuTransitionKernel_icu, IcuAction.toDischargeAction_keep,
    IcuAction.toDischargeAction_discharge, DischargeMDPModel.transitionProb_icu_keep_icu,
    DischargeMDPModel.transitionProb_icu_keep_sd, DischargeMDPModel.transitionProb_icu_keep_ud,
    DischargeMDPModel.transitionProb_icu_discharge_icu,
    DischargeMDPModel.transitionProb_icu_discharge_sd,
    DischargeMDPModel.transitionProb_icu_discharge_ud, zero_mul, add_zero, zero_add]
  have hsum :
      (∑ x : Fin H, M.keepProb i x * (1 / 2 : ℝ) * M.randomPolicyRP1Cost (.icu x)) =
        (1 / 2 : ℝ) * ∑ x : Fin H, M.keepProb i x * M.randomPolicyRP1Cost (.icu x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum]
  ring

/-- At absorbing state $SD$, $J_{\mu_{RP_1}}(SD) = \frac{g(SD)}{1 - \alpha}$. -/
@[simp, grind =]
theorem DischargeMDPModel.randomPolicyRP1Cost_sd :
    M.randomPolicyRP1Cost .sd = M.sdCost / (1 - M.discount) := by
  have hfp := congr_fun
    (ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue
      M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one
      (isStochasticMatrix_randomPolicyRP1 H)) .sd
  change ProbabilityTheory.mdpPolicyBellmanOp M.icuTransitionKernel M.icuStageCost M.discount
      (randomPolicyRP1 H) M.randomPolicyRP1Cost .sd = M.randomPolicyRP1Cost .sd at hfp
  simp [ProbabilityTheory.mdpPolicyBellmanOp_apply, ProbabilityTheory.mdpPolicyCost_apply,
    ProbabilityTheory.mdpPolicyTransitionMatrix_apply] at hfp
  rw [eq_div_iff M.one_sub_discount_ne_zero]
  linarith

/-- At absorbing state $UD$, $J_{\mu_{RP_1}}(UD) = \frac{g(UD)}{1 - \alpha}$. -/
@[simp, grind =]
theorem DischargeMDPModel.randomPolicyRP1Cost_ud :
    M.randomPolicyRP1Cost .ud = M.udCost / (1 - M.discount) := by
  have hfp := congr_fun
    (ProbabilityTheory.mdpPolicyBellmanOp_mdpPolicyValue
      M.isMDPTransitionKernel_icuTransitionKernel M.icuStageCost M.discount_nonneg M.discount_lt_one
      (isStochasticMatrix_randomPolicyRP1 H)) .ud
  change ProbabilityTheory.mdpPolicyBellmanOp M.icuTransitionKernel M.icuStageCost M.discount
      (randomPolicyRP1 H) M.randomPolicyRP1Cost .ud = M.randomPolicyRP1Cost .ud at hfp
  simp [ProbabilityTheory.mdpPolicyBellmanOp_apply, ProbabilityTheory.mdpPolicyCost_apply,
    ProbabilityTheory.mdpPolicyTransitionMatrix_apply] at hfp
  rw [eq_div_iff M.one_sub_discount_ne_zero]
  linarith

/-- **Cost dominance of $\mu_{OP}$ over $\mu_{RP_1}$ (Section 5.4, line 518)**:
the optimal policy $\mu_{OP}$ achieves lower or equal expected discounted cost than the purely
random discharge policy $\mu_{RP_1}$ at every state $x_0 \in \mathcal{S}$. -/
theorem DischargeMDPModel.optimalDischargePolicy_cost_le_randomPolicyRP1Cost
    (x₀ : DischargeState H) :
    M.policyCost M.optimalDischargePolicy x₀ ≤ M.randomPolicyRP1Cost x₀ := by
  rw [congr_fun M.isOptimalStationaryPolicy_optimalDischargePolicy x₀]
  exact M.optimalCost_le_randomizedPolicyCost (isStochasticMatrix_randomPolicyRP1 H) x₀

/-- Keep probability $\gamma = (n - N_D(\mu_{OP})) / n$ of the pseudo-random benchmark policy
$\mu_{RP_2}$, equal to the fraction of test patients kept in care by $\mu_{OP}$ out of $n$ test
trajectories (Section 5.4, line 520). -/
noncomputable def rp2KeepProb (n nDischargedOP : ℝ) : ℝ :=
  (n - nDischargedOP) / n

/-- Definitional formula for `rp2KeepProb`. -/
lemma rp2KeepProb_def (n nDischargedOP : ℝ) :
    rp2KeepProb n nDischargedOP = (n - nDischargedOP) / n := rfl

/-- When $0 \le N_D(\mu_{OP}) \le n$ and $n > 0$, the keep fraction $\gamma$ of $\mu_{RP_2}$ lies
in $[0, 1]$. -/
theorem rp2KeepProb_mem_Icc {n nDischargedOP : ℝ} (hn : 0 < n) (hd₀ : 0 ≤ nDischargedOP)
    (hd₁ : nDischargedOP ≤ n) :
    rp2KeepProb n nDischargedOP ∈ Set.Icc 0 1 := by
  rw [rp2KeepProb_def, Set.mem_Icc]
  refine ⟨div_nonneg (sub_nonneg.mpr hd₁) hn.le, (div_le_one hn).mpr ?_⟩
  linarith

/-- Expected number of patients discharged $(1 - \gamma)\,n$ by $\mu_{RP_2}$ across $n$ test
trajectories. -/
def rp2ExpectedDischarges (n γ : ℝ) : ℝ :=
  (1 - γ) * n

/-- Definitional formula for `rp2ExpectedDischarges`. -/
lemma rp2ExpectedDischarges_def (n γ : ℝ) :
    rp2ExpectedDischarges n γ = (1 - γ) * n := rfl

/-- **Table 1 & Section 5.4 Net Discharges Identity (`\label{tb:policies_summary}`, line 520)**:
when $\gamma = \mathrm{rp2KeepProb}\,n\,N_D(\mu_{OP})$ with $n \ne 0$, the expected number of
patients discharged by $\mu_{RP_2}$ equals $N_D(\mu_{OP})$. -/
theorem rp2ExpectedDischarges_eq_opDischarges {n nDischargedOP : ℝ} (hn : n ≠ 0) :
    rp2ExpectedDischarges n (rp2KeepProb n nDischargedOP) = nDischargedOP := by
  rw [rp2ExpectedDischarges_def, rp2KeepProb_def]
  field_simp [hn]
  ring

/-- **Section 6.2 Unsuccessful-Discharge Alignment of $\mu_{RP_2}$ with $\mu_{CP}$ (line 583)**:
because $\mu_{RP_2}$ samples discharged encounters uniformly at random with probability
$1 - \gamma > 0$ independently of health state, the ratio of expected unsuccessful discharges
$\sum_{l=1}^n (1 - \gamma)\,u_l$ to expected total discharges $(1 - \gamma)\,n$ under $\mu_{RP_2}$
equals the clinician policy's empirical unsuccessful-discharge fraction
$\frac{1}{n} \sum_{l=1}^n u_l$. -/
theorem rp2ExpectedUDFraction_eq_clinicianUDRate {n : ℕ} {γ : ℝ} (hγ : γ < 1)
    (isUD : Fin n → ℝ) :
    (∑ l : Fin n, (1 - γ) * isUD l) / ((1 - γ) * (n : ℝ)) =
      (∑ l : Fin n, isUD l) / (n : ℝ) := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [← Finset.mul_sum, mul_div_mul_left _ _ h1γ]

/-- **Section 6.2 Length-of-Stay Comparison for $\mu_{RP_2}$ vs $\mu_{CP}$ (line 592)**:
when $\mu_{RP_2}$ discharges encounter $l$ at the clinician discharge time $L_l$ with probability
$1 - \gamma$ and extends the stay by $\Delta L_l \ge 0$ periods with probability $\gamma \ge 0$,
the average expected length of stay under $\mu_{RP_2}$ is greater than or equal to the clinician
policy's average length of stay. -/
theorem clinicianMeanLOS_le_rp2ExpectedMeanLOS {n : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (clinicianLOS extraLOS : Fin n → ℝ) (hextra : ∀ l : Fin n, 0 ≤ extraLOS l) :
    datasetMeanCost clinicianLOS ≤
      datasetMeanCost (fun l : Fin n ↦
        (1 - γ) * clinicianLOS l + γ * (clinicianLOS l + extraLOS l)) := by
  rw [datasetMeanCost_def, datasetMeanCost_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
  have hnn : 0 ≤ γ * extraLOS l := mul_nonneg hγ₀ (hextra l)
  linarith

end RandomBenchmarkPolicies

/-! ### 3. Parametric Cost Family and Structural Trade-Offs (Section 6.2) -/

section ParametricTradeOffs

/-- The parametric ICU discharge MDP family investigated in Section 6.2, where $g(x, K) = 1$,
$g(x, D) = 0$, $g(SD) = 0$, and the
unsuccessful-discharge penalty $g(UD) = c_{UD}$ is varied while keeping $\alpha \in (0, 1)$ and the
transition probabilities fixed. -/
def parametricDischargeMDP {H : ℕ}
    (keepProb : Fin H → Fin H → ℝ)
    (hkeep_nonneg : ∀ i j : Fin H, 0 ≤ keepProb i j)
    (hkeep_sum : ∀ i : Fin H, ∑ j : Fin H, keepProb i j = 1)
    (udProb : Fin H → ℝ)
    (hud_nonneg : ∀ i : Fin H, 0 ≤ udProb i)
    (hud_le : ∀ i : Fin H, udProb i ≤ 1)
    (α : ℝ) (hα_pos : 0 < α) (hα_lt : α < 1) (cUD : ℝ) :
    DischargeMDPModel H where
  keepProb := keepProb
  keepProb_nonneg := hkeep_nonneg
  keepProb_sum_one := hkeep_sum
  udProb := udProb
  udProb_nonneg := hud_nonneg
  udProb_le_one := hud_le
  keepCost _ := 1
  dischargeCost _ := 0
  sdCost := 0
  udCost := cUD
  discount := α
  discount_pos := hα_pos
  discount_lt_one := hα_lt

variable {H : ℕ}
  {keepProb : Fin H → Fin H → ℝ}
  (hkeep_nonneg : ∀ i j : Fin H, 0 ≤ keepProb i j)
  (hkeep_sum : ∀ i : Fin H, ∑ j : Fin H, keepProb i j = 1)
  {udProb : Fin H → ℝ}
  (hud_nonneg : ∀ i : Fin H, 0 ≤ udProb i)
  (hud_le : ∀ i : Fin H, udProb i ≤ 1)
  {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)

/-- In the Section 6.2 parametric cost family, $J^*(SD) = 0$. -/
theorem parametricDischargeMDP_optimalCost_sd (cUD : ℝ) :
    (parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt cUD).optimalCost .sd = 0 := by
  simp [parametricDischargeMDP]

/-- In the Section 6.2 parametric cost family, $J^*(UD) = \frac{c_{UD}}{1 - \alpha}$. -/
theorem parametricDischargeMDP_optimalCost_ud (cUD : ℝ) :
    (parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt cUD).optimalCost .ud = cUD / (1 - α) := by
  simp [parametricDischargeMDP]

/-- In the Section 6.2 parametric cost family, the expected discounted cost of discharging at ICU
health state $i$ under any value function $J$ with $J(SD) = 0$ and
$J(UD) = \frac{c_{UD}}{1 - \alpha}$ equals $\frac{\alpha\,c_{UD}}{1 - \alpha} P(UD \mid i, D)$. -/
theorem parametricDischargeMDP_dischargeActionExpectedCost_optimalCost (cUD : ℝ) (i : Fin H) :
    let M := parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt cUD
    M.dischargeActionExpectedCost M.optimalCost i =
      (α * cUD / (1 - α)) * udProb i := by
  intro M
  rw [M.dischargeActionExpectedCost_optimalCost i]
  change 0 + (α / (1 - α)) * (M.sdProb i * 0 + udProb i * cUD) = (α * cUD / (1 - α)) * udProb i
  ring

/-- Stationary policy `alwaysDischargePolicy` that discharges every patient immediately
($\mu(i) = D$ for all $i \in \{1, \dots, H\}$). -/
def alwaysDischargePolicy (H : ℕ) : Fin H → IcuAction :=
  fun _ ↦ .discharge

/-- Stationary policy `alwaysKeepPolicy` that keeps every patient in care indefinitely
($\mu(i) = K$ for all $i \in \{1, \dots, H\}$). -/
def alwaysKeepPolicy (H : ℕ) : Fin H → IcuAction :=
  fun _ ↦ .keep

/-- Under `alwaysDischargePolicy`, the expected discounted cost at ICU state $i$ in the Section 6.2
parametric model is $\frac{\alpha\,c_{UD}}{1 - \alpha} P(UD \mid i, D)$. -/
theorem parametricDischargeMDP_policyCost_alwaysDischargePolicy_icu (cUD : ℝ) (i : Fin H) :
    (parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt cUD).policyCost (alwaysDischargePolicy H) (.icu i) =
      (α * cUD / (1 - α)) * udProb i := by
  let M := parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
    α hα_pos hα_lt cUD
  have hfp := congr_fun (M.policyBellmanOp_policyCost (alwaysDischargePolicy H)) (.icu i)
  rw [← hfp, DischargeMDPModel.policyBellmanOp_def, extendIcuPolicy_icu, alwaysDischargePolicy,
    IcuAction.toDischargeAction_discharge, M.actionExpectedCost_icu_discharge,
    DischargeMDPModel.dischargeActionExpectedCost_def, M.policyCost_sd, M.policyCost_ud]
  change 0 + α * (M.sdProb i * (0 / (1 - α)) + udProb i * (cUD / (1 - α))) =
    (α * cUD / (1 - α)) * udProb i
  ring

/-- Under `alwaysKeepPolicy`, the expected discounted cost at every ICU state $i$ in the
Section 6.2 parametric model is the geometric series $\frac{1}{1 - \alpha}$. -/
theorem parametricDischargeMDP_policyCost_alwaysKeepPolicy_icu (cUD : ℝ) (i : Fin H) :
    (parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt cUD).policyCost (alwaysKeepPolicy H) (.icu i) =
      1 / (1 - α) := by
  let M := parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
    α hα_pos hα_lt cUD
  let J : DischargeState H → ℝ := fun
    | .icu _ => 1 / (1 - α)
    | .sd => 0
    | .ud => cUD / (1 - α)
  have hfp : M.policyBellmanOp (alwaysKeepPolicy H) J = J := by
    ext x
    cases x with
    | icu j =>
      rw [DischargeMDPModel.policyBellmanOp_def, extendIcuPolicy_icu, alwaysKeepPolicy,
        IcuAction.toDischargeAction_keep, M.actionExpectedCost_icu_keep,
        DischargeMDPModel.keepActionExpectedCost_def]
      simp only [J, ← Finset.sum_mul, M.keepProb_sum_one j, one_mul]
      change 1 + α * (1 / (1 - α)) = 1 / (1 - α)
      have hne : 1 - α ≠ 0 := (sub_pos.mpr hα_lt).ne'
      field_simp [hne]
      ring
    | sd =>
      simp [DischargeMDPModel.policyBellmanOp_def, J, M, parametricDischargeMDP]
    | ud =>
      rw [DischargeMDPModel.policyBellmanOp_def, extendIcuPolicy_ud, M.actionExpectedCost_ud]
      simp only [J, M, parametricDischargeMDP]
      have hne : 1 - α ≠ 0 := (sub_pos.mpr hα_lt).ne'
      field_simp [hne]
      ring
  have hEq := M.eq_policyCost_of_policyBellmanOp_fixedPt (alwaysKeepPolicy H) hfp
  exact (congr_fun hEq (.icu i)).symm

/-- For $c_{UD} \ge 0$, the optimal cost $J^*(x; c_{UD})$ in the Section 6.2 parametric family is
nonnegative at every state $x \in \mathcal{S}$. -/
theorem parametricDischargeMDP_optimalCost_nonneg {cUD : ℝ} (hcUD : 0 ≤ cUD)
    (x : DischargeState H) :
    0 ≤ (parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt cUD).optimalCost x := by
  let M := parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
    α hα_pos hα_lt cUD
  have hsub : ProbabilityTheory.IsMdpSubharmonic M.icuTransitionKernel M.icuStageCost M.discount
      (fun _ : DischargeState H ↦ (0 : ℝ)) := by
    rw [ProbabilityTheory.isMdpSubharmonic_iff]
    intro s a
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    cases s with
    | icu i =>
      cases a <;> simp [M, parametricDischargeMDP]
    | sd => simp [M, parametricDischargeMDP]
    | ud => simpa [M, parametricDischargeMDP] using hcUD
  exact hsub.le_mdpOptimalValue M.isMDPTransitionKernel_icuTransitionKernel M.discount_nonneg
    M.discount_lt_one x

/-- Upper bound on $J^*(\mathrm{icu}(i); c_{UD})$ by the minimum of the always-keep cost
$\frac{1}{1 - \alpha}$ and the immediate-discharge cost
$\frac{\alpha\,c_{UD}}{1 - \alpha} P(UD \mid i, D)$. -/
theorem parametricDischargeMDP_optimalCost_icu_le_min (cUD : ℝ) (i : Fin H) :
    (parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt cUD).optimalCost (.icu i) ≤
      min (1 / (1 - α)) ((α * cUD / (1 - α)) * udProb i) := by
  let M := parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
    α hα_pos hα_lt cUD
  refine le_min ?_ ?_
  · rw [← parametricDischargeMDP_policyCost_alwaysKeepPolicy_icu hkeep_nonneg hkeep_sum
      hud_nonneg hud_le hα_pos hα_lt cUD i]
    exact M.optimalCost_le_policyCost (alwaysKeepPolicy H) (.icu i)
  · rw [← parametricDischargeMDP_policyCost_alwaysDischargePolicy_icu hkeep_nonneg hkeep_sum
      hud_nonneg hud_le hα_pos hα_lt cUD i]
    exact M.optimalCost_le_policyCost (alwaysDischargePolicy H) (.icu i)

/-- **Small-$g(UD)$ Immediate-Discharge Theorem (Section 6.2, line 583)**:
when $0 \le c_{UD} < \frac{1 - \alpha}{\alpha}$ (in particular as $g(UD) \to 0^+$), at every ICU
health state $i \in \{1, \dots, H\}$ the discharge branch strictly dominates the keep branch
($Q^*(i, D) < Q^*(i, K)$), the optimal policy $\mu_{OP}$ discharges every patient immediately
($\mu_{OP}(i) = D$), and $J^*(\mathrm{icu}(i)) = \frac{\alpha\,c_{UD}}{1 - \alpha} P(UD \mid i, D)$.
-/
theorem parametricDischargeMDP_optimalDischargePolicy_eq_discharge_of_lt
    {cUD : ℝ} (hcUD₀ : 0 ≤ cUD) (hcUD₁ : cUD < (1 - α) / α) (i : Fin H) :
    let M := parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt cUD
    M.dischargeActionExpectedCost M.optimalCost i < M.keepActionExpectedCost M.optimalCost i ∧
      M.optimalDischargePolicy i = .discharge ∧
      M.optimalCost (.icu i) = (α * cUD / (1 - α)) * udProb i := by
  intro M
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  have hαc : α * cUD < 1 - α := (lt_div_iff₀' hα_pos).mp hcUD₁
  have hdisch_lt_one : M.dischargeActionExpectedCost M.optimalCost i < 1 := by
    rw [parametricDischargeMDP_dischargeActionExpectedCost_optimalCost hkeep_nonneg hkeep_sum
      hud_nonneg hud_le hα_pos hα_lt cUD i]
    have hfrac_lt : α * cUD / (1 - α) < 1 := (div_lt_one h1α).mpr hαc
    have hfrac_nn : 0 ≤ α * cUD / (1 - α) := div_nonneg (mul_nonneg hα_pos.le hcUD₀) h1α.le
    calc
      (α * cUD / (1 - α)) * udProb i ≤ (α * cUD / (1 - α)) * 1 :=
        mul_le_mul_of_nonneg_left (hud_le i) hfrac_nn
      _ < 1 := by linarith
  have hone_le_keep : 1 ≤ M.keepActionExpectedCost M.optimalCost i := by
    rw [DischargeMDPModel.keepActionExpectedCost_def]
    have hsum_nn : 0 ≤ ∑ j : Fin H, keepProb i j * M.optimalCost (.icu j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hkeep_nonneg i j)
        (parametricDischargeMDP_optimalCost_nonneg hkeep_nonneg hkeep_sum hud_nonneg hud_le
          hα_pos hα_lt hcUD₀ (.icu j))
    have hmul_nn : 0 ≤ α * ∑ j : Fin H, keepProb i j * M.optimalCost (.icu j) :=
      mul_nonneg hα_pos.le hsum_nn
    change 1 ≤ 1 + α * ∑ j : Fin H, keepProb i j * M.optimalCost (.icu j)
    linarith
  have hlt : M.dischargeActionExpectedCost M.optimalCost i <
      M.keepActionExpectedCost M.optimalCost i := lt_of_lt_of_le hdisch_lt_one hone_le_keep
  refine ⟨hlt, ?_, ?_⟩
  · rw [DischargeMDPModel.optimalDischargePolicy_def]
    split_ifs with hif
    · rfl
    · exact (hif hlt.le).elim
  · rw [M.optimalCost_icu i, min_eq_right hlt.le,
      parametricDischargeMDP_dischargeActionExpectedCost_optimalCost hkeep_nonneg hkeep_sum
        hud_nonneg hud_le hα_pos hα_lt cUD i]

/-- **Large-$g(UD)$ Keep-in-Care Theorem (Section 3.2.1 line 245 & Section 6.2 line 583)**:
whenever an ICU state $i$ has positive unsuccessful-discharge risk $P(UD \mid i, D) > 0$ and the
penalty $c_{UD}$ exceeds $\frac{1}{\alpha\,P(UD \mid i, D)}$, keeping the patient in the ICU has
strictly lower expected discounted cost than discharging ($Q^*(i, K) < Q^*(i, D)$), so the optimal
policy chooses $\mu_{OP}(i) = K$. -/
theorem parametricDischargeMDP_optimalDischargePolicy_eq_keep_of_gt
    {cUD : ℝ} {i : Fin H} (hud_pos : 0 < udProb i) (hcUD : 1 / (α * udProb i) < cUD) :
    let M := parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt cUD
    M.keepActionExpectedCost M.optimalCost i < M.dischargeActionExpectedCost M.optimalCost i ∧
      M.optimalDischargePolicy i = .keep := by
  intro M
  have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
  have hkeep_le : M.keepActionExpectedCost M.optimalCost i ≤ 1 / (1 - α) := by
    rw [DischargeMDPModel.keepActionExpectedCost_def]
    have hsum_le : ∑ j : Fin H, keepProb i j * M.optimalCost (.icu j) ≤
        ∑ j : Fin H, keepProb i j * (1 / (1 - α)) := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hkeep_nonneg i j)
      exact (parametricDischargeMDP_optimalCost_icu_le_min hkeep_nonneg hkeep_sum hud_nonneg hud_le
        hα_pos hα_lt cUD j).trans (min_le_left _ _)
    rw [← Finset.sum_mul, hkeep_sum i, one_mul] at hsum_le
    change 1 + α * ∑ j : Fin H, keepProb i j * M.optimalCost (.icu j) ≤ 1 / (1 - α)
    have hmul_le : α * ∑ j : Fin H, keepProb i j * M.optimalCost (.icu j) ≤ α * (1 / (1 - α)) :=
      mul_le_mul_of_nonneg_left hsum_le hα_pos.le
    have hident : 1 + α * (1 / (1 - α)) = 1 / (1 - α) := by
      field_simp [h1α.ne']
      ring
    linarith
  have hlt_disch : 1 / (1 - α) < M.dischargeActionExpectedCost M.optimalCost i := by
    rw [parametricDischargeMDP_dischargeActionExpectedCost_optimalCost hkeep_nonneg hkeep_sum
      hud_nonneg hud_le hα_pos hα_lt cUD i]
    have hmul : 1 < cUD * (α * udProb i) := (div_lt_iff₀ (mul_pos hα_pos hud_pos)).mp hcUD
    have hrewrite : (α * cUD / (1 - α)) * udProb i = (cUD * (α * udProb i)) / (1 - α) := by ring
    rw [hrewrite]
    exact div_lt_div_of_pos_right hmul h1α
  have hlt : M.keepActionExpectedCost M.optimalCost i <
      M.dischargeActionExpectedCost M.optimalCost i := lt_of_le_of_lt hkeep_le hlt_disch
  refine ⟨hlt, ?_⟩
  rw [DischargeMDPModel.optimalDischargePolicy_def]
  split_ifs with hif
  · exfalso; linarith
  · rfl

/-- **One-Step Recovery Keep Theorem (Section 6.2, lines 581–583)**:
if keeping a patient in ICU state $i$ for one 12-hour period and then discharging from the
subsequent state reduces the discounted unsuccessful-discharge penalty by more than the 1-period
hospitalization cost $1$, i.e.,
$1 + \frac{\alpha^2 c_{UD}}{1 - \alpha} \sum_{j=1}^H P(j \mid i, K)\,P(UD \mid j, D) <
\frac{\alpha c_{UD}}{1 - \alpha} P(UD \mid i, D)$, then the optimal policy keeps the patient in
care at state $i$ ($\mu_{OP}(i) = K$). -/
theorem parametricDischargeMDP_optimalDischargePolicy_eq_keep_of_oneStep_improvement
    {cUD : ℝ} {i : Fin H}
    (himpr : 1 + α * ∑ j : Fin H, keepProb i j * ((α * cUD / (1 - α)) * udProb j) <
      (α * cUD / (1 - α)) * udProb i) :
    let M := parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt cUD
    M.keepActionExpectedCost M.optimalCost i < M.dischargeActionExpectedCost M.optimalCost i ∧
      M.optimalDischargePolicy i = .keep := by
  intro M
  have hkeep_le : M.keepActionExpectedCost M.optimalCost i ≤
      1 + α * ∑ j : Fin H, keepProb i j * ((α * cUD / (1 - α)) * udProb j) := by
    rw [DischargeMDPModel.keepActionExpectedCost_def]
    change 1 + α * ∑ j : Fin H, keepProb i j * M.optimalCost (.icu j) ≤ _
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hα_pos.le)
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hkeep_nonneg i j)
    exact (parametricDischargeMDP_optimalCost_icu_le_min hkeep_nonneg hkeep_sum hud_nonneg hud_le
      hα_pos hα_lt cUD j).trans (min_le_right _ _)
  have hdisch_eq := parametricDischargeMDP_dischargeActionExpectedCost_optimalCost hkeep_nonneg
    hkeep_sum hud_nonneg hud_le hα_pos hα_lt cUD i
  have hlt : M.keepActionExpectedCost M.optimalCost i <
      M.dischargeActionExpectedCost M.optimalCost i := by
    linarith
  refine ⟨hlt, ?_⟩
  rw [DischargeMDPModel.optimalDischargePolicy_def]
  split_ifs with hif
  · exfalso; linarith
  · rfl

/-- Monotonicity of the optimal cost $J^*(x; c_{UD})$ in the unsuccessful-discharge penalty
$c_{UD}$. -/
theorem parametricDischargeMDP_optimalCost_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (x : DischargeState H) :
    (parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt c₁).optimalCost x ≤
    (parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt c₂).optimalCost x := by
  let M₁ := parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
    α hα_pos hα_lt c₁
  let M₂ := parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
    α hα_pos hα_lt c₂
  have hsub : ProbabilityTheory.IsMdpSubharmonic M₂.icuTransitionKernel M₂.icuStageCost M₂.discount
      M₁.optimalCost := by
    have hsub₁ := ProbabilityTheory.isMdpSubharmonic_mdpOptimalValue
      M₁.isMDPTransitionKernel_icuTransitionKernel M₁.icuStageCost M₁.discount_nonneg
      M₁.discount_lt_one
    rw [ProbabilityTheory.isMdpSubharmonic_iff] at hsub₁ ⊢
    intro s a
    have hs : M₁.optimalCost s ≤
        M₁.icuStageCost s a +
          M₁.discount * ∑ s', M₁.icuTransitionKernel s a s' * M₁.optimalCost s' :=
      hsub₁ s a
    have hP : M₂.icuTransitionKernel = M₁.icuTransitionKernel := rfl
    have hdisc : M₂.discount = M₁.discount := rfl
    have hcost : M₁.icuStageCost s a ≤ M₂.icuStageCost s a := by
      cases s with
      | icu j => cases a <;> exact le_rfl
      | sd => exact le_rfl
      | ud => exact hc
    rw [hP, hdisc]
    linarith
  exact hsub.le_mdpOptimalValue M₂.isMDPTransitionKernel_icuTransitionKernel M₂.discount_nonneg
    M₂.discount_lt_one x

/-- Concavity of the optimal cost $c_{UD} \mapsto J^*(x; c_{UD})$ on $\mathbb{R}$ for every state
$x \in \mathcal{S}$. -/
theorem concaveOn_parametricDischargeMDP_optimalCost (x : DischargeState H) :
    ConcaveOn ℝ Set.univ (fun cUD : ℝ ↦
      (parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
        α hα_pos hα_lt cUD).optimalCost x) := by
  let M₀ := parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
    α hα_pos hα_lt 0
  let cFam : ℝ → DischargeState H → IcuAction → ℝ := fun cUD s a ↦
    (parametricDischargeMDP keepProb hkeep_nonneg hkeep_sum udProb hud_nonneg hud_le
      α hα_pos hα_lt cUD).icuStageCost s a
  have hc_conc : ∀ s a, ConcaveOn ℝ Set.univ (fun cUD : ℝ ↦ cFam cUD s a) := by
    intro s a
    refine ⟨convex_univ, fun u _ v _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
    cases s with
    | icu j =>
      cases a <;> simp [cFam, parametricDischargeMDP, ht]
    | sd =>
      simp [cFam, parametricDischargeMDP]
    | ud =>
      simp [cFam, parametricDischargeMDP]
  exact ProbabilityTheory.concaveOn_mdpOptimalValue M₀.isMDPTransitionKernel_icuTransitionKernel
    cFam M₀.discount_nonneg M₀.discount_lt_one convex_univ hc_conc x

end ParametricTradeOffs

/-! ### 4. Policy Interpretability: Gini Impurity, MDI, and ROC-AUC (Section 6.3) -/

section PolicyInterpretability

/-- Binary Gini impurity $G(p) = 2 p (1 - p)$ of a decision-tree node with positive-class
(discharge) proportion $p \in [0, 1]$ (Section 6.3). -/
def binaryGiniImpurity (p : ℝ) : ℝ :=
  2 * p * (1 - p)

/-- Definitional formula for `binaryGiniImpurity`. -/
lemma binaryGiniImpurity_def (p : ℝ) :
    binaryGiniImpurity p = 2 * p * (1 - p) := rfl

/-- At a pure negative node ($p = 0$), `binaryGiniImpurity 0 = 0`. -/
@[simp, grind =]
lemma binaryGiniImpurity_zero : binaryGiniImpurity 0 = 0 := by
  simp [binaryGiniImpurity_def]

/-- At a pure positive node ($p = 1$), `binaryGiniImpurity 1 = 0`. -/
@[simp, grind =]
lemma binaryGiniImpurity_one : binaryGiniImpurity 1 = 0 := by
  simp [binaryGiniImpurity_def]

/-- Symmetry $G(1 - p) = G(p)$. -/
@[simp]
lemma binaryGiniImpurity_one_sub (p : ℝ) :
    binaryGiniImpurity (1 - p) = binaryGiniImpurity p := by
  rw [binaryGiniImpurity_def, binaryGiniImpurity_def]
  ring

/-- For $p \in [0, 1]$, `binaryGiniImpurity p ∈ [0, 1/2]`. -/
theorem binaryGiniImpurity_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    binaryGiniImpurity p ∈ Set.Icc 0 (1 / 2) := by
  rw [binaryGiniImpurity_def, Set.mem_Icc]
  refine ⟨by nlinarith [hp.1, hp.2], ?_⟩
  have hsq : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg (p - 1 / 2)
  linarith

/-- Decrease in Gini impurity (mean decrease in impurity / MDI contribution) at a binary tree split
partitioning a parent node with child sample fractions $w_L, w_R$ ($w_L + w_R = 1$) and child
discharge proportions $p_L, p_R$ (Section 6.3, Figure 8). -/
def giniImpurityDecrease (wL wR pL pR : ℝ) : ℝ :=
  binaryGiniImpurity (wL * pL + wR * pR) -
    (wL * binaryGiniImpurity pL + wR * binaryGiniImpurity pR)

/-- Definitional formula for `giniImpurityDecrease`. -/
lemma giniImpurityDecrease_def (wL wR pL pR : ℝ) :
    giniImpurityDecrease wL wR pL pR =
      binaryGiniImpurity (wL * pL + wR * pR) -
        (wL * binaryGiniImpurity pL + wR * binaryGiniImpurity pR) := rfl

/-- **Exact Quadratic Decomposition of Gini Impurity Decrease (Section 6.3)**:
for child sample fractions satisfying $w_L + w_R = 1$,
$\Delta G = 2 w_L w_R (p_L - p_R)^2$. -/
theorem giniImpurityDecrease_eq_two_mul_sq {wL wR : ℝ} (hw : wL + wR = 1) (pL pR : ℝ) :
    giniImpurityDecrease wL wR pL pR = 2 * wL * wR * (pL - pR) ^ 2 := by
  have hwR : wR = 1 - wL := eq_sub_of_add_eq' hw
  rw [giniImpurityDecrease_def, binaryGiniImpurity_def, binaryGiniImpurity_def,
    binaryGiniImpurity_def, hwR]
  ring

/-- Nonnegativity $\Delta G \ge 0$ of the Gini impurity decrease at every binary tree split with
$w_L, w_R \ge 0$ and $w_L + w_R = 1$. -/
theorem giniImpurityDecrease_nonneg {wL wR : ℝ} (hwL : 0 ≤ wL) (hwR : 0 ≤ wR)
    (hw : wL + wR = 1) (pL pR : ℝ) :
    0 ≤ giniImpurityDecrease wL wR pL pR := by
  rw [giniImpurityDecrease_eq_two_mul_sq hw]
  positivity

/-- For strictly positive child weights $w_L, w_R > 0$ with $w_L + w_R = 1$, the Gini impurity
decrease is strictly positive if and only if $p_L \ne p_R$. -/
theorem giniImpurityDecrease_pos_iff {wL wR : ℝ} (hwL : 0 < wL) (hwR : 0 < wR)
    (hw : wL + wR = 1) (pL pR : ℝ) :
    0 < giniImpurityDecrease wL wR pL pR ↔ pL ≠ pR := by
  rw [giniImpurityDecrease_eq_two_mul_sq hw]
  have h2w : 0 < 2 * wL * wR := by positivity
  rw [mul_pos_iff_of_pos_left h2w, sq_pos_iff, sub_ne_zero]

/-- Normalized Gini feature importance $\mathrm{MDI}_f / \sum_{k=1}^d \mathrm{MDI}_k$ across $d$
clinical and demographic EHR features (Section 6.3, Figure 8). -/
noncomputable def normalizedFeatureImportance {d : ℕ} (mdi : Fin d → ℝ) (f : Fin d) : ℝ :=
  mdi f / ∑ k : Fin d, mdi k

/-- Definitional formula for `normalizedFeatureImportance`. -/
lemma normalizedFeatureImportance_def {d : ℕ} (mdi : Fin d → ℝ) (f : Fin d) :
    normalizedFeatureImportance mdi f = mdi f / ∑ k : Fin d, mdi k := rfl

/-- Nonnegativity of normalized feature importances when $\mathrm{MDI}_k \ge 0$. -/
theorem normalizedFeatureImportance_nonneg {d : ℕ} {mdi : Fin d → ℝ}
    (hmdi : ∀ k : Fin d, 0 ≤ mdi k) (f : Fin d) :
    0 ≤ normalizedFeatureImportance mdi f :=
  div_nonneg (hmdi f) (Finset.sum_nonneg fun k _ ↦ hmdi k)

/-- Normalized feature importances sum to $1$ across all $d$ clinical features when
$\sum_{k=1}^d \mathrm{MDI}_k > 0$. -/
theorem sum_normalizedFeatureImportance_eq_one {d : ℕ} {mdi : Fin d → ℝ}
    (hpos : 0 < ∑ k : Fin d, mdi k) :
    ∑ f : Fin d, normalizedFeatureImportance mdi f = 1 := by
  simp only [normalizedFeatureImportance_def, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Policy-prediction ROC Area Under the Curve (AUC) for a classifier predicting discharge vs
keep-in-care decisions from full-dimensional EHR features (Section 6.3, Figure S6), bridged directly
to `ProbabilityTheory.empiricalAuc` from `PaperLib.Statistics.Classification.RocAuc`. -/
noncomputable def policyPredictionAuc {ιDisch ιKeep : Type*} [Fintype ιDisch] [Fintype ιKeep]
    (dischScores : ιDisch → ℝ) (keepScores : ιKeep → ℝ) : ℝ :=
  ProbabilityTheory.empiricalAuc dischScores keepScores

/-- `policyPredictionAuc` takes values in $[0, 1]$ and equals $1$ on nonempty classes if and only if
every discharged encounter receives a strictly higher predicted discharge score than every kept
encounter. -/
theorem policyPredictionAuc_mem_Icc_and_eq_one_iff {ιDisch ιKeep : Type*}
    [Fintype ιDisch] [Nonempty ιDisch] [Fintype ιKeep] [Nonempty ιKeep]
    (dischScores : ιDisch → ℝ) (keepScores : ιKeep → ℝ) :
    policyPredictionAuc dischScores keepScores ∈ Set.Icc 0 1 ∧
      (policyPredictionAuc dischScores keepScores = 1 ↔
        ∀ i j, keepScores j < dischScores i) :=
  ⟨ProbabilityTheory.empiricalAuc_mem_Icc dischScores keepScores,
    ProbabilityTheory.empiricalAuc_eq_one_iff dischScores keepScores⟩

end PolicyInterpretability

/-! ### 5. Concrete Intended-Domain ICU Discharge Witnesses ($H = 400$ and 2-Cluster Recovery) -/

section IntendedDomainWitnesses

/-- **400-Cluster MIMIC-III Parameter Benchmark (`H = 400`, `\alpha = 0.95`, Sections 4.1 & 6.2)**:
concrete non-degenerate `DischargeMDPModel 400` with $H = 400$ health states, discount factor
$\alpha = 19/20 = 0.95$, hospitalization cost $g(x, K) = 1$, discharge cost $g(x, D) = 0$,
$g(SD) = 0$, penalty $g(UD) = c_{UD}$, and mortality/readmission risk gradient
$P(UD \mid i, D) = \frac{i + 1}{400} \in (0, 1]$. -/
noncomputable def mimicBenchmarkMDP400 (cUD : ℝ) : DischargeMDPModel 400 :=
  parametricDischargeMDP
    (fun _ j ↦ if j = ⟨0, by decide⟩ then 1 else 0)
    (fun _ j ↦ by split_ifs <;> norm_num)
    (fun _ ↦ by simp)
    (fun i : Fin 400 ↦ ((i.1 : ℝ) + 1) / 400)
    (fun i ↦ by positivity)
    (fun i ↦ by
      rw [div_le_one (by norm_num)]
      have hi : (i.1 : ℝ) < 400 := Nat.cast_lt.mpr i.2
      have hi_le : i.1 + 1 ≤ 400 := i.2
      exact_mod_cast hi_le)
    (19 / 20)
    (by norm_num)
    (by norm_num)
    cUD

/-- Joint verification of the main theorems on the 400-cluster MIMIC-III benchmark
`mimicBenchmarkMDP400`:
1. At $g(UD) = 0$, the optimal policy discharges patients in all $400$ health states immediately;
2. At $g(UD) = 3$ (the paper's parameter in Section 6.1, Figure 5), the optimal policy discharges
   patients in the lowest-risk health state $i = 0$ ($P(UD \mid 0, D) = 1 / 400$) and keeps patients
   in the highest-risk health state $i = 399$ ($P(UD \mid 399, D) = 1$) so they transition to the
   low-risk state before discharge;
3. Algorithm 1 terminates in at most $2^{400}$ steps at an optimal stationary policy. -/
theorem mimicBenchmarkMDP400_joint_verification :
    (∀ i : Fin 400, (mimicBenchmarkMDP400 0).optimalDischargePolicy i = .discharge) ∧
      (mimicBenchmarkMDP400 3).optimalDischargePolicy ⟨0, by decide⟩ = .discharge ∧
      (mimicBenchmarkMDP400 3).optimalDischargePolicy ⟨399, by decide⟩ = .keep ∧
      ∃ k < 2 ^ 400,
        (mimicBenchmarkMDP400 3).IsOptimalStationaryPolicy
          ((mimicBenchmarkMDP400 3).policyIterationSeq (alwaysKeepPolicy 400) k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact (parametricDischargeMDP_optimalDischargePolicy_eq_discharge_of_lt
      (by intro _ j; split_ifs <;> norm_num) (by intro _; simp)
      (fun i : Fin 400 ↦ by positivity)
      (fun i : Fin 400 ↦ by rw [div_le_one (by norm_num)]; exact_mod_cast i.2)
      (by norm_num) (by norm_num) le_rfl (by norm_num) i).2.1
  · let M := mimicBenchmarkMDP400 3
    let i₀ : Fin 400 := ⟨0, by decide⟩
    have hdisch : M.dischargeActionExpectedCost M.optimalCost i₀ =
        ((19 / 20 : ℝ) * 3 / (1 - 19 / 20)) * (((0 : ℝ) + 1) / 400) := by
      simpa [M, mimicBenchmarkMDP400, i₀] using
        parametricDischargeMDP_dischargeActionExpectedCost_optimalCost
          (keepProb := fun _ j : Fin 400 ↦ if j = ⟨0, by decide⟩ then 1 else 0)
          (by intro _ j; split_ifs <;> norm_num) (by intro _; simp)
          (udProb := fun i : Fin 400 ↦ ((i.1 : ℝ) + 1) / 400)
          (fun i ↦ by positivity)
          (fun i ↦ by rw [div_le_one (by norm_num)]; exact_mod_cast i.2)
          (by norm_num) (by norm_num) 3 i₀
    have hkeep_ge : 1 ≤ M.keepActionExpectedCost M.optimalCost i₀ := by
      rw [DischargeMDPModel.keepActionExpectedCost_def]
      have hnn : 0 ≤ M.discount * ∑ j : Fin 400, M.keepProb i₀ j * M.optimalCost (.icu j) := by
        refine mul_nonneg M.discount_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg
          (M.keepProb_nonneg i₀ j) ?_)
        exact parametricDischargeMDP_optimalCost_nonneg
          (by intro _ j; split_ifs <;> norm_num) (by intro _; simp)
          (fun i : Fin 400 ↦ by positivity)
          (fun i : Fin 400 ↦ by rw [div_le_one (by norm_num)]; exact_mod_cast i.2)
          (by norm_num) (by norm_num) (by norm_num) (.icu j)
      change 1 ≤ 1 + M.discount * ∑ j : Fin 400, M.keepProb i₀ j * M.optimalCost (.icu j)
      linarith
    have hlt : M.dischargeActionExpectedCost M.optimalCost i₀ <
        M.keepActionExpectedCost M.optimalCost i₀ := by
      linarith [hdisch]
    change M.optimalDischargePolicy i₀ = .discharge
    rw [DischargeMDPModel.optimalDischargePolicy_def]
    split_ifs with hif
    · rfl
    · exact (hif hlt.le).elim
  · let i₃₉₉ : Fin 400 := ⟨399, by decide⟩
    refine (parametricDischargeMDP_optimalDischargePolicy_eq_keep_of_oneStep_improvement
      (keepProb := fun _ j : Fin 400 ↦ if j = ⟨0, by decide⟩ then 1 else 0)
      (by intro _ j; split_ifs <;> norm_num) (by intro _; simp)
      (udProb := fun i : Fin 400 ↦ ((i.1 : ℝ) + 1) / 400)
      (fun i ↦ by positivity)
      (fun i ↦ by rw [div_le_one (by norm_num)]; exact_mod_cast i.2)
      (α := 19 / 20) (by norm_num) (by norm_num) (cUD := 3) (i := i₃₉₉) ?_).2
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, i₃₉₉]
    norm_num
  · obtain ⟨k, hk, _, hopt⟩ :=
      (mimicBenchmarkMDP400 3).exists_policyIterationSeq_terminates (alwaysKeepPolicy 400)
    exact ⟨k, hk, hopt⟩

/-- Concrete two-cluster ICU recovery MDP (`H = 2`, `\alpha = 0.95`) where cluster `0` represents a
critical high-risk state ($P(UD \mid 0, D) = 4 / 5 = 0.80$) that transitions under action $K$ to
cluster `1`, a recuperated low-risk state ($P(UD \mid 1, D) = 1 / 100 = 0.01$). -/
noncomputable def twoClusterRecoveryMDP (cUD : ℝ) : DischargeMDPModel 2 :=
  parametricDischargeMDP
    (fun _ j ↦ if j = 1 then 1 else 0)
    (fun _ j ↦ by split_ifs <;> norm_num)
    (fun _ ↦ by simp)
    ![4 / 5, 1 / 100]
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
    (19 / 20)
    (by norm_num)
    (by norm_num)
    cUD

/-- In `twoClusterRecoveryMDP 3` (with the paper's cost parameter $g(UD) = 3$), the optimal policy
keeps patients in the high-risk cluster `0` ($\mu_{OP}(0) = K$) and discharges patients once they
reach the low-risk cluster `1` ($\mu_{OP}(1) = D$), whereas at $g(UD) = 0$ it discharges both
clusters immediately. -/
theorem twoClusterRecoveryMDP_optimal_behavior :
    (twoClusterRecoveryMDP 3).optimalDischargePolicy 0 = .keep ∧
      (twoClusterRecoveryMDP 3).optimalDischargePolicy 1 = .discharge ∧
      (twoClusterRecoveryMDP 0).optimalDischargePolicy 0 = .discharge ∧
      (twoClusterRecoveryMDP 0).optimalDischargePolicy 1 = .discharge := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (parametricDischargeMDP_optimalDischargePolicy_eq_keep_of_oneStep_improvement
      (keepProb := fun _ j : Fin 2 ↦ if j = 1 then 1 else 0)
      (by intro _ j; split_ifs <;> norm_num) (by intro _; simp)
      (udProb := ![4 / 5, 1 / 100])
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
      (α := 19 / 20) (by norm_num) (by norm_num) (cUD := 3) (i := 0) ?_).2
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  · let M := twoClusterRecoveryMDP 3
    have hdisch : M.dischargeActionExpectedCost M.optimalCost 1 =
        ((19 / 20 : ℝ) * 3 / (1 - 19 / 20)) * (1 / 100) := by
      simpa [M, twoClusterRecoveryMDP] using
        parametricDischargeMDP_dischargeActionExpectedCost_optimalCost
          (keepProb := fun _ j : Fin 2 ↦ if j = 1 then 1 else 0)
          (by intro _ j; split_ifs <;> norm_num) (by intro _; simp)
          (udProb := ![4 / 5, 1 / 100])
          (fun i ↦ by fin_cases i <;> norm_num)
          (fun i ↦ by fin_cases i <;> norm_num)
          (by norm_num) (by norm_num) 3 1
    have hkeep_ge : 1 ≤ M.keepActionExpectedCost M.optimalCost 1 := by
      rw [DischargeMDPModel.keepActionExpectedCost_def]
      have hnn : 0 ≤ M.discount * ∑ j : Fin 2, M.keepProb 1 j * M.optimalCost (.icu j) := by
        refine mul_nonneg M.discount_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg
          (M.keepProb_nonneg 1 j) ?_)
        exact parametricDischargeMDP_optimalCost_nonneg
          (by intro _ j; split_ifs <;> norm_num) (by intro _; simp)
          (fun i ↦ by fin_cases i <;> norm_num)
          (fun i ↦ by fin_cases i <;> norm_num)
          (by norm_num) (by norm_num) (by norm_num) (.icu j)
      change 1 ≤ 1 + M.discount * ∑ j : Fin 2, M.keepProb 1 j * M.optimalCost (.icu j)
      linarith
    have hlt : M.dischargeActionExpectedCost M.optimalCost 1 <
        M.keepActionExpectedCost M.optimalCost 1 := by
      linarith [hdisch]
    change M.optimalDischargePolicy 1 = .discharge
    rw [DischargeMDPModel.optimalDischargePolicy_def]
    split_ifs with hif
    · rfl
    · exact (hif hlt.le).elim
  · exact (parametricDischargeMDP_optimalDischargePolicy_eq_discharge_of_lt
      (by intro _ j; split_ifs <;> norm_num) (by intro _; simp)
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
      (by norm_num) (by norm_num) le_rfl (by norm_num) 0).2.1
  · exact (parametricDischargeMDP_optimalDischargePolicy_eq_discharge_of_lt
      (by intro _ j; split_ifs <;> norm_num) (by intro _; simp)
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
      (by norm_num) (by norm_num) le_rfl (by norm_num) 1).2.1

end IntendedDomainWitnesses

end Papers.arxiv_2112_09315
