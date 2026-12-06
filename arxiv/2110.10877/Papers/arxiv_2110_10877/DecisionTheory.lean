module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaka Sakata, Yoshiyuki Kabashima,
   "Decision Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group Testing",
   arXiv:2110.10877, https://arxiv.org/abs/2110.10877, DOI:
   https://doi.org/10.1109/tit.2023.3276696. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.RocAuc
public import Papers.arxiv_2110_10877.Model

import Mathlib.Tactic.Linter.Style

/-!
# Bayesian Decision Theory, Posterior AUC Optimality, Optimal Cutoffs, and Bayes Factors

Bayesian decision-theoretic analysis of diagnostic statistics, classification cutoffs, Youden index
maximization, marginal posterior mode (MPM) mean-squared-error optimality, and item-wise Bayes
factors for noisy group testing from Section III of Ayaka Sakata and Yoshiyuki Kabashima,
*Decision Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group Testing*, arXiv:2110.10877
(`GT_ROC_IEEE_arxiv.tex`, ll. 357--737):

1. **Wilcoxon--Mann--Whitney AUC and posterior marginal optimality (Sec. III-A)**:
   `groupTestSampleAuc`, `groupTestExpectedAuc`, `groupTestExactPosteriorAuc`,
   `groupTestPosteriorAuc`, order-statistic and pairwise-difference identities, maximization at
   `posteriorMarginal`, exact maximizer characterization, strict-monotone invariance, and `ρ_i ^ k`.
2. **Confusion rates, utility, Bayes risk, optimal cutoff, Youden index, and MPM/MSE (Sec. III-B)**:
   `groupTestFnr`, `groupTestFpr`, `groupTestTpr`, `groupTestTnr`, `groupTestUtility`,
   `groupTestRisk`, `groupTestExpectedRisk`, `groupTestPosteriorFnr`, `groupTestPosteriorFpr`,
   `groupTestPosteriorRisk`, Nishimori unbiasedness, `optimalCutoff`, `cutoffEstimator`,
   `optimalGroupTestEstimator`, risk minimization, Youden maximization at `θ`, and MPM (`1 / 2`).
3. **Constrained marginal likelihood, Bayes factor, and odds decision rule (Sec. III-C)**:
   `constrainedMarginalLikelihood`, `groupTestBayesFactor`, `posteriorOdds`, `priorOdds`, strict
   positivity on `(0, 1)`, posterior-to-prior odds ratio, and Bayes-factor decision rule.
4. **Concrete intended-domain benchmark and errata disproofs (`disjointPooling42`, $N = 4$)**:
   exact values `ρ_0 = 1 / 2`, `ρ_2 = 1 / 22`, `BF_0 = 3`, `BF_2 = 1 / 7`, Youden decisions,
   strict suboptimality witnesses, and counterexamples to the four Section III display typos.

## Main declarations

* `Papers.arxiv_2110_10877.groupTestSampleAuc`, `Papers.arxiv_2110_10877.groupTestExpectedAuc`,
  `Papers.arxiv_2110_10877.groupTestExactPosteriorAuc`,
  `Papers.arxiv_2110_10877.groupTestPosteriorAuc`,
  `Papers.arxiv_2110_10877.groupTestPosteriorAuc_le_posteriorMarginal`,
  `Papers.arxiv_2110_10877.groupTestPosteriorAuc_eq_posteriorMarginal_iff`,
  `Papers.arxiv_2110_10877.groupTestPosteriorAuc_comp_strictMono`,
  `Papers.arxiv_2110_10877.groupTestPosteriorAuc_rpow_posteriorMarginal`
* `Papers.arxiv_2110_10877.groupTestFnr`, `Papers.arxiv_2110_10877.groupTestFpr`,
  `Papers.arxiv_2110_10877.groupTestTpr`, `Papers.arxiv_2110_10877.groupTestTnr`,
  `Papers.arxiv_2110_10877.groupTestUtility`, `Papers.arxiv_2110_10877.groupTestRisk`,
  `Papers.arxiv_2110_10877.groupTestExpectedRisk`,
  `Papers.arxiv_2110_10877.groupTestPosteriorFnr`,
  `Papers.arxiv_2110_10877.groupTestPosteriorFpr`,
  `Papers.arxiv_2110_10877.groupTestPosteriorRisk`,
  `Papers.arxiv_2110_10877.optimalCutoff`, `Papers.arxiv_2110_10877.cutoffEstimator`,
  `Papers.arxiv_2110_10877.optimalGroupTestEstimator`,
  `Papers.arxiv_2110_10877.groupTestPosteriorRisk_optimalGroupTestEstimator_le`,
  `Papers.arxiv_2110_10877.groupTestExpectedRisk_optimalGroupTestEstimator_le`,
  `Papers.arxiv_2110_10877.groupTestYouden`, `Papers.arxiv_2110_10877.groupTestPosteriorYouden`,
  `Papers.arxiv_2110_10877.groupTestExpectedYouden`,
  `Papers.arxiv_2110_10877.groupTestPosteriorYouden_le_cutoff_prevalence`,
  `Papers.arxiv_2110_10877.groupTestExpectedMse`,
  `Papers.arxiv_2110_10877.groupTestExpectedMse_mpm_le`
* `Papers.arxiv_2110_10877.constrainedMarginalLikelihood`,
  `Papers.arxiv_2110_10877.groupTestBayesFactor`, `Papers.arxiv_2110_10877.posteriorOdds`,
  `Papers.arxiv_2110_10877.priorOdds`,
  `Papers.arxiv_2110_10877.groupTestBayesFactor_eq_posteriorOdds_div_priorOdds`,
  `Papers.arxiv_2110_10877.optimalGroupTestEstimator_eq_decide_lt_bayesFactor`
* `Papers.arxiv_2110_10877.exists_monotone_orderStat_posteriorAuc_lt`,
  `Papers.arxiv_2110_10877.groupTestUtility_ne_printed_fp_baseline`,
  `Papers.arxiv_2110_10877.posteriorFpr_ne_printed_prevalence_denom`,
  `Papers.arxiv_2110_10877.groupTestYouden_ne_one_sub_half_risk`

## Source correspondence

* `GT_ROC_IEEE_arxiv.tex` (Sec. III, ll. 357--737):
  - Sec. III-A, unlabelled
    Theorem 1 & Remark 1 (ll. 383--474): `groupTestSampleAuc`, `groupTestExpectedAuc`,
    `groupTestExactPosteriorAuc`, `groupTestPosteriorAuc`,
    `groupTestPosteriorAuc_le_posteriorMarginal`, `groupTestPosteriorAuc_eq_posteriorMarginal_iff`,
    `groupTestPosteriorAuc_comp_strictMono`, `groupTestPosteriorAuc_rpow_posteriorMarginal`.
  - Sec. III-B, MPM/MSE (ll. 485--652): `groupTestUtility`,
    `groupTestRisk`, `groupTestExpectedRisk`, `groupTestPosteriorRisk`, `optimalCutoff`,
    `optimalGroupTestEstimator`, `groupTestPosteriorRisk_optimalGroupTestEstimator_le`,
    `groupTestExpectedRisk_optimalGroupTestEstimator_le`, `groupTestYouden`,
    `groupTestPosteriorYouden_le_cutoff_prevalence`, `groupTestExpectedMse_mpm_le`.
  - Sec. III-C,
    Eq. (27) (ll. 672--737): `constrainedMarginalLikelihood`,
    `groupTestBayesFactor`, `posteriorOdds`, `priorOdds`,
    `groupTestBayesFactor_eq_posteriorOdds_div_priorOdds`,
    `optimalGroupTestEstimator_eq_decide_lt_bayesFactor`.

## Formalization Notes

Four minor display typos in Section III of `GT_ROC_IEEE_arxiv.tex` are corrected in the formalized
identities while preserving every theorem conclusion:
1. In Eq. (9) (ll. 446--452) and Remark 1 (ll. 460--466), pairing $(i, j)$ with $(j, i)$
   via `rocIndicator u v + rocIndicator v u = 1` yields weight $(\rho_i - \rho_j)$ rather than
   $\rho_{\sigma(i)}(1 - \rho_{\sigma(j)})$, and because ties contribute $1 / 2 < 1$, equality
   requires strict order preservation $\rho_j < \rho_i \Rightarrow s_j < s_i$ rather than weak
   inequality $s_{\sigma(i)} \ge s_{\sigma(j)}$ (`exists_monotone_orderStat_posteriorAuc_lt`).
2. In Eq. (10) (l. 495), the baseline from $\mathrm{TN} = 1 - \mathrm{FP}$ is
   $\theta u_{\mathrm{TP}} + (1 - \theta) u_{\mathrm{TN}}$, printed as
   $(1 - \theta) u_{\mathrm{FP}}$ (`groupTestUtility_ne_printed_fp_baseline`).
3. In the intermediate display for $\widehat{\mathrm{FP}}$ (l. 558), the denominator is
   $N (1 - \theta)$ as in l. 560, printed as $N \theta$
   (`posteriorFpr_ne_printed_prevalence_denom`).
4. On l. 625, $J_Y = \mathrm{TP} - \mathrm{FP} = 1 - (\mathrm{FN} + \mathrm{FP})$ equals
   $1 - 2 R(\bm{x}^{(0)}, \hat{\bm{x}}; 1 / 2, 1 / 2)$, printed without the factor $2$
   (`groupTestYouden_ne_one_sub_half_risk`).
-/

public section

open ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2110_10877

/-! ### 1. Wilcoxon--Mann--Whitney AUC and Posterior Marginal Optimality (Sec. III-A) -/

section PosteriorAuc

private lemma sum_erase_eq_sum_of_diag_zero {N : ℕ} (f : Fin N → Fin N → ℝ) (h : ∀ i, f i i = 0)
    (i : Fin N) : (∑ j ∈ Finset.univ.erase i, f i j) = ∑ j : Fin N, f i j := by
  rw [← Finset.add_sum_erase Finset.univ (f i) (Finset.mem_univ i), h i, zero_add]

/-- Sample Wilcoxon--Mann--Whitney AUC statistic normalized by $N^2 \theta (1 - \theta)$ for
ground-truth item vector `x0` and diagnostic score vector `s`. -/
noncomputable def groupTestSampleAuc (θ : ℝ) {N : ℕ} (x0 : Fin N → Bool) (s : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      boolReal (x0 i) * (1 - boolReal (x0 j)) * rocIndicator (s i) (s j)) /
    ((N : ℝ) ^ 2 * θ * (1 - θ))
theorem groupTestSampleAuc_def (θ : ℝ) {N : ℕ} (x0 : Fin N → Bool) (s : Fin N → ℝ) :
    groupTestSampleAuc θ x0 s = (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      boolReal (x0 i) * (1 - boolReal (x0 j)) * rocIndicator (s i) (s j)) /
      ((N : ℝ) ^ 2 * θ * (1 - θ)) := by rfl

/-- Because `boolReal (x0 i) * (1 - boolReal (x0 i)) = 0` on `j = i`, `groupTestSampleAuc` equals
the unrestricted double sum over all `i, j : Fin N`. -/
theorem groupTestSampleAuc_eq_sum_univ (θ : ℝ) {N : ℕ} (x0 : Fin N → Bool) (s : Fin N → ℝ) :
    groupTestSampleAuc θ x0 s = (∑ i : Fin N, ∑ j : Fin N,
      boolReal (x0 i) * (1 - boolReal (x0 j)) * rocIndicator (s i) (s j)) /
      ((N : ℝ) ^ 2 * θ * (1 - θ)) := by
  rw [groupTestSampleAuc_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ sum_erase_eq_sum_of_diag_zero
    (fun a b ↦ boolReal (x0 a) * (1 - boolReal (x0 b)) * rocIndicator (s a) (s b))
    (fun k ↦ by cases x0 k <;> simp) i

/-- `groupTestSampleAuc θ x0 s` is nonnegative whenever `θ ∈ (0, 1)`. -/
theorem groupTestSampleAuc_nonneg {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N : ℕ}
    (x0 : Fin N → Bool) (s : Fin N → ℝ) : 0 ≤ groupTestSampleAuc θ x0 s := by
  rw [groupTestSampleAuc_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    (mul_nonneg (mul_nonneg (sq_nonneg (N : ℝ)) hθ₀.le) (sub_pos.mpr hθ₁).le)
  exact mul_nonneg (mul_nonneg (boolReal_nonneg (x0 i)) (one_sub_boolReal_nonneg (x0 j)))
    (rocIndicator_nonneg (s i) (s j))

/-- Prior-likelihood expected AUC $\overline{\mathrm{AUC}}[\bm{s}]$ of `s`. -/
noncomputable def groupTestExpectedAuc (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (s : TestOutcome c → Fin N → ℝ) : ℝ :=
  ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
    ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * groupTestSampleAuc θ x0 (s y)
theorem groupTestExpectedAuc_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (s : TestOutcome c → Fin N → ℝ) : groupTestExpectedAuc pTP pFP θ c s =
      ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * groupTestSampleAuc θ x0 (s y) :=
  by rfl

/-- Exact joint-posterior AUC conditioning `x_i (1 - x_j)` on `(y, c)` via `groupTestPosterior`. -/
noncomputable def groupTestExactPosteriorAuc (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (s : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (∑ x : Fin N → Bool, boolReal (x i) * (1 - boolReal (x j)) *
        groupTestPosterior pTP pFP θ c y x) * rocIndicator (s i) (s j)) /
    ((N : ℝ) ^ 2 * θ * (1 - θ))
theorem groupTestExactPosteriorAuc_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (s : Fin N → ℝ) : groupTestExactPosteriorAuc pTP pFP θ c y s =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (∑ x : Fin N → Bool, boolReal (x i) * (1 - boolReal (x j)) *
          groupTestPosterior pTP pFP θ c y x) * rocIndicator (s i) (s j)) /
        ((N : ℝ) ^ 2 * θ * (1 - θ)) := by rfl

/-- `groupTestExactPosteriorAuc` equals the posterior expectation of `groupTestSampleAuc`. -/
theorem groupTestExactPosteriorAuc_eq_sum_posterior (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (s : Fin N → ℝ) :
    groupTestExactPosteriorAuc pTP pFP θ c y s =
      ∑ x : Fin N → Bool, groupTestPosterior pTP pFP θ c y x * groupTestSampleAuc θ x s := by
  rw [groupTestExactPosteriorAuc_def]
  simp_rw [groupTestSampleAuc_def, ← mul_div_assoc, ← Finset.sum_div]
  congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bayes-optimal / Nishimori decomposition $\overline{\mathrm{AUC}}[\bm{s}] =
\sum_{\bm{y}} P_y(\bm{y} \mid \bm{c}) \widehat{\mathrm{AUC}}(\bm{y}, \bm{c})$ for
`pTP, pFP, θ ∈ [0, 1]`. -/
theorem groupTestExpectedAuc_eq_sum_partition_exactPosteriorAuc {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (s : TestOutcome c → Fin N → ℝ) :
    groupTestExpectedAuc pTP pFP θ c s = ∑ y : TestOutcome c,
      groupTestPartition pTP pFP θ c y * groupTestExactPosteriorAuc pTP pFP θ c y (s y) := by
  rw [groupTestExpectedAuc_def, sum_prior_likelihood_eq_sum_partition_posterior
    hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c (fun y x ↦ groupTestSampleAuc θ x (s y))]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [groupTestExactPosteriorAuc_eq_sum_posterior]

/-- Marginal-factorized posterior AUC replacing the joint posterior moment by
`posteriorMarginal ... i * (1 - posteriorMarginal ... j)`. -/
noncomputable def groupTestPosteriorAuc (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (s : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      posteriorMarginal pTP pFP θ c y i * (1 - posteriorMarginal pTP pFP θ c y j) *
        rocIndicator (s i) (s j)) / ((N : ℝ) ^ 2 * θ * (1 - θ))
theorem groupTestPosteriorAuc_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (s : Fin N → ℝ) : groupTestPosteriorAuc pTP pFP θ c y s =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        posteriorMarginal pTP pFP θ c y i * (1 - posteriorMarginal pTP pFP θ c y j) *
          rocIndicator (s i) (s j)) / ((N : ℝ) ^ 2 * θ * (1 - θ)) := by rfl

/-- `groupTestPosteriorAuc` is nonnegative whenever `pTP, pFP ∈ [0, 1]` and `θ ∈ (0, 1)`. -/
theorem groupTestPosteriorAuc_nonneg {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (s : Fin N → ℝ) :
    0 ≤ groupTestPosteriorAuc pTP pFP θ c y s := by
  rw [groupTestPosteriorAuc_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    (mul_nonneg (mul_nonneg (sq_nonneg (N : ℝ)) hθ₀.le) (sub_pos.mpr hθ₁).le)
  exact mul_nonneg (mul_nonneg
    (posteriorMarginal_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le c y i)
    (sub_nonneg.mpr (posteriorMarginal_le_one hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le c y j)))
    (rocIndicator_nonneg (s i) (s j))

private lemma sum_erase_comp_equiv {N : ℕ} (σ : Fin N ≃ Fin N) (f : Fin N → Fin N → ℝ) :
    (∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, f a b) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f (σ i) (σ j) := by
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_bij (fun b _ ↦ σ.symm b) ?_ ?_ ?_ ?_
  · intro b hb; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
    exact fun h ↦ hb (by simpa using congrArg σ h)
  · exact fun _ _ _ _ h ↦ σ.symm.injective h
  · intro j hj; refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true, σ.injective.ne_iff] using hj
  · exact fun b _ ↦ by rw [σ.apply_symm_apply]

/-- Order-statistic representation of `groupTestPosteriorAuc` at `s = posteriorMarginal` for any
permutation `σ : Fin N ≃ Fin N` sorting `posteriorMarginal` nondecreasingly (`Monotone`). -/
theorem groupTestPosteriorAuc_posteriorMarginal_eq_orderStat_of_monotone (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (σ : Fin N ≃ Fin N)
    (hσ : Monotone (posteriorMarginal pTP pFP θ c y ∘ σ)) :
    groupTestPosteriorAuc pTP pFP θ c y (posteriorMarginal pTP pFP θ c y) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i),
        posteriorMarginal pTP pFP θ c y (σ i) * (1 - posteriorMarginal pTP pFP θ c y (σ j))) /
        ((N : ℝ) ^ 2 * θ * (1 - θ)) := by
  set ρ := posteriorMarginal pTP pFP θ c y
  rw [groupTestPosteriorAuc_def]; congr 1
  rw [sum_erase_comp_equiv σ (fun a b ↦ ρ a * (1 - ρ b) * rocIndicator (ρ a) (ρ b))]
  have hsplit : ∀ i : Fin N, Finset.univ.erase i =
      Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := fun i ↦ by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin N,
      Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := fun i ↦
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂
  simp_rw [hsplit]
  have hunion : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·),
        ρ (σ i) * (1 - ρ (σ j)) * rocIndicator (ρ (σ i)) (ρ (σ j))) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i),
        ρ (σ i) * (1 - ρ (σ j)) * rocIndicator (ρ (σ i)) (ρ (σ j))) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ρ (σ i) * (1 - ρ (σ j)) * rocIndicator (ρ (σ i)) (ρ (σ j))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_union (hdisj i)
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ρ (σ i) * (1 - ρ (σ j)) * rocIndicator (ρ (σ i)) (ρ (σ j))) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i),
        ρ (σ j) * (1 - ρ (σ i)) * rocIndicator (ρ (σ j)) (ρ (σ i)) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  rw [hunion, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : ρ (σ j) ≤ ρ (σ i) := hσ (Finset.mem_filter.mp hj).2.le
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [rocIndicator_of_lt hlt, rocIndicator_of_gt hlt]; ring
  · rw [heq, rocIndicator_self]; ring

/-- Order-statistic representation of `groupTestPosteriorAuc` at `s = posteriorMarginal` when
`σ : Fin N ≃ Fin N` strictly orders `posteriorMarginal` (`StrictMono`). -/
theorem groupTestPosteriorAuc_posteriorMarginal_eq_orderStat (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (σ : Fin N ≃ Fin N)
    (hσ : StrictMono (posteriorMarginal pTP pFP θ c y ∘ σ)) :
    groupTestPosteriorAuc pTP pFP θ c y (posteriorMarginal pTP pFP θ c y) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i),
        posteriorMarginal pTP pFP θ c y (σ i) * (1 - posteriorMarginal pTP pFP θ c y (σ j))) /
        ((N : ℝ) ^ 2 * θ * (1 - θ)) :=
  groupTestPosteriorAuc_posteriorMarginal_eq_orderStat_of_monotone pTP pFP θ c y σ hσ.monotone

/-- Exact tie-safe pairwise antisymmetric difference formula between `groupTestPosteriorAuc` at
`posteriorMarginal` and at an arbitrary score vector `s : Fin N → ℝ`. -/
theorem groupTestPosteriorAuc_posteriorMarginal_sub (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (s : Fin N → ℝ) :
    groupTestPosteriorAuc pTP pFP θ c y (posteriorMarginal pTP pFP θ c y) -
        groupTestPosteriorAuc pTP pFP θ c y s =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (posteriorMarginal pTP pFP θ c y i - posteriorMarginal pTP pFP θ c y j) *
            (rocIndicator (posteriorMarginal pTP pFP θ c y i)
                (posteriorMarginal pTP pFP θ c y j) - rocIndicator (s i) (s j))) /
        (2 * ((N : ℝ) ^ 2 * θ * (1 - θ))) := by
  rw [groupTestPosteriorAuc_def, groupTestPosteriorAuc_def, ← sub_div]
  set ρ := posteriorMarginal pTP pFP θ c y
  set D : ℝ := (N : ℝ) ^ 2 * θ * (1 - θ)
  have hlhs := sum_erase_eq_sum_of_diag_zero
    (fun i j ↦ ρ i * (1 - ρ j) * (rocIndicator (ρ i) (ρ j) - rocIndicator (s i) (s j)))
    (fun i ↦ by rw [rocIndicator_self, rocIndicator_self, sub_self, mul_zero])
  have hrhs := sum_erase_eq_sum_of_diag_zero
    (fun i j ↦ (ρ i - ρ j) * (rocIndicator (ρ i) (ρ j) - rocIndicator (s i) (s j)))
    (fun i ↦ by rw [sub_self, zero_mul])
  have hdouble : 2 * (∑ i : Fin N, ∑ j : Fin N,
        ρ i * (1 - ρ j) * (rocIndicator (ρ i) (ρ j) - rocIndicator (s i) (s j))) =
      ∑ i : Fin N, ∑ j : Fin N,
        (ρ i - ρ j) * (rocIndicator (ρ i) (ρ j) - rocIndicator (s i) (s j)) := by
    rw [two_mul]; nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hswap : rocIndicator (ρ j) (ρ i) - rocIndicator (s j) (s i) =
        -(rocIndicator (ρ i) (ρ j) - rocIndicator (s i) (s j)) := by
      linarith [rocIndicator_add_swap (ρ i) (ρ j), rocIndicator_add_swap (s i) (s j)]
    rw [hswap]; ring
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, hlhs, hrhs]
  rw [← hdouble, mul_div_mul_left _ D (by norm_num : (2 : ℝ) ≠ 0)]

private lemma mul_rocIndicator_sub_nonneg (a b u v : ℝ) :
    0 ≤ (a - b) * (rocIndicator a b - rocIndicator u v) := by
  rcases lt_trichotomy b a with h | rfl | h
  · rw [rocIndicator_of_lt h]
    exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (rocIndicator_le_one u v))
  · simp
  · rw [rocIndicator_of_gt h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
      (sub_nonpos.mpr (rocIndicator_nonneg u v))

private lemma mul_rocIndicator_sub_eq_zero_iff {a b u v : ℝ} :
    (a - b) * (rocIndicator a b - rocIndicator u v) = 0 ↔
      (b < a → v < u) ∧ (a < b → u < v) := by
  rcases lt_trichotomy b a with h | rfl | h
  · rw [rocIndicator_of_lt h, mul_eq_zero, or_iff_right (sub_ne_zero.mpr h.ne'), sub_eq_zero,
      eq_comm, rocIndicator_eq_one_iff]
    exact ⟨fun huv ↦ ⟨fun _ ↦ huv, fun hab ↦ (lt_asymm h hab).elim⟩, fun h' ↦ h'.1 h⟩
  · simp
  · rw [rocIndicator_of_gt h, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero,
      or_iff_right (sub_ne_zero.mpr h.ne), rocIndicator_eq_zero_iff]
    exact ⟨fun huv ↦ ⟨fun hba ↦ (lt_asymm h hba).elim, fun _ ↦ huv⟩, fun h' ↦ h'.2 h⟩

/-- Posterior AUC optimality: for `0 < N` and `θ ∈ (0, 1)`, `groupTestPosteriorAuc pTP pFP θ c y s`
is maximized over all `s : Fin N → ℝ` at `s = posteriorMarginal pTP pFP θ c y`. -/
theorem groupTestPosteriorAuc_le_posteriorMarginal {θ : ℝ} {N K : ℕ}
    (hN : 0 < N) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (pTP pFP : ℝ)
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (s : Fin N → ℝ) :
    groupTestPosteriorAuc pTP pFP θ c y s ≤
      groupTestPosteriorAuc pTP pFP θ c y (posteriorMarginal pTP pFP θ c y) := by
  have hden : 0 < 2 * ((N : ℝ) ^ 2 * θ * (1 - θ)) :=
    mul_pos zero_lt_two (mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hN) 2) hθ₀) (sub_pos.mpr hθ₁))
  rw [← sub_nonneg, groupTestPosteriorAuc_posteriorMarginal_sub, le_div_iff₀ hden, zero_mul]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_rocIndicator_sub_nonneg _ _ _ _

/-- Exact characterization of posterior AUC maximizers: for `0 < N` and `θ ∈ (0, 1)`, `s` achieves
maximum posterior AUC iff `s` strictly preserves every strict ordering of `posteriorMarginal`. -/
theorem groupTestPosteriorAuc_eq_posteriorMarginal_iff {θ : ℝ} {N K : ℕ}
    (hN : 0 < N) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (pTP pFP : ℝ)
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (s : Fin N → ℝ) :
    groupTestPosteriorAuc pTP pFP θ c y s =
        groupTestPosteriorAuc pTP pFP θ c y (posteriorMarginal pTP pFP θ c y) ↔
      ∀ i j : Fin N,
        posteriorMarginal pTP pFP θ c y j < posteriorMarginal pTP pFP θ c y i → s j < s i := by
  set ρ := posteriorMarginal pTP pFP θ c y
  have hden : 0 < 2 * ((N : ℝ) ^ 2 * θ * (1 - θ)) :=
    mul_pos zero_lt_two (mul_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hN) 2) hθ₀) (sub_pos.mpr hθ₁))
  rw [eq_comm, ← sub_eq_zero, groupTestPosteriorAuc_posteriorMarginal_sub, div_eq_zero_iff,
    or_iff_left hden.ne', Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_rocIndicator_sub_nonneg _ _ _ _)]
  constructor
  · intro h i j hlt
    have hij : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨fun heq ↦ hlt.ne (congrArg ρ heq), Finset.mem_univ j⟩
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ mul_rocIndicator_sub_nonneg _ _ _ _)).mp (h i (Finset.mem_univ i)) j hij
    exact (mul_rocIndicator_sub_eq_zero_iff.mp hzero).1 hlt
  · intro h i _
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_rocIndicator_sub_nonneg _ _ _ _)).mpr fun j _ ↦
      mul_rocIndicator_sub_eq_zero_iff.mpr ⟨h i j, h j i⟩

/-- Composing `s` with any strictly increasing `f : ℝ → ℝ` leaves `groupTestPosteriorAuc`
unchanged. -/
theorem groupTestPosteriorAuc_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f)
    (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool) (y : TestOutcome c)
    (s : Fin N → ℝ) :
    groupTestPosteriorAuc pTP pFP θ c y (f ∘ s) = groupTestPosteriorAuc pTP pFP θ c y s := by
  simp only [groupTestPosteriorAuc_def, Function.comp_apply, rocIndicator_comp_strictMono hf]

/-- For `pTP, pFP ∈ [0, 1]`, `0 < N`, `θ ∈ (0, 1)`, and `0 < k`, the power score
`s i = (posteriorMarginal pTP pFP θ c y i) ^ k` achieves the maximum of `groupTestPosteriorAuc`. -/
theorem groupTestPosteriorAuc_rpow_posteriorMarginal {pTP pFP θ k : ℝ} {N K : ℕ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hN : 0 < N) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hk : 0 < k)
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) :
    groupTestPosteriorAuc pTP pFP θ c y (fun i ↦ (posteriorMarginal pTP pFP θ c y i) ^ k) =
      groupTestPosteriorAuc pTP pFP θ c y (posteriorMarginal pTP pFP θ c y) := by
  rw [groupTestPosteriorAuc_eq_posteriorMarginal_iff hN hθ₀ hθ₁ pTP pFP c y]
  exact fun _ j hlt ↦ Real.rpow_lt_rpow
    (posteriorMarginal_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le c y j) hlt hk

end PosteriorAuc

/-! ### 2. Utility, Confusion Rates, Bayes Risk, Optimal Cutoff, Youden, and MPM (Sec. III-B) -/

section CutoffRisk

/-- Sample false negative rate $\frac{1}{N \theta} \sum_{i=1}^N x_i^{(0)} (1 - \hat{x}_i)$. -/
noncomputable def groupTestFnr (θ : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, boolReal (x0 i) * (1 - boolReal (xHat i))) / ((N : ℝ) * θ)
theorem groupTestFnr_def (θ : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) : groupTestFnr θ x0 xHat =
    (∑ i : Fin N, boolReal (x0 i) * (1 - boolReal (xHat i))) / ((N : ℝ) * θ) := by rfl

/-- Sample false positive rate $\frac{1}{N (1 - \theta)} \sum_{i=1}^N (1 - x_i^{(0)}) \hat{x}_i$. -/
noncomputable def groupTestFpr (θ : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, (1 - boolReal (x0 i)) * boolReal (xHat i)) / ((N : ℝ) * (1 - θ))
theorem groupTestFpr_def (θ : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) : groupTestFpr θ x0 xHat =
    (∑ i : Fin N, (1 - boolReal (x0 i)) * boolReal (xHat i)) / ((N : ℝ) * (1 - θ)) := by rfl

/-- Sample true positive rate `1 - groupTestFnr θ x0 xHat`. -/
noncomputable def groupTestTpr (θ : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) : ℝ :=
  1 - groupTestFnr θ x0 xHat
theorem groupTestTpr_def (θ : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) :
    groupTestTpr θ x0 xHat = 1 - groupTestFnr θ x0 xHat := by rfl

/-- Sample true negative rate `1 - groupTestFpr θ x0 xHat`. -/
noncomputable def groupTestTnr (θ : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) : ℝ :=
  1 - groupTestFpr θ x0 xHat
theorem groupTestTnr_def (θ : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) :
    groupTestTnr θ x0 xHat = 1 - groupTestFpr θ x0 xHat := by rfl

/-- Decision-theoretic utility $U(\bm{x}^{(0)}, \hat{\bm{x}}; \bm{u})$. -/
noncomputable def groupTestUtility (θ uTP uFN uFP uTN : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) : ℝ :=
  θ * (uTP * groupTestTpr θ x0 xHat + uFN * groupTestFnr θ x0 xHat) +
    (1 - θ) * groupTestFpr θ x0 xHat * uFP + (1 - θ) * groupTestTnr θ x0 xHat * uTN
theorem groupTestUtility_def (θ uTP uFN uFP uTN : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) :
    groupTestUtility θ uTP uFN uFP uTN x0 xHat =
      θ * (uTP * groupTestTpr θ x0 xHat + uFN * groupTestFnr θ x0 xHat) +
        (1 - θ) * groupTestFpr θ x0 xHat * uFP + (1 - θ) * groupTestTnr θ x0 xHat * uTN := by rfl

/-- Linear classification risk $\lambda_{\mathrm{FN}} \mathrm{FN} +
\lambda_{\mathrm{FP}} \mathrm{FP}$. -/
noncomputable def groupTestRisk (θ lamFN lamFP : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) : ℝ :=
  lamFN * groupTestFnr θ x0 xHat + lamFP * groupTestFpr θ x0 xHat
theorem groupTestRisk_def (θ lamFN lamFP : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) :
    groupTestRisk θ lamFN lamFP x0 xHat =
      lamFN * groupTestFnr θ x0 xHat + lamFP * groupTestFpr θ x0 xHat := by rfl

/-- Linear expansion of `groupTestUtility` in terms of `groupTestFnr` and `groupTestFpr`. -/
theorem groupTestUtility_eq_add_fnr_fpr (θ uTP uFN uFP uTN : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) :
    groupTestUtility θ uTP uFN uFP uTN x0 xHat = θ * uTP + (1 - θ) * uTN +
      θ * (uFN - uTP) * groupTestFnr θ x0 xHat +
      (1 - θ) * (uFP - uTN) * groupTestFpr θ x0 xHat := by
  rw [groupTestUtility_def, groupTestTpr_def, groupTestTnr_def]; ring

/-- Exact affine identity relating `groupTestUtility` and `groupTestRisk`. -/
theorem groupTestUtility_eq_sub_groupTestRisk (θ uTP uFN uFP uTN : ℝ) {N : ℕ}
    (x0 xHat : Fin N → Bool) : groupTestUtility θ uTP uFN uFP uTN x0 xHat =
      θ * uTP + (1 - θ) * uTN -
        groupTestRisk θ (-(θ * (uFN - uTP))) (-((1 - θ) * (uFP - uTN))) x0 xHat := by
  rw [groupTestUtility_eq_add_fnr_fpr, groupTestRisk_def]; ring

/-- Maximizing `groupTestUtility` is equivalent to minimizing `groupTestRisk`. -/
theorem groupTestUtility_le_iff_groupTestRisk_le (θ uTP uFN uFP uTN : ℝ) {N : ℕ}
    (x0 xHat₁ xHat₂ : Fin N → Bool) :
    groupTestUtility θ uTP uFN uFP uTN x0 xHat₁ ≤ groupTestUtility θ uTP uFN uFP uTN x0 xHat₂ ↔
      groupTestRisk θ (-(θ * (uFN - uTP))) (-((1 - θ) * (uFP - uTN))) x0 xHat₂ ≤
        groupTestRisk θ (-(θ * (uFN - uTP))) (-((1 - θ) * (uFP - uTN))) x0 xHat₁ := by
  rw [groupTestUtility_eq_sub_groupTestRisk, groupTestUtility_eq_sub_groupTestRisk]
  constructor <;> intro h <;> linarith

/-- Expected Bayes risk $\overline{R}[\hat{\bm{x}}; \bm{\lambda}]$ of an estimator `est`. -/
noncomputable def groupTestExpectedRisk (pTP pFP θ lamFN lamFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (est : TestOutcome c → Fin N → Bool) : ℝ :=
  ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
    ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * groupTestRisk θ lamFN lamFP x0 (est y)
theorem groupTestExpectedRisk_def (pTP pFP θ lamFN lamFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (est : TestOutcome c → Fin N → Bool) :
    groupTestExpectedRisk pTP pFP θ lamFN lamFP c est =
      ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 *
          groupTestRisk θ lamFN lamFP x0 (est y) := by rfl

/-- Posterior false negative rate $\frac{1}{N \theta} \sum_i \rho_i (1 - \hat{x}_i)$. -/
noncomputable def groupTestPosteriorFnr (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, posteriorMarginal pTP pFP θ c y i * (1 - boolReal (xHat i))) / ((N : ℝ) * θ)
theorem groupTestPosteriorFnr_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (xHat : Fin N → Bool) : groupTestPosteriorFnr pTP pFP θ c y xHat =
      (∑ i : Fin N, posteriorMarginal pTP pFP θ c y i * (1 - boolReal (xHat i))) /
        ((N : ℝ) * θ) := by rfl

/-- Posterior false positive rate $\frac{1}{N (1 - \theta)} \sum_i (1 - \rho_i) \hat{x}_i$. -/
noncomputable def groupTestPosteriorFpr (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, (1 - posteriorMarginal pTP pFP θ c y i) * boolReal (xHat i)) / ((N : ℝ) * (1 - θ))
theorem groupTestPosteriorFpr_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (xHat : Fin N → Bool) : groupTestPosteriorFpr pTP pFP θ c y xHat =
      (∑ i : Fin N, (1 - posteriorMarginal pTP pFP θ c y i) * boolReal (xHat i)) /
        ((N : ℝ) * (1 - θ)) := by rfl

/-- Posterior risk $\lambda_{\mathrm{FN}} \widehat{\mathrm{FN}} +
\lambda_{\mathrm{FP}} \widehat{\mathrm{FP}}$. -/
noncomputable def groupTestPosteriorRisk (pTP pFP θ lamFN lamFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) : ℝ :=
  lamFN * groupTestPosteriorFnr pTP pFP θ c y xHat +
    lamFP * groupTestPosteriorFpr pTP pFP θ c y xHat
theorem groupTestPosteriorRisk_def (pTP pFP θ lamFN lamFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) :
    groupTestPosteriorRisk pTP pFP θ lamFN lamFP c y xHat =
      lamFN * groupTestPosteriorFnr pTP pFP θ c y xHat +
        lamFP * groupTestPosteriorFpr pTP pFP θ c y xHat := by rfl

/-- `groupTestPosteriorFnr` equals the posterior expectation of `groupTestFnr`. -/
theorem groupTestPosteriorFnr_eq_sum_posterior (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) :
    groupTestPosteriorFnr pTP pFP θ c y xHat =
      ∑ x : Fin N → Bool, groupTestPosterior pTP pFP θ c y x * groupTestFnr θ x xHat := by
  rw [groupTestPosteriorFnr_def]; simp_rw [groupTestFnr_def, ← mul_div_assoc, ← Finset.sum_div]
  congr 1; simp_rw [posteriorMarginal_def, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `groupTestPartition ≠ 0`, `groupTestPosteriorFpr` equals the posterior expectation of
`groupTestFpr`. -/
theorem groupTestPosteriorFpr_eq_sum_posterior {pTP pFP θ : ℝ} {N K : ℕ}
    {c : GroupTestingPool N K → Bool} {y : TestOutcome c}
    (hZ : groupTestPartition pTP pFP θ c y ≠ 0) (xHat : Fin N → Bool) :
    groupTestPosteriorFpr pTP pFP θ c y xHat =
      ∑ x : Fin N → Bool, groupTestPosterior pTP pFP θ c y x * groupTestFpr θ x xHat := by
  rw [groupTestPosteriorFpr_def]; simp_rw [groupTestFpr_def, ← mul_div_assoc, ← Finset.sum_div]
  congr 1; simp_rw [one_sub_posteriorMarginal hZ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `groupTestPartition ≠ 0`, `groupTestPosteriorRisk` equals the posterior expectation of
`groupTestRisk`. -/
theorem groupTestPosteriorRisk_eq_sum_posterior {pTP pFP θ : ℝ} (lamFN lamFP : ℝ) {N K : ℕ}
    {c : GroupTestingPool N K → Bool} {y : TestOutcome c}
    (hZ : groupTestPartition pTP pFP θ c y ≠ 0) (xHat : Fin N → Bool) :
    groupTestPosteriorRisk pTP pFP θ lamFN lamFP c y xHat =
      ∑ x : Fin N → Bool, groupTestPosterior pTP pFP θ c y x * groupTestRisk θ lamFN lamFP x xHat :=
  by
  rw [groupTestPosteriorRisk_def, groupTestPosteriorFnr_eq_sum_posterior,
    groupTestPosteriorFpr_eq_sum_posterior hZ, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [groupTestRisk_def]; ring

private lemma sum_prior_likelihood_outcome_only (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (f : TestOutcome c → ℝ) :
    (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * f y) =
      ∑ y : TestOutcome c, groupTestPartition pTP pFP θ c y * f y := by
  simp_rw [Finset.mul_sum, groupTestPartition_def, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Partition-weighted expectation of `groupTestPosteriorFnr` equals the prior-likelihood
expectation of `groupTestFnr` for `pTP, pFP, θ ∈ [0, 1]`. -/
theorem sum_prior_likelihood_fnr_eq_sum_partition_posteriorFnr {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (est : TestOutcome c → Fin N → Bool) :
    (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * groupTestFnr θ x0 (est y)) =
      ∑ y : TestOutcome c,
        groupTestPartition pTP pFP θ c y * groupTestPosteriorFnr pTP pFP θ c y (est y) := by
  rw [sum_prior_likelihood_eq_sum_partition_posterior hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c
    (fun y x ↦ groupTestFnr θ x (est y))]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [groupTestPosteriorFnr_eq_sum_posterior]

/-- Nishimori unbiasedness of `groupTestPosteriorFnr` for `pTP, pFP, θ ∈ [0, 1]`. -/
theorem sum_prior_likelihood_posteriorFnr_eq_fnr {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (est : TestOutcome c → Fin N → Bool) :
    (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * ∑ y : TestOutcome c,
        groupTestLikelihood pTP pFP c y x0 * groupTestPosteriorFnr pTP pFP θ c y (est y)) =
      ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * ∑ y : TestOutcome c,
        groupTestLikelihood pTP pFP c y x0 * groupTestFnr θ x0 (est y) := by
  rw [sum_prior_likelihood_outcome_only,
    sum_prior_likelihood_fnr_eq_sum_partition_posteriorFnr hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁]

/-- Partition-weighted expectation of `groupTestPosteriorFpr` equals the prior-likelihood
expectation of `groupTestFpr` for `pTP, pFP, θ ∈ [0, 1]`. -/
theorem sum_prior_likelihood_fpr_eq_sum_partition_posteriorFpr {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (est : TestOutcome c → Fin N → Bool) :
    (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * groupTestFpr θ x0 (est y)) =
      ∑ y : TestOutcome c,
        groupTestPartition pTP pFP θ c y * groupTestPosteriorFpr pTP pFP θ c y (est y) := by
  simp_rw [groupTestFpr_def, groupTestPosteriorFpr_def, ← mul_div_assoc, ← Finset.sum_div,
    ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  have hinner : ∀ x0 : Fin N → Bool,
      (∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 *
          ∑ i : Fin N, (1 - boolReal (x0 i)) * boolReal (est y i)) =
        ∑ i : Fin N, ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 *
          ((1 - boolReal (x0 i)) * boolReal (est y i)) := fun _ ↦ by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hlhs : (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 *
          ∑ i : Fin N, (1 - boolReal (x0 i)) * boolReal (est y i)) =
      ∑ i : Fin N, ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 *
          ((1 - boolReal (x0 i)) * boolReal (est y i)) := by
    simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  have hrhs : (∑ y : TestOutcome c, groupTestPartition pTP pFP θ c y *
        ∑ i : Fin N, (1 - posteriorMarginal pTP pFP θ c y i) * boolReal (est y i)) =
      ∑ i : Fin N, ∑ y : TestOutcome c, groupTestPartition pTP pFP θ c y *
        ((1 - posteriorMarginal pTP pFP θ c y i) * boolReal (est y i)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun i _ ↦
    sum_prior_likelihood_one_sub_boolReal_eq_sum_partition_one_sub_posteriorMarginal
      hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c i (fun y ↦ boolReal (est y i))

/-- Nishimori unbiasedness of `groupTestPosteriorFpr` for `pTP, pFP, θ ∈ [0, 1]`. -/
theorem sum_prior_likelihood_posteriorFpr_eq_fpr {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (est : TestOutcome c → Fin N → Bool) :
    (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * ∑ y : TestOutcome c,
        groupTestLikelihood pTP pFP c y x0 * groupTestPosteriorFpr pTP pFP θ c y (est y)) =
      ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * ∑ y : TestOutcome c,
        groupTestLikelihood pTP pFP c y x0 * groupTestFpr θ x0 (est y) := by
  rw [sum_prior_likelihood_outcome_only,
    sum_prior_likelihood_fpr_eq_sum_partition_posteriorFpr hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁]

/-- Exact Bayes-risk identity $\overline{R}[\hat{\bm{x}}; \bm{\lambda}] =
\sum_{\bm{y}} P_y(\bm{y} \mid \bm{c}) \hat{R}(\hat{\bm{x}}(\bm{y}, \bm{c}); \bm{\lambda})$ for
`pTP, pFP, θ ∈ [0, 1]`. -/
theorem groupTestExpectedRisk_eq_sum_partition_posteriorRisk {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (lamFN lamFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (est : TestOutcome c → Fin N → Bool) :
    groupTestExpectedRisk pTP pFP θ lamFN lamFP c est = ∑ y : TestOutcome c,
      groupTestPartition pTP pFP θ c y * groupTestPosteriorRisk pTP pFP θ lamFN lamFP c y (est y) :=
  by
  have split_sum : (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 *
          groupTestRisk θ lamFN lamFP x0 (est y)) =
      lamFN * (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * groupTestFnr θ x0 (est y)) +
      lamFP * (∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * groupTestFpr θ x0 (est y)) := by
    simp_rw [groupTestRisk_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [groupTestExpectedRisk_def, split_sum,
    sum_prior_likelihood_fnr_eq_sum_partition_posteriorFnr hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁,
    sum_prior_likelihood_fpr_eq_sum_partition_posteriorFpr hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [groupTestPosteriorRisk_def]; ring

/-- Coordinate-wise expansion of `groupTestPosteriorRisk` isolating each `boolReal (xHat i)`. -/
theorem groupTestPosteriorRisk_eq_sum_coord (pTP pFP θ lamFN lamFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) :
    groupTestPosteriorRisk pTP pFP θ lamFN lamFP c y xHat =
      (∑ i : Fin N, (lamFN * posteriorMarginal pTP pFP θ c y i / θ + boolReal (xHat i) *
        (lamFP * (1 - posteriorMarginal pTP pFP θ c y i) / (1 - θ) -
          lamFN * posteriorMarginal pTP pFP θ c y i / θ))) / (N : ℝ) := by
  rw [groupTestPosteriorRisk_def, groupTestPosteriorFnr_def, groupTestPosteriorFpr_def]
  set ρ := posteriorMarginal pTP pFP θ c y
  rw [mul_comm (N : ℝ) θ, mul_comm (N : ℝ) (1 - θ), ← div_div, ← div_div]
  simp_rw [← mul_div_assoc]; rw [← add_div]; congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : lamFN * (ρ i * (1 - boolReal (xHat i))) / θ =
      lamFN * ρ i / θ - boolReal (xHat i) * (lamFN * ρ i / θ) := by ring
  have h2 : lamFP * ((1 - ρ i) * boolReal (xHat i)) / (1 - θ) =
      boolReal (xHat i) * (lamFP * (1 - ρ i) / (1 - θ)) := by ring
  rw [h1, h2]; ring

/-- Bayes-optimal posterior marginal cutoff `(θ * lamFP) / (lamFN * (1 - θ) + θ * lamFP)`. -/
noncomputable def optimalCutoff (θ lamFN lamFP : ℝ) : ℝ :=
  (θ * lamFP) / (lamFN * (1 - θ) + θ * lamFP)
theorem optimalCutoff_def (θ lamFN lamFP : ℝ) :
    optimalCutoff θ lamFN lamFP = (θ * lamFP) / (lamFN * (1 - θ) + θ * lamFP) := by rfl

/-- Denominator positivity of `optimalCutoff` for `θ ∈ (0, 1)`, `0 < lamFN`, and `0 < lamFP`. -/
theorem optimalCutoff_denom_pos {θ lamFN lamFP : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hlamFN : 0 < lamFN) (hlamFP : 0 < lamFP) : 0 < lamFN * (1 - θ) + θ * lamFP :=
  add_pos (mul_pos hlamFN (sub_pos.mpr hθ₁)) (mul_pos hθ₀ hlamFP)

/-- `optimalCutoff θ lamFN lamFP` lies in `(0, 1)` when `θ ∈ (0, 1)`, `0 < lamFN`, `0 < lamFP`. -/
theorem optimalCutoff_mem_Ioo {θ lamFN lamFP : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hlamFN : 0 < lamFN) (hlamFP : 0 < lamFP) : optimalCutoff θ lamFN lamFP ∈ Set.Ioo 0 1 := by
  have hA : 0 < lamFN * (1 - θ) := mul_pos hlamFN (sub_pos.mpr hθ₁)
  have hB : 0 < θ * lamFP := mul_pos hθ₀ hlamFP
  rw [optimalCutoff_def]
  exact ⟨div_pos hB (add_pos hA hB), (div_lt_one (add_pos hA hB)).mpr (lt_add_of_pos_left _ hA)⟩

/-- Threshold decision rule classifying item `i` as `true` iff `τ < s i`. -/
noncomputable def cutoffEstimator {N : ℕ} (s : Fin N → ℝ) (τ : ℝ) (i : Fin N) : Bool :=
  decide (τ < s i)
theorem cutoffEstimator_def {N : ℕ} (s : Fin N → ℝ) (τ : ℝ) (i : Fin N) :
    cutoffEstimator s τ i = decide (τ < s i) := by rfl
@[simp, grind =] theorem cutoffEstimator_eq_true_iff {N : ℕ} {s : Fin N → ℝ} {τ : ℝ} {i : Fin N} :
    cutoffEstimator s τ i = true ↔ τ < s i := by simp [cutoffEstimator_def]
@[simp, grind =] theorem cutoffEstimator_eq_false_iff {N : ℕ} {s : Fin N → ℝ} {τ : ℝ} {i : Fin N} :
    cutoffEstimator s τ i = false ↔ s i ≤ τ := by simp [cutoffEstimator_def]

/-- Bayes-optimal group-testing estimator thresholding `posteriorMarginal` at `optimalCutoff`. -/
noncomputable def optimalGroupTestEstimator (pTP pFP θ lamFN lamFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) : Fin N → Bool :=
  cutoffEstimator (posteriorMarginal pTP pFP θ c y) (optimalCutoff θ lamFN lamFP)
theorem optimalGroupTestEstimator_def (pTP pFP θ lamFN lamFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) :
    optimalGroupTestEstimator pTP pFP θ lamFN lamFP c y =
      cutoffEstimator (posteriorMarginal pTP pFP θ c y) (optimalCutoff θ lamFN lamFP) := by rfl
@[simp, grind =] theorem optimalGroupTestEstimator_eq_true_iff {pTP pFP θ lamFN lamFP : ℝ} {N K : ℕ}
    {c : GroupTestingPool N K → Bool} {y : TestOutcome c} {i : Fin N} :
    optimalGroupTestEstimator pTP pFP θ lamFN lamFP c y i = true ↔
      optimalCutoff θ lamFN lamFP < posteriorMarginal pTP pFP θ c y i := by
  simp [optimalGroupTestEstimator_def]
@[simp, grind =] theorem optimalGroupTestEstimator_eq_false_iff {pTP pFP θ lamFN lamFP : ℝ}
    {N K : ℕ} {c : GroupTestingPool N K → Bool} {y : TestOutcome c} {i : Fin N} :
    optimalGroupTestEstimator pTP pFP θ lamFN lamFP c y i = false ↔
      posteriorMarginal pTP pFP θ c y i ≤ optimalCutoff θ lamFN lamFP := by
  simp [optimalGroupTestEstimator_def]

private lemma coord_risk_coeff_eq {θ lamFN lamFP : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hlamFN : 0 < lamFN) (hlamFP : 0 < lamFP) (r : ℝ) :
    lamFP * (1 - r) / (1 - θ) - lamFN * r / θ =
      ((lamFN * (1 - θ) + θ * lamFP) / (θ * (1 - θ))) * (optimalCutoff θ lamFN lamFP - r) := by
  have hθ_ne : θ ≠ 0 := hθ₀.ne'
  have h1θ_ne : 1 - θ ≠ 0 := (sub_pos.mpr hθ₁).ne'
  have hden_ne : lamFN * (1 - θ) + θ * lamFP ≠ 0 :=
    (optimalCutoff_denom_pos hθ₀ hθ₁ hlamFN hlamFP).ne'
  rw [optimalCutoff_def]; field_simp [hθ_ne, h1θ_ne, hden_ne]; ring

private lemma cutoff_coord_sub_nonneg (τ r : ℝ) (b : Bool) :
    0 ≤ (boolReal b - boolReal (decide (τ < r))) * (τ - r) := by
  rcases lt_trichotomy τ r with h | rfl | h
  · rw [decide_eq_true h, boolReal_true]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (boolReal_le_one b))
      (sub_nonpos.mpr h.le)
  · simp
  · rw [decide_eq_false (not_lt.mpr h.le), boolReal_false, sub_zero]
    exact mul_nonneg (boolReal_nonneg b) (sub_nonneg.mpr h.le)

private lemma cutoff_coord_sub_eq_zero_iff {τ r : ℝ} {b : Bool} :
    (boolReal b - boolReal (decide (τ < r))) * (τ - r) = 0 ↔
      (τ < r → b = true) ∧ (r < τ → b = false) := by
  rcases lt_trichotomy τ r with h | rfl | h
  · rw [decide_eq_true h, boolReal_true, mul_eq_zero, or_iff_left (sub_ne_zero.mpr h.ne),
      sub_eq_zero, boolReal_eq_one_iff]
    exact ⟨fun hb ↦ ⟨fun _ ↦ hb, fun hr ↦ (lt_asymm h hr).elim⟩, fun h' ↦ h'.1 h⟩
  · simp
  · rw [decide_eq_false (not_lt.mpr h.le), boolReal_false, sub_zero, mul_eq_zero,
      or_iff_left (sub_ne_zero.mpr h.ne'), boolReal_eq_zero_iff]
    exact ⟨fun hb ↦ ⟨fun hr ↦ (lt_asymm h hr).elim, fun _ ↦ hb⟩, fun h' ↦ h'.2 h⟩

private lemma posteriorRisk_sub_optimal_eq {θ lamFN lamFP : ℝ} {N K : ℕ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hlamFN : 0 < lamFN) (hlamFP : 0 < lamFP)
    (pTP pFP : ℝ) (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) :
    groupTestPosteriorRisk pTP pFP θ lamFN lamFP c y xHat -
        groupTestPosteriorRisk pTP pFP θ lamFN lamFP c y
          (optimalGroupTestEstimator pTP pFP θ lamFN lamFP c y) =
      ((lamFN * (1 - θ) + θ * lamFP) / (θ * (1 - θ))) *
        (∑ i : Fin N, (boolReal (xHat i) -
            boolReal (decide (optimalCutoff θ lamFN lamFP < posteriorMarginal pTP pFP θ c y i))) *
          (optimalCutoff θ lamFN lamFP - posteriorMarginal pTP pFP θ c y i)) / (N : ℝ) := by
  rw [groupTestPosteriorRisk_eq_sum_coord, groupTestPosteriorRisk_eq_sum_coord, ← sub_div,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [optimalGroupTestEstimator_def, cutoffEstimator_def,
    coord_risk_coeff_eq hθ₀ hθ₁ hlamFN hlamFP (posteriorMarginal pTP pFP θ c y i)]; ring

/-- Pointwise posterior-risk optimality: for `0 < N`, `θ ∈ (0, 1)`, `0 < lamFN`, and `0 < lamFP`,
`optimalGroupTestEstimator` minimizes `groupTestPosteriorRisk` over all `xHat : Fin N → Bool`. -/
theorem groupTestPosteriorRisk_optimalGroupTestEstimator_le {θ lamFN lamFP : ℝ} {N K : ℕ}
    (hN : 0 < N) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hlamFN : 0 < lamFN) (hlamFP : 0 < lamFP)
    (pTP pFP : ℝ) (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) :
    groupTestPosteriorRisk pTP pFP θ lamFN lamFP c y
        (optimalGroupTestEstimator pTP pFP θ lamFN lamFP c y) ≤
      groupTestPosteriorRisk pTP pFP θ lamFN lamFP c y xHat := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hw : 0 < (lamFN * (1 - θ) + θ * lamFP) / (θ * (1 - θ)) :=
    div_pos (optimalCutoff_denom_pos hθ₀ hθ₁ hlamFN hlamFP) (mul_pos hθ₀ (sub_pos.mpr hθ₁))
  rw [← sub_nonneg, posteriorRisk_sub_optimal_eq hθ₀ hθ₁ hlamFN hlamFP, le_div_iff₀ hN_pos,
    zero_mul]
  exact mul_nonneg hw.le (Finset.sum_nonneg fun i _ ↦ cutoff_coord_sub_nonneg _ _ _)

/-- Exact characterization of all posterior-risk minimizers: for `0 < N`, `θ ∈ (0, 1)`, `0 < lamFN`,
and `0 < lamFP`, `xHat` achieves minimum posterior risk iff it classifies items strictly above
`optimalCutoff` as `true` and items strictly below `optimalCutoff` as `false`. -/
theorem groupTestPosteriorRisk_eq_optimal_iff {θ lamFN lamFP : ℝ} {N K : ℕ}
    (hN : 0 < N) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hlamFN : 0 < lamFN) (hlamFP : 0 < lamFP)
    (pTP pFP : ℝ) (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) :
    groupTestPosteriorRisk pTP pFP θ lamFN lamFP c y xHat =
        groupTestPosteriorRisk pTP pFP θ lamFN lamFP c y
          (optimalGroupTestEstimator pTP pFP θ lamFN lamFP c y) ↔
      ∀ i : Fin N,
        (optimalCutoff θ lamFN lamFP < posteriorMarginal pTP pFP θ c y i → xHat i = true) ∧
          (posteriorMarginal pTP pFP θ c y i < optimalCutoff θ lamFN lamFP → xHat i = false) := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hw_ne : (lamFN * (1 - θ) + θ * lamFP) / (θ * (1 - θ)) ≠ 0 :=
    (div_pos (optimalCutoff_denom_pos hθ₀ hθ₁ hlamFN hlamFP) (mul_pos hθ₀ (sub_pos.mpr hθ₁))).ne'
  rw [← sub_eq_zero, posteriorRisk_sub_optimal_eq hθ₀ hθ₁ hlamFN hlamFP, div_eq_zero_iff,
    or_iff_left hN_ne, mul_eq_zero, or_iff_right hw_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ cutoff_coord_sub_nonneg _ _ _)]
  simp only [Finset.mem_univ, forall_true_left, cutoff_coord_sub_eq_zero_iff]

/-- Bayes-risk optimality: for `pTP, pFP ∈ [0, 1]`, `0 < N`, `θ ∈ (0, 1)`, `0 < lamFN`, and
`0 < lamFP`, `optimalGroupTestEstimator` minimizes `groupTestExpectedRisk` over all estimators. -/
theorem groupTestExpectedRisk_optimalGroupTestEstimator_le {pTP pFP θ lamFN lamFP : ℝ} {N K : ℕ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hN : 0 < N) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hlamFN : 0 < lamFN) (hlamFP : 0 < lamFP)
    (c : GroupTestingPool N K → Bool) (est : TestOutcome c → Fin N → Bool) :
    groupTestExpectedRisk pTP pFP θ lamFN lamFP c
        (optimalGroupTestEstimator pTP pFP θ lamFN lamFP c) ≤
      groupTestExpectedRisk pTP pFP θ lamFN lamFP c est := by
  rw [groupTestExpectedRisk_eq_sum_partition_posteriorRisk hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le,
    groupTestExpectedRisk_eq_sum_partition_posteriorRisk hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le]
  exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
    (groupTestPosteriorRisk_optimalGroupTestEstimator_le hN hθ₀ hθ₁ hlamFN hlamFP pTP pFP c y
      (est y))
    (groupTestPartition_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le c y)

/-- Sample Youden index $J_Y(\bm{x}^{(0)}, \hat{\bm{x}}) = \mathrm{TP} - \mathrm{FP}$. -/
noncomputable def groupTestYouden (θ : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) : ℝ :=
  groupTestTpr θ x0 xHat - groupTestFpr θ x0 xHat
theorem groupTestYouden_def (θ : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) :
    groupTestYouden θ x0 xHat = groupTestTpr θ x0 xHat - groupTestFpr θ x0 xHat := by rfl

/-- Posterior Youden index $(1 - \widehat{\mathrm{FN}}) - \widehat{\mathrm{FP}}$. -/
noncomputable def groupTestPosteriorYouden (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) : ℝ :=
  (1 - groupTestPosteriorFnr pTP pFP θ c y xHat) - groupTestPosteriorFpr pTP pFP θ c y xHat
theorem groupTestPosteriorYouden_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (xHat : Fin N → Bool) : groupTestPosteriorYouden pTP pFP θ c y xHat =
      (1 - groupTestPosteriorFnr pTP pFP θ c y xHat) - groupTestPosteriorFpr pTP pFP θ c y xHat :=
  by rfl

/-- Prior-likelihood expected Youden index of `est : TestOutcome c → Fin N → Bool`. -/
noncomputable def groupTestExpectedYouden (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (est : TestOutcome c → Fin N → Bool) : ℝ :=
  ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
    ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * groupTestYouden θ x0 (est y)
theorem groupTestExpectedYouden_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (est : TestOutcome c → Fin N → Bool) : groupTestExpectedYouden pTP pFP θ c est =
      ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
        ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * groupTestYouden θ x0 (est y) :=
  by rfl

/-- Affine identity relating `groupTestYouden` and `groupTestRisk` at weights `(1 / 2, 1 / 2)`. -/
theorem groupTestYouden_eq_one_sub_two_mul_risk (θ : ℝ) {N : ℕ} (x0 xHat : Fin N → Bool) :
    groupTestYouden θ x0 xHat = 1 - 2 * groupTestRisk θ (1 / 2) (1 / 2) x0 xHat := by
  rw [groupTestYouden_def, groupTestTpr_def, groupTestRisk_def]; ring

/-- Affine identity relating `groupTestPosteriorYouden` and `groupTestPosteriorRisk` at
`(1 / 2, 1 / 2)`. -/
theorem groupTestPosteriorYouden_eq_one_sub_two_mul_posteriorRisk (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) :
    groupTestPosteriorYouden pTP pFP θ c y xHat =
      1 - 2 * groupTestPosteriorRisk pTP pFP θ (1 / 2) (1 / 2) c y xHat := by
  rw [groupTestPosteriorYouden_def, groupTestPosteriorRisk_def]; ring

/-- Affine identity relating `groupTestExpectedYouden` and `groupTestExpectedRisk` at
`(1 / 2, 1 / 2)`. -/
theorem groupTestExpectedYouden_eq_one_sub_two_mul_expectedRisk (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (est : TestOutcome c → Fin N → Bool) :
    groupTestExpectedYouden pTP pFP θ c est =
      1 - 2 * groupTestExpectedRisk pTP pFP θ (1 / 2) (1 / 2) c est := by
  rw [groupTestExpectedYouden_def, groupTestExpectedRisk_def]
  have h1 : (1 : ℝ) = ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 *
      ∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 := by
    simp_rw [sum_groupTestLikelihood, mul_one, sum_bernoulliItemPrior]
  nth_rw 1 [h1]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x0 _ ↦ ?_
  rw [← mul_left_comm, ← mul_sub]; congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [groupTestYouden_eq_one_sub_two_mul_risk]; ring

/-- At equal risk weights `lamFN = lamFP = 2⁻¹`, `optimalCutoff` equals the prevalence `θ`. -/
@[simp] theorem optimalCutoff_inv_two (θ : ℝ) : optimalCutoff θ 2⁻¹ 2⁻¹ = θ := by
  rw [optimalCutoff_def]; ring

/-- At equal risk weights `lamFN = lamFP = 1 / 2`, `optimalCutoff` equals the prevalence `θ`. -/
theorem optimalCutoff_half_half (θ : ℝ) : optimalCutoff θ (1 / 2) (1 / 2) = θ := by
  rw [optimalCutoff_def]; ring

/-- At equal risk weights `lamFN = lamFP = 1 / 2`, `optimalGroupTestEstimator` thresholds
`posteriorMarginal` at `θ`. -/
theorem optimalGroupTestEstimator_half_half (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) :
    optimalGroupTestEstimator pTP pFP θ (1 / 2) (1 / 2) c y =
      cutoffEstimator (posteriorMarginal pTP pFP θ c y) θ := by
  rw [optimalGroupTestEstimator_def, optimalCutoff_half_half]

/-- Posterior Youden optimality: for `0 < N` and `θ ∈ (0, 1)`, thresholding `posteriorMarginal` at
`θ` maximizes `groupTestPosteriorYouden` over all `xHat : Fin N → Bool`. -/
theorem groupTestPosteriorYouden_le_cutoff_prevalence {θ : ℝ} {N K : ℕ}
    (hN : 0 < N) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (pTP pFP : ℝ)
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (xHat : Fin N → Bool) :
    groupTestPosteriorYouden pTP pFP θ c y xHat ≤ groupTestPosteriorYouden pTP pFP θ c y
      (cutoffEstimator (posteriorMarginal pTP pFP θ c y) θ) := by
  rw [← optimalGroupTestEstimator_half_half,
    groupTestPosteriorYouden_eq_one_sub_two_mul_posteriorRisk,
    groupTestPosteriorYouden_eq_one_sub_two_mul_posteriorRisk]
  linarith [groupTestPosteriorRisk_optimalGroupTestEstimator_le hN hθ₀ hθ₁
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) pTP pFP c y xHat]

/-- Expected Youden optimality: for `pTP, pFP ∈ [0, 1]`, `0 < N`, and `θ ∈ (0, 1)`, thresholding
`posteriorMarginal` at `θ` maximizes `groupTestExpectedYouden` over all estimators. -/
theorem groupTestExpectedYouden_le_cutoff_prevalence {pTP pFP θ : ℝ} {N K : ℕ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hN : 0 < N) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (c : GroupTestingPool N K → Bool) (est : TestOutcome c → Fin N → Bool) :
    groupTestExpectedYouden pTP pFP θ c est ≤ groupTestExpectedYouden pTP pFP θ c
      (fun y ↦ cutoffEstimator (posteriorMarginal pTP pFP θ c y) θ) := by
  simp_rw [← optimalGroupTestEstimator_half_half]
  rw [groupTestExpectedYouden_eq_one_sub_two_mul_expectedRisk,
    groupTestExpectedYouden_eq_one_sub_two_mul_expectedRisk]
  linarith [groupTestExpectedRisk_optimalGroupTestEstimator_le hpTP₀ hpTP₁ hpFP₀ hpFP₁ hN hθ₀ hθ₁
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) c est]

/-- At `lamFN = θ` and `lamFP = 1 - θ` for `θ ∈ (0, 1)`, `optimalCutoff` equals `1 / 2`. -/
theorem optimalCutoff_mpm {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    optimalCutoff θ θ (1 - θ) = 1 / 2 := by
  have hprod : θ * (1 - θ) ≠ 0 := (mul_pos hθ₀ (sub_pos.mpr hθ₁)).ne'
  rw [optimalCutoff_def, ← two_mul, div_mul_eq_div_div_swap, div_self hprod]

/-- At `lamFN = θ` and `lamFP = 1 - θ` for `θ ∈ (0, 1)`, `optimalGroupTestEstimator` equals the MPM
threshold rule `cutoffEstimator ... (1 / 2)`. -/
theorem optimalGroupTestEstimator_mpm {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (pTP pFP : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) :
    optimalGroupTestEstimator pTP pFP θ θ (1 - θ) c y =
      cutoffEstimator (posteriorMarginal pTP pFP θ c y) (1 / 2) := by
  rw [optimalGroupTestEstimator_def, optimalCutoff_mpm hθ₀ hθ₁]

/-- At `lamFN = θ` and `lamFP = 1 - θ` with `0 < N` and `θ ∈ (0, 1)`, `groupTestRisk` equals the
sample mean squared error $\frac{1}{N} \sum_{i=1}^N (x_i^{(0)} - \hat{x}_i)^2$. -/
theorem groupTestRisk_mpm_eq_mse {θ : ℝ} {N : ℕ} (hN : 0 < N) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (x0 xHat : Fin N → Bool) : groupTestRisk θ θ (1 - θ) x0 xHat =
      (∑ i : Fin N, (boolReal (x0 i) - boolReal (xHat i)) ^ 2) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hterm1 : θ * ((∑ i : Fin N, boolReal (x0 i) * (1 - boolReal (xHat i))) / ((N : ℝ) * θ)) =
      (∑ i : Fin N, boolReal (x0 i) * (1 - boolReal (xHat i))) / (N : ℝ) := by
    rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero hN_ne hθ₀.ne') hN_ne]; ring
  have hterm2 : (1 - θ) *
        ((∑ i : Fin N, (1 - boolReal (x0 i)) * boolReal (xHat i)) / ((N : ℝ) * (1 - θ))) =
      (∑ i : Fin N, (1 - boolReal (x0 i)) * boolReal (xHat i)) / (N : ℝ) := by
    rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero hN_ne (sub_pos.mpr hθ₁).ne') hN_ne]; ring
  rw [groupTestRisk_def, groupTestFnr_def, groupTestFpr_def, hterm1, hterm2, ← add_div,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x0 i <;> cases xHat i <;> simp

/-- Prior-likelihood expected mean squared error
$\frac{1}{N} \mathbb{E}[\sum_{i=1}^N (x_i^{(0)} - \hat{x}_i(\bm{y}, \bm{c}))^2]$. -/
noncomputable def groupTestExpectedMse (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (est : TestOutcome c → Fin N → Bool) : ℝ :=
  ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * ∑ y : TestOutcome c,
    groupTestLikelihood pTP pFP c y x0 *
      ((∑ i : Fin N, (boolReal (x0 i) - boolReal (est y i)) ^ 2) / (N : ℝ))
theorem groupTestExpectedMse_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (est : TestOutcome c → Fin N → Bool) : groupTestExpectedMse pTP pFP θ c est =
      ∑ x0 : Fin N → Bool, bernoulliItemPrior θ x0 * ∑ y : TestOutcome c,
        groupTestLikelihood pTP pFP c y x0 *
          ((∑ i : Fin N, (boolReal (x0 i) - boolReal (est y i)) ^ 2) / (N : ℝ)) := by rfl

/-- For `0 < N` and `θ ∈ (0, 1)`, expected risk at `(θ, 1 - θ)` equals `groupTestExpectedMse`. -/
theorem groupTestExpectedRisk_mpm_eq_expectedMse {θ : ℝ} {N K : ℕ}
    (hN : 0 < N) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (pTP pFP : ℝ)
    (c : GroupTestingPool N K → Bool) (est : TestOutcome c → Fin N → Bool) :
    groupTestExpectedRisk pTP pFP θ θ (1 - θ) c est = groupTestExpectedMse pTP pFP θ c est := by
  rw [groupTestExpectedRisk_def, groupTestExpectedMse_def]
  refine Finset.sum_congr rfl fun x0 _ ↦ ?_; congr 1
  exact Finset.sum_congr rfl fun y _ ↦ by rw [groupTestRisk_mpm_eq_mse hN hθ₀ hθ₁]

/-- MPM mean-squared-error optimality: for `pTP, pFP ∈ [0, 1]`, `0 < N`, and `θ ∈ (0, 1)`, the MPM
estimator (`τ = 1 / 2`) minimizes `groupTestExpectedMse` over all estimators. -/
theorem groupTestExpectedMse_mpm_le {pTP pFP θ : ℝ} {N K : ℕ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hN : 0 < N) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (c : GroupTestingPool N K → Bool) (est : TestOutcome c → Fin N → Bool) :
    groupTestExpectedMse pTP pFP θ c
        (fun y ↦ cutoffEstimator (posteriorMarginal pTP pFP θ c y) (1 / 2)) ≤
      groupTestExpectedMse pTP pFP θ c est := by
  simp_rw [← optimalGroupTestEstimator_mpm hθ₀ hθ₁]
  rw [← groupTestExpectedRisk_mpm_eq_expectedMse hN hθ₀ hθ₁,
    ← groupTestExpectedRisk_mpm_eq_expectedMse hN hθ₀ hθ₁]
  exact groupTestExpectedRisk_optimalGroupTestEstimator_le hpTP₀ hpTP₁ hpFP₀ hpFP₁ hN hθ₀ hθ₁
    hθ₀ (sub_pos.mpr hθ₁) c est

end CutoffRisk

/-! ### 3. Constrained Marginal Likelihood, Bayes Factor, and Decision Rule (Sec. III-C) -/

section BayesFactor

/-- Normalized marginal likelihood $\tilde{f}_i(\bm{y} \mid \bm{c}, x_i)$ under `x i = xi`. -/
noncomputable def constrainedMarginalLikelihood (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) (xi : Bool) : ℝ :=
  (∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ x i = xi),
      groupTestLikelihood pTP pFP c y x * ∏ j ∈ Finset.univ.erase i, (if x j then θ else 1 - θ)) /
    groupTestPartition pTP pFP θ c y
theorem constrainedMarginalLikelihood_def (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) (xi : Bool) :
    constrainedMarginalLikelihood pTP pFP θ c y i xi =
      (∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ x i = xi),
        groupTestLikelihood pTP pFP c y x * ∏ j ∈ Finset.univ.erase i, (if x j then θ else 1 - θ)) /
        groupTestPartition pTP pFP θ c y := by rfl

private lemma mul_prior_erase_eq_bernoulliItemPrior (θ : ℝ) {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    (if x i then θ else 1 - θ) * (∏ j ∈ Finset.univ.erase i, (if x j then θ else 1 - θ)) =
      bernoulliItemPrior θ x := by
  rw [bernoulliItemPrior_def]
  exact Finset.mul_prod_erase Finset.univ (fun j ↦ if x j then θ else 1 - θ) (Finset.mem_univ i)

/-- Multiplying `constrainedMarginalLikelihood ... true` by `θ` recovers `posteriorMarginal`. -/
theorem mul_constrainedMarginalLikelihood_true (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    θ * constrainedMarginalLikelihood pTP pFP θ c y i true =
      posteriorMarginal pTP pFP θ c y i := by
  rw [constrainedMarginalLikelihood_def, posteriorMarginal_def, ← mul_div_assoc, Finset.mul_sum]
  simp_rw [groupTestPosterior_def, ← mul_div_assoc, ← Finset.sum_div, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprior := mul_prior_erase_eq_bernoulliItemPrior θ x i
  cases hxi : x i
  · simp
  · rw [hxi] at hprior; simp only [↓reduceIte, boolReal_true, one_mul] at hprior ⊢
    rw [← hprior]; ring

/-- When `groupTestPartition ≠ 0`, multiplying `constrainedMarginalLikelihood ... false` by
`1 - θ` recovers `1 - posteriorMarginal`. -/
theorem mul_constrainedMarginalLikelihood_false {pTP pFP θ : ℝ} {N K : ℕ}
    {c : GroupTestingPool N K → Bool} {y : TestOutcome c}
    (hZ : groupTestPartition pTP pFP θ c y ≠ 0) (i : Fin N) :
    (1 - θ) * constrainedMarginalLikelihood pTP pFP θ c y i false =
      1 - posteriorMarginal pTP pFP θ c y i := by
  rw [constrainedMarginalLikelihood_def, one_sub_posteriorMarginal hZ i, ← mul_div_assoc,
    Finset.mul_sum]
  simp_rw [groupTestPosterior_def, ← mul_div_assoc, ← Finset.sum_div, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hprior := mul_prior_erase_eq_bernoulliItemPrior θ x i
  cases hxi : x i
  · rw [hxi] at hprior
    simp only [Bool.false_eq_true, ↓reduceIte, boolReal_false, sub_zero, one_mul] at hprior ⊢
    rw [← hprior]; ring
  · simp

/-- Item-wise Bayes factor $\mathrm{BF}_i^{10}(\bm{y}, \bm{c})$. -/
noncomputable def groupTestBayesFactor (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) : ℝ :=
  constrainedMarginalLikelihood pTP pFP θ c y i true /
    constrainedMarginalLikelihood pTP pFP θ c y i false
theorem groupTestBayesFactor_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (i : Fin N) : groupTestBayesFactor pTP pFP θ c y i =
      constrainedMarginalLikelihood pTP pFP θ c y i true /
        constrainedMarginalLikelihood pTP pFP θ c y i false := by rfl

/-- Posterior odds $O_i^{\mathrm{post}}(\bm{y}, \bm{c}) = \rho_i / (1 - \rho_i)$ of item `i`. -/
noncomputable def posteriorOdds (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) : ℝ :=
  posteriorMarginal pTP pFP θ c y i / (1 - posteriorMarginal pTP pFP θ c y i)
theorem posteriorOdds_def (pTP pFP θ : ℝ) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (i : Fin N) : posteriorOdds pTP pFP θ c y i =
      posteriorMarginal pTP pFP θ c y i / (1 - posteriorMarginal pTP pFP θ c y i) := by rfl

/-- Prior odds $O^{\mathrm{pri}} = \theta / (1 - \theta)$ at prevalence `θ`. -/
noncomputable def priorOdds (θ : ℝ) : ℝ := θ / (1 - θ)
theorem priorOdds_def (θ : ℝ) : priorOdds θ = θ / (1 - θ) := by rfl

/-- `constrainedMarginalLikelihood` is strictly positive whenever `pTP, pFP, θ ∈ (0, 1)`. -/
theorem constrainedMarginalLikelihood_pos {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (i : Fin N) (xi : Bool) :
    0 < constrainedMarginalLikelihood pTP pFP θ c y i xi := by
  cases xi
  · have hZ := (groupTestPartition_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y).ne'
    have hprod : 0 < (1 - θ) * constrainedMarginalLikelihood pTP pFP θ c y i false := by
      rw [mul_constrainedMarginalLikelihood_false hZ i]
      exact sub_pos.mpr (posteriorMarginal_lt_one hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i)
    exact pos_of_mul_pos_right hprod (sub_pos.mpr hθ₁).le
  · have hprod : 0 < θ * constrainedMarginalLikelihood pTP pFP θ c y i true := by
      rw [mul_constrainedMarginalLikelihood_true]
      exact posteriorMarginal_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i
    exact pos_of_mul_pos_right hprod hθ₀.le

/-- `groupTestBayesFactor` is strictly positive whenever `pTP, pFP, θ ∈ (0, 1)`. -/
theorem groupTestBayesFactor_pos {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (i : Fin N) : 0 < groupTestBayesFactor pTP pFP θ c y i :=
  div_pos (constrainedMarginalLikelihood_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i true)
    (constrainedMarginalLikelihood_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i false)

/-- Posterior-to-prior odds identity $\mathrm{BF}_i^{10} = O_i^{\mathrm{post}} / O^{\mathrm{pri}}$
for `pTP, pFP, θ ∈ (0, 1)`. -/
theorem groupTestBayesFactor_eq_posteriorOdds_div_priorOdds {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (c : GroupTestingPool N K → Bool)
    (y : TestOutcome c) (i : Fin N) :
    groupTestBayesFactor pTP pFP θ c y i = posteriorOdds pTP pFP θ c y i / priorOdds θ := by
  have hZ := (groupTestPartition_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y).ne'
  have hθ_ne : θ ≠ 0 := hθ₀.ne'
  have h1θ_ne : 1 - θ ≠ 0 := (sub_pos.mpr hθ₁).ne'
  have h1ρ_ne : 1 - posteriorMarginal pTP pFP θ c y i ≠ 0 :=
    (sub_pos.mpr (posteriorMarginal_lt_one hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i)).ne'
  have htrue : constrainedMarginalLikelihood pTP pFP θ c y i true =
      posteriorMarginal pTP pFP θ c y i / θ := by
    rw [← mul_constrainedMarginalLikelihood_true pTP pFP θ c y i, mul_div_cancel_left₀ _ hθ_ne]
  have hfalse : constrainedMarginalLikelihood pTP pFP θ c y i false =
      (1 - posteriorMarginal pTP pFP θ c y i) / (1 - θ) := by
    rw [← mul_constrainedMarginalLikelihood_false hZ i, mul_div_cancel_left₀ _ h1θ_ne]
  rw [groupTestBayesFactor_def, posteriorOdds_def, priorOdds_def, htrue, hfalse]
  field_simp [hθ_ne, h1θ_ne, h1ρ_ne]

/-- Bayes-factor threshold equivalence: for `pTP, pFP, θ ∈ (0, 1)`, `0 < lamFN`, and `0 < lamFP`,
`optimalCutoff θ lamFN lamFP < posteriorMarginal` iff `lamFP / lamFN < groupTestBayesFactor`. -/
theorem optimalCutoff_lt_posteriorMarginal_iff_lt_bayesFactor {pTP pFP θ lamFN lamFP : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hlamFN : 0 < lamFN) (hlamFP : 0 < lamFP) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    optimalCutoff θ lamFN lamFP < posteriorMarginal pTP pFP θ c y i ↔
      lamFP / lamFN < groupTestBayesFactor pTP pFP θ c y i := by
  set ρ := posteriorMarginal pTP pFP θ c y i
  have hden := optimalCutoff_denom_pos hθ₀ hθ₁ hlamFN hlamFP
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h1ρ : 0 < 1 - ρ :=
    sub_pos.mpr (posteriorMarginal_lt_one hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i)
  rw [optimalCutoff_def, div_lt_iff₀ hden,
    groupTestBayesFactor_eq_posteriorOdds_div_priorOdds hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i,
    posteriorOdds_def, priorOdds_def, lt_div_iff₀ (div_pos hθ₀ h1θ), div_mul_div_comm,
    div_lt_div_iff₀ (mul_pos hlamFN h1θ) h1ρ]
  constructor <;> intro h <;> linarith

/-- Bayes-factor representation of `optimalGroupTestEstimator` for `pTP, pFP, θ ∈ (0, 1)`,
`0 < lamFN`, and `0 < lamFP`. -/
theorem optimalGroupTestEstimator_eq_decide_lt_bayesFactor {pTP pFP θ lamFN lamFP : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hlamFN : 0 < lamFN) (hlamFP : 0 < lamFP) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    optimalGroupTestEstimator pTP pFP θ lamFN lamFP c y i =
      decide (lamFP / lamFN < groupTestBayesFactor pTP pFP θ c y i) := by
  rw [Bool.eq_iff_iff, optimalGroupTestEstimator_eq_true_iff, decide_eq_true_eq,
    optimalCutoff_lt_posteriorMarginal_iff_lt_bayesFactor hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁
      hlamFN hlamFP]

/-- Under equal positive risk weights `lamFN = lamFP = lam > 0`, `optimalGroupTestEstimator`
classifies item `i` as `true` iff `1 < groupTestBayesFactor`. -/
theorem optimalGroupTestEstimator_equal_eq_decide_one_lt_bayesFactor {pTP pFP θ lam : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hlam : 0 < lam) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    optimalGroupTestEstimator pTP pFP θ lam lam c y i =
      decide (1 < groupTestBayesFactor pTP pFP θ c y i) := by
  rw [optimalGroupTestEstimator_eq_decide_lt_bayesFactor hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hlam
    hlam, div_self hlam.ne']

/-- Thresholding `posteriorMarginal` at `θ` (Youden cutoff) classifies item `i` as `true` iff
`1 < groupTestBayesFactor`. -/
theorem cutoffEstimator_prevalence_eq_decide_one_lt_bayesFactor {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    cutoffEstimator (posteriorMarginal pTP pFP θ c y) θ i =
      decide (1 < groupTestBayesFactor pTP pFP θ c y i) := by
  rw [← optimalGroupTestEstimator_half_half]
  exact optimalGroupTestEstimator_equal_eq_decide_one_lt_bayesFactor hpTP₀ hpTP₁ hpFP₀ hpFP₁
    hθ₀ hθ₁ (by norm_num) c y i

/-- Under MPM weights `(θ, 1 - θ)`, `optimalGroupTestEstimator` classifies item `i` as `true` iff
`(1 - θ) / θ < groupTestBayesFactor`. -/
theorem optimalGroupTestEstimator_mpm_eq_decide_lt_bayesFactor {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    optimalGroupTestEstimator pTP pFP θ θ (1 - θ) c y i =
      decide ((1 - θ) / θ < groupTestBayesFactor pTP pFP θ c y i) :=
  optimalGroupTestEstimator_eq_decide_lt_bayesFactor hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hθ₀
    (sub_pos.mpr hθ₁) c y i

/-- At prevalence `θ = 1 / 100`, the MPM estimator classifies item `i` as defective (`true`) iff
`99 < groupTestBayesFactor`. -/
theorem optimalGroupTestEstimator_mpm_one_hundredth {pTP pFP : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (i : Fin N) :
    optimalGroupTestEstimator pTP pFP (1 / 100) (1 / 100) (1 - 1 / 100) c y i =
      decide (99 < groupTestBayesFactor pTP pFP (1 / 100) c y i) := by
  rw [optimalGroupTestEstimator_mpm_eq_decide_lt_bayesFactor hpTP₀ hpTP₁ hpFP₀ hpFP₁
    (by norm_num) (by norm_num)]
  have h99 : ((1 : ℝ) - 1 / 100) / (1 / 100) = 99 := by norm_num
  rw [h99]

end BayesFactor

/-! ### 4. Concrete Intended-Domain Benchmark Verification (`disjointPooling42`, $N = 4$) -/

section Benchmark

private def fin4Bool (b0 b1 b2 b3 : Bool) : Fin 4 → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3

private lemma sum_fin4_bool (f : (Fin 4 → Bool) → ℝ) :
    (∑ x : Fin 4 → Bool, f x) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, f (fin4Bool b0 b1 b2 b3) := by
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun ⟨b0, b1, b2, b3⟩ ↦ fin4Bool b0 b1 b2 b3
      invFun := fun x ↦ (x 0, x 1, x 2, x 3)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]; simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]

private lemma likelihood_disjointPooling42_eq (pTP pFP : ℝ) (x : Fin 4 → Bool) :
    groupTestLikelihood pTP pFP disjointPooling42 disjointOutcomePosNeg x =
      (if x 0 || x 1 then pTP else pFP) * (if x 2 || x 3 then 1 - pTP else 1 - pFP) := by
  have hact : activePools disjointPooling42 = {disjointPool01, disjointPool23} := by decide
  have hne : disjointPool01 ≠ disjointPool23 := by decide
  have hc01 : disjointPooling42 disjointPool01 = true := by decide
  have hc23 : disjointPooling42 disjointPool23 = true := by decide
  have hy01 : disjointOutcomePosNeg.1 disjointPool01 = true := by decide
  have hy23 : disjointOutcomePosNeg.1 disjointPool23 = false := by decide
  have hor01 : poolOrState disjointPool01 x = (x 0 || x 1) :=
    (by decide : ∀ z : Fin 4 → Bool, poolOrState disjointPool01 z = (z 0 || z 1)) x
  have hor23 : poolOrState disjointPool23 x = (x 2 || x 3) :=
    (by decide : ∀ z : Fin 4 → Bool, poolOrState disjointPool23 z = (z 2 || z 3)) x
  rw [groupTestLikelihood_eq_prod_activePools, hact, Finset.prod_pair hne,
    poolTestProb_of_true pTP pFP hc01, poolTestProb_of_true pTP pFP hc23,
    hy01, hy23, hor01, hor23]
  cases x 0 || x 1 <;> cases x 2 || x 3 <;> simp

private lemma bernoulliItemPrior_fin4_eq (θ : ℝ) (x : Fin 4 → Bool) :
    bernoulliItemPrior θ x = ((if x 0 then θ else 1 - θ) * (if x 1 then θ else 1 - θ) *
      (if x 2 then θ else 1 - θ)) * (if x 3 then θ else 1 - θ) := by
  rw [bernoulliItemPrior_def, Fin.prod_univ_four]

/-- Exact partition function $P_y = 99 / 400$ on `disjointPooling42` and `disjointOutcomePosNeg`
at `pTP = 9 / 10`, `pFP = 1 / 10`, `θ = 1 / 4`. -/
theorem groupTestPartition_disjointPooling42_benchmark :
    groupTestPartition (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg =
      99 / 400 := by
  rw [groupTestPartition_def]; simp_rw [likelihood_disjointPooling42_eq, bernoulliItemPrior_fin4_eq]
  rw [sum_fin4_bool]; dsimp only [fin4Bool]
  simp only [Fintype.sum_bool, Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
  norm_num

private lemma posteriorMarginal_disjointPooling42_benchmark_val (i : Fin 4) :
    posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg i =
      if i.1 < 2 then 1 / 2 else 1 / 22 := by
  have hmul := groupTestPartition_mul_posteriorMarginal
    (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) disjointPooling42 disjointOutcomePosNeg i
  rw [groupTestPartition_disjointPooling42_benchmark] at hmul
  simp_rw [likelihood_disjointPooling42_eq, bernoulliItemPrior_fin4_eq] at hmul
  rw [sum_fin4_bool] at hmul; dsimp only [fin4Bool] at hmul
  fin_cases i <;>
    (simp only [Fintype.sum_bool, Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true,
        boolReal_true, boolReal_false] at hmul;
      dsimp; norm_num at hmul; linarith)

/-- On `disjointPooling42` and `disjointOutcomePosNeg` at `(9 / 10, 1 / 10, 1 / 4)`, item `0` in
the positive pool `{0, 1}` has posterior marginal `1 / 2`. -/
theorem posteriorMarginal_disjointPooling42_benchmark_zero :
    posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg 0 =
      1 / 2 := by
  simpa using posteriorMarginal_disjointPooling42_benchmark_val 0

/-- On `disjointPooling42` and `disjointOutcomePosNeg` at `(9 / 10, 1 / 10, 1 / 4)`, item `2` in
the negative pool `{2, 3}` has posterior marginal `1 / 22`. -/
theorem posteriorMarginal_disjointPooling42_benchmark_two :
    posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg 2 =
      1 / 22 := by
  simpa using posteriorMarginal_disjointPooling42_benchmark_val 2

/-- On `disjointPooling42` at `(9 / 10, 1 / 10, 1 / 4)`, item `0` has Bayes factor `3`. -/
theorem groupTestBayesFactor_disjointPooling42_benchmark_zero :
    groupTestBayesFactor (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg 0 = 3 :=
  by
  rw [groupTestBayesFactor_eq_posteriorOdds_div_priorOdds (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), posteriorOdds_def, priorOdds_def,
    posteriorMarginal_disjointPooling42_benchmark_zero]; norm_num

/-- On `disjointPooling42` at `(9 / 10, 1 / 10, 1 / 4)`, item `2` has Bayes factor `1 / 7`. -/
theorem groupTestBayesFactor_disjointPooling42_benchmark_two :
    groupTestBayesFactor (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg 2 =
      1 / 7 := by
  rw [groupTestBayesFactor_eq_posteriorOdds_div_priorOdds (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), posteriorOdds_def, priorOdds_def,
    posteriorMarginal_disjointPooling42_benchmark_two]; norm_num

/-- On the `(4, 2, 2, 1)` benchmark at `(9 / 10, 1 / 10, 1 / 4)`, the Youden cutoff `1 / 4`
classifies item `0` as `true` and item `2` as `false`. -/
theorem cutoffEstimator_disjointPooling42_youden_benchmark :
    cutoffEstimator
        (posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg)
        (1 / 4) 0 = true ∧
      cutoffEstimator
        (posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg)
        (1 / 4) 2 = false := by
  rw [cutoffEstimator_eq_true_iff, cutoffEstimator_eq_false_iff,
    posteriorMarginal_disjointPooling42_benchmark_zero,
    posteriorMarginal_disjointPooling42_benchmark_two]; norm_num

/-- Non-degeneracy witness for posterior AUC maximization on `disjointPooling42`: negating the
posterior marginal score vector strictly lowers `groupTestPosteriorAuc`. -/
theorem groupTestPosteriorAuc_disjointPooling42_neg_lt :
    groupTestPosteriorAuc (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg
        (fun i ↦ -posteriorMarginal (9 / 10) (1 / 10) (1 / 4)
          disjointPooling42 disjointOutcomePosNeg i) <
      groupTestPosteriorAuc (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg
        (posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg) := by
  refine lt_of_le_of_ne
    (groupTestPosteriorAuc_le_posteriorMarginal (by decide) (by norm_num) (by norm_num)
      (9 / 10) (1 / 10) disjointPooling42 disjointOutcomePosNeg _) fun heq ↦ ?_
  have h := (groupTestPosteriorAuc_eq_posteriorMarginal_iff (by decide) (by norm_num)
    (by norm_num) (9 / 10) (1 / 10) disjointPooling42 disjointOutcomePosNeg _).mp heq
  linarith [posteriorMarginal_disjointPooling42_benchmark_lt,
    h 0 2 posteriorMarginal_disjointPooling42_benchmark_lt]

/-- Non-degeneracy witness for Youden maximization on `disjointPooling42`: the all-negative
classification achieves strictly smaller `groupTestPosteriorYouden` than cutoff `1 / 4`. -/
theorem groupTestPosteriorYouden_disjointPooling42_const_false_lt :
    groupTestPosteriorYouden (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg
        (fun _ ↦ false) <
      groupTestPosteriorYouden (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg
        (cutoffEstimator
          (posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg)
          (1 / 4)) := by
  refine lt_of_le_of_ne
    (groupTestPosteriorYouden_le_cutoff_prevalence (by decide) (by norm_num) (by norm_num)
      (9 / 10) (1 / 10) disjointPooling42 disjointOutcomePosNeg _) ?_
  rw [← optimalGroupTestEstimator_half_half,
    groupTestPosteriorYouden_eq_one_sub_two_mul_posteriorRisk,
    groupTestPosteriorYouden_eq_one_sub_two_mul_posteriorRisk]
  intro heq
  have hrisk : groupTestPosteriorRisk (9 / 10) (1 / 10) (1 / 4) (1 / 2) (1 / 2)
        disjointPooling42 disjointOutcomePosNeg (fun _ ↦ false) =
      groupTestPosteriorRisk (9 / 10) (1 / 10) (1 / 4) (1 / 2) (1 / 2)
        disjointPooling42 disjointOutcomePosNeg
        (optimalGroupTestEstimator (9 / 10) (1 / 10) (1 / 4) (1 / 2) (1 / 2)
          disjointPooling42 disjointOutcomePosNeg) := by linarith
  have hopt := (groupTestPosteriorRisk_eq_optimal_iff (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (9 / 10) (1 / 10) disjointPooling42 disjointOutcomePosNeg
    (fun _ ↦ false)).mp hrisk 0
  have hgt : optimalCutoff (1 / 4) (1 / 2) (1 / 2) <
      posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg 0 := by
    rw [optimalCutoff_half_half, posteriorMarginal_disjointPooling42_benchmark_zero]; norm_num
  exact Bool.false_ne_true (hopt.1 hgt)

private def disjointBenchmarkOrderEquiv : Fin 4 ≃ Fin 4 where
  toFun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  invFun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Weak order-preservation (`Monotone (s ∘ σ)` along a permutation `σ` sorting `posteriorMarginal`
nondecreasingly) does not suffice to maximize `groupTestPosteriorAuc`: on `disjointPooling42` and
`disjointOutcomePosNeg` at `(9 / 10, 1 / 10, 1 / 4)`, the constant score `fun _ ↦ 0` satisfies
`Monotone (s ∘ σ)` yet achieves strictly smaller `groupTestPosteriorAuc` than
`posteriorMarginal`. -/
theorem exists_monotone_orderStat_posteriorAuc_lt :
    ∃ (σ : Fin 4 ≃ Fin 4) (s : Fin 4 → ℝ),
      Monotone (posteriorMarginal (9 / 10) (1 / 10) (1 / 4)
        disjointPooling42 disjointOutcomePosNeg ∘ σ) ∧
      Monotone (s ∘ σ) ∧
      groupTestPosteriorAuc (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg s <
        groupTestPosteriorAuc (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg
          (posteriorMarginal (9 / 10) (1 / 10) (1 / 4)
            disjointPooling42 disjointOutcomePosNeg) := by
  refine ⟨disjointBenchmarkOrderEquiv, fun _ ↦ 0, ?_, monotone_const, ?_⟩
  · intro a b hab
    change posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg
        (disjointBenchmarkOrderEquiv a) ≤
      posteriorMarginal (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg
        (disjointBenchmarkOrderEquiv b)
    rw [posteriorMarginal_disjointPooling42_benchmark_val,
      posteriorMarginal_disjointPooling42_benchmark_val]
    fin_cases a <;> fin_cases b <;> dsimp [disjointBenchmarkOrderEquiv] at hab ⊢ <;>
      first | contradiction | norm_num
  · refine lt_of_le_of_ne
      (groupTestPosteriorAuc_le_posteriorMarginal (by decide) (by norm_num) (by norm_num)
        (9 / 10) (1 / 10) disjointPooling42 disjointOutcomePosNeg _) fun heq ↦ ?_
    have h := (groupTestPosteriorAuc_eq_posteriorMarginal_iff (by decide) (by norm_num)
      (by norm_num) (9 / 10) (1 / 10) disjointPooling42 disjointOutcomePosNeg _).mp heq
    exact lt_irrefl (0 : ℝ) (h 0 2 posteriorMarginal_disjointPooling42_benchmark_lt)

/-- Replacing the true-negative baseline `(1 - θ) * uTN` in the linear expansion of
`groupTestUtility` by `(1 - θ) * uFP` fails for `N = 4`, `θ = 1 / 4`, and positive risk weights
induced by `uTP = 1`, `uFN = 0`, `uFP = 0`, `uTN = 1`. -/
theorem groupTestUtility_ne_printed_fp_baseline :
    groupTestUtility (1 / 4) 1 0 0 1 (fun _ : Fin 4 ↦ false) (fun _ : Fin 4 ↦ false) ≠
      (1 / 4) * 1 + (1 - 1 / 4) * 0 +
        (1 / 4) * (0 - 1) * groupTestFnr (1 / 4) (fun _ : Fin 4 ↦ false) (fun _ : Fin 4 ↦ false) +
        (1 - 1 / 4) * (0 - 1) *
          groupTestFpr (1 / 4) (fun _ : Fin 4 ↦ false) (fun _ : Fin 4 ↦ false) := by
  have hfnr : groupTestFnr (1 / 4) (fun _ : Fin 4 ↦ false) (fun _ : Fin 4 ↦ false) = 0 := by
    simp [groupTestFnr_def]
  have hfpr : groupTestFpr (1 / 4) (fun _ : Fin 4 ↦ false) (fun _ : Fin 4 ↦ false) = 0 := by
    simp [groupTestFpr_def]
  rw [groupTestUtility_eq_add_fnr_fpr, hfnr, hfpr]
  norm_num

/-- Normalizing the posterior expectation of false positives by `N * θ` instead of `N * (1 - θ)`
differs from `groupTestPosteriorFpr` on `disjointPooling42` and `disjointOutcomePosNeg` at
`(9 / 10, 1 / 10, 1 / 4)` with `xHat = fun _ ↦ true`. -/
theorem posteriorFpr_ne_printed_prevalence_denom :
    (∑ x : Fin 4 → Bool,
        groupTestPosterior (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg x *
          ((∑ i : Fin 4, (1 - boolReal (x i)) * boolReal ((fun _ : Fin 4 ↦ true) i)) /
            ((4 : ℝ) * (1 / 4)))) ≠
      groupTestPosteriorFpr (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg
        (fun _ : Fin 4 ↦ true) := by
  have hZ : groupTestPartition (9 / 10) (1 / 10) (1 / 4)
      disjointPooling42 disjointOutcomePosNeg ≠ 0 := by
    rw [groupTestPartition_disjointPooling42_benchmark]; norm_num
  have hlhs : (∑ x : Fin 4 → Bool,
        groupTestPosterior (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg x *
          ((∑ i : Fin 4, (1 - boolReal (x i)) * boolReal ((fun _ : Fin 4 ↦ true) i)) /
            ((4 : ℝ) * (1 / 4)))) =
      3 * groupTestPosteriorFpr (9 / 10) (1 / 10) (1 / 4) disjointPooling42 disjointOutcomePosNeg
        (fun _ : Fin 4 ↦ true) := by
    rw [groupTestPosteriorFpr_eq_sum_posterior hZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [groupTestFpr_def]; ring
  have hrhs : groupTestPosteriorFpr (9 / 10) (1 / 10) (1 / 4)
      disjointPooling42 disjointOutcomePosNeg (fun _ : Fin 4 ↦ true) = 32 / 33 := by
    rw [groupTestPosteriorFpr_def, Fin.sum_univ_four]
    simp_rw [posteriorMarginal_disjointPooling42_benchmark_val, boolReal_true]
    dsimp; norm_num
  rw [hlhs, hrhs]; norm_num

/-- Omitting the factor `2` in `1 - 2 * groupTestRisk θ (1 / 2) (1 / 2) x0 xHat` fails to equal
`groupTestYouden θ x0 xHat` at `N = 4`, `θ = 1 / 4`, `x0 = fun i ↦ decide (i = 0)`, and
`xHat = fun _ ↦ false`. -/
theorem groupTestYouden_ne_one_sub_half_risk :
    groupTestYouden (1 / 4) (fun i : Fin 4 ↦ decide (i = 0)) (fun _ : Fin 4 ↦ false) ≠
      1 - groupTestRisk (1 / 4) (1 / 2) (1 / 2)
        (fun i : Fin 4 ↦ decide (i = 0)) (fun _ : Fin 4 ↦ false) := by
  have hfnr : groupTestFnr (1 / 4)
      (fun i : Fin 4 ↦ decide (i = 0)) (fun _ : Fin 4 ↦ false) = 1 := by
    rw [groupTestFnr_def, Fin.sum_univ_four]
    simp_rw [boolReal_def]; dsimp; norm_num
  have hfpr : groupTestFpr (1 / 4)
      (fun i : Fin 4 ↦ decide (i = 0)) (fun _ : Fin 4 ↦ false) = 0 := by
    simp [groupTestFpr_def]
  rw [groupTestYouden_eq_one_sub_two_mul_risk, groupTestRisk_def, hfnr, hfpr]
  norm_num

end Benchmark

attribute [nolint defsWithUnderscore]
  constrainedMarginalLikelihood cutoffEstimator groupTestBayesFactor groupTestExactPosteriorAuc
  groupTestExpectedAuc groupTestExpectedMse groupTestExpectedRisk groupTestExpectedYouden
  groupTestFnr groupTestFpr groupTestPosteriorAuc groupTestPosteriorFnr groupTestPosteriorFpr
  groupTestPosteriorRisk groupTestPosteriorYouden groupTestRisk groupTestSampleAuc groupTestTnr
  groupTestTpr groupTestUtility groupTestYouden optimalCutoff optimalGroupTestEstimator
  posteriorOdds priorOdds

end Papers.arxiv_2110_10877
