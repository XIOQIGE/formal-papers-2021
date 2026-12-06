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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linter.Style

/-!
# Replica-Symmetric Cavity Operators, Population Dynamics, and Distributional ROC Analysis

Borel probability-measure replica-symmetric (RS) cavity density-evolution operators, population
dynamics recursion, exponential moment-generating series, variational log-kernel saddle-point
identities, measure-level ROC curves, and group-testing ROC effectiveness analysis from Section IV
and Appendices C.2--C.3 of Ayaka Sakata and Yoshiyuki Kabashima, *Decision Theoretic Cutoff and ROC
Analysis for Bayesian Optimal Group Testing*, arXiv:2110.10877
(`GT_ROC_IEEE_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2110_10877.rsItemCombineMeasure`, `Papers.arxiv_2110_10877.rsItemCavityUpdate`,
  `Papers.arxiv_2110_10877.rsScoreDistPlus`, `Papers.arxiv_2110_10877.rsScoreDistMinus`,
  `Papers.arxiv_2110_10877.rsPriorMixtureMeasure`,
  `Papers.arxiv_2110_10877.rsPoolCavityUpdatePlus`,
  `Papers.arxiv_2110_10877.rsPoolCavityUpdateMinus`
* `Papers.arxiv_2110_10877.rsPoolCavityUpdateMinus_real_eq_sub`,
  `Papers.arxiv_2110_10877.integral_rsPoolCavityUpdateMinus_eq_sub`
* `Papers.arxiv_2110_10877.pdStep`, `Papers.arxiv_2110_10877.pdTrajectory`,
  `Papers.arxiv_2110_10877.pdStandardInit`, `Papers.arxiv_2110_10877.IsRsSaddlePoint`
* `Papers.arxiv_2110_10877.rsScoreMomentPlus`, `Papers.arxiv_2110_10877.rsScoreMomentMinus`,
  `Papers.arxiv_2110_10877.tsum_rsScoreMomentPlus_eq_integral_exp`,
  `Papers.arxiv_2110_10877.tsum_rsScoreMomentMinus_eq_integral_exp`
* `Papers.arxiv_2110_10877.rsItemLagrangeMultiplier`,
  `Papers.arxiv_2110_10877.integral_log_bernoulliKernel_rsItemCavityUpdate`,
  `Papers.arxiv_2110_10877.integral_log_bernoulliKernel_rsItemCavityUpdate_lagrange`,
  `Papers.arxiv_2110_10877.integral_log_bernoulliKernel_rsPoolCavityUpdatePlus`,
  `Papers.arxiv_2110_10877.integral_log_bernoulliKernel_rsPoolCavityUpdateMinus`
* `Papers.arxiv_2110_10877.rsRocTpr`, `Papers.arxiv_2110_10877.rsRocFpr`,
  `Papers.arxiv_2110_10877.rsRocYouden`,
  `Papers.arxiv_2110_10877.IsRocSuperiorToIndividualTest`
* `Papers.arxiv_2110_10877.isRsSaddlePoint_c_eq_one`,
  `Papers.arxiv_2110_10877.pdTrajectory_c_eq_one_two`,
  `Papers.arxiv_2110_10877.isRsSaddlePoint_k_eq_one`,
  `Papers.arxiv_2110_10877.distributionalAuc_rsScoreDist_one_one`,
  `Papers.arxiv_2110_10877.not_isRocSuperiorToIndividualTest_one_one`,
  `Papers.arxiv_2110_10877.isRocSuperiorToIndividualTest_one_three_benchmark`

## Source correspondence

* `GT_ROC_IEEE_arxiv.tex`:
  - Sec. IV, Eqs. (45)--(51) (ll. 926--980): `rsItemCombineMeasure`,
    `rsItemCavityUpdate`, `rsScoreDistPlus`, `rsScoreDistMinus`, `rsPriorMixtureMeasure`,
    `rsPoolCavityUpdatePlus`, `rsPoolCavityUpdateMinus`,
    `rsPoolCavityUpdateMinus_real_eq_sub`, `integral_rsPoolCavityUpdateMinus_eq_sub`.
  - Sec. IV-A, Eqs. (52)--(54),
    Fig. 3 (ll. 981--1154) & Sec. V-B (ll. 1627--1635): `pdStep`, `pdTrajectory`,
    `pdStandardInit`, `IsRsSaddlePoint`, `isProbabilityMeasure_pdTrajectory`.
  - Sec. IV-B--IV-C, Fig. 5 (ll. 1156--1306): `rsRocTpr`,
    `rsRocFpr`, `rsRocYouden`, `IsRocSuperiorToIndividualTest`, `isRsSaddlePoint_c_eq_one`,
    `isRsSaddlePoint_k_eq_one`, `distributionalAuc_rsScoreDist_one_one`,
    `not_isRocSuperiorToIndividualTest_one_one`,
    `isRocSuperiorToIndividualTest_one_three_benchmark`.
  - Appendix C.2, Eqs. (103)--(104) (ll. 2228--2244):
    `rsScoreMomentPlus`, `rsScoreMomentMinus`, `summable_rsScoreMomentPlus`,
    `summable_rsScoreMomentMinus`, `tsum_rsScoreMomentPlus_eq_integral_exp`,
    `tsum_rsScoreMomentMinus_eq_integral_exp`.
  - Appendix C.3 (ll. 2262--2305): `rsItemLagrangeMultiplier`,
    `integral_log_bernoulliKernel_rsItemCavityUpdate`,
    `integral_log_bernoulliKernel_rsItemCavityUpdate_lagrange`,
    `integral_log_bernoulliKernel_rsPoolCavityUpdatePlus`,
    `integral_log_bernoulliKernel_rsPoolCavityUpdateMinus`.

## Formalization Notes

Two pseudocode indexing typos in Algorithm 1 (ll. 1040--1089) are
corrected in `pdStep`, `rsScoreDistPlus`, and `rsScoreDistMinus` to match
Eq. (52), and Eq. (46):
1. On l. 1051, the negative conjugate cavity sample draws from $\hat{\bm{\pi}}^-$
   ($\hat{\mu}_\gamma^- \gets \hat{\pi}_{i^-}^-$) rather than $\hat{\pi}_{i^-}^+$.
2. On ll. 1080--1081, evaluating $P_\rho^\pm(\rho)$ draws $C$ conjugate cavity components from
   $\hat{\bm{\pi}}^\pm$ ($\hat{\mu}_\gamma^\pm \gets \hat{\pi}_{i^\pm}^\pm$) rather than
   $\pi_{i^\pm}^\pm$ (consistent with Eqs. (45)--(46) and l. 1037).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2110_10877

/-! ### 1. Borel Probability-Measure RS Cavity and Score Operators -/

section CavityOperators

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma sigmaFinite_bool_ite (b : Bool) (pi0 pi1 : Measure ℝ)
    [SigmaFinite pi0] [SigmaFinite pi1] : SigmaFinite (if b then pi1 else pi0) := by
  cases b <;> dsimp <;> infer_instance

private lemma isProbabilityMeasure_bool_ite (b : Bool) (pi0 pi1 : Measure ℝ)
    [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1] :
    IsProbabilityMeasure (if b then pi1 else pi0) := by
  cases b <;> dsimp <;> infer_instance

private lemma ae_forall_mem_measure_pi {d : ℕ} {μ : Fin d → Measure ℝ}
    [∀ k, SigmaFinite (μ k)] {S : Set ℝ} (hμ : ∀ k, μ k Sᶜ = 0) :
    ∀ᵐ x ∂Measure.pi μ, ∀ k, x k ∈ S := by
  rw [ae_iff]
  have hcompl : {x : Fin d → ℝ | ¬ ∀ k, x k ∈ S} = ⋃ k : Fin d, {x : Fin d → ℝ | x k ∈ Sᶜ} := by
    ext x; simp
  rw [hcompl, measure_iUnion_null_iff]; intro k
  classical
  have hrect : {x : Fin d → ℝ | x k ∈ Sᶜ} =
      Set.pi Set.univ (fun j : Fin d ↦ if j = k then Sᶜ else Set.univ) := by ext x; simp
  rw [hrect, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hμ k])

private lemma map_compl_eq_zero_of_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {T : Set β} (hT : MeasurableSet T)
    (hae : ∀ᵐ x ∂μ, f x ∈ T) : (μ.map f) Tᶜ = 0 := by
  rw [Measure.map_apply hf hT.compl]; exact ae_iff.mp hae

private lemma poolCombine_map_compl_Ioo_eq_zero {d : ℕ} {μ : Fin d → Measure ℝ}
    [∀ k, SigmaFinite (μ k)] (hμ : ∀ k, μ k (Set.Icc 0 1)ᶜ = 0) {u w : ℝ} (hu : 0 < u)
    (hw : 0 < w) : ((Measure.pi μ).map (cavityPoolCombine u w)) (Set.Ioo 0 1)ᶜ = 0 := by
  refine map_compl_eq_zero_of_ae (measurable_cavityPoolCombine u w) measurableSet_Ioo ?_
  filter_upwards [ae_forall_mem_measure_pi hμ] with m hm using cavityPoolCombine_mem_Ioo hu hw hm

private lemma poolCombine_map_compl_Icc_eq_zero {d : ℕ} {μ : Fin d → Measure ℝ}
    [∀ k, SigmaFinite (μ k)] (hμ : ∀ k, μ k (Set.Icc 0 1)ᶜ = 0) {u w : ℝ} (hu : 0 < u)
    (hw : 0 < w) : ((Measure.pi μ).map (cavityPoolCombine u w)) (Set.Icc 0 1)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr Set.Ioo_subset_Icc_self)
    (poolCombine_map_compl_Ioo_eq_zero hμ hu hw)

private lemma isProbabilityMeasure_convex_add {μ₀ μ₁ : Measure ℝ} {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    IsProbabilityMeasure (ENNReal.ofReal p • μ₀ + ENNReal.ofReal (1 - p) • μ₁) := by
  rw [isProbabilityMeasure_iff]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
    ← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁), add_sub_cancel, ENNReal.ofReal_one]

private lemma measure_map_finset_sum {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

private lemma measure_pi_dirac_eq {d : ℕ} (v : Fin d → ℝ) :
    Measure.pi (fun k : Fin d ↦ Measure.dirac (v k)) = Measure.dirac v := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' v (MeasurableSet.univ_pi hs)]
  classical
  by_cases hv : ∀ k : Fin d, v k ∈ s k
  · rw [Set.indicator_of_mem (Set.mem_pi.mpr fun k _ ↦ hv k)]
    symm; refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [Measure.dirac_apply' (v k) (hs k), Set.indicator_of_mem (hv k)]; rfl
  · rw [Set.indicator_of_notMem (fun h ↦ hv fun k ↦ Set.mem_pi.mp h k (Set.mem_univ k))]
    push Not at hv; rcases hv with ⟨k₀, hk₀⟩
    symm; refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    rw [Measure.dirac_apply' (v k₀) (hs k₀), Set.indicator_of_notMem hk₀]

/-- Pushforward law of `d` independent cavity messages drawn from `piHat` through
`cavityItemCombine θ`. -/
noncomputable def rsItemCombineMeasure (θ : ℝ) (d : ℕ) (piHat : Measure ℝ) : Measure ℝ :=
  (Measure.pi fun _ : Fin d ↦ piHat).map (cavityItemCombine θ)
theorem rsItemCombineMeasure_def (θ : ℝ) (d : ℕ) (piHat : Measure ℝ) :
    rsItemCombineMeasure θ d piHat =
      (Measure.pi fun _ : Fin d ↦ piHat).map (cavityItemCombine θ) := by rfl

/-- Whenever `piHat` is a probability measure, `rsItemCombineMeasure θ d piHat` is a probability
measure. -/
theorem isProbabilityMeasure_rsItemCombineMeasure (θ : ℝ) (d : ℕ) (piHat : Measure ℝ)
    [IsProbabilityMeasure piHat] : IsProbabilityMeasure (rsItemCombineMeasure θ d piHat) := by
  rw [rsItemCombineMeasure_def]; infer_instance
instance instIsProbabilityMeasureRsItemCombineMeasure (θ : ℝ) (d : ℕ) (piHat : Measure ℝ)
    [IsProbabilityMeasure piHat] : IsProbabilityMeasure (rsItemCombineMeasure θ d piHat) :=
  isProbabilityMeasure_rsItemCombineMeasure θ d piHat

/-- Change-of-variables formula for integrating against `rsItemCombineMeasure θ d piHat`. -/
theorem integral_rsItemCombineMeasure (θ : ℝ) (d : ℕ) (piHat : Measure ℝ) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (rsItemCombineMeasure θ d piHat)) :
    ∫ ρ, g ρ ∂(rsItemCombineMeasure θ d piHat) =
      ∫ mHat : Fin d → ℝ, g (cavityItemCombine θ mHat) ∂(Measure.pi fun _ : Fin d ↦ piHat) :=
  integral_map (measurable_cavityItemCombine θ).aemeasurable hg

/-- `[0, 1]` concentration of `rsItemCombineMeasure` for `θ ∈ [0, 1]`. -/
theorem rsItemCombineMeasure_compl_Icc_eq_zero {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (d : ℕ)
    (piHat : Measure ℝ) [IsProbabilityMeasure piHat] (hpiHat : piHat (Set.Icc 0 1)ᶜ = 0) :
    rsItemCombineMeasure θ d piHat (Set.Icc 0 1)ᶜ = 0 := by
  refine map_compl_eq_zero_of_ae (measurable_cavityItemCombine θ) measurableSet_Icc ?_
  filter_upwards [ae_forall_mem_measure_pi (fun _ : Fin d ↦ hpiHat)] with mHat hmHat
  exact cavityItemCombine_mem_Icc hθ₀ hθ₁ hmHat

/-- `(0, 1)` concentration of `rsItemCombineMeasure` for `θ ∈ (0, 1)`. -/
theorem rsItemCombineMeasure_compl_Ioo_eq_zero {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (d : ℕ)
    (piHat : Measure ℝ) [IsProbabilityMeasure piHat] (hpiHat : piHat (Set.Ioo 0 1)ᶜ = 0) :
    rsItemCombineMeasure θ d piHat (Set.Ioo 0 1)ᶜ = 0 := by
  refine map_compl_eq_zero_of_ae (measurable_cavityItemCombine θ) measurableSet_Ioo ?_
  filter_upwards [ae_forall_mem_measure_pi (fun _ : Fin d ↦ hpiHat)] with mHat hmHat
  exact cavityItemCombine_mem_Ioo hθ₀ hθ₁ hmHat

/-- Replica-symmetric variable-node cavity update $\pi(\mu \mid x^{(0)})$ combining `C - 1`
independent conjugate cavity draws from `piHat` at prior prevalence `θ`. -/
noncomputable def rsItemCavityUpdate (θ : ℝ) (C : ℕ) (piHat : Measure ℝ) : Measure ℝ :=
  rsItemCombineMeasure θ (C - 1) piHat
theorem rsItemCavityUpdate_def (θ : ℝ) (C : ℕ) (piHat : Measure ℝ) :
    rsItemCavityUpdate θ C piHat = rsItemCombineMeasure θ (C - 1) piHat := by rfl

/-- `rsItemCavityUpdate θ C piHat` is a probability measure whenever `piHat` is. -/
theorem isProbabilityMeasure_rsItemCavityUpdate (θ : ℝ) (C : ℕ) (piHat : Measure ℝ)
    [IsProbabilityMeasure piHat] : IsProbabilityMeasure (rsItemCavityUpdate θ C piHat) :=
  isProbabilityMeasure_rsItemCombineMeasure θ (C - 1) piHat
instance instIsProbabilityMeasureRsItemCavityUpdate (θ : ℝ) (C : ℕ) (piHat : Measure ℝ)
    [IsProbabilityMeasure piHat] : IsProbabilityMeasure (rsItemCavityUpdate θ C piHat) :=
  isProbabilityMeasure_rsItemCavityUpdate θ C piHat

/-- At column degree `C = 1`, `rsItemCavityUpdate θ 1 piHat = Measure.dirac θ`. -/
@[simp, grind =]
theorem rsItemCavityUpdate_one (θ : ℝ) (piHat : Measure ℝ) [IsProbabilityMeasure piHat] :
    rsItemCavityUpdate θ 1 piHat = Measure.dirac θ := by
  rw [rsItemCavityUpdate_def, Nat.sub_self, rsItemCombineMeasure_def]
  have hconst : (cavityItemCombine θ : (Fin 0 → ℝ) → ℝ) = fun _ ↦ θ :=
    funext fun mHat ↦ cavityItemCombine_isEmpty θ mHat
  rw [hconst, Measure.map_const, measure_univ, one_smul]

/-- `[0, 1]` concentration of `rsItemCavityUpdate`. -/
theorem rsItemCavityUpdate_compl_Icc_eq_zero {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (C : ℕ)
    (piHat : Measure ℝ) [IsProbabilityMeasure piHat] (hpiHat : piHat (Set.Icc 0 1)ᶜ = 0) :
    rsItemCavityUpdate θ C piHat (Set.Icc 0 1)ᶜ = 0 :=
  rsItemCombineMeasure_compl_Icc_eq_zero hθ₀ hθ₁ (C - 1) piHat hpiHat

/-- `(0, 1)` concentration of `rsItemCavityUpdate`. -/
theorem rsItemCavityUpdate_compl_Ioo_eq_zero {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (C : ℕ)
    (piHat : Measure ℝ) [IsProbabilityMeasure piHat] (hpiHat : piHat (Set.Ioo 0 1)ᶜ = 0) :
    rsItemCavityUpdate θ C piHat (Set.Ioo 0 1)ᶜ = 0 :=
  rsItemCombineMeasure_compl_Ioo_eq_zero hθ₀ hθ₁ (C - 1) piHat hpiHat

/-- Replica-symmetric posterior marginal law $P_\rho^+(\rho)$ of defective items. -/
noncomputable def rsScoreDistPlus (θ : ℝ) (C : ℕ) (piHat1 : Measure ℝ) : Measure ℝ :=
  rsItemCombineMeasure θ C piHat1
theorem rsScoreDistPlus_def (θ : ℝ) (C : ℕ) (piHat1 : Measure ℝ) :
    rsScoreDistPlus θ C piHat1 = rsItemCombineMeasure θ C piHat1 := by rfl

/-- `rsScoreDistPlus θ C piHat1` is a probability measure whenever `piHat1` is. -/
theorem isProbabilityMeasure_rsScoreDistPlus (θ : ℝ) (C : ℕ) (piHat1 : Measure ℝ)
    [IsProbabilityMeasure piHat1] : IsProbabilityMeasure (rsScoreDistPlus θ C piHat1) :=
  isProbabilityMeasure_rsItemCombineMeasure θ C piHat1
instance instIsProbabilityMeasureRsScoreDistPlus (θ : ℝ) (C : ℕ) (piHat1 : Measure ℝ)
    [IsProbabilityMeasure piHat1] : IsProbabilityMeasure (rsScoreDistPlus θ C piHat1) :=
  isProbabilityMeasure_rsScoreDistPlus θ C piHat1

/-- Replica-symmetric posterior marginal law $P_\rho^-(\rho)$ of non-defective items. -/
noncomputable def rsScoreDistMinus (θ : ℝ) (C : ℕ) (piHat0 : Measure ℝ) : Measure ℝ :=
  rsItemCombineMeasure θ C piHat0
theorem rsScoreDistMinus_def (θ : ℝ) (C : ℕ) (piHat0 : Measure ℝ) :
    rsScoreDistMinus θ C piHat0 = rsItemCombineMeasure θ C piHat0 := by rfl

/-- `rsScoreDistMinus θ C piHat0` is a probability measure whenever `piHat0` is. -/
theorem isProbabilityMeasure_rsScoreDistMinus (θ : ℝ) (C : ℕ) (piHat0 : Measure ℝ)
    [IsProbabilityMeasure piHat0] : IsProbabilityMeasure (rsScoreDistMinus θ C piHat0) :=
  isProbabilityMeasure_rsItemCombineMeasure θ C piHat0
instance instIsProbabilityMeasureRsScoreDistMinus (θ : ℝ) (C : ℕ) (piHat0 : Measure ℝ)
    [IsProbabilityMeasure piHat0] : IsProbabilityMeasure (rsScoreDistMinus θ C piHat0) :=
  isProbabilityMeasure_rsScoreDistMinus θ C piHat0

/-- Prior-weighted cavity mixture $(1 - \theta) \pi_0 + \theta \pi_1$. -/
noncomputable def rsPriorMixtureMeasure (θ : ℝ) (pi0 pi1 : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - θ) • pi0 + ENNReal.ofReal θ • pi1
theorem rsPriorMixtureMeasure_def (θ : ℝ) (pi0 pi1 : Measure ℝ) :
    rsPriorMixtureMeasure θ pi0 pi1 =
      ENNReal.ofReal (1 - θ) • pi0 + ENNReal.ofReal θ • pi1 := by rfl

private instance instIsFiniteMeasureRsPriorMixtureMeasure (θ : ℝ) (pi0 pi1 : Measure ℝ)
    [IsFiniteMeasure pi0] [IsFiniteMeasure pi1] :
    IsFiniteMeasure (rsPriorMixtureMeasure θ pi0 pi1) :=
  ⟨by
    rw [rsPriorMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top pi0 _),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top pi1 _)⟩⟩

/-- For `θ ∈ [0, 1]`, `rsPriorMixtureMeasure θ pi0 pi1` is a probability measure. -/
theorem isProbabilityMeasure_rsPriorMixtureMeasure {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (pi0 pi1 : Measure ℝ) [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1] :
    IsProbabilityMeasure (rsPriorMixtureMeasure θ pi0 pi1) := by
  rw [rsPriorMixtureMeasure_def, add_comm]; exact isProbabilityMeasure_convex_add hθ₀ hθ₁

private lemma measure_pi_rsPriorMixtureMeasure {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (d : ℕ)
    (pi0 pi1 : Measure ℝ) [IsFiniteMeasure pi0] [IsFiniteMeasure pi1] :
    (Measure.pi fun _ : Fin d ↦ rsPriorMixtureMeasure θ pi0 pi1) =
      ∑ u : Fin d → Bool, ENNReal.ofReal (∏ k : Fin d, if u k then θ else 1 - θ) •
        Measure.pi (fun k : Fin d ↦ if u k then pi1 else pi0) := by
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [finset_sum_measure_apply]
  have hterm : ∀ u : Fin d → Bool,
      (ENNReal.ofReal (∏ k : Fin d, if u k then θ else 1 - θ) •
          Measure.pi (fun k : Fin d ↦ if u k then pi1 else pi0)) (Set.pi Set.univ s) =
        ∏ k : Fin d, (ENNReal.ofReal (if u k then θ else 1 - θ) *
          (if u k then pi1 else pi0) (s k)) := fun u ↦ by
    have : ∀ j : Fin d, SigmaFinite (if u j then pi1 else pi0) :=
      fun j ↦ sigmaFinite_bool_ite (u j) pi0 pi1
    rw [smul_apply, smul_eq_mul, Measure.pi_pi,
      ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ by cases u k <;> simp <;> linarith),
      Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (k : Fin d) (b : Bool) ↦
    ENNReal.ofReal (if b then θ else 1 - θ) * (if b then pi1 else pi0) (s k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool, rsPriorMixtureMeasure_def, add_apply, smul_apply, smul_apply]
  simp [add_comm]

/-- Positive-item conjugate pool cavity update $\hat{\pi}(\hat{\mu} \mid 1)$. -/
noncomputable def rsPoolCavityUpdatePlus (pTP pFP θ : ℝ) (K : ℕ)
    (pi0 pi1 : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal pTP • (Measure.pi fun _ : Fin (K - 1) ↦ rsPriorMixtureMeasure θ pi0 pi1).map
      (cavityPoolCombine pTP pFP) +
    ENNReal.ofReal (1 - pTP) •
      (Measure.pi fun _ : Fin (K - 1) ↦ rsPriorMixtureMeasure θ pi0 pi1).map
        (cavityPoolCombine (1 - pTP) (1 - pFP))
theorem rsPoolCavityUpdatePlus_def (pTP pFP θ : ℝ) (K : ℕ) (pi0 pi1 : Measure ℝ) :
    rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1 =
      ENNReal.ofReal pTP • (Measure.pi fun _ : Fin (K - 1) ↦ rsPriorMixtureMeasure θ pi0 pi1).map
          (cavityPoolCombine pTP pFP) +
        ENNReal.ofReal (1 - pTP) •
          (Measure.pi fun _ : Fin (K - 1) ↦ rsPriorMixtureMeasure θ pi0 pi1).map
            (cavityPoolCombine (1 - pTP) (1 - pFP)) := by rfl

/-- For `pTP, θ ∈ [0, 1]`, `rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1` is a probability measure. -/
theorem isProbabilityMeasure_rsPoolCavityUpdatePlus {pTP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (pFP : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (K : ℕ) (pi0 pi1 : Measure ℝ)
    [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1] :
    IsProbabilityMeasure (rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1) := by
  have := isProbabilityMeasure_rsPriorMixtureMeasure hθ₀ hθ₁ pi0 pi1
  rw [rsPoolCavityUpdatePlus_def]; exact isProbabilityMeasure_convex_add hpTP₀ hpTP₁

/-- Change-of-variables formula for integrating against `rsPoolCavityUpdatePlus`. -/
theorem integral_rsPoolCavityUpdatePlus {pTP : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (pFP θ : ℝ) (K : ℕ) (pi0 pi1 : Measure ℝ) {g : ℝ → ℝ}
    (hg₁ : Integrable g ((Measure.pi fun _ : Fin (K - 1) ↦ rsPriorMixtureMeasure θ pi0 pi1).map
      (cavityPoolCombine pTP pFP)))
    (hg₂ : Integrable g ((Measure.pi fun _ : Fin (K - 1) ↦ rsPriorMixtureMeasure θ pi0 pi1).map
      (cavityPoolCombine (1 - pTP) (1 - pFP)))) :
    ∫ mHat, g mHat ∂(rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1) =
      pTP * ∫ mVec : Fin (K - 1) → ℝ, g (cavityPoolCombine pTP pFP mVec)
          ∂(Measure.pi fun _ : Fin (K - 1) ↦ rsPriorMixtureMeasure θ pi0 pi1) +
        (1 - pTP) * ∫ mVec : Fin (K - 1) → ℝ, g (cavityPoolCombine (1 - pTP) (1 - pFP) mVec)
          ∂(Measure.pi fun _ : Fin (K - 1) ↦ rsPriorMixtureMeasure θ pi0 pi1) := by
  rw [rsPoolCavityUpdatePlus_def,
    integral_add_measure (hg₁.smul_measure ENNReal.ofReal_ne_top)
      (hg₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hpTP₀,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hpTP₁), smul_eq_mul, smul_eq_mul,
    integral_map (measurable_cavityPoolCombine pTP pFP).aemeasurable hg₁.aestronglyMeasurable,
    integral_map (measurable_cavityPoolCombine (1 - pTP) (1 - pFP)).aemeasurable
      hg₂.aestronglyMeasurable]

/-- `(0, 1)` concentration of `rsPoolCavityUpdatePlus` when `pTP, pFP ∈ (0, 1)` and `pi0`, `pi1`
concentrate on `[0, 1]`. -/
theorem rsPoolCavityUpdatePlus_compl_Ioo_eq_zero {pTP pFP : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (θ : ℝ) (K : ℕ) (pi0 pi1 : Measure ℝ) [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1]
    (hpi0 : pi0 (Set.Icc 0 1)ᶜ = 0) (hpi1 : pi1 (Set.Icc 0 1)ᶜ = 0) :
    rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1 (Set.Ioo 0 1)ᶜ = 0 := by
  have hmix : rsPriorMixtureMeasure θ pi0 pi1 (Set.Icc 0 1)ᶜ = 0 := by
    rw [rsPriorMixtureMeasure_def, add_apply, smul_apply, smul_apply]; simp [hpi0, hpi1]
  rw [rsPoolCavityUpdatePlus_def, add_apply, smul_apply, smul_apply,
    poolCombine_map_compl_Ioo_eq_zero (fun _ : Fin (K - 1) ↦ hmix) hpTP₀ hpFP₀,
    poolCombine_map_compl_Ioo_eq_zero (fun _ : Fin (K - 1) ↦ hmix)
      (sub_pos.mpr hpTP₁) (sub_pos.mpr hpFP₁)]
  simp

/-- Negative-item conjugate pool cavity update $\hat{\pi}(\hat{\mu} \mid 0)$ defined without
`ℝ≥0∞` measure subtraction as the positive mixture over latent neighbor states
`u : Fin (K - 1) → Bool`. -/
noncomputable def rsPoolCavityUpdateMinus (pTP pFP θ : ℝ) (K : ℕ)
    (pi0 pi1 : Measure ℝ) : Measure ℝ :=
  ∑ u : Fin (K - 1) → Bool,
    ENNReal.ofReal (∏ k : Fin (K - 1), if u k then θ else 1 - θ) •
      (let pPos := if (∃ k, u k = true) then pTP else pFP
       let prodU := Measure.pi fun k : Fin (K - 1) ↦ if u k then pi1 else pi0
       ENNReal.ofReal pPos • prodU.map (cavityPoolCombine pTP pFP) +
         ENNReal.ofReal (1 - pPos) • prodU.map (cavityPoolCombine (1 - pTP) (1 - pFP)))
theorem rsPoolCavityUpdateMinus_def (pTP pFP θ : ℝ) (K : ℕ) (pi0 pi1 : Measure ℝ) :
    rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1 =
      ∑ u : Fin (K - 1) → Bool,
        ENNReal.ofReal (∏ k : Fin (K - 1), if u k then θ else 1 - θ) •
          (let pPos := if (∃ k, u k = true) then pTP else pFP
           let prodU := Measure.pi fun k : Fin (K - 1) ↦ if u k then pi1 else pi0
           ENNReal.ofReal pPos • prodU.map (cavityPoolCombine pTP pFP) +
             ENNReal.ofReal (1 - pPos) •
               prodU.map (cavityPoolCombine (1 - pTP) (1 - pFP))) := by rfl

/-- For `pTP, pFP, θ ∈ [0, 1]`, `rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1` is a probability
measure. -/
theorem isProbabilityMeasure_rsPoolCavityUpdateMinus {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (K : ℕ) (pi0 pi1 : Measure ℝ)
    [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1] :
    IsProbabilityMeasure (rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1) := by
  rw [isProbabilityMeasure_iff, rsPoolCavityUpdateMinus_def, finset_sum_measure_apply]
  have hterm : ∀ u : Fin (K - 1) → Bool,
      (ENNReal.ofReal (∏ k : Fin (K - 1), if u k then θ else 1 - θ) •
        (let pPos := if (∃ k, u k = true) then pTP else pFP
         let prodU := Measure.pi fun k : Fin (K - 1) ↦ if u k then pi1 else pi0
         ENNReal.ofReal pPos • prodU.map (cavityPoolCombine pTP pFP) +
           ENNReal.ofReal (1 - pPos) • prodU.map (cavityPoolCombine (1 - pTP) (1 - pFP))))
        Set.univ = ENNReal.ofReal (bernoulliItemPrior θ u) := fun u ↦ by
    have : ∀ k : Fin (K - 1), IsProbabilityMeasure (if u k then pi1 else pi0) :=
      fun k ↦ isProbabilityMeasure_bool_ite (u k) pi0 pi1
    have hpPos : (if (∃ k, u k = true) then pTP else pFP) ∈ Set.Icc 0 1 := by
      split_ifs <;> exact ⟨by assumption, by assumption⟩
    have hprob := isProbabilityMeasure_convex_add
      (μ₀ := (Measure.pi fun k : Fin (K - 1) ↦ if u k then pi1 else pi0).map
        (cavityPoolCombine pTP pFP))
      (μ₁ := (Measure.pi fun k : Fin (K - 1) ↦ if u k then pi1 else pi0).map
        (cavityPoolCombine (1 - pTP) (1 - pFP))) hpPos.1 hpPos.2
    rw [smul_apply, hprob.measure_univ, smul_eq_mul, mul_one, bernoulliItemPrior_def]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ bernoulliItemPrior_nonneg hθ₀ hθ₁ u),
    sum_bernoulliItemPrior, ENNReal.ofReal_one]

/-- `(0, 1)` concentration of `rsPoolCavityUpdateMinus` when `pTP, pFP ∈ (0, 1)` and `pi0`, `pi1`
concentrate on `[0, 1]`. -/
theorem rsPoolCavityUpdateMinus_compl_Ioo_eq_zero {pTP pFP : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (θ : ℝ) (K : ℕ) (pi0 pi1 : Measure ℝ) [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1]
    (hpi0 : pi0 (Set.Icc 0 1)ᶜ = 0) (hpi1 : pi1 (Set.Icc 0 1)ᶜ = 0) :
    rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1 (Set.Ioo 0 1)ᶜ = 0 := by
  rw [rsPoolCavityUpdateMinus_def, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have : ∀ k : Fin (K - 1), SigmaFinite (if u k then pi1 else pi0) :=
    fun k ↦ sigmaFinite_bool_ite (u k) pi0 pi1
  have hu : ∀ k : Fin (K - 1), (if u k then pi1 else pi0) (Set.Icc 0 1)ᶜ = 0 :=
    fun k ↦ match u k with | false => hpi0 | true => hpi1
  dsimp only
  rw [smul_apply, add_apply, smul_apply, smul_apply,
    poolCombine_map_compl_Ioo_eq_zero hu hpTP₀ hpFP₀,
    poolCombine_map_compl_Ioo_eq_zero hu (sub_pos.mpr hpTP₁) (sub_pos.mpr hpFP₁)]
  simp

private lemma integrable_of_measurable_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g) (hbdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    Integrable g μ := by
  obtain ⟨B, hB⟩ := hbdd
  refine Integrable.of_bound hg.aestronglyMeasurable B ?_
  filter_upwards with x; simpa only [Real.norm_eq_abs] using hB x

/-- Exact signed-difference integral identity for
any bounded Borel-measurable function `g : ℝ → ℝ` when `pTP, pFP, θ ∈ [0, 1]`. -/
theorem integral_rsPoolCavityUpdateMinus_eq_sub {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (K : ℕ) (pi0 pi1 : Measure ℝ)
    [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1]
    {g : ℝ → ℝ} (hg : Measurable g) (hbdd : ∃ B : ℝ, ∀ x, |g x| ≤ B) :
    ∫ mHat, g mHat ∂(rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1) =
      ∫ mHat, g mHat ∂(rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1) -
        (1 - θ) ^ (K - 1) * (pTP - pFP) *
          (∫ mHat, g mHat ∂((Measure.pi fun _ : Fin (K - 1) ↦ pi0).map
              (cavityPoolCombine pTP pFP)) -
            ∫ mHat, g mHat ∂((Measure.pi fun _ : Fin (K - 1) ↦ pi0).map
              (cavityPoolCombine (1 - pTP) (1 - pFP)))) := by
  set d := K - 1
  set fPos : (Fin d → ℝ) → ℝ := cavityPoolCombine pTP pFP
  set fNeg : (Fin d → ℝ) → ℝ := cavityPoolCombine (1 - pTP) (1 - pFP)
  set prodU : (Fin d → Bool) → Measure (Fin d → ℝ) :=
    fun u ↦ Measure.pi fun k : Fin d ↦ if u k then pi1 else pi0
  set term : ℝ → (Fin d → Bool) → Measure ℝ := fun p u ↦
    ENNReal.ofReal (∏ k : Fin d, if u k then θ else 1 - θ) •
      (ENNReal.ofReal p • (prodU u).map fPos + ENNReal.ofReal (1 - p) • (prodU u).map fNeg)
  have hprobU : ∀ u : Fin d → Bool, IsProbabilityMeasure (prodU u) := fun u ↦ by
    have : ∀ k : Fin d, IsProbabilityMeasure (if u k then pi1 else pi0) :=
      fun k ↦ isProbabilityMeasure_bool_ite (u k) pi0 pi1
    dsimp only [prodU]; infer_instance
  have hintPos : ∀ u, Integrable g ((prodU u).map fPos) :=
    fun u ↦ by have := hprobU u; exact integrable_of_measurable_bounded _ hg hbdd
  have hintNeg : ∀ u, Integrable g ((prodU u).map fNeg) :=
    fun u ↦ by have := hprobU u; exact integrable_of_measurable_bounded _ hg hbdd
  have hintTerm : ∀ p u, Integrable g (term p u) := fun p u ↦
    (((hintPos u).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hintNeg u).smul_measure ENNReal.ofReal_ne_top)).smul_measure ENNReal.ofReal_ne_top
  have hPlus_eq : rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1 = ∑ u, term pTP u := by
    rw [rsPoolCavityUpdatePlus_def, measure_pi_rsPriorMixtureMeasure hθ₀ hθ₁ d pi0 pi1,
      measure_map_finset_sum _ _ (measurable_cavityPoolCombine pTP pFP),
      measure_map_finset_sum _ _ (measurable_cavityPoolCombine (1 - pTP) (1 - pFP)),
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [term]
    rw [Measure.map_smul _ (measurable_cavityPoolCombine pTP pFP).aemeasurable,
      Measure.map_smul _ (measurable_cavityPoolCombine (1 - pTP) (1 - pFP)).aemeasurable,
      smul_add, smul_comm (ENNReal.ofReal pTP), smul_comm (ENNReal.ofReal (1 - pTP))]
  have hMinus_eq : rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1 =
      ∑ u : Fin d → Bool, term (if ∃ k, u k = true then pTP else pFP) u := by rfl
  rw [hMinus_eq, hPlus_eq, integral_finsetSum_measure (fun u _ ↦ hintTerm _ u),
    integral_finsetSum_measure (fun u _ ↦ hintTerm _ u)]
  let u0 : Fin d → Bool := fun _ ↦ false
  have hdiff : (∑ u : Fin d → Bool, ∫ x, g x ∂term (if ∃ k, u k = true then pTP else pFP) u) -
      (∑ u : Fin d → Bool, ∫ x, g x ∂term pTP u) =
      -(1 - θ) ^ d * (pTP - pFP) *
        (∫ x, g x ∂((prodU u0).map fPos) - ∫ x, g x ∂((prodU u0).map fNeg)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u0]
    · have hex : ¬ ∃ k : Fin d, u0 k = true := by simp [u0]
      have hw0 : (∏ k : Fin d, if u0 k then θ else 1 - θ) = (1 - θ) ^ d := by simp [u0]
      simp only [term, hex, ↓reduceIte, hw0]
      rw [integral_smul_measure, integral_smul_measure,
        integral_add_measure ((hintPos u0).smul_measure ENNReal.ofReal_ne_top)
          ((hintNeg u0).smul_measure ENNReal.ofReal_ne_top),
        integral_add_measure ((hintPos u0).smul_measure ENNReal.ofReal_ne_top)
          ((hintNeg u0).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hθ₁) d), ENNReal.toReal_ofReal hpFP₀,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hpFP₁), ENNReal.toReal_ofReal hpTP₀,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hpTP₁)]
      simp only [smul_eq_mul]; ring
    · intro u _ hu
      have hex : ∃ k : Fin d, u k = true := by
        by_contra hnot; push Not at hnot
        exact hu (funext fun k ↦ Bool.eq_false_iff.mpr (hnot k))
      simp only [hex, ↓reduceIte, sub_self]
    · exact fun h ↦ absurd (Finset.mem_univ u0) h
  have hu0_eq : prodU u0 = Measure.pi fun _ : Fin d ↦ pi0 := by rfl
  rw [hu0_eq] at hdiff; linarith

/-- Exact signed-difference measure identity on
any measurable set `A : Set ℝ` when `pTP, pFP, θ ∈ [0, 1]`. -/
theorem rsPoolCavityUpdateMinus_real_eq_sub {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (K : ℕ) (pi0 pi1 : Measure ℝ)
    [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1] {A : Set ℝ} (hA : MeasurableSet A) :
    (rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1).real A =
      (rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1).real A -
        (1 - θ) ^ (K - 1) * (pTP - pFP) *
          (((Measure.pi fun _ : Fin (K - 1) ↦ pi0).map (cavityPoolCombine pTP pFP)).real A -
            ((Measure.pi fun _ : Fin (K - 1) ↦ pi0).map
              (cavityPoolCombine (1 - pTP) (1 - pFP))).real A) := by
  have hind := integral_rsPoolCavityUpdateMinus_eq_sub hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ K pi0 pi1
    ((measurable_const (a := (1 : ℝ))).indicator hA)
    ⟨1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩
  simpa only [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one] using hind

end CavityOperators

/-! ### 2. Population Dynamics Recursion and RS Saddle Points -/

section PopulationDynamics

/-- Single synchronous population-dynamics step updating `(pi0, pi1, piHat0, piHat1)`. -/
noncomputable def pdStep (pTP pFP θ : ℝ) (K C : ℕ)
    (st : Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ) :
    Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ :=
  (rsItemCavityUpdate θ C st.2.2.1, rsItemCavityUpdate θ C st.2.2.2,
   rsPoolCavityUpdateMinus pTP pFP θ K st.1 st.2.1,
   rsPoolCavityUpdatePlus pTP pFP θ K st.1 st.2.1)
theorem pdStep_def (pTP pFP θ : ℝ) (K C : ℕ)
    (st : Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ) :
    pdStep pTP pFP θ K C st =
      (rsItemCavityUpdate θ C st.2.2.1, rsItemCavityUpdate θ C st.2.2.2,
       rsPoolCavityUpdateMinus pTP pFP θ K st.1 st.2.1,
       rsPoolCavityUpdatePlus pTP pFP θ K st.1 st.2.1) := by rfl

@[simp, grind =]
theorem pdStep_mk (pTP pFP θ : ℝ) (K C : ℕ) (pi0 pi1 piHat0 piHat1 : Measure ℝ) :
    pdStep pTP pFP θ K C (pi0, pi1, piHat0, piHat1) =
      (rsItemCavityUpdate θ C piHat0, rsItemCavityUpdate θ C piHat1,
       rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1,
       rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1) := by rfl

/-- Iterated population-dynamics trajectory `(pdStep pTP pFP θ K C)^[t] init` at step `t : ℕ`. -/
noncomputable def pdTrajectory (pTP pFP θ : ℝ) (K C : ℕ)
    (init : Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ) (t : ℕ) :
    Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ := (pdStep pTP pFP θ K C)^[t] init
theorem pdTrajectory_def (pTP pFP θ : ℝ) (K C : ℕ)
    (init : Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ) (t : ℕ) :
    pdTrajectory pTP pFP θ K C init t = (pdStep pTP pFP θ K C)^[t] init := by rfl

@[simp, grind =]
theorem pdTrajectory_zero (pTP pFP θ : ℝ) (K C : ℕ)
    (init : Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ) :
    pdTrajectory pTP pFP θ K C init 0 = init := by rfl

/-- One-step recursion `pdTrajectory ... (t + 1) = pdStep ... (pdTrajectory ... t)`. -/
theorem pdTrajectory_succ (pTP pFP θ : ℝ) (K C : ℕ)
    (init : Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ) (t : ℕ) :
    pdTrajectory pTP pFP θ K C init (t + 1) =
      pdStep pTP pFP θ K C (pdTrajectory pTP pFP θ K C init t) :=
  Function.iterate_succ_apply' (pdStep pTP pFP θ K C) t init

/-- Standard deterministic initialization `(δ_θ, δ_θ, δ_{1/2}, δ_{1/2})` (Sec. V-C,
ll. 1628--1631). -/
noncomputable def pdStandardInit (θ : ℝ) : Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ :=
  (Measure.dirac θ, Measure.dirac θ, Measure.dirac (1 / 2), Measure.dirac (1 / 2))
theorem pdStandardInit_def (θ : ℝ) : pdStandardInit θ =
    (Measure.dirac θ, Measure.dirac θ, Measure.dirac (1 / 2), Measure.dirac (1 / 2)) := by rfl

/-- When `pTP, pFP, θ ∈ [0, 1]`, `pdTrajectory` preserves `IsProbabilityMeasure` across all four
cavity distributions for all `t : ℕ`. -/
theorem isProbabilityMeasure_pdTrajectory {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (K C : ℕ)
    (init : Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ)
    [h0 : IsProbabilityMeasure init.1] [h1 : IsProbabilityMeasure init.2.1]
    [hHat0 : IsProbabilityMeasure init.2.2.1] [hHat1 : IsProbabilityMeasure init.2.2.2] (t : ℕ) :
    IsProbabilityMeasure (pdTrajectory pTP pFP θ K C init t).1 ∧
      IsProbabilityMeasure (pdTrajectory pTP pFP θ K C init t).2.1 ∧
      IsProbabilityMeasure (pdTrajectory pTP pFP θ K C init t).2.2.1 ∧
      IsProbabilityMeasure (pdTrajectory pTP pFP θ K C init t).2.2.2 := by
  induction t with
  | zero => exact ⟨h0, h1, hHat0, hHat1⟩
  | succ t ih =>
    rcases ih with ⟨ih0, ih1, ihHat0, ihHat1⟩
    rw [pdTrajectory_succ, pdStep_def]
    exact ⟨isProbabilityMeasure_rsItemCavityUpdate θ C _,
      isProbabilityMeasure_rsItemCavityUpdate θ C _,
      isProbabilityMeasure_rsPoolCavityUpdateMinus hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ K _ _,
      isProbabilityMeasure_rsPoolCavityUpdatePlus hpTP₀ hpTP₁ pFP hθ₀ hθ₁ K _ _⟩

/-- Starting from `pdStandardInit θ`, all four components of `pdTrajectory` remain probability
measures for all `t : ℕ` whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem isProbabilityMeasure_pdTrajectory_pdStandardInit {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (K C t : ℕ) :
    IsProbabilityMeasure (pdTrajectory pTP pFP θ K C (pdStandardInit θ) t).1 ∧
      IsProbabilityMeasure (pdTrajectory pTP pFP θ K C (pdStandardInit θ) t).2.1 ∧
      IsProbabilityMeasure (pdTrajectory pTP pFP θ K C (pdStandardInit θ) t).2.2.1 ∧
      IsProbabilityMeasure (pdTrajectory pTP pFP θ K C (pdStandardInit θ) t).2.2.2 := by
  rw [pdStandardInit_def]
  exact isProbabilityMeasure_pdTrajectory hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ K C
    (Measure.dirac θ, Measure.dirac θ, Measure.dirac (1 / 2), Measure.dirac (1 / 2)) t

/-- Stationary replica-symmetric saddle-point predicate. -/
def IsRsSaddlePoint (pTP pFP θ : ℝ) (K C : ℕ) (pi0 pi1 piHat0 piHat1 : Measure ℝ) : Prop :=
  pi0 = rsItemCavityUpdate θ C piHat0 ∧ pi1 = rsItemCavityUpdate θ C piHat1 ∧
    piHat1 = rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1 ∧
    piHat0 = rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1
theorem isRsSaddlePoint_def (pTP pFP θ : ℝ) (K C : ℕ) (pi0 pi1 piHat0 piHat1 : Measure ℝ) :
    IsRsSaddlePoint pTP pFP θ K C pi0 pi1 piHat0 piHat1 ↔
      pi0 = rsItemCavityUpdate θ C piHat0 ∧ pi1 = rsItemCavityUpdate θ C piHat1 ∧
        piHat1 = rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1 ∧
        piHat0 = rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1 := by exact Iff.rfl

@[simp, grind =]
theorem isRsSaddlePoint_iff {pTP pFP θ : ℝ} {K C : ℕ} {pi0 pi1 piHat0 piHat1 : Measure ℝ} :
    IsRsSaddlePoint pTP pFP θ K C pi0 pi1 piHat0 piHat1 ↔
      pi0 = rsItemCavityUpdate θ C piHat0 ∧ pi1 = rsItemCavityUpdate θ C piHat1 ∧
        piHat1 = rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1 ∧
        piHat0 = rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1 := by exact Iff.rfl

/-- `(pi0, pi1, piHat0, piHat1)` satisfies `IsRsSaddlePoint` iff it is a fixed point of `pdStep`. -/
theorem isRsSaddlePoint_iff_pdStep_eq (pTP pFP θ : ℝ) (K C : ℕ)
    (pi0 pi1 piHat0 piHat1 : Measure ℝ) :
    IsRsSaddlePoint pTP pFP θ K C pi0 pi1 piHat0 piHat1 ↔
      pdStep pTP pFP θ K C (pi0, pi1, piHat0, piHat1) = (pi0, pi1, piHat0, piHat1) := by
  simp only [isRsSaddlePoint_iff, pdStep_mk, Prod.mk.injEq]; tauto

/-- Any `IsRsSaddlePoint` is stationary under `pdTrajectory` for all `t : ℕ`. -/
theorem IsRsSaddlePoint.pdTrajectory_eq {pTP pFP θ : ℝ} {K C : ℕ}
    {pi0 pi1 piHat0 piHat1 : Measure ℝ}
    (h : IsRsSaddlePoint pTP pFP θ K C pi0 pi1 piHat0 piHat1) (t : ℕ) :
    pdTrajectory pTP pFP θ K C (pi0, pi1, piHat0, piHat1) t = (pi0, pi1, piHat0, piHat1) := by
  have hfp := (isRsSaddlePoint_iff_pdStep_eq pTP pFP θ K C pi0 pi1 piHat0 piHat1).mp h
  induction t with
  | zero => rfl
  | succ t ih => rw [pdTrajectory_succ, ih, hfp]

end PopulationDynamics

/-! ### 3. Appendix C.2--C.3 Moment-Generating and Variational Log-Kernel Identities -/

section AppendixIdentities

/-- Replica-symmetric defective score moment $m_k^+ = \theta \int \rho^k \, dP_\rho^+(\rho)$. -/
noncomputable def rsScoreMomentPlus (θ : ℝ) (C : ℕ) (piHat1 : Measure ℝ) (k : ℕ) : ℝ :=
  θ * ∫ ρ, ρ ^ k ∂(rsScoreDistPlus θ C piHat1)
theorem rsScoreMomentPlus_def (θ : ℝ) (C : ℕ) (piHat1 : Measure ℝ) (k : ℕ) :
    rsScoreMomentPlus θ C piHat1 k = θ * ∫ ρ, ρ ^ k ∂(rsScoreDistPlus θ C piHat1) := by rfl

@[simp, grind =]
theorem rsScoreMomentPlus_zero (θ : ℝ) (C : ℕ) (piHat1 : Measure ℝ)
    [IsProbabilityMeasure piHat1] : rsScoreMomentPlus θ C piHat1 0 = θ := by
  simp [rsScoreMomentPlus_def]

/-- Replica-symmetric non-defective score moment
$m_k^- = (1 - \theta) \int \rho^k \, dP_\rho^-(\rho)$. -/
noncomputable def rsScoreMomentMinus (θ : ℝ) (C : ℕ) (piHat0 : Measure ℝ) (k : ℕ) : ℝ :=
  (1 - θ) * ∫ ρ, ρ ^ k ∂(rsScoreDistMinus θ C piHat0)
theorem rsScoreMomentMinus_def (θ : ℝ) (C : ℕ) (piHat0 : Measure ℝ) (k : ℕ) :
    rsScoreMomentMinus θ C piHat0 k = (1 - θ) * ∫ ρ, ρ ^ k ∂(rsScoreDistMinus θ C piHat0) := by rfl

@[simp, grind =]
theorem rsScoreMomentMinus_zero (θ : ℝ) (C : ℕ) (piHat0 : Measure ℝ)
    [IsProbabilityMeasure piHat0] : rsScoreMomentMinus θ C piHat0 0 = 1 - θ := by
  simp [rsScoreMomentMinus_def]

private lemma hasSum_pow_div_factorial_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (rhoHat : ℝ) :
    HasSum (fun k : ℕ ↦ (rhoHat ^ k / (k.factorial : ℝ)) * ∫ ρ, ρ ^ k ∂μ)
      (∫ ρ, Real.exp (rhoHat * ρ) ∂μ) := by
  have hae : ∀ᵐ ρ ∂μ, ρ ∈ Set.Icc 0 1 := ae_iff.mpr hμ
  have hdom : HasSum (fun k : ℕ ↦ ∫ ρ, (rhoHat ^ k / (k.factorial : ℝ)) * ρ ^ k ∂μ)
      (∫ ρ, Real.exp (rhoHat * ρ) ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun k _ ↦ |rhoHat| ^ k / (k.factorial : ℝ))
      (fun k ↦ ((measurable_id.pow_const k).const_mul _).aestronglyMeasurable) (fun k ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦
        (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp |rhoHat|).summable)
      (integrable_const _) (Filter.Eventually.of_forall fun ρ ↦ ?_)
    · filter_upwards [hae] with ρ hρ
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow, Nat.abs_cast, abs_of_nonneg hρ.1]
      exact mul_le_of_le_one_right
        (div_nonneg (pow_nonneg (abs_nonneg rhoHat) k) (Nat.cast_nonneg k.factorial))
        (pow_le_one₀ hρ.1 hρ.2)
    · have hexp := NormedSpace.expSeries_div_hasSum_exp (rhoHat * ρ)
      rw [← Real.exp_eq_exp_ℝ] at hexp
      simpa only [mul_pow, div_mul_eq_mul_div] using hexp
  simpa only [integral_const_mul] using hdom

/-- Summability of $\sum_{k=0}^\infty \frac{\hat{\rho}^k}{k!} m_k^+$ for `θ ∈ [0, 1]` and `piHat1`
concentrated on `[0, 1]`. -/
theorem summable_rsScoreMomentPlus {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (C : ℕ)
    (piHat1 : Measure ℝ) [IsProbabilityMeasure piHat1] (hpiHat1 : piHat1 (Set.Icc 0 1)ᶜ = 0)
    (rhoHat : ℝ) :
    Summable (fun k : ℕ ↦ rhoHat ^ k / (k.factorial : ℝ) * rsScoreMomentPlus θ C piHat1 k) := by
  have hconc := rsItemCombineMeasure_compl_Icc_eq_zero hθ₀ hθ₁ C piHat1 hpiHat1
  refine ((hasSum_pow_div_factorial_integral hconc rhoHat).mul_left θ).summable.congr fun k ↦ ?_
  rw [rsScoreMomentPlus_def, rsScoreDistPlus_def]; ring

/-- Defective exponential MGF identity (Eq. (103), Appendix C.2, ll. 2231--2235). -/
theorem tsum_rsScoreMomentPlus_eq_integral_exp {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (C : ℕ)
    (piHat1 : Measure ℝ) [IsProbabilityMeasure piHat1] (hpiHat1 : piHat1 (Set.Icc 0 1)ᶜ = 0)
    (rhoHat : ℝ) :
    (∑' k : ℕ, rhoHat ^ k / (k.factorial : ℝ) * rsScoreMomentPlus θ C piHat1 k) =
      θ * ∫ mHat : Fin C → ℝ, Real.exp (rhoHat * cavityItemCombine θ mHat)
        ∂(Measure.pi fun _ : Fin C ↦ piHat1) := by
  have hconc := rsItemCombineMeasure_compl_Icc_eq_zero hθ₀ hθ₁ C piHat1 hpiHat1
  have hsum : HasSum
      (fun k : ℕ ↦ rhoHat ^ k / (k.factorial : ℝ) * rsScoreMomentPlus θ C piHat1 k)
      (θ * ∫ ρ, Real.exp (rhoHat * ρ) ∂(rsScoreDistPlus θ C piHat1)) := by
    refine ((hasSum_pow_div_factorial_integral hconc rhoHat).mul_left θ).congr_fun fun k ↦ ?_
    rw [rsScoreMomentPlus_def, rsScoreDistPlus_def]; ring
  have hmeas : Measurable (fun ρ : ℝ ↦ Real.exp (rhoHat * ρ)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_id)
  rw [hsum.tsum_eq, rsScoreDistPlus_def,
    integral_rsItemCombineMeasure θ C piHat1 hmeas.aestronglyMeasurable]

/-- Summability of $\sum_{k=0}^\infty \frac{\hat{\rho}^k}{k!} m_k^-$ for `θ ∈ [0, 1]` and `piHat0`
concentrated on `[0, 1]`. -/
theorem summable_rsScoreMomentMinus {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (C : ℕ)
    (piHat0 : Measure ℝ) [IsProbabilityMeasure piHat0] (hpiHat0 : piHat0 (Set.Icc 0 1)ᶜ = 0)
    (rhoHat : ℝ) :
    Summable (fun k : ℕ ↦ rhoHat ^ k / (k.factorial : ℝ) * rsScoreMomentMinus θ C piHat0 k) := by
  have hconc := rsItemCombineMeasure_compl_Icc_eq_zero hθ₀ hθ₁ C piHat0 hpiHat0
  refine ((hasSum_pow_div_factorial_integral hconc rhoHat).mul_left (1 - θ)).summable.congr
    fun k ↦ ?_
  rw [rsScoreMomentMinus_def, rsScoreDistMinus_def]; ring

/-- Non-defective exponential MGF identity (Eq. (104), Appendix C.2,
ll. 2236--2240). -/
theorem tsum_rsScoreMomentMinus_eq_integral_exp {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (C : ℕ)
    (piHat0 : Measure ℝ) [IsProbabilityMeasure piHat0] (hpiHat0 : piHat0 (Set.Icc 0 1)ᶜ = 0)
    (rhoHat : ℝ) :
    (∑' k : ℕ, rhoHat ^ k / (k.factorial : ℝ) * rsScoreMomentMinus θ C piHat0 k) =
      (1 - θ) * ∫ mHat : Fin C → ℝ, Real.exp (rhoHat * cavityItemCombine θ mHat)
        ∂(Measure.pi fun _ : Fin C ↦ piHat0) := by
  have hconc := rsItemCombineMeasure_compl_Icc_eq_zero hθ₀ hθ₁ C piHat0 hpiHat0
  have hsum : HasSum
      (fun k : ℕ ↦ rhoHat ^ k / (k.factorial : ℝ) * rsScoreMomentMinus θ C piHat0 k)
      ((1 - θ) * ∫ ρ, Real.exp (rhoHat * ρ) ∂(rsScoreDistMinus θ C piHat0)) := by
    refine ((hasSum_pow_div_factorial_integral hconc rhoHat).mul_left (1 - θ)).congr_fun fun k ↦ ?_
    rw [rsScoreMomentMinus_def, rsScoreDistMinus_def]; ring
  have hmeas : Measurable (fun ρ : ℝ ↦ Real.exp (rhoHat * ρ)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_id)
  rw [hsum.tsum_eq, rsScoreDistMinus_def,
    integral_rsItemCombineMeasure θ C piHat0 hmeas.aestronglyMeasurable]

private lemma measurable_log_bernoulliKernel (q : ℝ) :
    Measurable (fun x : ℝ ↦ Real.log ((1 - x) * (1 - q) + x * q)) :=
  Real.measurable_log.comp (((measurable_const.sub measurable_id).mul measurable_const).add
    (measurable_id.mul measurable_const))

private lemma measurable_log_bernoulliKernel_right (m : ℝ) :
    Measurable (fun mHat : ℝ ↦ Real.log ((1 - m) * (1 - mHat) + m * mHat)) :=
  Real.measurable_log.comp ((measurable_const.mul (measurable_const.sub measurable_id)).add
    (measurable_const.mul measurable_id))

private lemma abs_log_bernoulliKernel_le_on_Icc {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |Real.log ((1 - x) * (1 - q) + x * q)| ≤ -Real.log (min q (1 - q)) := by
  have hmin_pos : 0 < min q (1 - q) := lt_min hq.1 (sub_pos.mpr hq.2)
  have hlo : min q (1 - q) ≤ (1 - x) * (1 - q) + x * q := by
    calc min q (1 - q) = (1 - x) * min q (1 - q) + x * min q (1 - q) := by ring
      _ ≤ (1 - x) * (1 - q) + x * q := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_right q (1 - q)) (sub_nonneg.mpr hx.2))
          (mul_le_mul_of_nonneg_left (min_le_left q (1 - q)) hx.1)
  have hhi : (1 - x) * (1 - q) + x * q ≤ 1 := by
    calc (1 - x) * (1 - q) + x * q ≤ (1 - x) * 1 + x * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (by linarith [hq.1]) (sub_nonneg.mpr hx.2))
          (mul_le_mul_of_nonneg_left hq.2.le hx.1)
      _ = 1 := by ring
  rw [abs_of_nonpos (Real.log_nonpos (hmin_pos.trans_le hlo).le hhi)]
  linarith [Real.log_le_log hmin_pos hlo]

private lemma log_bernoulliKernel_cavityItemCombine_eq {d : ℕ} {θ mHat : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hmHat : mHat ∈ Set.Ioo 0 1) {mHatVec : Fin d → ℝ}
    (hmVec : ∀ γ, mHatVec γ ∈ Set.Ioo 0 1) :
    Real.log ((1 - cavityItemCombine θ mHatVec) * (1 - mHat) + cavityItemCombine θ mHatVec * mHat) =
      Real.log ((1 - θ) * (1 - mHat) * (∏ γ : Fin d, (1 - mHatVec γ)) +
          θ * mHat * ∏ γ : Fin d, mHatVec γ) -
        Real.log ((1 - θ) * (∏ γ : Fin d, (1 - mHatVec γ)) + θ * ∏ γ : Fin d, mHatVec γ) := by
  have hden_pos := cavityItemCombine_denom_pos hθ₀ hθ₁ hmVec
  have hnum_pos : 0 < (1 - θ) * (1 - mHat) * (∏ γ : Fin d, (1 - mHatVec γ)) +
      θ * mHat * ∏ γ : Fin d, mHatVec γ :=
    add_pos (mul_pos (mul_pos (sub_pos.mpr hθ₁) (sub_pos.mpr hmHat.2))
      (Finset.prod_pos fun γ _ ↦ sub_pos.mpr (hmVec γ).2))
      (mul_pos (mul_pos hθ₀ hmHat.1) (Finset.prod_pos fun γ _ ↦ (hmVec γ).1))
  rw [← Real.log_div hnum_pos.ne' hden_pos.ne']
  congr 1; rw [one_sub_cavityItemCombine hθ₀ hθ₁ hmVec, cavityItemCombine_def]
  field_simp [hden_pos.ne']

/-- Lagrange multiplier $\hat{\eta}$ normalizing $\hat{\pi}(\cdot \mid u)$ in Appendix C.3
(ll. 2273--2284). -/
noncomputable def rsItemLagrangeMultiplier (θ : ℝ) (C : ℕ) (piHat : Measure ℝ) : ℝ :=
  -∫ mHatVec : Fin (C - 1) → ℝ,
    Real.log ((1 - θ) * (∏ γ : Fin (C - 1), (1 - mHatVec γ)) + θ * ∏ γ : Fin (C - 1), mHatVec γ)
    ∂(Measure.pi fun _ : Fin (C - 1) ↦ piHat)
theorem rsItemLagrangeMultiplier_def (θ : ℝ) (C : ℕ) (piHat : Measure ℝ) :
    rsItemLagrangeMultiplier θ C piHat =
      -∫ mHatVec : Fin (C - 1) → ℝ,
        Real.log ((1 - θ) * (∏ γ : Fin (C - 1), (1 - mHatVec γ)) +
          θ * ∏ γ : Fin (C - 1), mHatVec γ) ∂(Measure.pi fun _ : Fin (C - 1) ↦ piHat) := by rfl

/-- Variational log-kernel saddle-point identity for `rsItemCavityUpdate` (Appendix C.3,
ll. 2273--2280) when `θ ∈ (0, 1)`, `mHat ∈ (0, 1)`, and `piHat` concentrates on `(0, 1)`. -/
theorem integral_log_bernoulliKernel_rsItemCavityUpdate {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (C : ℕ) (piHat : Measure ℝ) [IsProbabilityMeasure piHat] (hpiHat : piHat (Set.Ioo 0 1)ᶜ = 0)
    {mHat : ℝ} (hmHat : mHat ∈ Set.Ioo 0 1) :
    ∫ m, Real.log ((1 - m) * (1 - mHat) + m * mHat) ∂(rsItemCavityUpdate θ C piHat) =
      ∫ mHatVec : Fin (C - 1) → ℝ,
        (Real.log ((1 - θ) * (1 - mHat) * (∏ γ : Fin (C - 1), (1 - mHatVec γ)) +
            θ * mHat * ∏ γ : Fin (C - 1), mHatVec γ) -
          Real.log ((1 - θ) * (∏ γ : Fin (C - 1), (1 - mHatVec γ)) +
            θ * ∏ γ : Fin (C - 1), mHatVec γ)) ∂(Measure.pi fun _ : Fin (C - 1) ↦ piHat) := by
  rw [rsItemCavityUpdate_def, integral_rsItemCombineMeasure θ (C - 1) piHat
    (measurable_log_bernoulliKernel mHat).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_forall_mem_measure_pi (fun _ : Fin (C - 1) ↦ hpiHat)] with mHatVec hmVec
  exact log_bernoulliKernel_cavityItemCombine_eq hθ₀ hθ₁ hmHat hmVec

/-- Lagrange-multiplier saddle-point form of Appendix C.3 (ll. 2273--2284). -/
theorem integral_log_bernoulliKernel_rsItemCavityUpdate_lagrange {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (C : ℕ) (piHat : Measure ℝ) [IsProbabilityMeasure piHat]
    (hpiHat : piHat (Set.Ioo 0 1)ᶜ = 0) {mHat : ℝ} (hmHat : mHat ∈ Set.Ioo 0 1)
    (hint : Integrable (fun mHatVec : Fin (C - 1) → ℝ ↦
      Real.log ((1 - θ) * (∏ γ : Fin (C - 1), (1 - mHatVec γ)) +
        θ * ∏ γ : Fin (C - 1), mHatVec γ)) (Measure.pi fun _ : Fin (C - 1) ↦ piHat)) :
    rsItemLagrangeMultiplier θ C piHat +
        ∫ mHatVec : Fin (C - 1) → ℝ,
          Real.log ((1 - θ) * (1 - mHat) * (∏ γ : Fin (C - 1), (1 - mHatVec γ)) +
            θ * mHat * ∏ γ : Fin (C - 1), mHatVec γ) ∂(Measure.pi fun _ : Fin (C - 1) ↦ piHat) =
      ∫ m, Real.log ((1 - m) * (1 - mHat) + m * mHat) ∂(rsItemCavityUpdate θ C piHat) := by
  rw [integral_log_bernoulliKernel_rsItemCavityUpdate hθ₀ hθ₁ C piHat hpiHat hmHat,
    rsItemLagrangeMultiplier_def]
  have hint_ker : Integrable (fun mHatVec : Fin (C - 1) → ℝ ↦
      Real.log ((1 - cavityItemCombine θ mHatVec) * (1 - mHat) +
        cavityItemCombine θ mHatVec * mHat)) (Measure.pi fun _ : Fin (C - 1) ↦ piHat) := by
    refine Integrable.of_bound ((measurable_log_bernoulliKernel mHat).comp
      (measurable_cavityItemCombine θ)).aestronglyMeasurable (-Real.log (min mHat (1 - mHat))) ?_
    filter_upwards [ae_forall_mem_measure_pi (fun _ : Fin (C - 1) ↦ hpiHat)] with mHatVec hmVec
    rw [Real.norm_eq_abs]
    exact abs_log_bernoulliKernel_le_on_Icc hmHat
      (cavityItemCombine_mem_Icc hθ₀.le hθ₁.le fun γ ↦ ⟨(hmVec γ).1.le, (hmVec γ).2.le⟩)
  have hint_diff := hint_ker.congr (by
    filter_upwards [ae_forall_mem_measure_pi (fun _ : Fin (C - 1) ↦ hpiHat)] with mHatVec hmVec
    exact log_bernoulliKernel_cavityItemCombine_eq hθ₀ hθ₁ hmHat hmVec)
  have hint_num := (hint_diff.add hint).congr
    (Filter.Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  rw [integral_sub hint_num hint]; ring

private lemma integrable_log_bernoulliKernel_of_compl_Icc_eq_zero {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hμ : μ (Set.Icc 0 1)ᶜ = 0) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    Integrable (fun mHat : ℝ ↦ Real.log ((1 - m) * (1 - mHat) + m * mHat)) μ := by
  refine Integrable.of_bound (measurable_log_bernoulliKernel_right m).aestronglyMeasurable
    (-Real.log (min m (1 - m))) ?_
  filter_upwards [ae_iff.mpr hμ] with mHat hmHat
  have hcomm : (1 - m) * (1 - mHat) + m * mHat = (1 - mHat) * (1 - m) + mHat * m := by ring
  rw [Real.norm_eq_abs, hcomm]; exact abs_log_bernoulliKernel_le_on_Icc hm hmHat

/-- Variational log-kernel saddle-point identity for `rsPoolCavityUpdatePlus` (Appendix C.3,
ll. 2289--2300) when `pTP, pFP, θ ∈ (0, 1)`, `m ∈ (0, 1)`, and `pi0`, `pi1` concentrate on
`[0, 1]`. -/
theorem integral_log_bernoulliKernel_rsPoolCavityUpdatePlus {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (K : ℕ) (pi0 pi1 : Measure ℝ)
    [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1]
    (hpi0 : pi0 (Set.Icc 0 1)ᶜ = 0) (hpi1 : pi1 (Set.Icc 0 1)ᶜ = 0) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ∫ mHat, Real.log ((1 - m) * (1 - mHat) + m * mHat)
        ∂(rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1) =
      ∫ mVec : Fin (K - 1) → ℝ,
        (pTP * Real.log ((1 - m) * (1 - cavityPoolCombine pTP pFP mVec) +
            m * cavityPoolCombine pTP pFP mVec) +
          (1 - pTP) * Real.log ((1 - m) * (1 - cavityPoolCombine (1 - pTP) (1 - pFP) mVec) +
            m * cavityPoolCombine (1 - pTP) (1 - pFP) mVec))
        ∂(Measure.pi fun _ : Fin (K - 1) ↦ rsPriorMixtureMeasure θ pi0 pi1) := by
  have := isProbabilityMeasure_rsPriorMixtureMeasure hθ₀.le hθ₁.le pi0 pi1
  have hmix : rsPriorMixtureMeasure θ pi0 pi1 (Set.Icc 0 1)ᶜ = 0 := by
    rw [rsPriorMixtureMeasure_def, add_apply, smul_apply, smul_apply]; simp [hpi0, hpi1]
  have hg₁ := integrable_log_bernoulliKernel_of_compl_Icc_eq_zero
    (poolCombine_map_compl_Icc_eq_zero (fun _ : Fin (K - 1) ↦ hmix) hpTP₀ hpFP₀) hm
  have hg₂ := integrable_log_bernoulliKernel_of_compl_Icc_eq_zero
    (poolCombine_map_compl_Icc_eq_zero (fun _ : Fin (K - 1) ↦ hmix)
      (sub_pos.mpr hpTP₁) (sub_pos.mpr hpFP₁)) hm
  rw [integral_rsPoolCavityUpdatePlus hpTP₀.le hpTP₁.le pFP θ K pi0 pi1 hg₁ hg₂]
  have hint₁ : Integrable (fun mVec : Fin (K - 1) → ℝ ↦
      Real.log ((1 - m) * (1 - cavityPoolCombine pTP pFP mVec) +
        m * cavityPoolCombine pTP pFP mVec))
      (Measure.pi fun _ : Fin (K - 1) ↦ rsPriorMixtureMeasure θ pi0 pi1) :=
    (integrable_map_measure hg₁.aestronglyMeasurable
      (measurable_cavityPoolCombine pTP pFP).aemeasurable).mp hg₁
  have hint₂ : Integrable (fun mVec : Fin (K - 1) → ℝ ↦
      Real.log ((1 - m) * (1 - cavityPoolCombine (1 - pTP) (1 - pFP) mVec) +
        m * cavityPoolCombine (1 - pTP) (1 - pFP) mVec))
      (Measure.pi fun _ : Fin (K - 1) ↦ rsPriorMixtureMeasure θ pi0 pi1) :=
    (integrable_map_measure hg₂.aestronglyMeasurable
      (measurable_cavityPoolCombine (1 - pTP) (1 - pFP)).aemeasurable).mp hg₂
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint₁.const_mul pTP) (hint₂.const_mul (1 - pTP))]

/-- Variational log-kernel saddle-point identity for `rsPoolCavityUpdateMinus` (Appendix C.3,
ll. 2303--2304) when `pTP, pFP, θ ∈ (0, 1)`, `m ∈ (0, 1)`, and `pi0`, `pi1` concentrate on
`[0, 1]`. -/
theorem integral_log_bernoulliKernel_rsPoolCavityUpdateMinus {pTP pFP θ : ℝ}
    (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1) (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (K : ℕ) (pi0 pi1 : Measure ℝ)
    [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1]
    (hpi0 : pi0 (Set.Icc 0 1)ᶜ = 0) (hpi1 : pi1 (Set.Icc 0 1)ᶜ = 0) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    ∫ mHat, Real.log ((1 - m) * (1 - mHat) + m * mHat)
        ∂(rsPoolCavityUpdateMinus pTP pFP θ K pi0 pi1) =
      ∫ mHat, Real.log ((1 - m) * (1 - mHat) + m * mHat)
          ∂(rsPoolCavityUpdatePlus pTP pFP θ K pi0 pi1) -
        (1 - θ) ^ (K - 1) * (pTP - pFP) *
          ∫ mVec : Fin (K - 1) → ℝ,
            (Real.log ((1 - m) * (1 - cavityPoolCombine pTP pFP mVec) +
                m * cavityPoolCombine pTP pFP mVec) -
              Real.log ((1 - m) * (1 - cavityPoolCombine (1 - pTP) (1 - pFP) mVec) +
                m * cavityPoolCombine (1 - pTP) (1 - pFP) mVec))
            ∂(Measure.pi fun _ : Fin (K - 1) ↦ pi0) := by
  set kFun : ℝ → ℝ := fun mHat ↦ Real.log ((1 - m) * (1 - mHat) + m * mHat)
  set g : ℝ → ℝ := (Set.Icc 0 1).indicator kFun
  have hg_meas : Measurable g :=
    (measurable_log_bernoulliKernel_right m).indicator measurableSet_Icc
  have hB_nn : 0 ≤ -Real.log (min m (1 - m)) := by
    have hmin_pos : 0 < min m (1 - m) := lt_min hm.1 (sub_pos.mpr hm.2)
    linarith [Real.log_nonpos hmin_pos.le ((min_le_left m (1 - m)).trans hm.2.le)]
  have hbdd : ∃ B : ℝ, ∀ x, |g x| ≤ B := ⟨-Real.log (min m (1 - m)), fun x ↦ by
    by_cases hx : x ∈ Set.Icc 0 1
    · simp only [g, Set.indicator_of_mem hx, kFun]
      have hcomm : (1 - m) * (1 - x) + m * x = (1 - x) * (1 - m) + x * m := by ring
      rw [hcomm]; exact abs_log_bernoulliKernel_le_on_Icc hm hx
    · simp only [g, Set.indicator_of_notMem hx, abs_zero]; exact hB_nn⟩
  have heq_on_Icc : ∀ {ν : Measure ℝ}, ν (Set.Icc 0 1)ᶜ = 0 →
      ∫ mHat, kFun mHat ∂ν = ∫ mHat, g mHat ∂ν := fun hν ↦ by
    refine integral_congr_ae ?_; filter_upwards [ae_iff.mpr hν] with x hx; simp [g, hx]
  have hIoo_to_Icc : ∀ {ν : Measure ℝ}, ν (Set.Ioo 0 1)ᶜ = 0 → ν (Set.Icc 0 1)ᶜ = 0 :=
    fun hν ↦ measure_mono_null (Set.compl_subset_compl.mpr Set.Ioo_subset_Icc_self) hν
  have hMinus := hIoo_to_Icc
    (rsPoolCavityUpdateMinus_compl_Ioo_eq_zero hpTP₀ hpTP₁ hpFP₀ hpFP₁ θ K pi0 pi1 hpi0 hpi1)
  have hPlus := hIoo_to_Icc
    (rsPoolCavityUpdatePlus_compl_Ioo_eq_zero hpTP₀ hpTP₁ hpFP₀ hpFP₁ θ K pi0 pi1 hpi0 hpi1)
  have h0Pos := poolCombine_map_compl_Icc_eq_zero (fun _ : Fin (K - 1) ↦ hpi0) hpTP₀ hpFP₀
  have h0Neg := poolCombine_map_compl_Icc_eq_zero (fun _ : Fin (K - 1) ↦ hpi0)
    (sub_pos.mpr hpTP₁) (sub_pos.mpr hpFP₁)
  rw [heq_on_Icc hMinus, heq_on_Icc hPlus,
    integral_rsPoolCavityUpdateMinus_eq_sub hpTP₀.le hpTP₁.le hpFP₀.le hpFP₁.le hθ₀.le hθ₁.le
      K pi0 pi1 hg_meas hbdd, ← heq_on_Icc h0Pos, ← heq_on_Icc h0Neg]
  congr 2
  have hintPos := integrable_log_bernoulliKernel_of_compl_Icc_eq_zero h0Pos hm
  have hintNeg := integrable_log_bernoulliKernel_of_compl_Icc_eq_zero h0Neg hm
  have hintMapPos : Integrable (fun mVec : Fin (K - 1) → ℝ ↦
      Real.log ((1 - m) * (1 - cavityPoolCombine pTP pFP mVec) +
        m * cavityPoolCombine pTP pFP mVec)) (Measure.pi fun _ : Fin (K - 1) ↦ pi0) :=
    (integrable_map_measure hintPos.aestronglyMeasurable
      (measurable_cavityPoolCombine pTP pFP).aemeasurable).mp hintPos
  have hintMapNeg : Integrable (fun mVec : Fin (K - 1) → ℝ ↦
      Real.log ((1 - m) * (1 - cavityPoolCombine (1 - pTP) (1 - pFP) mVec) +
        m * cavityPoolCombine (1 - pTP) (1 - pFP) mVec)) (Measure.pi fun _ : Fin (K - 1) ↦ pi0) :=
    (integrable_map_measure hintNeg.aestronglyMeasurable
      (measurable_cavityPoolCombine (1 - pTP) (1 - pFP)).aemeasurable).mp hintNeg
  rw [integral_map (measurable_cavityPoolCombine pTP pFP).aemeasurable hintPos.aestronglyMeasurable,
    integral_map (measurable_cavityPoolCombine (1 - pTP) (1 - pFP)).aemeasurable
      hintNeg.aestronglyMeasurable, ← integral_sub hintMapPos hintMapNeg]

end AppendixIdentities

/-! ### 4. Measure-Level ROC Curve, Effectiveness Criterion, and Exact Benchmarks -/

section RocAnalysis

/-- Measure-level true positive rate $\mathrm{TP}(\tau) = P_+(\tau, \infty)$ at cutoff `τ`. -/
noncomputable def rsRocTpr (PPlus : Measure ℝ) (τ : ℝ) : ℝ := PPlus.real (Set.Ioi τ)
theorem rsRocTpr_def (PPlus : Measure ℝ) (τ : ℝ) :
    rsRocTpr PPlus τ = PPlus.real (Set.Ioi τ) := by rfl

/-- `rsRocTpr PPlus τ` is nonnegative. -/
theorem rsRocTpr_nonneg (PPlus : Measure ℝ) (τ : ℝ) : 0 ≤ rsRocTpr PPlus τ := measureReal_nonneg

/-- For a probability measure `PPlus`, `rsRocTpr PPlus τ ≤ 1`. -/
theorem rsRocTpr_le_one (PPlus : Measure ℝ) [IsProbabilityMeasure PPlus] (τ : ℝ) :
    rsRocTpr PPlus τ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- For a probability measure `PPlus`, `rsRocTpr PPlus τ ∈ [0, 1]`. -/
theorem rsRocTpr_mem_Icc (PPlus : Measure ℝ) [IsProbabilityMeasure PPlus] (τ : ℝ) :
    rsRocTpr PPlus τ ∈ Set.Icc 0 1 := ⟨rsRocTpr_nonneg PPlus τ, rsRocTpr_le_one PPlus τ⟩

/-- For a finite measure `PPlus`, `rsRocTpr PPlus` is antitone in `τ`. -/
theorem rsRocTpr_antitone (PPlus : Measure ℝ) [IsFiniteMeasure PPlus] :
    Antitone (rsRocTpr PPlus) := fun _ _ hτ ↦ measureReal_mono (Set.Ioi_subset_Ioi hτ)

/-- Measure-level false positive rate $\mathrm{FP}(\tau) = P_-(\tau, \infty)$ at cutoff `τ`. -/
noncomputable def rsRocFpr (PMinus : Measure ℝ) (τ : ℝ) : ℝ := PMinus.real (Set.Ioi τ)
theorem rsRocFpr_def (PMinus : Measure ℝ) (τ : ℝ) :
    rsRocFpr PMinus τ = PMinus.real (Set.Ioi τ) := by rfl

/-- `rsRocFpr PMinus τ` is nonnegative. -/
theorem rsRocFpr_nonneg (PMinus : Measure ℝ) (τ : ℝ) : 0 ≤ rsRocFpr PMinus τ := measureReal_nonneg

/-- For a probability measure `PMinus`, `rsRocFpr PMinus τ ≤ 1`. -/
theorem rsRocFpr_le_one (PMinus : Measure ℝ) [IsProbabilityMeasure PMinus] (τ : ℝ) :
    rsRocFpr PMinus τ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- For a probability measure `PMinus`, `rsRocFpr PMinus τ ∈ [0, 1]`. -/
theorem rsRocFpr_mem_Icc (PMinus : Measure ℝ) [IsProbabilityMeasure PMinus] (τ : ℝ) :
    rsRocFpr PMinus τ ∈ Set.Icc 0 1 := ⟨rsRocFpr_nonneg PMinus τ, rsRocFpr_le_one PMinus τ⟩

/-- For a finite measure `PMinus`, `rsRocFpr PMinus` is antitone in `τ`. -/
theorem rsRocFpr_antitone (PMinus : Measure ℝ) [IsFiniteMeasure PMinus] :
    Antitone (rsRocFpr PMinus) := fun _ _ hτ ↦ measureReal_mono (Set.Ioi_subset_Ioi hτ)

/-- Measure-level Youden index $J_Y(\tau) = \mathrm{TP}(\tau) - \mathrm{FP}(\tau)$ at cutoff `τ`. -/
noncomputable def rsRocYouden (PPlus PMinus : Measure ℝ) (τ : ℝ) : ℝ :=
  rsRocTpr PPlus τ - rsRocFpr PMinus τ
theorem rsRocYouden_def (PPlus PMinus : Measure ℝ) (τ : ℝ) :
    rsRocYouden PPlus PMinus τ = rsRocTpr PPlus τ - rsRocFpr PMinus τ := by rfl

/-- For probability measures `PPlus` and `PMinus`, `rsRocYouden PPlus PMinus τ ∈ [-1, 1]`. -/
theorem rsRocYouden_mem_Icc (PPlus PMinus : Measure ℝ)
    [IsProbabilityMeasure PPlus] [IsProbabilityMeasure PMinus] (τ : ℝ) :
    rsRocYouden PPlus PMinus τ ∈ Set.Icc (-1) 1 := by
  rw [rsRocYouden_def]
  exact ⟨by linarith [rsRocTpr_nonneg PPlus τ, rsRocFpr_le_one PMinus τ],
    by linarith [rsRocTpr_le_one PPlus τ, rsRocFpr_nonneg PMinus τ]⟩

/-- For probability cavity laws `piHat1` and `piHat0`, the RS distributional AUC lies in
`[0, 1]`. -/
theorem distributionalAuc_rsScoreDist_mem_Icc (θ : ℝ) (C : ℕ) (piHat1 piHat0 : Measure ℝ)
    [IsProbabilityMeasure piHat1] [IsProbabilityMeasure piHat0] :
    distributionalAuc (rsScoreDistPlus θ C piHat1) (rsScoreDistMinus θ C piHat0) ∈ Set.Icc 0 1 :=
  distributionalAuc_mem_Icc (rsScoreDistPlus θ C piHat1) (rsScoreDistMinus θ C piHat0)

/-- Group-testing ROC effectiveness criterion (Fig. 4, Sec. IV-C, ll. 1223--1255):
`(rsRocFpr PMinus τ, rsRocTpr PPlus τ)` strictly dominates `(pFP, pTP)` at some threshold `τ`. -/
def IsRocSuperiorToIndividualTest (PPlus PMinus : Measure ℝ) (pTP pFP : ℝ) : Prop :=
  ∃ τ : ℝ, rsRocFpr PMinus τ ≤ pFP ∧ pTP < rsRocTpr PPlus τ
theorem isRocSuperiorToIndividualTest_def (PPlus PMinus : Measure ℝ) (pTP pFP : ℝ) :
    IsRocSuperiorToIndividualTest PPlus PMinus pTP pFP ↔
      ∃ τ : ℝ, rsRocFpr PMinus τ ≤ pFP ∧ pTP < rsRocTpr PPlus τ := by exact Iff.rfl
@[simp, grind =]
theorem isRocSuperiorToIndividualTest_iff {PPlus PMinus : Measure ℝ} {pTP pFP : ℝ} :
    IsRocSuperiorToIndividualTest PPlus PMinus pTP pFP ↔
      ∃ τ : ℝ, rsRocFpr PMinus τ ≤ pFP ∧ pTP < rsRocTpr PPlus τ := by exact Iff.rfl

/-- Exact RS saddle point at column degree `C = 1` for all `K : ℕ` when `pTP, pFP, θ ∈ [0, 1]`. -/
theorem isRsSaddlePoint_c_eq_one {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (K : ℕ) :
    IsRsSaddlePoint pTP pFP θ K 1 (Measure.dirac θ) (Measure.dirac θ)
      (rsPoolCavityUpdateMinus pTP pFP θ K (Measure.dirac θ) (Measure.dirac θ))
      (rsPoolCavityUpdatePlus pTP pFP θ K (Measure.dirac θ) (Measure.dirac θ)) := by
  have := isProbabilityMeasure_rsPoolCavityUpdateMinus hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ K
    (Measure.dirac θ) (Measure.dirac θ)
  have := isProbabilityMeasure_rsPoolCavityUpdatePlus hpTP₀ hpTP₁ pFP hθ₀ hθ₁ K
    (Measure.dirac θ) (Measure.dirac θ)
  simp [isRsSaddlePoint_iff]

/-- At `C = 1` and `pTP, pFP, θ ∈ [0, 1]`, `pdTrajectory` reaches the exact `C = 1` RS saddle point
in `t = 2` steps from any initial tuple of probability measures. -/
theorem pdTrajectory_c_eq_one_two {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (K : ℕ)
    (init : Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ)
    [IsProbabilityMeasure init.1] [IsProbabilityMeasure init.2.1]
    [IsProbabilityMeasure init.2.2.1] [IsProbabilityMeasure init.2.2.2] :
    pdTrajectory pTP pFP θ K 1 init 2 =
      (Measure.dirac θ, Measure.dirac θ,
       rsPoolCavityUpdateMinus pTP pFP θ K (Measure.dirac θ) (Measure.dirac θ),
       rsPoolCavityUpdatePlus pTP pFP θ K (Measure.dirac θ) (Measure.dirac θ)) := by
  have := isProbabilityMeasure_rsPoolCavityUpdateMinus hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ K
    init.1 init.2.1
  have := isProbabilityMeasure_rsPoolCavityUpdatePlus hpTP₀ hpTP₁ pFP hθ₀ hθ₁ K init.1 init.2.1
  rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, pdTrajectory_succ, pdTrajectory_succ, pdTrajectory_zero]
  simp only [pdStep_def, rsItemCavityUpdate_one]

/-- At `C = 1`, `pdTrajectory` stays at the exact `C = 1` RS saddle point for all `t ≥ 2`. -/
theorem pdTrajectory_c_eq_one_of_two_le {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (K : ℕ)
    (init : Measure ℝ × Measure ℝ × Measure ℝ × Measure ℝ)
    [IsProbabilityMeasure init.1] [IsProbabilityMeasure init.2.1]
    [IsProbabilityMeasure init.2.2.1] [IsProbabilityMeasure init.2.2.2] {t : ℕ} (ht : 2 ≤ t) :
    pdTrajectory pTP pFP θ K 1 init t =
      (Measure.dirac θ, Measure.dirac θ,
       rsPoolCavityUpdateMinus pTP pFP θ K (Measure.dirac θ) (Measure.dirac θ),
       rsPoolCavityUpdatePlus pTP pFP θ K (Measure.dirac θ) (Measure.dirac θ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pdTrajectory_def, add_comm 2 d, Function.iterate_add_apply, ← pdTrajectory_def,
    ← pdTrajectory_def pTP pFP θ K 1 init 2,
    pdTrajectory_c_eq_one_two hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ K init]
  exact (isRsSaddlePoint_c_eq_one hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ K).pdTrajectory_eq d

/-- Single-item (`K = 1`) conjugate cavity message $\hat{\mu}_+ = p_{\mathrm{TP}} /
(p_{\mathrm{TP}} + p_{\mathrm{FP}})$ emitted by a positive test. -/
noncomputable def individualTestPoolPos (pTP pFP : ℝ) : ℝ := pTP / (pTP + pFP)
theorem individualTestPoolPos_def (pTP pFP : ℝ) :
    individualTestPoolPos pTP pFP = pTP / (pTP + pFP) := by rfl

/-- Single-item (`K = 1`) conjugate cavity message $\hat{\mu}_- = (1 - p_{\mathrm{TP}}) /
((1 - p_{\mathrm{TP}}) + (1 - p_{\mathrm{FP}}))$ emitted by a negative test. -/
noncomputable def individualTestPoolNeg (pTP pFP : ℝ) : ℝ := (1 - pTP) / ((1 - pTP) + (1 - pFP))
theorem individualTestPoolNeg_def (pTP pFP : ℝ) :
    individualTestPoolNeg pTP pFP = (1 - pTP) / ((1 - pTP) + (1 - pFP)) := by rfl

/-- At `K = 1`, `rsPoolCavityUpdatePlus` equals the `(pTP, 1 - pTP)` two-atom mixture. -/
theorem rsPoolCavityUpdatePlus_one (pTP pFP : ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (pi0 pi1 : Measure ℝ) [IsProbabilityMeasure pi0] [IsProbabilityMeasure pi1] :
    rsPoolCavityUpdatePlus pTP pFP θ 1 pi0 pi1 =
      ENNReal.ofReal pTP • Measure.dirac (individualTestPoolPos pTP pFP) +
        ENNReal.ofReal (1 - pTP) • Measure.dirac (individualTestPoolNeg pTP pFP) := by
  have := isProbabilityMeasure_rsPriorMixtureMeasure hθ₀ hθ₁ pi0 pi1
  rw [rsPoolCavityUpdatePlus_def, Nat.sub_self]
  have hPos : (cavityPoolCombine pTP pFP : (Fin 0 → ℝ) → ℝ) =
      fun _ ↦ individualTestPoolPos pTP pFP := funext fun m ↦ cavityPoolCombine_isEmpty pTP pFP m
  have hNeg : (cavityPoolCombine (1 - pTP) (1 - pFP) : (Fin 0 → ℝ) → ℝ) =
      fun _ ↦ individualTestPoolNeg pTP pFP :=
    funext fun m ↦ cavityPoolCombine_isEmpty (1 - pTP) (1 - pFP) m
  rw [hPos, hNeg, Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul]

/-- At `K = 1`, `rsPoolCavityUpdateMinus` equals the `(pFP, 1 - pFP)` two-atom mixture. -/
theorem rsPoolCavityUpdateMinus_one (pTP pFP θ : ℝ) (pi0 pi1 : Measure ℝ) :
    rsPoolCavityUpdateMinus pTP pFP θ 1 pi0 pi1 =
      ENNReal.ofReal pFP • Measure.dirac (individualTestPoolPos pTP pFP) +
        ENNReal.ofReal (1 - pFP) • Measure.dirac (individualTestPoolNeg pTP pFP) := by
  rw [rsPoolCavityUpdateMinus_def, Nat.sub_self, Finset.univ_unique, Finset.sum_singleton]
  dsimp only
  have hprob : ∀ (u : Fin 0 → Bool) (k : Fin 0),
      IsProbabilityMeasure (if u k then pi1 else pi0) := fun _ k ↦ Fin.elim0 k
  have := hprob (@default (Fin 0 → Bool) Unique.instInhabited)
  have hPos : (cavityPoolCombine pTP pFP : (Fin 0 → ℝ) → ℝ) =
      fun _ ↦ individualTestPoolPos pTP pFP := funext fun m ↦ cavityPoolCombine_isEmpty pTP pFP m
  have hNeg : (cavityPoolCombine (1 - pTP) (1 - pFP) : (Fin 0 → ℝ) → ℝ) =
      fun _ ↦ individualTestPoolNeg pTP pFP :=
    funext fun m ↦ cavityPoolCombine_isEmpty (1 - pTP) (1 - pFP) m
  split_ifs with h
  · rcases h with ⟨k, _⟩; exact Fin.elim0 k
  · rw [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_smul, hPos, hNeg,
      Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul]

/-- Exact RS saddle point at pool size `K = 1` for all `C : ℕ` when `pTP, pFP, θ ∈ [0, 1]`. -/
theorem isRsSaddlePoint_k_eq_one {pTP pFP θ : ℝ}
    (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (C : ℕ) :
    let piHat0 := ENNReal.ofReal pFP • Measure.dirac (individualTestPoolPos pTP pFP) +
      ENNReal.ofReal (1 - pFP) • Measure.dirac (individualTestPoolNeg pTP pFP)
    let piHat1 := ENNReal.ofReal pTP • Measure.dirac (individualTestPoolPos pTP pFP) +
      ENNReal.ofReal (1 - pTP) • Measure.dirac (individualTestPoolNeg pTP pFP)
    IsRsSaddlePoint pTP pFP θ 1 C
      (rsItemCavityUpdate θ C piHat0) (rsItemCavityUpdate θ C piHat1) piHat0 piHat1 := by
  intro piHat0 piHat1
  have : IsProbabilityMeasure piHat0 := isProbabilityMeasure_convex_add hpFP₀ hpFP₁
  have : IsProbabilityMeasure piHat1 := isProbabilityMeasure_convex_add hpTP₀ hpTP₁
  exact ⟨rfl, rfl, (rsPoolCavityUpdatePlus_one pTP pFP hθ₀ hθ₁ _ _).symm,
    (rsPoolCavityUpdateMinus_one pTP pFP θ _ _).symm⟩

private lemma rsItemCombineMeasure_two_dirac (θ : ℝ) (d : ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (a b : ℝ) :
    rsItemCombineMeasure θ d (ENNReal.ofReal p • Measure.dirac a +
        ENNReal.ofReal (1 - p) • Measure.dirac b) =
      ∑ u : Fin d → Bool, ENNReal.ofReal (∏ k : Fin d, if u k then p else 1 - p) •
        Measure.dirac (cavityItemCombine θ (fun k : Fin d ↦ if u k then a else b)) := by
  have hmix : ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b =
      rsPriorMixtureMeasure p (Measure.dirac b) (Measure.dirac a) := by
    rw [rsPriorMixtureMeasure_def, add_comm]
  rw [rsItemCombineMeasure_def, hmix,
    measure_pi_rsPriorMixtureMeasure hp₀ hp₁ d (Measure.dirac b) (Measure.dirac a),
    measure_map_finset_sum _ _ (measurable_cavityItemCombine θ)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hite : (fun k : Fin d ↦ if u k then Measure.dirac a else Measure.dirac b) =
      fun k : Fin d ↦ Measure.dirac (if u k then a else b) := funext fun k ↦ by cases u k <;> rfl
  rw [hite, measure_pi_dirac_eq, Measure.map_smul _ (measurable_cavityItemCombine θ).aemeasurable,
    Measure.map_dirac' (measurable_cavityItemCombine θ)]

/-- Bayes posterior defective probability $\frac{\theta p_{\mathrm{TP}}}{\theta p_{\mathrm{TP}} +
(1 - \theta) p_{\mathrm{FP}}}$ of a single positive individual test. -/
noncomputable def individualTestPosteriorPos (pTP pFP θ : ℝ) : ℝ :=
  (θ * pTP) / (θ * pTP + (1 - θ) * pFP)
theorem individualTestPosteriorPos_def (pTP pFP θ : ℝ) :
    individualTestPosteriorPos pTP pFP θ = (θ * pTP) / (θ * pTP + (1 - θ) * pFP) := by rfl

/-- Bayes posterior defective probability $\frac{\theta (1 - p_{\mathrm{TP}})}{\theta
(1 - p_{\mathrm{TP}}) + (1 - \theta) (1 - p_{\mathrm{FP}})}$ of a single negative individual
test. -/
noncomputable def individualTestPosteriorNeg (pTP pFP θ : ℝ) : ℝ :=
  (θ * (1 - pTP)) / (θ * (1 - pTP) + (1 - θ) * (1 - pFP))
theorem individualTestPosteriorNeg_def (pTP pFP θ : ℝ) :
    individualTestPosteriorNeg pTP pFP θ =
      (θ * (1 - pTP)) / (θ * (1 - pTP) + (1 - θ) * (1 - pFP)) := by rfl

/-- Under `0 < pFP < pTP < 1` and `0 < θ < 1`,
`individualTestPosteriorNeg pTP pFP θ < individualTestPosteriorPos pTP pFP θ`. -/
theorem individualTestPosteriorNeg_lt_pos {pTP pFP θ : ℝ}
    (hpFP₀ : 0 < pFP) (hpFP_lt : pFP < pTP) (hpTP₁ : pTP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    individualTestPosteriorNeg pTP pFP θ < individualTestPosteriorPos pTP pFP θ := by
  have hpTP₀ : 0 < pTP := hpFP₀.trans hpFP_lt
  have hpFP₁ : pFP < 1 := hpFP_lt.trans hpTP₁
  have hdNeg : 0 < θ * (1 - pTP) + (1 - θ) * (1 - pFP) :=
    add_pos (mul_pos hθ₀ (sub_pos.mpr hpTP₁)) (mul_pos (sub_pos.mpr hθ₁) (sub_pos.mpr hpFP₁))
  have hdPos : 0 < θ * pTP + (1 - θ) * pFP :=
    add_pos (mul_pos hθ₀ hpTP₀) (mul_pos (sub_pos.mpr hθ₁) hpFP₀)
  rw [individualTestPosteriorNeg_def, individualTestPosteriorPos_def, div_lt_div_iff₀ hdNeg hdPos]
  nlinarith [mul_pos hθ₀ (sub_pos.mpr hθ₁)]

private lemma cavityItemCombine_fin1_poolPos {pTP pFP : ℝ} (hpTP₀ : 0 < pTP) (hpFP₀ : 0 < pFP)
    (θ : ℝ) : cavityItemCombine θ (fun _ : Fin 1 ↦ individualTestPoolPos pTP pFP) =
      individualTestPosteriorPos pTP pFP θ := by
  have hsum : pTP + pFP ≠ 0 := (add_pos hpTP₀ hpFP₀).ne'
  rw [cavityItemCombine_def, Fin.prod_univ_one, Fin.prod_univ_one, individualTestPoolPos_def,
    individualTestPosteriorPos_def]; field_simp [hsum]; ring

private lemma cavityItemCombine_fin1_poolNeg {pTP pFP : ℝ} (hpTP₁ : pTP < 1) (hpFP₁ : pFP < 1)
    (θ : ℝ) : cavityItemCombine θ (fun _ : Fin 1 ↦ individualTestPoolNeg pTP pFP) =
      individualTestPosteriorNeg pTP pFP θ := by
  have hsum : (1 - pTP) + (1 - pFP) ≠ 0 :=
    (add_pos (sub_pos.mpr hpTP₁) (sub_pos.mpr hpFP₁)).ne'
  rw [cavityItemCombine_def, Fin.prod_univ_one, Fin.prod_univ_one, individualTestPoolNeg_def,
    individualTestPosteriorNeg_def]; field_simp [hsum]; ring

private lemma rsItemCombineMeasure_one_two_dirac (θ : ℝ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (a b : ℝ) :
    rsItemCombineMeasure θ 1 (ENNReal.ofReal p • Measure.dirac a +
        ENNReal.ofReal (1 - p) • Measure.dirac b) =
      ENNReal.ofReal p • Measure.dirac (cavityItemCombine θ (fun _ : Fin 1 ↦ a)) +
        ENNReal.ofReal (1 - p) • Measure.dirac (cavityItemCombine θ (fun _ : Fin 1 ↦ b)) := by
  rw [rsItemCombineMeasure_two_dirac θ 1 hp₀ hp₁ a b]
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun s _ ↦ s, invFun := fun u ↦ u 0,
      left_inv := fun _ ↦ rfl, right_inv := fun u ↦ by ext i; fin_cases i; rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_bool]; simp [e]

/-- Exact defective score law $P_\rho^+$ at the `(K = 1, C = 1)` RS saddle point. -/
theorem rsScoreDistPlus_one_one {pTP pFP θ : ℝ}
    (hpFP₀ : 0 < pFP) (hpFP_lt : pFP < pTP) (hpTP₁ : pTP < 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    rsScoreDistPlus θ 1
        (rsPoolCavityUpdatePlus pTP pFP θ 1 (Measure.dirac θ) (Measure.dirac θ)) =
      ENNReal.ofReal pTP • Measure.dirac (individualTestPosteriorPos pTP pFP θ) +
        ENNReal.ofReal (1 - pTP) • Measure.dirac (individualTestPosteriorNeg pTP pFP θ) := by
  have hpTP₀ : 0 < pTP := hpFP₀.trans hpFP_lt
  have hpFP₁ : pFP < 1 := hpFP_lt.trans hpTP₁
  rw [rsScoreDistPlus_def, rsPoolCavityUpdatePlus_one pTP pFP hθ₀ hθ₁,
    rsItemCombineMeasure_one_two_dirac θ hpTP₀.le hpTP₁.le,
    cavityItemCombine_fin1_poolPos hpTP₀ hpFP₀ θ, cavityItemCombine_fin1_poolNeg hpTP₁ hpFP₁ θ]

/-- Exact non-defective score law $P_\rho^-$ at the `(K = 1, C = 1)` RS saddle point. -/
theorem rsScoreDistMinus_one_one {pTP pFP : ℝ}
    (hpFP₀ : 0 < pFP) (hpFP_lt : pFP < pTP) (hpTP₁ : pTP < 1) (θ : ℝ) :
    rsScoreDistMinus θ 1
        (rsPoolCavityUpdateMinus pTP pFP θ 1 (Measure.dirac θ) (Measure.dirac θ)) =
      ENNReal.ofReal pFP • Measure.dirac (individualTestPosteriorPos pTP pFP θ) +
        ENNReal.ofReal (1 - pFP) • Measure.dirac (individualTestPosteriorNeg pTP pFP θ) := by
  have hpTP₀ : 0 < pTP := hpFP₀.trans hpFP_lt
  have hpFP₁ : pFP < 1 := hpFP_lt.trans hpTP₁
  rw [rsScoreDistMinus_def, rsPoolCavityUpdateMinus_one pTP pFP θ,
    rsItemCombineMeasure_one_two_dirac θ hpFP₀.le hpFP₁.le,
    cavityItemCombine_fin1_poolPos hpTP₀ hpFP₀ θ, cavityItemCombine_fin1_poolNeg hpTP₁ hpFP₁ θ]

private lemma measureReal_two_dirac_Ioi {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (a b τ : ℝ) :
    (ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b).real
        (Set.Ioi τ) = p * (if τ < a then 1 else 0) + (1 - p) * (if τ < b then 1 else 0) := by
  rw [measureReal_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' a measurableSet_Ioi, Measure.dirac_apply' b measurableSet_Ioi,
    smul_eq_mul, smul_eq_mul]
  have h1 : ENNReal.ofReal p * (Set.Ioi τ).indicator 1 a ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : τ < a <;> simp [h])
  have h2 : ENNReal.ofReal (1 - p) * (Set.Ioi τ).indicator 1 b ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : τ < b <;> simp [h])
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]
  by_cases ha : τ < a <;> by_cases hb : τ < b <;> simp [ha, hb]

/-- At the `(K = 1, C = 1)` RS saddle point with `0 < pFP < pTP < 1` and `0 < θ < 1`, any cutoff
`τ` strictly between `individualTestPosteriorNeg` and `individualTestPosteriorPos` recovers
`(rsRocFpr PMinus τ, rsRocTpr PPlus τ) = (pFP, pTP)`. -/
theorem rsRocFpr_rsRocTpr_one_one {pTP pFP θ τ : ℝ}
    (hpFP₀ : 0 < pFP) (hpFP_lt : pFP < pTP) (hpTP₁ : pTP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hτ_lo : individualTestPosteriorNeg pTP pFP θ < τ)
    (hτ_hi : τ < individualTestPosteriorPos pTP pFP θ) :
    let PPlus := rsScoreDistPlus θ 1
      (rsPoolCavityUpdatePlus pTP pFP θ 1 (Measure.dirac θ) (Measure.dirac θ))
    let PMinus := rsScoreDistMinus θ 1
      (rsPoolCavityUpdateMinus pTP pFP θ 1 (Measure.dirac θ) (Measure.dirac θ))
    (rsRocFpr PMinus τ, rsRocTpr PPlus τ) = (pFP, pTP) := by
  have hpTP₀ : 0 < pTP := hpFP₀.trans hpFP_lt
  have hpFP₁ : pFP < 1 := hpFP_lt.trans hpTP₁
  dsimp only
  rw [rsRocFpr_def, rsRocTpr_def, rsScoreDistMinus_one_one hpFP₀ hpFP_lt hpTP₁ θ,
    rsScoreDistPlus_one_one hpFP₀ hpFP_lt hpTP₁ hθ₀.le hθ₁.le,
    measureReal_two_dirac_Ioi hpFP₀.le hpFP₁.le, measureReal_two_dirac_Ioi hpTP₀.le hpTP₁.le]
  simp [hτ_hi, not_lt.mpr hτ_lo.le]

private lemma integral_two_dirac {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (a b : ℝ) {h : ℝ → ℝ}
    (hh : Measurable h) (hbdd : ∃ B : ℝ, ∀ x, |h x| ≤ B) :
    ∫ x, h x ∂(ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b) =
      p * h a + (1 - p) * h b := by
  have ha : Integrable h (ENNReal.ofReal p • Measure.dirac a) :=
    (integrable_of_measurable_bounded (Measure.dirac a) hh hbdd).smul_measure ENNReal.ofReal_ne_top
  have hb : Integrable h (ENNReal.ofReal (1 - p) • Measure.dirac b) :=
    (integrable_of_measurable_bounded (Measure.dirac b) hh hbdd).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁),
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

/-- At the `(K = 1, C = 1)` RS saddle point with `0 < pFP < pTP < 1` and `0 < θ < 1`,
`distributionalAuc PPlus PMinus = (1 + pTP - pFP) / 2`. -/
theorem distributionalAuc_rsScoreDist_one_one {pTP pFP θ : ℝ}
    (hpFP₀ : 0 < pFP) (hpFP_lt : pFP < pTP) (hpTP₁ : pTP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    let PPlus := rsScoreDistPlus θ 1
      (rsPoolCavityUpdatePlus pTP pFP θ 1 (Measure.dirac θ) (Measure.dirac θ))
    let PMinus := rsScoreDistMinus θ 1
      (rsPoolCavityUpdateMinus pTP pFP θ 1 (Measure.dirac θ) (Measure.dirac θ))
    distributionalAuc PPlus PMinus = (1 + pTP - pFP) / 2 := by
  have hpTP₀ : 0 < pTP := hpFP₀.trans hpFP_lt
  have hpFP₁ : pFP < 1 := hpFP_lt.trans hpTP₁
  have hlt := individualTestPosteriorNeg_lt_pos hpFP₀ hpFP_lt hpTP₁ hθ₀ hθ₁
  set a := individualTestPosteriorPos pTP pFP θ
  set b := individualTestPosteriorNeg pTP pFP θ
  have : IsProbabilityMeasure
      (ENNReal.ofReal pTP • Measure.dirac a + ENNReal.ofReal (1 - pTP) • Measure.dirac b) :=
    isProbabilityMeasure_convex_add hpTP₀.le hpTP₁.le
  have : IsProbabilityMeasure
      (ENNReal.ofReal pFP • Measure.dirac a + ENNReal.ofReal (1 - pFP) • Measure.dirac b) :=
    isProbabilityMeasure_convex_add hpFP₀.le hpFP₁.le
  dsimp only
  rw [rsScoreDistPlus_one_one hpFP₀ hpFP_lt hpTP₁ hθ₀.le hθ₁.le,
    rsScoreDistMinus_one_one hpFP₀ hpFP_lt hpTP₁ θ,
    distributionalAuc_def, integral_prod _ (integrable_rocIndicator _ _)]
  have hinner : ∀ x : ℝ,
      ∫ y, rocIndicator x y ∂(ENNReal.ofReal pFP • Measure.dirac a +
          ENNReal.ofReal (1 - pFP) • Measure.dirac b) =
        pFP * rocIndicator x a + (1 - pFP) * rocIndicator x b := fun x ↦
    integral_two_dirac hpFP₀.le hpFP₁.le a b
      (measurable_rocIndicator.comp (measurable_const.prodMk measurable_id))
      ⟨1, fun y ↦ by rw [abs_of_nonneg (rocIndicator_nonneg x y)]; exact rocIndicator_le_one x y⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  have hm1 : Measurable (fun x : ℝ ↦ rocIndicator x a) :=
    measurable_rocIndicator.comp (measurable_id.prodMk measurable_const)
  have hm2 : Measurable (fun x : ℝ ↦ rocIndicator x b) :=
    measurable_rocIndicator.comp (measurable_id.prodMk measurable_const)
  rw [integral_two_dirac (h := fun x ↦ pFP * rocIndicator x a + (1 - pFP) * rocIndicator x b)
    hpTP₀.le hpTP₁.le a b ((measurable_const.mul hm1).add (measurable_const.mul hm2))
    ⟨2, fun x ↦ by
      have h1 := rocIndicator_mem_Icc x a; have h2 := rocIndicator_mem_Icc x b
      rw [abs_of_nonneg (by nlinarith [h1.1, h2.1])]; nlinarith [h1.2, h2.2]⟩,
    rocIndicator_self, rocIndicator_self, rocIndicator_of_lt hlt, rocIndicator_of_gt hlt]
  ring

/-- Sharpness of `IsRocSuperiorToIndividualTest` at `(K = 1, C = 1)`: individual testing cannot
strictly dominate its own `(pFP, pTP)` operating point for `0 < pFP < pTP < 1` and `0 < θ < 1`. -/
theorem not_isRocSuperiorToIndividualTest_one_one {pTP pFP θ : ℝ}
    (hpFP₀ : 0 < pFP) (hpFP_lt : pFP < pTP) (hpTP₁ : pTP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    let PPlus := rsScoreDistPlus θ 1
      (rsPoolCavityUpdatePlus pTP pFP θ 1 (Measure.dirac θ) (Measure.dirac θ))
    let PMinus := rsScoreDistMinus θ 1
      (rsPoolCavityUpdateMinus pTP pFP θ 1 (Measure.dirac θ) (Measure.dirac θ))
    ¬ IsRocSuperiorToIndividualTest PPlus PMinus pTP pFP := by
  have hpTP₀ : 0 < pTP := hpFP₀.trans hpFP_lt
  have hpFP₁ : pFP < 1 := hpFP_lt.trans hpTP₁
  have hlt := individualTestPosteriorNeg_lt_pos hpFP₀ hpFP_lt hpTP₁ hθ₀ hθ₁
  dsimp only; rintro ⟨τ, hfpr, htpr⟩
  rw [rsRocFpr_def, rsScoreDistMinus_one_one hpFP₀ hpFP_lt hpTP₁ θ,
    measureReal_two_dirac_Ioi hpFP₀.le hpFP₁.le] at hfpr
  rw [rsRocTpr_def, rsScoreDistPlus_one_one hpFP₀ hpFP_lt hpTP₁ hθ₀.le hθ₁.le,
    measureReal_two_dirac_Ioi hpTP₀.le hpTP₁.le] at htpr
  by_cases ha : τ < individualTestPosteriorPos pTP pFP θ
  · by_cases hb : τ < individualTestPosteriorNeg pTP pFP θ
    · simp only [ha, hb, ↓reduceIte] at hfpr; linarith
    · simp only [ha, hb, ↓reduceIte] at htpr; linarith
  · have hb : ¬ τ < individualTestPosteriorNeg pTP pFP θ := fun h ↦ ha (h.trans hlt)
    simp only [ha, hb, ↓reduceIte] at htpr; linarith

private def fin3Bool (b0 b1 b2 : Bool) : Fin 3 → Bool
  | 0 => b0 | 1 => b1 | 2 => b2

private lemma measureReal_fin3_dirac_Ioi {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (f : (Fin 3 → Bool) → ℝ) (τ : ℝ) :
    (∑ u : Fin 3 → Bool, ENNReal.ofReal (∏ k : Fin 3, if u k then p else 1 - p) •
        Measure.dirac (f u)).real (Set.Ioi τ) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        ((if b0 then p else 1 - p) * (if b1 then p else 1 - p) * (if b2 then p else 1 - p)) *
          (if τ < f (fin3Bool b0 b1 b2) then 1 else 0) := by
  rw [measureReal_def, finset_sum_measure_apply,
    ENNReal.toReal_sum (fun u _ ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioi]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by by_cases h : τ < f u <;> simp [h]))]
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ ↦ fin3Bool b0 b1 b2, invFun := fun u ↦ (u 0, u 1, u 2),
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun u ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]; simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦
    Finset.sum_congr rfl fun b2 _ ↦ ?_
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  simp only [smul_apply, Measure.dirac_apply' _ measurableSet_Ioi, smul_eq_mul, ENNReal.toReal_mul,
    Fin.prod_univ_three]
  by_cases h : τ < f (fin3Bool b0 b1 b2) <;> cases b0 <;> cases b1 <;> cases b2 <;>
    simp [fin3Bool, h, ENNReal.toReal_ofReal, hp₀, hp1, mul_nonneg]

/-- Concrete positive witness of `IsRocSuperiorToIndividualTest` at the exact `(K = 1, C = 3)` RS
saddle point for `(pTP, pFP, θ) = (9 / 10, 1 / 5, 1 / 100)`: at the Youden threshold
`τ = θ = 1 / 100`, `rsRocFpr PMinus (1 / 100) = 13 / 125 ≤ 1 / 5` while
`rsRocTpr PPlus (1 / 100) = 243 / 250 > 9 / 10`. -/
theorem isRocSuperiorToIndividualTest_one_three_benchmark :
    let piHat0 := rsPoolCavityUpdateMinus (9 / 10) (1 / 5) (1 / 100) 1
      (Measure.dirac (1 / 100)) (Measure.dirac (1 / 100))
    let piHat1 := rsPoolCavityUpdatePlus (9 / 10) (1 / 5) (1 / 100) 1
      (Measure.dirac (1 / 100)) (Measure.dirac (1 / 100))
    IsRsSaddlePoint (9 / 10) (1 / 5) (1 / 100) 1 3
      (rsItemCavityUpdate (1 / 100) 3 piHat0) (rsItemCavityUpdate (1 / 100) 3 piHat1)
      piHat0 piHat1 ∧
    IsRocSuperiorToIndividualTest
      (rsScoreDistPlus (1 / 100) 3 piHat1) (rsScoreDistMinus (1 / 100) 3 piHat0)
      (9 / 10) (1 / 5) := by
  dsimp only
  have h1 : rsPoolCavityUpdatePlus (9 / 10) (1 / 5) (1 / 100) 1
      (Measure.dirac (1 / 100)) (Measure.dirac (1 / 100)) =
      ENNReal.ofReal (9 / 10) • Measure.dirac (individualTestPoolPos (9 / 10) (1 / 5)) +
        ENNReal.ofReal (1 - 9 / 10) • Measure.dirac (individualTestPoolNeg (9 / 10) (1 / 5)) :=
    rsPoolCavityUpdatePlus_one (9 / 10) (1 / 5) (by norm_num) (by norm_num) _ _
  have h0 : rsPoolCavityUpdateMinus (9 / 10) (1 / 5) (1 / 100) 1
      (Measure.dirac (1 / 100)) (Measure.dirac (1 / 100)) =
      ENNReal.ofReal (1 / 5) • Measure.dirac (individualTestPoolPos (9 / 10) (1 / 5)) +
        ENNReal.ofReal (1 - 1 / 5) • Measure.dirac (individualTestPoolNeg (9 / 10) (1 / 5)) :=
    rsPoolCavityUpdateMinus_one (9 / 10) (1 / 5) (1 / 100) _ _
  refine ⟨?_, ⟨1 / 100, ?_, ?_⟩⟩
  · rw [h0, h1]
    exact isRsSaddlePoint_k_eq_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 3
  · rw [rsRocFpr_def, rsScoreDistMinus_def, h0,
      rsItemCombineMeasure_two_dirac (1 / 100) 3 (by norm_num) (by norm_num),
      measureReal_fin3_dirac_Ioi (by norm_num) (by norm_num)]
    simp only [Fintype.sum_bool, cavityItemCombine_def, Fin.prod_univ_three,
      individualTestPoolPos_def, individualTestPoolNeg_def]
    dsimp only [fin3Bool]; norm_num
  · rw [rsRocTpr_def, rsScoreDistPlus_def, h1,
      rsItemCombineMeasure_two_dirac (1 / 100) 3 (by norm_num) (by norm_num),
      measureReal_fin3_dirac_Ioi (by norm_num) (by norm_num)]
    simp only [Fintype.sum_bool, cavityItemCombine_def, Fin.prod_univ_three,
      individualTestPoolPos_def, individualTestPoolNeg_def]
    dsimp only [fin3Bool]; norm_num

end RocAnalysis

attribute [nolint defsWithUnderscore]
  IsRocSuperiorToIndividualTest IsRsSaddlePoint individualTestPoolNeg individualTestPoolPos
  individualTestPosteriorNeg individualTestPosteriorPos pdStandardInit pdStep pdTrajectory
  rsItemCavityUpdate rsItemCombineMeasure rsItemLagrangeMultiplier rsPoolCavityUpdateMinus
  rsPoolCavityUpdatePlus rsPriorMixtureMeasure rsRocFpr rsRocTpr rsRocYouden rsScoreDistMinus
  rsScoreDistPlus rsScoreMomentMinus rsScoreMomentPlus

end Papers.arxiv_2110_10877
