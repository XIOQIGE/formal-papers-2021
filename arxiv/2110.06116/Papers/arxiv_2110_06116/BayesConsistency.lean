module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Dai, Xiaotong Shen, Wei Pan, "Two-level
   monotonic multistage recommender systems", arXiv:2110.06116 (v1),
   https://arxiv.org/abs/2110.06116, DOI: https://doi.org/10.1214/21-EJS1924. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.MarginLoss
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2110_06116.LatentModel
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Multistage Bayes Rule, Fisher Consistency, and Framework Comparisons

This module formalizes Lemma 1 (optimality of the multistage Bayes decision rule, two-level
monotonicity, and logarithmic additive representation), reduced misclassification risk, Lemma 2
(multistage Fisher consistency for margin surrogate losses), and the Section 2.3 / Table 1
comparison against standard and ordinal frameworks from Ben Dai, Xiaotong Shen, and Wei Pan,
*Two-level monotonic multistage recommender systems* (`arXiv:2110.06116v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2110_06116.obsStagePosEvent`, `Papers.arxiv_2110_06116.condStagePosProb`,
  `Papers.arxiv_2110_06116.bayesPairScore`, `Papers.arxiv_2110_06116.bayesDecision`,
  `Papers.arxiv_2110_06116.SupportsMonotonicChain`
* `Papers.arxiv_2110_06116.bayesDecision_le_pairwiseMisclassError`,
  `Papers.arxiv_2110_06116.bayesDecision_le_multistageMisclassError`,
  `Papers.arxiv_2110_06116.isTwoLevelMonotonic_bayesPairScore`,
  `Papers.arxiv_2110_06116.bayesLogAdditiveIncrements`,
  `Papers.arxiv_2110_06116.binarySign_additiveScore_bayesLog_eq`,
  `Papers.arxiv_2110_06116.isTwoLevelMonotonic_additiveScore`,
  `Papers.arxiv_2110_06116.isTwoLevelMonotonic_latentPairScore`
* `Papers.arxiv_2110_06116.exists_twoLevelMonotonic_not_supportsMonotonicChain`,
  `Papers.arxiv_2110_06116.exists_supportsMonotonicChain_not_exact_additive_bayesPairScore`
* `Papers.arxiv_2110_06116.pairwiseMisclassError_scoreToDecision_eq`,
  `Papers.arxiv_2110_06116.integral_obsSurrogateLoss_eq_sum_binaryConditionalRisk`,
  `Papers.arxiv_2110_06116.multistage_fisher_consistent`,
  `Papers.arxiv_2110_06116.multistage_fisher_consistent_bayes_optimal`,
  `Papers.arxiv_2110_06116.multistage_fisher_consistent_hingeLoss`,
  `Papers.arxiv_2110_06116.multistage_fisher_consistent_psiLoss`
* `Papers.arxiv_2110_06116.standardParamDim`,
  `Papers.arxiv_2110_06116.standardPairEmpiricalLoss`,
  `Papers.arxiv_2110_06116.ordinalParamDim`,
  `Papers.arxiv_2110_06116.ordinalStageEmpiricalLoss`,
  `Papers.arxiv_2110_06116.IsOrdinalDecreasing`,
  `Papers.arxiv_2110_06116.IsOrdinalDecreasing.isForwardMonotonic`,
  `Papers.arxiv_2110_06116.exists_not_forward_not_backward_monotonic`,
  `Papers.arxiv_2110_06116.exists_ordinalDecreasing_not_backwardMonotonic`,
  `Papers.arxiv_2110_06116.ordinalParamDim_le_standardParamDim`,
  `Papers.arxiv_2110_06116.paramDim_le_ordinalParamDim`,
  `Papers.arxiv_2110_06116.paramDim_lt_ordinalParamDim`

## Source correspondence

Corresponds to `arXiv_sub.tex` (`arXiv:2110.06116v1`):
* Lemma 1 (`\label{lem:bayes-rule}`, lines 199–223, 305; Appendix lines 702–739) —
  `bayesDecision`, `bayesDecision_le_pairwiseMisclassError`,
  `bayesDecision_le_multistageMisclassError`, `isTwoLevelMonotonic_bayesPairScore`,
  `bayesLogAdditiveIncrements`, `binarySign_additiveScore_bayesLog_eq`,
  `isTwoLevelMonotonic_additiveScore`, `isTwoLevelMonotonic_latentPairScore`.
* `\label{eqn:reduce_loss}` (lines 260–265) — `pairwiseMisclassError_scoreToDecision_eq`.
* Lemma 2 (`\label{lem:FC}`, lines 268, 283–286; Appendix line 741) —
  `multistage_fisher_consistent`, `multistage_fisher_consistent_bayes_optimal`,
  `multistage_fisher_consistent_hingeLoss`, `multistage_fisher_consistent_psiLoss`.
* Section 2.3 & Table 1 (`\label{eqn:indv}`,
  lines 332–353, 523–539) — `standardParamDim`, `standardPairEmpiricalLoss`, `ordinalParamDim`,
  `ordinalStageEmpiricalLoss`, `IsOrdinalDecreasing`, `IsOrdinalDecreasing.isForwardMonotonic`,
  `exists_not_forward_not_backward_monotonic`, `exists_ordinalDecreasing_not_backwardMonotonic`,
  `ordinalParamDim_le_standardParamDim`, `paramDim_le_ordinalParamDim`,
  `paramDim_lt_ordinalParamDim`.

## Formalization Notes

Documents and resolves two formal discrepancies in Lemma 1 (`arXiv:2110.06116v1`, lines 209–219)
via `exists_twoLevelMonotonic_not_supportsMonotonicChain` and
`exists_supportsMonotonicChain_not_exact_additive_bayesPairScore` (see
`Papers/arxiv_2110_06116/README.md`).
-/

public section

namespace Papers.arxiv_2110_06116

open MeasureTheory BigOperators

/-! ### 1. Conditional Stage Probabilities, Bayes Score, and Chain Support -/

/-- Observed positive-stage event $\{\Delta_{ij} = 1, Y^t_{ij} = 1\}$. -/
def obsStagePosEvent {T : ℕ} (t : Fin (T + 1)) : Set (PairObservation T) :=
  {z | z.obs = true ∧ z.outcome t = 1}

lemma obsStagePosEvent_def {T : ℕ} (t : Fin (T + 1)) :
    obsStagePosEvent t = {z | z.obs = true ∧ z.outcome t = 1} := by
  unfold obsStagePosEvent
  rfl

@[simp]
theorem mem_obsStagePosEvent {T : ℕ} {t : Fin (T + 1)} {z : PairObservation T} :
    z ∈ obsStagePosEvent t ↔ z.obs = true ∧ z.outcome t = 1 := by
  rw [obsStagePosEvent_def]
  rfl

@[simp]
theorem obsStagePosEvent_zero {T : ℕ} :
    obsStagePosEvent (T := T) 0 = {z | z.obs = true} := by
  ext z
  simp [obsStagePosEvent_def]

/-- Conditional positive-stage probability
$\mathbb{P}_{ij}(Y^t_{ij} = 1 \mid Y^{t'}_{ij} = 1, \Delta_{ij} = 1)$. -/
noncomputable def condStagePosProb {T : ℕ} (μij : Measure (PairObservation T))
    (t' t : Fin (T + 1)) : ℝ :=
  μij.real (obsStagePosEvent t ∩ obsStagePosEvent t') / μij.real (obsStagePosEvent t')

lemma condStagePosProb_def {T : ℕ} (μij : Measure (PairObservation T)) (t' t : Fin (T + 1)) :
    condStagePosProb μij t' t =
      μij.real (obsStagePosEvent t ∩ obsStagePosEvent t') / μij.real (obsStagePosEvent t') := by
  unfold condStagePosProb
  rfl

theorem condStagePosProb_nonneg {T : ℕ} (μij : Measure (PairObservation T))
    (t' t : Fin (T + 1)) : 0 ≤ condStagePosProb μij t' t :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem condStagePosProb_le_one {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (t' t : Fin (T + 1)) : condStagePosProb μij t' t ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono Set.inter_subset_right) measureReal_nonneg

theorem condStagePosProb_mem_Icc {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (t' t : Fin (T + 1)) :
    condStagePosProb μij t' t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨condStagePosProb_nonneg μij t' t, condStagePosProb_le_one μij t' t⟩

/-- Centered Bayes score
$\bar{f}^{t't}_{ij}(\bm{x}_{ij}) =
\mathbb{P}_{ij}(Y^t_{ij} = 1 \mid Y^{t'}_{ij} = 1, \Delta_{ij} = 1) - 1 / 2$. -/
noncomputable def bayesPairScore {T : ℕ} (μij : Measure (PairObservation T))
    (t' t : Fin (T + 1)) : ℝ :=
  condStagePosProb μij t' t - 1 / 2

lemma bayesPairScore_def {T : ℕ} (μij : Measure (PairObservation T)) (t' t : Fin (T + 1)) :
    bayesPairScore μij t' t = condStagePosProb μij t' t - 1 / 2 := by
  unfold bayesPairScore
  rfl

/-- Multistage Bayes decision function $\bar{\phi}^{t't}_{ij}(\bm{x}_{ij}, y^{t'}_{ij})$ returning
$-1$ when $y^{t'}_{ij} = -1$ and $\mathrm{sign}(\bar{f}^{t't}_{ij}(\bm{x}_{ij}))$ otherwise. -/
noncomputable def bayesDecision {T : ℕ} (μij : Measure (PairObservation T))
    (t' t : Fin (T + 1)) (y : ℝ) : ℝ :=
  scoreToDecision (fun a b ↦ binarySign (bayesPairScore μij a b)) t' t y

lemma bayesDecision_def {T : ℕ} (μij : Measure (PairObservation T)) (t' t : Fin (T + 1))
    (y : ℝ) :
    bayesDecision μij t' t y =
      scoreToDecision (fun a b ↦ binarySign (bayesPairScore μij a b)) t' t y := by
  unfold bayesDecision
  rfl

@[simp]
theorem bayesDecision_neg_one {T : ℕ} (μij : Measure (PairObservation T)) (t' t : Fin (T + 1)) :
    bayesDecision μij t' t (-1) = -1 :=
  scoreToDecision_neg_one _ t' t

@[simp]
theorem bayesDecision_one {T : ℕ} (μij : Measure (PairObservation T)) (t' t : Fin (T + 1)) :
    bayesDecision μij t' t 1 = binarySign (bayesPairScore μij t' t) :=
  scoreToDecision_one _ t' t

theorem binarySign_bayesDecision_eq {T : ℕ} (μij : Measure (PairObservation T))
    (t' t : Fin (T + 1)) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    binarySign (bayesDecision μij t' t y) = bayesDecision μij t' t y := by
  rcases hy with rfl | rfl
  · rw [bayesDecision_one]
    rcases binarySign_eq_one_or_neg_one (bayesPairScore μij t' t) with h | h
    · rw [h, binarySign_of_pos zero_lt_one]
    · rw [h, binarySign_of_nonpos (by norm_num)]
  · rw [bayesDecision_neg_one, binarySign_of_nonpos (by norm_num)]

/-- Almost-sure monotonic behavior chain condition on observed pairs under $\mu_{ij}$. -/
def SupportsMonotonicChain {T : ℕ} (μij : Measure (PairObservation T)) : Prop :=
  ∀ᵐ z ∂μij, z.obs = true → z.IsMonotonicChain

lemma supportsMonotonicChain_def {T : ℕ} (μij : Measure (PairObservation T)) :
    SupportsMonotonicChain μij = ∀ᵐ z ∂μij, z.obs = true → z.IsMonotonicChain := by
  unfold SupportsMonotonicChain
  rfl

theorem supportsMonotonicChain_iff_forall_measureReal_ne_zero {T : ℕ}
    (μij : Measure (PairObservation T)) [IsFiniteMeasure μij] :
    SupportsMonotonicChain μij ↔
      ∀ z : PairObservation T, μij.real {z} ≠ 0 → z.obs = true → z.IsMonotonicChain := by
  classical
  rw [supportsMonotonicChain_def, ae_iff]
  constructor
  · intro h0 z hz hobs
    by_contra hnot
    apply hz
    have hsub : ({z} : Set (PairObservation T)) ⊆
        {w | ¬ (w.obs = true → w.IsMonotonicChain)} :=
      fun w hw ↦ by
        rw [Set.mem_singleton_iff] at hw
        subst hw
        exact fun h ↦ hnot (h hobs)
    have hle := measure_mono_null hsub h0
    simp [Measure.real, hle]
  · intro h
    have hunion : {w : PairObservation T | ¬ (w.obs = true → w.IsMonotonicChain)} ⊆
        ⋃ z ∈ (Finset.univ.filter fun w : PairObservation T ↦
          ¬ (w.obs = true → w.IsMonotonicChain)), ({z} : Set (PairObservation T)) := by
      intro w hw
      exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, rfl⟩
    refine measure_mono_null hunion ?_
    rw [measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hnot : ¬ (z.obs = true → z.IsMonotonicChain) := (Finset.mem_filter.mp hz).2
    have hreal : μij.real {z} = 0 := by
      by_contra hne
      exact hnot (h z hne)
    rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top μij {z})

private lemma integral_eq_sum_measureReal {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (g : PairObservation T → ℝ) :
    ∫ z, g z ∂μij = ∑ z : PairObservation T, μij.real {z} * g z := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_eq_mul, mul_comm, Measure.real]

private lemma measureReal_eq_sum_ite {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (S : Set (PairObservation T)) [DecidablePred (· ∈ S)] :
    μij.real S = ∑ z : PairObservation T, if z ∈ S then μij.real {z} else 0 := by
  have hS : S = ⋃ z ∈ Finset.univ.filter (· ∈ S), ({z} : Set (PairObservation T)) := by
    ext w
    simp
  conv_lhs => rw [hS]
  rw [measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun _ _ ↦ measurableSet_singleton _), Finset.sum_filter]

/-- Antitone stage probability bound (`\eqref{pf:monotonicity}`): along a monotonic chain,
$\mathbb{P}_{ij}(Y^t_{ij} = 1, \Delta_{ij} = 1) \le
\mathbb{P}_{ij}(Y^{t'}_{ij} = 1, \Delta_{ij} = 1)$ for $t' \le t$. -/
theorem measureReal_obsStagePosEvent_antitone {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (hchain : SupportsMonotonicChain μij) {t' t : Fin (T + 1)}
    (hle : t' ≤ t) :
    μij.real (obsStagePosEvent t) ≤ μij.real (obsStagePosEvent t') := by
  classical
  rw [measureReal_eq_sum_ite, measureReal_eq_sum_ite]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split_ifs with ht ht' ht'
  · exact le_rfl
  · by_cases hz0 : μij.real {z} = 0
    · simp [hz0]
    · exfalso
      have hc := (supportsMonotonicChain_iff_forall_measureReal_ne_zero μij).mp hchain z hz0
        (mem_obsStagePosEvent.mp ht).1
      exact ht' ⟨(mem_obsStagePosEvent.mp ht).1, hc.pos_of_le hle (mem_obsStagePosEvent.mp ht).2⟩
  · exact measureReal_nonneg
  · exact le_rfl

/-- Under a monotonic behavior chain and $t' \le t$,
$\mathbb{P}_{ij}(Y^t_{ij} = 1 \mid Y^{t'}_{ij} = 1, \Delta_{ij} = 1) =
\mathbb{P}_{ij}(Y^t_{ij} = 1, \Delta_{ij} = 1) /
\mathbb{P}_{ij}(Y^{t'}_{ij} = 1, \Delta_{ij} = 1)$. -/
theorem condStagePosProb_eq_div {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (hchain : SupportsMonotonicChain μij) {t' t : Fin (T + 1)}
    (hle : t' ≤ t) :
    condStagePosProb μij t' t =
      μij.real (obsStagePosEvent t) / μij.real (obsStagePosEvent t') := by
  classical
  rw [condStagePosProb_def]
  congr 1
  rw [measureReal_eq_sum_ite, measureReal_eq_sum_ite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz0 : μij.real {z} = 0
  · simp [hz0]
  · by_cases ht : z ∈ obsStagePosEvent t
    · have hc := (supportsMonotonicChain_iff_forall_measureReal_ne_zero μij).mp hchain z hz0
        (mem_obsStagePosEvent.mp ht).1
      have ht' : z ∈ obsStagePosEvent t' :=
        ⟨(mem_obsStagePosEvent.mp ht).1, hc.pos_of_le hle (mem_obsStagePosEvent.mp ht).2⟩
      simp [ht, ht']
    · simp [ht]

/-! ### 2. Lemma 1: Optimality of Multistage Bayes Rule, Two-Level Monotonicity, and Additivity -/

private lemma binarySign_sub_half_optimal {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (u : ℝ) :
    M₁ * (if binarySign (M₁ / (M₁ + M₂) - 1 / 2) ≤ 0 then 1 else 0) +
      M₂ * (if -binarySign (M₁ / (M₁ + M₂) - 1 / 2) ≤ 0 then 1 else 0) ≤
    M₁ * (if u ≤ 0 then 1 else 0) + M₂ * (if -u ≤ 0 then 1 else 0) := by
  have hmin_le : min M₁ M₂ ≤
      M₁ * (if u ≤ 0 then 1 else 0) + M₂ * (if -u ≤ 0 then 1 else 0) := by
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have h1 : u ≤ 0 := le_of_lt hu
      have h2 : ¬ (-u ≤ 0) := not_le.mpr (neg_pos.mpr hu)
      simp only [h1, ↓reduceIte, h2, mul_one, mul_zero, add_zero]
      exact min_le_left M₁ M₂
    · simp only [le_rfl, ↓reduceIte, neg_zero, mul_one]
      linarith [min_le_left M₁ M₂]
    · have h1 : ¬ (u ≤ 0) := not_le.mpr hu
      have h2 : -u ≤ 0 := neg_nonpos.mpr (le_of_lt hu)
      simp only [h1, ↓reduceIte, h2, mul_zero, mul_one, zero_add]
      exact min_le_right M₁ M₂
  by_cases hsum : M₁ + M₂ = 0
  · have h1 : M₁ = 0 := by linarith
    have h2 : M₂ = 0 := by linarith
    simp [h1, h2]
  · have hsum_pos : 0 < M₁ + M₂ := lt_of_le_of_ne (add_nonneg hM₁ hM₂) (Ne.symm hsum)
    by_cases hp : 0 < M₁ / (M₁ + M₂) - 1 / 2
    · have hb : binarySign (M₁ / (M₁ + M₂) - 1 / 2) = 1 := binarySign_of_pos hp
      have hlt : M₂ < M₁ := by
        have h1 : 1 / 2 < M₁ / (M₁ + M₂) := sub_pos.mp hp
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hsum_pos] at h1
        linarith
      simp only [hb, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte,
        show (-1 : ℝ) ≤ 0 by norm_num, mul_zero, mul_one, zero_add]
      exact le_trans (le_min (le_of_lt hlt) le_rfl) hmin_le
    · have hle_p : M₁ / (M₁ + M₂) - 1 / 2 ≤ 0 := le_of_not_gt hp
      have hb : binarySign (M₁ / (M₁ + M₂) - 1 / 2) = -1 := binarySign_of_nonpos hle_p
      have hle : M₁ ≤ M₂ := by
        have h1 : M₁ / (M₁ + M₂) ≤ 1 / 2 := sub_nonpos.mp hle_p
        rw [div_le_div_iff₀ hsum_pos (by norm_num : (0 : ℝ) < 2)] at h1
        linarith
      simp only [hb, show (-1 : ℝ) ≤ 0 by norm_num, ↓reduceIte,
        show ¬ (-(-1 : ℝ) ≤ 0) by norm_num, mul_one, mul_zero, add_zero]
      exact le_trans (le_min le_rfl hle) hmin_le

/-- **Lemma 1, Part (a) (Pairwise Bayes Optimality)**: Under a monotonic behavior chain and
nonnegative stage weights, `bayesDecision μij` minimizes `pairwiseMisclassError w μij` among all
pairwise decision rules. -/
theorem bayesDecision_le_pairwiseMisclassError {T : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μij : Measure (PairObservation T)) [IsFiniteMeasure μij]
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) (hchain : SupportsMonotonicChain μij)
    (φij : Fin (T + 1) → Fin (T + 1) → ℝ → ℝ) :
    pairwiseMisclassError w μij (bayesDecision μij) ≤ pairwiseMisclassError w μij φij := by
  classical
  rw [pairwiseMisclassError_def, pairwiseMisclassError_def,
    integral_eq_sum_measureReal, integral_eq_sum_measureReal]
  simp only [obsMisclassLoss_def, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := stagePairs T)]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hwp : 0 ≤ w p.1 p.2 := hw p hp
  have hle_p : p.1 ≤ p.2 := le_of_lt (mem_stagePairs.mp hp)
  have hfactor : ∀ (ψ : Fin (T + 1) → Fin (T + 1) → ℝ → ℝ),
      (∑ z : PairObservation T, μij.real {z} *
        (w p.1 p.2 * z.delta * (if z.outcome p.2 * ψ p.1 p.2 (z.outcome p.1) ≤ 0 then 1 else 0))) =
      w p.1 p.2 * ∑ z : PairObservation T, μij.real {z} *
        (z.delta * (if z.outcome p.2 * ψ p.1 p.2 (z.outcome p.1) ≤ 0 then 1 else 0)) := by
    intro ψ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hfactor (bayesDecision μij), hfactor φij]
  refine mul_le_mul_of_nonneg_left ?_ hwp
  let pos1 : Finset (PairObservation T) :=
    Finset.univ.filter fun z ↦ z.obs = true ∧ z.outcome p.1 = 1
  let rest : Finset (PairObservation T) :=
    Finset.univ.filter fun z ↦ ¬ (z.obs = true ∧ z.outcome p.1 = 1)
  have hsplit : ∀ (ψ : Fin (T + 1) → Fin (T + 1) → ℝ → ℝ),
      (∑ z : PairObservation T, μij.real {z} *
        (z.delta * (if z.outcome p.2 * ψ p.1 p.2 (z.outcome p.1) ≤ 0 then 1 else 0))) =
      (∑ z ∈ pos1, μij.real {z} *
        (z.delta * (if z.outcome p.2 * ψ p.1 p.2 (z.outcome p.1) ≤ 0 then 1 else 0))) +
      (∑ z ∈ rest, μij.real {z} *
        (z.delta * (if z.outcome p.2 * ψ p.1 p.2 (z.outcome p.1) ≤ 0 then 1 else 0))) := by
    intro ψ
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : PairObservation T ↦ z.obs = true ∧ z.outcome p.1 = 1) _).symm
  rw [hsplit (bayesDecision μij), hsplit φij]
  refine add_le_add ?_ ?_
  · let pos11 := pos1.filter fun z ↦ z.outcome p.2 = 1
    let pos1m := pos1.filter fun z ↦ z.outcome p.2 ≠ 1
    have hsplit1 : ∀ (ψ : Fin (T + 1) → Fin (T + 1) → ℝ → ℝ),
        (∑ z ∈ pos1, μij.real {z} *
          (z.delta * (if z.outcome p.2 * ψ p.1 p.2 (z.outcome p.1) ≤ 0 then 1 else 0))) =
        (∑ z ∈ pos11, μij.real {z}) * (if ψ p.1 p.2 1 ≤ 0 then 1 else 0) +
        (∑ z ∈ pos1m, μij.real {z}) * (if -ψ p.1 p.2 1 ≤ 0 then 1 else 0) := by
      intro ψ
      rw [← Finset.sum_filter_add_sum_filter_not pos1 (fun z ↦ z.outcome p.2 = 1),
        Finset.sum_mul, Finset.sum_mul]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun z hz ↦ ?_)
        (Finset.sum_congr rfl fun z hz ↦ ?_)
      · obtain ⟨hz1, hzt⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, htp⟩ := Finset.mem_filter.mp hz1
        simp [PairObservation.delta_def, htp, hzt]
      · obtain ⟨hz1, hzt⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, htp⟩ := Finset.mem_filter.mp hz1
        have htm : z.outcome p.2 = -1 :=
          (z.outcome_eq_one_or_neg_one p.2).resolve_left hzt
        simp [PairObservation.delta_def, htp, htm]
    rw [hsplit1 (bayesDecision μij), hsplit1 φij]
    have hM₁ : (∑ z ∈ pos11, μij.real {z}) =
        μij.real (obsStagePosEvent p.2 ∩ obsStagePosEvent p.1) := by
      rw [measureReal_eq_sum_ite, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext z
      simp only [pos11, pos1, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
        mem_obsStagePosEvent]
      tauto
    have hMsum : (∑ z ∈ pos11, μij.real {z}) + (∑ z ∈ pos1m, μij.real {z}) =
        μij.real (obsStagePosEvent p.1) := by
      rw [Finset.sum_filter_add_sum_filter_not pos1 (fun z ↦ z.outcome p.2 = 1),
        measureReal_eq_sum_ite, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext z
      simp [pos1, mem_obsStagePosEvent]
    have hscore : bayesPairScore μij p.1 p.2 =
        (∑ z ∈ pos11, μij.real {z}) /
          ((∑ z ∈ pos11, μij.real {z}) + (∑ z ∈ pos1m, μij.real {z})) - 1 / 2 := by
      rw [bayesPairScore_def, condStagePosProb_def, ← hM₁, ← hMsum]
    rw [bayesDecision_one, hscore]
    exact binarySign_sub_half_optimal
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (φij p.1 p.2 1)
  · refine Finset.sum_le_sum fun z hz ↦ ?_
    have hnot : ¬ (z.obs = true ∧ z.outcome p.1 = 1) := (Finset.mem_filter.mp hz).2
    by_cases hobs : z.obs = true
    · have htp : z.outcome p.1 = -1 :=
        (z.outcome_eq_one_or_neg_one p.1).resolve_left fun h1 ↦ hnot ⟨hobs, h1⟩
      by_cases hz0 : μij.real {z} = 0
      · simp [hz0]
      · have hc := (supportsMonotonicChain_iff_forall_measureReal_ne_zero μij).mp hchain z hz0 hobs
        have htm : z.outcome p.2 = -1 := hc.neg_of_le hle_p htp
        have hpos : ¬ (z.outcome p.2 * bayesDecision μij p.1 p.2 (z.outcome p.1) ≤ 0) := by
          rw [htp, htm, bayesDecision_neg_one]
          norm_num
        simp only [hpos, ↓reduceIte, mul_zero]
        exact mul_nonneg measureReal_nonneg (mul_nonneg z.delta_nonneg (by split_ifs <;> norm_num))
    · simp [PairObservation.delta_def, hobs]

/-- **Lemma 1, Part (a) (Overall Multistage Bayes Optimality)**: Under monotonic behavior chains
and nonnegative stage weights, `fun i j ↦ bayesDecision (μ i j)` globally minimizes
`multistageMisclassError w μ`. -/
theorem bayesDecision_le_multistageMisclassError {n m T : ℕ}
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsFiniteMeasure (μ i j)] (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hchain : ∀ i j, SupportsMonotonicChain (μ i j))
    (φ : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ → ℝ) :
    multistageMisclassError w μ (fun i j ↦ bayesDecision (μ i j)) ≤
      multistageMisclassError w μ φ := by
  rw [multistageMisclassError_def, multistageMisclassError_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    bayesDecision_le_pairwiseMisclassError w (μ i j) hw (hchain i j) (φ i j)

/-- Forward monotonicity of the Bayes score (`\eqref{eqn:two_side}`): along a monotonic behavior
chain, $\mathrm{sign}(\bar{f}^{t't}_{ij}) = -1 \implies \mathrm{sign}(\bar{f}^{t'(t+1)}_{ij}) = -1$.
-/
theorem isForwardMonotonic_bayesPairScore {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (hchain : SupportsMonotonicChain μij) :
    IsForwardMonotonic (bayesPairScore μij) := by
  rw [isForwardMonotonic_iff]
  intro t' t hlt hneg
  have hle1 : t' ≤ t.castSucc := le_of_lt hlt
  have hle2 : t.castSucc ≤ t.succ := Fin.castSucc_le_succ t
  have hle3 : t' ≤ t.succ := le_trans hle1 hle2
  have hdiv : condStagePosProb μij t' t.succ ≤ condStagePosProb μij t' t.castSucc := by
    rw [condStagePosProb_eq_div μij hchain hle3, condStagePosProb_eq_div μij hchain hle1]
    exact div_le_div_of_nonneg_right
      (measureReal_obsStagePosEvent_antitone μij hchain hle2) measureReal_nonneg
  rw [binarySign_eq_neg_one_iff, bayesPairScore_def] at hneg ⊢
  linarith

/-- Backward monotonicity of the Bayes score (`\eqref{eqn:two_side}`): along a monotonic behavior
chain with positive stage probabilities,
$\mathrm{sign}(\bar{f}^{(t'+1)t}_{ij}) = -1 \implies \mathrm{sign}(\bar{f}^{t't}_{ij}) = -1$. -/
theorem isBackwardMonotonic_bayesPairScore {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (hchain : SupportsMonotonicChain μij)
    (hpos : ∀ r : Fin (T + 1), 0 < μij.real (obsStagePosEvent r)) :
    IsBackwardMonotonic (bayesPairScore μij) := by
  rw [isBackwardMonotonic_iff]
  intro t' t hlt hneg
  have hle1 : t'.succ ≤ t := le_of_lt hlt
  have hle2 : t'.castSucc ≤ t'.succ := Fin.castSucc_le_succ t'
  have hle3 : t'.castSucc ≤ t := le_trans hle2 hle1
  have hdiv : condStagePosProb μij t'.castSucc t ≤ condStagePosProb μij t'.succ t := by
    rw [condStagePosProb_eq_div μij hchain hle3, condStagePosProb_eq_div μij hchain hle1]
    exact div_le_div_of_nonneg_left measureReal_nonneg (hpos t'.succ)
      (measureReal_obsStagePosEvent_antitone μij hchain hle2)
  rw [binarySign_eq_neg_one_iff, bayesPairScore_def] at hneg ⊢
  linarith

/-- **Lemma 1, Part (b) (Two-Level Monotonicity)**: Along a monotonic behavior chain with positive
stage probabilities, `bayesPairScore μij` satisfies `IsTwoLevelMonotonic`. -/
theorem isTwoLevelMonotonic_bayesPairScore {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (hchain : SupportsMonotonicChain μij)
    (hpos : ∀ r : Fin (T + 1), 0 < μij.real (obsStagePosEvent r)) :
    IsTwoLevelMonotonic (bayesPairScore μij) := by
  rw [isTwoLevelMonotonic_iff]
  exact ⟨isForwardMonotonic_bayesPairScore μij hchain,
    isBackwardMonotonic_bayesPairScore μij hchain hpos⟩

/-- **Discrepancy 1 Counterexample (`arXiv:2110.06116v1`, Lemma 1, line 209)**: Two-level
monotonicity of `bayesPairScore μ` does not imply `SupportsMonotonicChain μ`. For $T = 2$,
placing probability $3/4$ on $(\Delta = 1, Y^1 = 1, Y^2 = 1)$ and $1/4$ on
$(\Delta = 1, Y^1 = -1, Y^2 = 1)$ yields strictly positive Bayes scores on all ordered stage
pairs while violating the monotonic chain property with probability $1/4$. -/
theorem exists_twoLevelMonotonic_not_supportsMonotonicChain :
    ∃ μ : Measure (PairObservation 2),
      IsProbabilityMeasure μ ∧
      (∀ r : Fin 3, 0 < μ.real (obsStagePosEvent r)) ∧
      IsTwoLevelMonotonic (bayesPairScore μ) ∧
      ¬ SupportsMonotonicChain μ := by
  classical
  let z₁ : PairObservation 2 := ⟨true, ![true, true]⟩
  let z₂ : PairObservation 2 := ⟨true, ![false, true]⟩
  have hne : z₁ ≠ z₂ := by
    intro h
    have h0 := congrArg (fun z ↦ z.stagePos 0) h
    simp [z₁, z₂] at h0
  let μ : Measure (PairObservation 2) :=
    (3 / 4 : ENNReal) • Measure.dirac z₁ + (1 / 4 : ENNReal) • Measure.dirac z₂
  have huniv : μ Set.univ = 1 := by
    simp only [μ, FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.toReal_eq_one_iff,
      ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
        (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num
  have hprob : IsProbabilityMeasure μ := ⟨huniv⟩
  have hz₁ : μ.real {z₁} = 3 / 4 := by
    simp [μ, Measure.real, hne]
  have hz₂ : μ.real {z₂} = 1 / 4 := by
    simp [μ, Measure.real, Ne.symm hne]
  have hother : ∀ z : PairObservation 2, z ≠ z₁ → z ≠ z₂ → μ.real {z} = 0 := by
    intro z h1 h2
    simp [μ, Measure.real, h1, h2]
  have hmeas : ∀ S : Set (PairObservation 2),
      μ.real S = (if z₁ ∈ S then (3 / 4 : ℝ) else 0) + (if z₂ ∈ S then (1 / 4 : ℝ) else 0) := by
    intro S
    rw [measureReal_eq_sum_ite, ← Finset.add_sum_erase _ _ (Finset.mem_univ z₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ z₂⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase z₁).erase z₂,
        (if x ∈ S then μ.real {x} else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx2 := Finset.mem_erase.mp hx
      have hx1 := Finset.mem_erase.mp hx2.2
      simp [hother x hx1.1 hx2.1]
    rw [hrest, add_zero]
    simp [hz₁, hz₂]
  have hz₁_1 : z₁.outcome 1 = 1 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl, PairObservation.outcome_succ]
    simp [z₁]
  have hz₁_2 : z₁.outcome 2 = 1 := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ by rfl, PairObservation.outcome_succ]
    simp [z₁]
  have hz₂_1 : z₂.outcome 1 = -1 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl, PairObservation.outcome_succ]
    simp [z₂]
  have hz₂_2 : z₂.outcome 2 = 1 := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ by rfl, PairObservation.outcome_succ]
    simp [z₂]
  have hq0 : μ.real (obsStagePosEvent (T := 2) 0) = 1 := by
    rw [hmeas]
    have h1 : z₁ ∈ obsStagePosEvent (T := 2) 0 := by simp [z₁]
    have h2 : z₂ ∈ obsStagePosEvent (T := 2) 0 := by simp [z₂]
    simp only [h1, h2, ↓reduceIte]
    norm_num
  have hq1 : μ.real (obsStagePosEvent (T := 2) 1) = 3 / 4 := by
    rw [hmeas]
    have h1 : z₁ ∈ obsStagePosEvent (T := 2) 1 := ⟨rfl, hz₁_1⟩
    have h2 : z₂ ∉ obsStagePosEvent (T := 2) 1 := fun h ↦ by
      have : (-1 : ℝ) = 1 := hz₂_1 ▸ mem_obsStagePosEvent.mp h |>.2
      norm_num at this
    simp [h1, h2]
  have hq2 : μ.real (obsStagePosEvent (T := 2) 2) = 1 := by
    rw [hmeas]
    have h1 : z₁ ∈ obsStagePosEvent (T := 2) 2 := ⟨rfl, hz₁_2⟩
    have h2 : z₂ ∈ obsStagePosEvent (T := 2) 2 := ⟨rfl, hz₂_2⟩
    simp [h1, h2]
    norm_num
  have hq21 : μ.real (obsStagePosEvent (T := 2) 2 ∩ obsStagePosEvent (T := 2) 1) = 3 / 4 := by
    rw [hmeas]
    have h1 : z₁ ∈ obsStagePosEvent (T := 2) 2 ∩ obsStagePosEvent (T := 2) 1 :=
      ⟨⟨rfl, hz₁_2⟩, ⟨rfl, hz₁_1⟩⟩
    have h2 : z₂ ∉ obsStagePosEvent (T := 2) 2 ∩ obsStagePosEvent (T := 2) 1 := fun h ↦ by
      have : (-1 : ℝ) = 1 := hz₂_1 ▸ mem_obsStagePosEvent.mp h.2 |>.2
      norm_num at this
    simp [h1, h2]
  have hpos_all : ∀ r : Fin 3, 0 < μ.real (obsStagePosEvent r) := by
    intro r
    fin_cases r
    · dsimp; rw [hq0]; norm_num
    · dsimp; rw [hq1]; norm_num
    · dsimp; rw [hq2]; norm_num
  have h01 : bayesPairScore μ 0 1 = 1 / 4 := by
    rw [bayesPairScore_def, condStagePosProb_def, obsStagePosEvent_zero]
    have hinter :
        obsStagePosEvent (T := 2) 1 ∩ {z | z.obs = true} = obsStagePosEvent (T := 2) 1 := by
      ext z; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_obsStagePosEvent.mp h).1⟩⟩
    rw [hinter, hq1, ← obsStagePosEvent_zero, hq0]
    norm_num
  have h02 : bayesPairScore μ 0 2 = 1 / 2 := by
    rw [bayesPairScore_def, condStagePosProb_def, obsStagePosEvent_zero]
    have hinter :
        obsStagePosEvent (T := 2) 2 ∩ {z | z.obs = true} = obsStagePosEvent (T := 2) 2 := by
      ext z; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (mem_obsStagePosEvent.mp h).1⟩⟩
    rw [hinter, hq2, ← obsStagePosEvent_zero, hq0]
    norm_num
  have h12 : bayesPairScore μ 1 2 = 1 / 2 := by
    rw [bayesPairScore_def, condStagePosProb_def, hq21, hq1]
    norm_num
  have hmono : IsTwoLevelMonotonic (bayesPairScore μ) := by
    rw [isTwoLevelMonotonic_iff, isForwardMonotonic_iff, isBackwardMonotonic_iff]
    refine ⟨fun t' t hlt hneg ↦ ?_, fun t' t hlt hneg ↦ ?_⟩
    · fin_cases t' <;> fin_cases t <;> simp at hlt
      dsimp at hneg ⊢
      rw [binarySign_eq_neg_one_iff] at hneg
      linarith [h01, h02, h12]
    · fin_cases t' <;> fin_cases t <;> simp at hlt
      dsimp at hneg ⊢
      rw [binarySign_eq_neg_one_iff] at hneg
      linarith [h01, h02, h12]
  refine ⟨μ, hprob, hpos_all, hmono, fun hchain ↦ ?_⟩
  have hc := (supportsMonotonicChain_iff_forall_measureReal_ne_zero μ).mp hchain z₂
    (by rw [hz₂]; norm_num) rfl
  rw [PairObservation.isMonotonicChain_iff] at hc
  have hm := hc (1 : Fin 2) hz₂_1
  rw [show (1 : Fin 2).succ = (2 : Fin 3) by rfl, hz₂_2] at hm
  norm_num at hm

/-- **Discrepancy 2 Counterexample (`arXiv:2110.06116v1`, Lemma 1, `\eqref{eqn:additive}`)**: The
centered Bayes score
$\bar{f}^{t't}_{ij} = \mathbb{P}_{ij}(Y^t_{ij}=1 \mid Y^{t'}_{ij}=1, \Delta_{ij}=1) - 1/2$
itself need not equal $h^0 - \sum_{r=t'+1}^t h^r$ with $h^r \ge 0$ along a monotonic chain: for
$T = 2$ and $(q_0, q_1, q_2) = (1, 1/4, 1/16)$, exact additivity forces $h^0 = -1/16 < 0$. -/
theorem exists_supportsMonotonicChain_not_exact_additive_bayesPairScore :
    ∃ μ : Measure (PairObservation 2),
      IsProbabilityMeasure μ ∧
      SupportsMonotonicChain μ ∧
      (∀ r : Fin 3, 0 < μ.real (obsStagePosEvent r)) ∧
      ¬ ∃ h : Fin 3 → ℝ, (∀ r : Fin 3, 0 ≤ h r) ∧
        ∀ p ∈ stagePairs 2, bayesPairScore μ p.1 p.2 = additiveScore h p.1 p.2 := by
  classical
  let z₁ : PairObservation 2 := ⟨true, ![true, true]⟩
  let z₂ : PairObservation 2 := ⟨true, ![true, false]⟩
  let z₃ : PairObservation 2 := ⟨true, ![false, false]⟩
  have h12 : z₁ ≠ z₂ := fun h ↦ by simpa [z₁, z₂] using congrArg (fun z ↦ z.stagePos 1) h
  have h13 : z₁ ≠ z₃ := fun h ↦ by simpa [z₁, z₃] using congrArg (fun z ↦ z.stagePos 0) h
  have h23 : z₂ ≠ z₃ := fun h ↦ by simpa [z₂, z₃] using congrArg (fun z ↦ z.stagePos 0) h
  let μ : Measure (PairObservation 2) :=
    (1 / 16 : ENNReal) • Measure.dirac z₁ +
      (3 / 16 : ENNReal) • Measure.dirac z₂ +
      (3 / 4 : ENNReal) • Measure.dirac z₃
  have huniv : μ Set.univ = 1 := by
    simp only [μ, FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    have hne1 : (1 / 16 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have hne2 : (3 / 16 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have hne3 : (3 / 4 : ENNReal) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have h16 : ((1 / 16 : ENNReal) + 3 / 16 + 3 / 4).toReal = 1 := by
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hne3,
        ENNReal.toReal_add hne1 hne2]
      norm_num
    rw [← ENNReal.toReal_eq_one_iff]
    exact h16
  have hprob : IsProbabilityMeasure μ := ⟨huniv⟩
  have hz₁ : μ.real {z₁} = 1 / 16 := by
    simp [μ, Measure.real, h12, h13]
  have hz₂ : μ.real {z₂} = 3 / 16 := by
    simp [μ, Measure.real, Ne.symm h12, h23]
  have hz₃ : μ.real {z₃} = 3 / 4 := by
    simp [μ, Measure.real, Ne.symm h13, Ne.symm h23]
  have hz₁_1 : z₁.outcome 1 = 1 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl, PairObservation.outcome_succ]; simp [z₁]
  have hz₁_2 : z₁.outcome 2 = 1 := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ by rfl, PairObservation.outcome_succ]; simp [z₁]
  have hz₂_1 : z₂.outcome 1 = 1 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl, PairObservation.outcome_succ]; simp [z₂]
  have hz₂_2 : z₂.outcome 2 = -1 := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ by rfl, PairObservation.outcome_succ]; simp [z₂]
  have hz₃_1 : z₃.outcome 1 = -1 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl, PairObservation.outcome_succ]; simp [z₃]
  have hz₃_2 : z₃.outcome 2 = -1 := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ by rfl, PairObservation.outcome_succ]; simp [z₃]
  have hother : ∀ z : PairObservation 2, z ≠ z₁ → z ≠ z₂ → z ≠ z₃ → μ.real {z} = 0 := by
    intro z h1 h2 h3
    simp [μ, Measure.real, h1, h2, h3]
  have hchain : SupportsMonotonicChain μ := by
    rw [supportsMonotonicChain_iff_forall_measureReal_ne_zero]
    intro z hzne _
    rw [PairObservation.isMonotonicChain_iff]
    by_cases h1 : z = z₁
    · subst h1; intro r hneg
      fin_cases r
      · norm_num at hneg
      · dsimp at hneg; rw [hz₁_1] at hneg; norm_num at hneg
    · by_cases h2 : z = z₂
      · subst h2; intro r hneg
        fin_cases r
        · norm_num at hneg
        · simpa using hz₂_2
      · by_cases h3 : z = z₃
        · subst h3; intro r hneg
          fin_cases r
          · simpa using hz₃_1
          · simpa using hz₃_2
        · exact absurd (hother z h1 h2 h3) hzne
  have hmeas : ∀ S : Set (PairObservation 2),
      μ.real S = (if z₁ ∈ S then (1 / 16 : ℝ) else 0) +
        (if z₂ ∈ S then (3 / 16 : ℝ) else 0) +
        (if z₃ ∈ S then (3 / 4 : ℝ) else 0) := by
    intro S
    rw [measureReal_eq_sum_ite, ← Finset.add_sum_erase _ _ (Finset.mem_univ z₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ z₂⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h23,
        Finset.mem_erase.mpr ⟨Ne.symm h13, Finset.mem_univ z₃⟩⟩)]
    have hrest : ∑ x ∈ ((Finset.univ.erase z₁).erase z₂).erase z₃,
        (if x ∈ S then μ.real {x} else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx3 := Finset.mem_erase.mp hx
      have hx2 := Finset.mem_erase.mp hx3.2
      have hx1 := Finset.mem_erase.mp hx2.2
      simp [hother x hx1.1 hx2.1 hx3.1]
    rw [hrest, add_zero]
    simp only [hz₁, hz₂, hz₃]
    ring
  have hq0 : μ.real (obsStagePosEvent (T := 2) 0) = 1 := by
    rw [hmeas]
    have h1 : z₁ ∈ obsStagePosEvent (T := 2) 0 := by simp [z₁]
    have h2 : z₂ ∈ obsStagePosEvent (T := 2) 0 := by simp [z₂]
    have h3 : z₃ ∈ obsStagePosEvent (T := 2) 0 := by simp [z₃]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]
    norm_num
  have hq1 : μ.real (obsStagePosEvent (T := 2) 1) = 1 / 4 := by
    rw [hmeas]
    have h1 : z₁ ∈ obsStagePosEvent (T := 2) 1 := ⟨rfl, hz₁_1⟩
    have h2 : z₂ ∈ obsStagePosEvent (T := 2) 1 := ⟨rfl, hz₂_1⟩
    have h3 : z₃ ∉ obsStagePosEvent (T := 2) 1 := fun h ↦ by
      have : (-1 : ℝ) = 1 := hz₃_1 ▸ mem_obsStagePosEvent.mp h |>.2
      norm_num at this
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]
    norm_num
  have hq2 : μ.real (obsStagePosEvent (T := 2) 2) = 1 / 16 := by
    rw [hmeas]
    have h1 : z₁ ∈ obsStagePosEvent (T := 2) 2 := ⟨rfl, hz₁_2⟩
    have h2 : z₂ ∉ obsStagePosEvent (T := 2) 2 := fun h ↦ by
      have : (-1 : ℝ) = 1 := hz₂_2 ▸ mem_obsStagePosEvent.mp h |>.2
      norm_num at this
    have h3 : z₃ ∉ obsStagePosEvent (T := 2) 2 := fun h ↦ by
      have : (-1 : ℝ) = 1 := hz₃_2 ▸ mem_obsStagePosEvent.mp h |>.2
      norm_num at this
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]
    norm_num
  have hpos_all : ∀ r : Fin 3, 0 < μ.real (obsStagePosEvent r) := by
    intro r
    fin_cases r
    · dsimp; rw [hq0]; norm_num
    · dsimp; rw [hq1]; norm_num
    · dsimp; rw [hq2]; norm_num
  refine ⟨μ, hprob, hchain, hpos_all, ?_⟩
  rintro ⟨h, hnn, hadd⟩
  have h01 := hadd (0, 1) (by simp)
  have h02 := hadd (0, 2) (by simp)
  have h12' := hadd (1, 2) (by simp)
  rw [bayesPairScore_def, condStagePosProb_eq_div μ hchain (by decide : (0 : Fin 3) ≤ 1),
    hq1, hq0, additiveScore_def, Fin.sum_univ_two] at h01
  rw [bayesPairScore_def, condStagePosProb_eq_div μ hchain (by decide : (0 : Fin 3) ≤ 2),
    hq2, hq0, additiveScore_def, Fin.sum_univ_two] at h02
  rw [bayesPairScore_def, condStagePosProb_eq_div μ hchain (by decide : (1 : Fin 3) ≤ 2),
    hq2, hq1, additiveScore_def, Fin.sum_univ_two] at h12'
  simp at h01 h02 h12'
  have hh0 : 0 ≤ h 0 := hnn 0
  linarith

/-- Logarithmic additive Bayes increments (`arXiv:2110.06116v1`, Appendix lines 730–739):
$\bar{h}^0 = c \log_\alpha(2)$ and
$\bar{h}^r = c \log_\alpha\big(\mathbb{P}_{ij}(Y^{r-1}_{ij}=1 \mid \Delta_{ij}=1) /
\mathbb{P}_{ij}(Y^r_{ij}=1 \mid \Delta_{ij}=1)\big)$ for $1 \le r \le T$. -/
noncomputable def bayesLogAdditiveIncrements {T : ℕ} (μij : Measure (PairObservation T))
    (c α : ℝ) : Fin (T + 1) → ℝ :=
  Fin.cases (c * Real.logb α 2) fun r ↦
    c * Real.logb α (μij.real (obsStagePosEvent r.castSucc) / μij.real (obsStagePosEvent r.succ))

/-- For $c > 0$, $\alpha > 1$, and a monotonic behavior chain with positive stage probabilities,
all logarithmic additive Bayes increments are nonnegative with $\bar{h}^0 > 0$. -/
theorem bayesLogAdditiveIncrements_nonneg {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (hchain : SupportsMonotonicChain μij)
    (hpos : ∀ r : Fin (T + 1), 0 < μij.real (obsStagePosEvent r)) {c α : ℝ} (hc : 0 < c)
    (hα : 1 < α) :
    0 < bayesLogAdditiveIncrements μij c α 0 ∧
      ∀ r : Fin (T + 1), 0 ≤ bayesLogAdditiveIncrements μij c α r := by
  have h0 : 0 < bayesLogAdditiveIncrements μij c α 0 := by
    simp only [bayesLogAdditiveIncrements, Fin.cases_zero]
    exact mul_pos hc (Real.logb_pos hα (by norm_num))
  refine ⟨h0, fun r ↦ ?_⟩
  refine Fin.cases (le_of_lt h0) (fun r' ↦ ?_) r
  simp only [bayesLogAdditiveIncrements, Fin.cases_succ]
  refine mul_nonneg (le_of_lt hc) (Real.logb_nonneg hα ?_)
  exact (one_le_div (hpos r'.succ)).mpr
    (measureReal_obsStagePosEvent_antitone μij hchain (Fin.castSucc_le_succ r'))

/-- Telescoping evaluation of the logarithmic additive Bayes score (`arXiv:2110.06116v1`, Appendix
lines 733–739): for $0 \le t' \le t \le T$,
$\bar{\bar{f}}^{t't}_{ij} = c \log_\alpha\big(2 \, \mathbb{P}_{ij}(Y^t_{ij}=1 \mid Y^{t'}_{ij}=1,
\Delta_{ij}=1)\big)$. -/
theorem additiveScore_bayesLogAdditiveIncrements_eq {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (hchain : SupportsMonotonicChain μij)
    (hpos : ∀ r : Fin (T + 1), 0 < μij.real (obsStagePosEvent r)) (c α : ℝ)
    {t' t : Fin (T + 1)} (hle : t' ≤ t) :
    additiveScore (bayesLogAdditiveIncrements μij c α) t' t =
      c * Real.logb α (2 * condStagePosProb μij t' t) := by
  have hsum : (∑ r : Fin T,
      if t' ≤ r.castSucc ∧ r.succ ≤ t then bayesLogAdditiveIncrements μij c α r.succ else 0) =
      c * Real.logb α (μij.real (obsStagePosEvent t') / μij.real (obsStagePosEvent t)) := by
    obtain ⟨a, ha⟩ := t'
    obtain ⟨b, hb⟩ := t
    have hab : a ≤ b := hle
    induction b with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0
      have hzero : (∑ r : Fin T,
          if (⟨0, ha⟩ : Fin (T + 1)) ≤ r.castSucc ∧ r.succ ≤ ⟨0, hb⟩ then
            bayesLogAdditiveIncrements μij c α r.succ
          else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp
      rw [hzero, div_self (ne_of_gt (hpos _)), Real.logb_one, mul_zero]
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · have hzero : (∑ r : Fin T,
            if (⟨b + 1, ha⟩ : Fin (T + 1)) ≤ r.castSucc ∧ r.succ ≤ ⟨b + 1, hb⟩ then
              bayesLogAdditiveIncrements μij c α r.succ
            else 0) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
            split_ifs with h
            · omega
            · rfl
        rw [hzero, div_self (ne_of_gt (hpos _)), Real.logb_one, mul_zero]
      · have hle' : a ≤ b := Nat.lt_succ_iff.mp hlt
        have hb' : b < T + 1 := Nat.lt_trans (Nat.lt_succ_self b) hb
        let rb : Fin T := ⟨b, Nat.succ_lt_succ_iff.mp hb⟩
        have hsplit : (∑ r : Fin T,
            if (⟨a, ha⟩ : Fin (T + 1)) ≤ r.castSucc ∧ r.succ ≤ ⟨b + 1, hb⟩ then
              bayesLogAdditiveIncrements μij c α r.succ
            else 0) =
            (∑ r : Fin T,
              if (⟨a, ha⟩ : Fin (T + 1)) ≤ r.castSucc ∧ r.succ ≤ ⟨b, hb'⟩ then
                bayesLogAdditiveIncrements μij c α r.succ
              else 0) + bayesLogAdditiveIncrements μij c α rb.succ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rb),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ rb), add_comm]
          have hrb1 : (⟨a, ha⟩ : Fin (T + 1)) ≤ rb.castSucc ∧ rb.succ ≤ ⟨b + 1, hb⟩ :=
            ⟨hle', le_rfl⟩
          have hrb2 : ¬ ((⟨a, ha⟩ : Fin (T + 1)) ≤ rb.castSucc ∧ rb.succ ≤ ⟨b, hb'⟩) := by
            simp [rb, Fin.le_def]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrb1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hrb2), zero_add]
          congr 1
          refine Finset.sum_congr rfl fun (r : Fin T) hr ↦ ?_
          have hne : r.1 ≠ b := fun h ↦ Finset.ne_of_mem_erase hr (Fin.ext h)
          have hiff : ((⟨a, ha⟩ : Fin (T + 1)) ≤ r.castSucc ∧ r.succ ≤ ⟨b + 1, hb⟩) ↔
              ((⟨a, ha⟩ : Fin (T + 1)) ≤ r.castSucc ∧ r.succ ≤ ⟨b, hb'⟩) := by
            simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
            omega
          by_cases hcond : (⟨a, ha⟩ : Fin (T + 1)) ≤ r.castSucc ∧ r.succ ≤ ⟨b, hb'⟩
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hcond) h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (mt hiff.mp hcond)),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
        rw [hsplit, ih hb' hle' hle']
        simp only [bayesLogAdditiveIncrements, Fin.cases_succ, ← mul_add]
        congr 1
        have hrb_eq : (⟨b, hb'⟩ : Fin (T + 1)) = rb.castSucc := rfl
        have hrs_eq : (⟨b + 1, hb⟩ : Fin (T + 1)) = rb.succ := rfl
        rw [hrb_eq, hrs_eq]
        have hpos_a : 0 < μij.real (obsStagePosEvent ⟨a, ha⟩) := hpos _
        have hpos_b : 0 < μij.real (obsStagePosEvent rb.castSucc) := hpos _
        have hpos_s : 0 < μij.real (obsStagePosEvent rb.succ) := hpos _
        rw [← Real.logb_mul (ne_of_gt (div_pos hpos_a hpos_b)) (ne_of_gt (div_pos hpos_b hpos_s)),
          div_mul_div_cancel₀ (ne_of_gt hpos_b)]
  rw [additiveScore_def, hsum]
  simp only [bayesLogAdditiveIncrements, Fin.cases_zero]
  rw [← mul_sub, ← Real.logb_div (by norm_num)
    (ne_of_gt (div_pos (hpos t') (hpos t))), condStagePosProb_eq_div μij hchain hle]
  congr 1
  field_simp [ne_of_gt (hpos t'), ne_of_gt (hpos t)]

/-- **Lemma 1, Repaired Additive Representation (`arXiv:2110.06116v1`, Appendix lines 730–739)**:
For any $c > 0$ and $\alpha > 1$, the nonnegative logarithmic additive score generated by
`bayesLogAdditiveIncrements μij c α` has the exact same sign as `bayesPairScore μij` on every
stage pair $0 \le t' \le t \le T$. -/
theorem binarySign_additiveScore_bayesLog_eq {T : ℕ} (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (hchain : SupportsMonotonicChain μij)
    (hpos : ∀ r : Fin (T + 1), 0 < μij.real (obsStagePosEvent r)) {c α : ℝ} (hc : 0 < c)
    (hα : 1 < α) {t' t : Fin (T + 1)} (hle : t' ≤ t) :
    binarySign (additiveScore (bayesLogAdditiveIncrements μij c α) t' t) =
      binarySign (bayesPairScore μij t' t) := by
  rw [additiveScore_bayesLogAdditiveIncrements_eq μij hchain hpos c α hle, bayesPairScore_def]
  have hp_pos : 0 < 2 * condStagePosProb μij t' t := by
    rw [condStagePosProb_eq_div μij hchain hle]
    exact mul_pos (by norm_num) (div_pos (hpos t) (hpos t'))
  by_cases hgt : 1 / 2 < condStagePosProb μij t' t
  · have h1 : 1 < 2 * condStagePosProb μij t' t := by linarith
    have hlog : 0 < c * Real.logb α (2 * condStagePosProb μij t' t) :=
      mul_pos hc (Real.logb_pos hα h1)
    rw [binarySign_of_pos hlog, binarySign_of_pos (sub_pos.mpr hgt)]
  · have hle_p : condStagePosProb μij t' t ≤ 1 / 2 := le_of_not_gt hgt
    have h1 : 2 * condStagePosProb μij t' t ≤ 1 := by linarith
    have hlog : c * Real.logb α (2 * condStagePosProb μij t' t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) (Real.logb_nonpos hα (le_of_lt hp_pos) h1)
    rw [binarySign_of_nonpos hlog, binarySign_of_nonpos (sub_nonpos.mpr hle_p)]

/-- Any additive score $h^0 - \sum_{r=t'+1}^t h^r$ with nonnegative increments $h^r \ge 0$
($1 \le r \le T$) satisfies two-level monotonicity (`arXiv:2110.06116v1`, line 223). -/
theorem isTwoLevelMonotonic_additiveScore {T : ℕ} {h : Fin (T + 1) → ℝ}
    (hh : ∀ r : Fin T, 0 ≤ h r.succ) :
    IsTwoLevelMonotonic (additiveScore h) := by
  rw [isTwoLevelMonotonic_iff, isForwardMonotonic_iff, isBackwardMonotonic_iff]
  refine ⟨fun t' t _ hneg ↦ ?_, fun t' t _ hneg ↦ ?_⟩
  · have hle : additiveScore h t' t.succ ≤ additiveScore h t' t.castSucc := by
      simp only [additiveScore_def, sub_le_sub_iff_left]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        exact h2 ⟨h1.1, le_trans h1.2 (Fin.castSucc_le_succ t)⟩
      · exact hh r
      · exact le_rfl
    rw [binarySign_eq_neg_one_iff] at hneg ⊢
    linarith
  · have hle : additiveScore h t'.castSucc t ≤ additiveScore h t'.succ t := by
      simp only [additiveScore_def, sub_le_sub_iff_left]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        exact h2 ⟨le_trans (Fin.castSucc_le_succ t') h1.1, h1.2⟩
      · exact hh r
      · exact le_rfl
    rw [binarySign_eq_neg_one_iff] at hneg ⊢
    linarith

/-- Under nonnegative latent parameters and unit-scaled covariates, the latent factor score
`latentPairScore θ x` satisfies two-level monotonicity (`arXiv:2110.06116v1`, line 305). -/
theorem isTwoLevelMonotonic_latentPairScore {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K}
    (hθ : θ.IsNonneg) {x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat} (hx : x.IsUnitScaled) :
    IsTwoLevelMonotonic (latentPairScore θ x) := by
  have hfun : latentPairScore θ x = additiveScore (latentStageIncrements θ x) := by
    ext t' t
    exact latentPairScore_def θ x t' t
  rw [hfun]
  exact isTwoLevelMonotonic_additiveScore fun r ↦ latentStageIncrements_nonneg hθ hx r.succ

/-! ### 3. Reduced Misclassification Loss and Lemma 2 (Multistage Fisher Consistency) -/

/-- Reduced misclassification error identity (`\eqref{eqn:reduce_loss}`, lines 260–265): under a
monotonic behavior chain, `pairwiseMisclassError w μij (scoreToDecision fij)` restricts to
observed positive conditioning events $\{Y^{t'}_{ij} = 1\}$. -/
theorem pairwiseMisclassError_scoreToDecision_eq {T : ℕ}
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (hchain : SupportsMonotonicChain μij)
    (fij : Fin (T + 1) → Fin (T + 1) → ℝ) :
    pairwiseMisclassError w μij (scoreToDecision fij) =
      ∑ p ∈ stagePairs T, w p.1 p.2 *
        ∫ z, z.delta * (if z.outcome p.2 * fij p.1 p.2 ≤ 0 then 1 else 0) *
          (if z.outcome p.1 = 1 then 1 else 0) ∂μij := by
  rw [pairwiseMisclassError_def, integral_eq_sum_measureReal]
  simp only [obsMisclassLoss_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [integral_eq_sum_measureReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hle_p : p.1 ≤ p.2 := le_of_lt (mem_stagePairs.mp hp)
  by_cases hz0 : μij.real {z} = 0
  · simp [hz0]
  · by_cases hobs : z.obs = true
    · rcases z.outcome_eq_one_or_neg_one p.1 with htp | htp
      · simp [htp, scoreToDecision_one]
        ring
      · have hc := (supportsMonotonicChain_iff_forall_measureReal_ne_zero μij).mp hchain z hz0 hobs
        have htm : z.outcome p.2 = -1 := hc.neg_of_le hle_p htp
        simp [htp, htm, scoreToDecision_neg_one]
        norm_num
    · simp [PairObservation.delta_def, hobs]

/-- Decomposition of the expected surrogate loss $\mathbb{E}_{ij}[L(\bff_{ij}, \bm{Z}_{ij})]$ into
stage-pair weighted binary conditional risks `Statistics.binaryConditionalRisk`. -/
theorem integral_obsSurrogateLoss_eq_sum_binaryConditionalRisk {T : ℕ} (V : ℝ → ℝ)
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (μij : Measure (PairObservation T))
    [IsFiniteMeasure μij] (fij : Fin (T + 1) → Fin (T + 1) → ℝ) :
    ∫ z, obsSurrogateLoss V w fij z ∂μij =
      ∑ p ∈ stagePairs T, w p.1 p.2 * μij.real (obsStagePosEvent p.1) *
        Statistics.binaryConditionalRisk V (condStagePosProb μij p.1 p.2) (fij p.1 p.2) := by
  classical
  rw [integral_eq_sum_measureReal]
  simp only [obsSurrogateLoss_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let pos1 : Finset (PairObservation T) :=
    Finset.univ.filter fun z ↦ z.obs = true ∧ z.outcome p.1 = 1
  let pos11 := pos1.filter fun z ↦ z.outcome p.2 = 1
  let pos1m := pos1.filter fun z ↦ z.outcome p.2 ≠ 1
  have hsum_z : (∑ z : PairObservation T, μij.real {z} *
      (w p.1 p.2 * z.delta * V (z.outcome p.2 * fij p.1 p.2) *
        (if z.outcome p.1 = 1 then 1 else 0))) =
      w p.1 p.2 * ((∑ z ∈ pos11, μij.real {z}) * V (fij p.1 p.2) +
        (∑ z ∈ pos1m, μij.real {z}) * V (-fij p.1 p.2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z ↦ z.obs = true ∧ z.outcome p.1 = 1)]
    have hrest : (∑ z ∈ Finset.univ.filter fun z : PairObservation T ↦
        ¬ (z.obs = true ∧ z.outcome p.1 = 1),
        μij.real {z} * (w p.1 p.2 * z.delta * V (z.outcome p.2 * fij p.1 p.2) *
          (if z.outcome p.1 = 1 then 1 else 0))) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hnot : ¬ (z.obs = true ∧ z.outcome p.1 = 1) := (Finset.mem_filter.mp hz).2
      by_cases hobs : z.obs = true
      · have htp : z.outcome p.1 ≠ 1 := fun h1 ↦ hnot ⟨hobs, h1⟩
        simp [htp]
      · simp [PairObservation.delta_def, hobs]
    rw [hrest, add_zero, ← Finset.sum_filter_add_sum_filter_not pos1 (fun z ↦ z.outcome p.2 = 1),
      Finset.sum_mul, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun z hz ↦ ?_)
      (Finset.sum_congr rfl fun z hz ↦ ?_)
    · obtain ⟨hz1, hzt⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, htp⟩ := Finset.mem_filter.mp hz1
      simp only [PairObservation.delta_def, ↓reduceIte, htp, hzt, one_mul, mul_one]
      ring
    · obtain ⟨hz1, hzt⟩ := Finset.mem_filter.mp hz
      obtain ⟨_, htp⟩ := Finset.mem_filter.mp hz1
      have htm : z.outcome p.2 = -1 := (z.outcome_eq_one_or_neg_one p.2).resolve_left hzt
      simp only [PairObservation.delta_def, ↓reduceIte, htp, htm, neg_one_mul, mul_one]
      ring
  have hM₁ : (∑ z ∈ pos11, μij.real {z}) =
      μij.real (obsStagePosEvent p.2 ∩ obsStagePosEvent p.1) := by
    rw [measureReal_eq_sum_ite, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z
    simp only [pos11, pos1, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      mem_obsStagePosEvent]
    tauto
  have hMsum : (∑ z ∈ pos11, μij.real {z}) + (∑ z ∈ pos1m, μij.real {z}) =
      μij.real (obsStagePosEvent p.1) := by
    rw [Finset.sum_filter_add_sum_filter_not pos1 (fun z ↦ z.outcome p.2 = 1),
      measureReal_eq_sum_ite, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z
    simp [pos1, mem_obsStagePosEvent]
  rw [hsum_z, mul_assoc]
  congr 1
  by_cases hM : μij.real (obsStagePosEvent p.1) = 0
  · have h1 : (∑ z ∈ pos11, μij.real {z}) = 0 := by
      linarith [Finset.sum_nonneg (s := pos11) (fun z _ ↦ measureReal_nonneg (μ := μij) (s := {z})),
        Finset.sum_nonneg (s := pos1m) (fun z _ ↦ measureReal_nonneg (μ := μij) (s := {z}))]
    have h2 : (∑ z ∈ pos1m, μij.real {z}) = 0 := by linarith
    simp [hM, h1, h2]
  · rw [Statistics.binaryConditionalRisk_def, condStagePosProb_def, ← hM₁]
    have hM₂ : (∑ z ∈ pos1m, μij.real {z}) =
        μij.real (obsStagePosEvent p.1) - ∑ z ∈ pos11, μij.real {z} := by linarith
    rw [hM₂]
    field_simp [hM]

/-- **Lemma 2 (`\label{lem:FC}`, Multistage Fisher Consistency)**: If $V$ is Fisher-consistent for
binary classification and $\bff^*$ globally minimizes `populationSurrogateCost V w μ`, then on
every positive-weight, positive-conditioning-probability stage pair $(t', t)$ away from the Bayes
tie boundary, $\mathrm{sign}(f^{*,t't}_{ij}) = \mathrm{sign}(\bar{f}^{t't}_{ij})$. -/
theorem multistage_fisher_consistent {n m T : ℕ} {V : ℝ → ℝ}
    (hV : Statistics.IsFisherConsistent V) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T)) [∀ i j, IsFiniteMeasure (μ i j)]
    (hn : 0 < n) (hm : 0 < m)
    {fStar : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ}
    (hmin : ∀ f, populationSurrogateCost V w μ fStar ≤ populationSurrogateCost V w μ f)
    {i : Fin n} {j : Fin m} {p : Fin (T + 1) × Fin (T + 1)} (hp : p ∈ stagePairs T)
    (hw : 0 < w p.1 p.2) (hpos : 0 < (μ i j).real (obsStagePosEvent p.1))
    (hne : condStagePosProb (μ i j) p.1 p.2 ≠ 1 / 2) :
    binarySign (fStar i j p.1 p.2) = binarySign (bayesPairScore (μ i j) p.1 p.2) := by
  classical
  have hlocal_min : ∀ u : ℝ,
      Statistics.binaryConditionalRisk V (condStagePosProb (μ i j) p.1 p.2) (fStar i j p.1 p.2) ≤
        Statistics.binaryConditionalRisk V (condStagePosProb (μ i j) p.1 p.2) u := by
    intro u
    let f' : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ :=
      fun i' j' a b ↦ if i' = i ∧ j' = j ∧ a = p.1 ∧ b = p.2 then u else fStar i' j' a b
    have hcost := hmin f'
    rw [populationSurrogateCost_def, populationSurrogateCost_def] at hcost
    have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
    have hsum_le :
        (∑ i' : Fin n, ∑ j' : Fin m, ∫ z, obsSurrogateLoss V w (fStar i' j') z ∂(μ i' j')) ≤
        (∑ i' : Fin n, ∑ j' : Fin m, ∫ z, obsSurrogateLoss V w (f' i' j') z ∂(μ i' j')) :=
      le_of_mul_le_mul_left hcost (inv_pos.mpr hnm_pos)
    have hother_ij : ∀ i' : Fin n, ∀ j' : Fin m, ¬ (i' = i ∧ j' = j) →
        (∫ z, obsSurrogateLoss V w (fStar i' j') z ∂(μ i' j')) =
          (∫ z, obsSurrogateLoss V w (f' i' j') z ∂(μ i' j')) := by
      intro i' j' hne_ij
      congr 1
      ext z
      simp only [obsSurrogateLoss_def]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hfeq : f' i' j' q.1 q.2 = fStar i' j' q.1 q.2 := by
        simp [f']
        tauto
      rw [hfeq]
    have hij_le :
        (∫ z, obsSurrogateLoss V w (fStar i j) z ∂(μ i j)) ≤
        (∫ z, obsSurrogateLoss V w (f' i j) z ∂(μ i j)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum_le
      have h1 : (∑ j' ∈ Finset.univ.erase j,
          ∫ z, obsSurrogateLoss V w (fStar i j') z ∂(μ i j')) =
          ∑ j' ∈ Finset.univ.erase j,
            ∫ z, obsSurrogateLoss V w (f' i j') z ∂(μ i j') :=
        Finset.sum_congr rfl fun j' hj' ↦
          hother_ij i j' fun h ↦ Finset.ne_of_mem_erase hj' h.2
      have h2 : (∑ i' ∈ Finset.univ.erase i, ∑ j' : Fin m,
          ∫ z, obsSurrogateLoss V w (fStar i' j') z ∂(μ i' j')) =
          ∑ i' ∈ Finset.univ.erase i, ∑ j' : Fin m,
            ∫ z, obsSurrogateLoss V w (f' i' j') z ∂(μ i' j') :=
        Finset.sum_congr rfl fun i' hi' ↦ Finset.sum_congr rfl fun j' _ ↦
          hother_ij i' j' fun h ↦ Finset.ne_of_mem_erase hi' h.1
      linarith
    rw [integral_obsSurrogateLoss_eq_sum_binaryConditionalRisk,
      integral_obsSurrogateLoss_eq_sum_binaryConditionalRisk,
      ← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hp] at hij_le
    have hp_rest : (∑ q ∈ (stagePairs T).erase p,
        w q.1 q.2 * (μ i j).real (obsStagePosEvent q.1) *
          Statistics.binaryConditionalRisk V
            (condStagePosProb (μ i j) q.1 q.2) (fStar i j q.1 q.2)) =
        ∑ q ∈ (stagePairs T).erase p,
          w q.1 q.2 * (μ i j).real (obsStagePosEvent q.1) *
            Statistics.binaryConditionalRisk V
              (condStagePosProb (μ i j) q.1 q.2) (f' i j q.1 q.2) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne_q : q ≠ p := Finset.ne_of_mem_erase hq
      have hfeq : f' i j q.1 q.2 = fStar i j q.1 q.2 := by
        simp only [f', true_and, ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd (Prod.ext h1 h2) hne_q
      rw [hfeq]
    have hp_le : w p.1 p.2 * (μ i j).real (obsStagePosEvent p.1) *
        Statistics.binaryConditionalRisk V (condStagePosProb (μ i j) p.1 p.2) (fStar i j p.1 p.2) ≤
        w p.1 p.2 * (μ i j).real (obsStagePosEvent p.1) *
          Statistics.binaryConditionalRisk V (condStagePosProb (μ i j) p.1 p.2) u := by
      have hfu : f' i j p.1 p.2 = u := by simp [f']
      rw [hfu] at hij_le
      linarith
    exact le_of_mul_le_mul_left hp_le (mul_pos hw hpos)
  have hmem := condStagePosProb_mem_Icc (μ i j) p.1 p.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg := hV.neg_of_lt_half ⟨hmem.1, hlt⟩ hlocal_min
    rw [binarySign_of_nonpos (le_of_lt hneg), bayesPairScore_def,
      binarySign_of_nonpos (sub_nonpos.mpr (le_of_lt hlt))]
  · have hpos_u := hV.pos_of_gt_half ⟨hgt, hmem.2⟩ hlocal_min
    rw [binarySign_of_pos hpos_u, bayesPairScore_def, binarySign_of_pos (sub_pos.mpr hgt)]

/-- **Lemma 2 (Bayes Risk Optimality of Surrogate Minimizer)**: Under strictly positive stage
weights and monotonic behavior chains, applying `scoreToDecision` to the sign of any global
minimizer $\bff^*$ of `populationSurrogateCost V w μ` attains the exact Bayes minimum risk across
all multistage decision rules (including at Bayes ties $\mathbb{P}_{ij}(Y^t=1 \mid Y^{t'}=1,
\Delta_{ij}=1) = 1/2$). -/
theorem multistage_fisher_consistent_bayes_optimal {n m T : ℕ} {V : ℝ → ℝ}
    (hV : Statistics.IsFisherConsistent V) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T)) [∀ i j, IsFiniteMeasure (μ i j)]
    (hn : 0 < n) (hm : 0 < m) (hw : ∀ p ∈ stagePairs T, 0 < w p.1 p.2)
    (hchain : ∀ i j, SupportsMonotonicChain (μ i j))
    {fStar : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ}
    (hmin : ∀ f, populationSurrogateCost V w μ fStar ≤ populationSurrogateCost V w μ f)
    (φ : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ → ℝ) :
    multistageMisclassError w μ
        (fun i j ↦ scoreToDecision (fun a b ↦ binarySign (fStar i j a b))) ≤
      multistageMisclassError w μ φ := by
  classical
  have heq : multistageMisclassError w μ
      (fun i j ↦ scoreToDecision (fun a b ↦ binarySign (fStar i j a b))) =
      multistageMisclassError w μ (fun i j ↦ bayesDecision (μ i j)) := by
    rw [multistageMisclassError_def, multistageMisclassError_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hbayes_eq : bayesDecision (μ i j) =
        scoreToDecision (fun a b ↦ binarySign (bayesPairScore (μ i j) a b)) := by
      funext a b y
      exact bayesDecision_def (μ i j) a b y
    rw [hbayes_eq, pairwiseMisclassError_scoreToDecision_eq w (μ i j) (hchain i j),
      pairwiseMisclassError_scoreToDecision_eq w (μ i j) (hchain i j)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    congr 1
    by_cases hpos : 0 < (μ i j).real (obsStagePosEvent p.1)
    · by_cases hne : condStagePosProb (μ i j) p.1 p.2 = 1 / 2
      · rw [integral_eq_sum_measureReal, integral_eq_sum_measureReal]
        let pos1 : Finset (PairObservation T) :=
          Finset.univ.filter fun z ↦ z.obs = true ∧ z.outcome p.1 = 1
        let pos11 := pos1.filter fun z ↦ z.outcome p.2 = 1
        let pos1m := pos1.filter fun z ↦ z.outcome p.2 ≠ 1
        have heval : ∀ (g : Fin (T + 1) → Fin (T + 1) → ℝ),
            (∑ z : PairObservation T, (μ i j).real {z} *
              (z.delta * (if z.outcome p.2 * g p.1 p.2 ≤ 0 then 1 else 0) *
                (if z.outcome p.1 = 1 then 1 else 0))) =
            (∑ z ∈ pos11, (μ i j).real {z}) * (if g p.1 p.2 ≤ 0 then 1 else 0) +
              (∑ z ∈ pos1m, (μ i j).real {z}) * (if -g p.1 p.2 ≤ 0 then 1 else 0) := by
          intro g
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun z ↦ z.obs = true ∧ z.outcome p.1 = 1)]
          have hrest : (∑ z ∈ Finset.univ.filter fun z : PairObservation T ↦
              ¬ (z.obs = true ∧ z.outcome p.1 = 1),
              (μ i j).real {z} * (z.delta * (if z.outcome p.2 * g p.1 p.2 ≤ 0 then 1 else 0) *
                (if z.outcome p.1 = 1 then 1 else 0))) = 0 := by
            refine Finset.sum_eq_zero fun z hz ↦ ?_
            have hnot : ¬ (z.obs = true ∧ z.outcome p.1 = 1) := (Finset.mem_filter.mp hz).2
            by_cases hobs : z.obs = true
            · have htp : z.outcome p.1 ≠ 1 := fun h1 ↦ hnot ⟨hobs, h1⟩
              simp [htp]
            · simp [PairObservation.delta_def, hobs]
          rw [hrest, add_zero,
            ← Finset.sum_filter_add_sum_filter_not pos1 (fun z ↦ z.outcome p.2 = 1),
            Finset.sum_mul, Finset.sum_mul]
          refine congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun z hz ↦ ?_)
            (Finset.sum_congr rfl fun z hz ↦ ?_)
          · obtain ⟨hz1, hzt⟩ := Finset.mem_filter.mp hz
            obtain ⟨_, htp⟩ := Finset.mem_filter.mp hz1
            simp [PairObservation.delta_def, htp, hzt]
          · obtain ⟨hz1, hzt⟩ := Finset.mem_filter.mp hz
            obtain ⟨_, htp⟩ := Finset.mem_filter.mp hz1
            have htm : z.outcome p.2 = -1 := (z.outcome_eq_one_or_neg_one p.2).resolve_left hzt
            simp [PairObservation.delta_def, htp, htm]
        have hM₁ : (∑ z ∈ pos11, (μ i j).real {z}) =
            (μ i j).real (obsStagePosEvent p.2 ∩ obsStagePosEvent p.1) := by
          rw [measureReal_eq_sum_ite, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext z
          simp only [pos11, pos1, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
            mem_obsStagePosEvent]
          tauto
        have hMsum : (∑ z ∈ pos11, (μ i j).real {z}) + (∑ z ∈ pos1m, (μ i j).real {z}) =
            (μ i j).real (obsStagePosEvent p.1) := by
          rw [Finset.sum_filter_add_sum_filter_not pos1 (fun z ↦ z.outcome p.2 = 1),
            measureReal_eq_sum_ite, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext z
          simp [pos1, mem_obsStagePosEvent]
        have hM_eq : (∑ z ∈ pos11, (μ i j).real {z}) = (∑ z ∈ pos1m, (μ i j).real {z}) := by
          rw [condStagePosProb_def, ← hM₁] at hne
          have hne0 := ne_of_gt hpos
          rw [div_eq_iff hne0] at hne
          linarith
        rw [heval (fun a b ↦ binarySign (fStar i j a b)),
          heval (fun a b ↦ binarySign (bayesPairScore (μ i j) a b)), hM_eq]
        rcases binarySign_eq_one_or_neg_one (fStar i j p.1 p.2) with hf | hf <;>
          rcases binarySign_eq_one_or_neg_one (bayesPairScore (μ i j) p.1 p.2) with hb | hb <;>
          simp [hf, hb]
        all_goals norm_num
      · have hsign := multistage_fisher_consistent hV w μ hn hm hmin hp (hw p hp) hpos hne
        rw [hsign]
    · have hzero : (μ i j).real (obsStagePosEvent p.1) = 0 :=
        le_antisymm (le_of_not_gt hpos) measureReal_nonneg
      have hint0 : ∀ (g : Fin (T + 1) → Fin (T + 1) → ℝ),
          (∫ z, z.delta * (if z.outcome p.2 * g p.1 p.2 ≤ 0 then 1 else 0) *
            (if z.outcome p.1 = 1 then 1 else 0) ∂(μ i j)) = 0 := by
        intro g
        rw [integral_eq_sum_measureReal]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hobs : z.obs = true
        · by_cases htp : z.outcome p.1 = 1
          · have hz_mem : z ∈ obsStagePosEvent p.1 := ⟨hobs, htp⟩
            have hle_z : (μ i j).real {z} ≤ (μ i j).real (obsStagePosEvent p.1) :=
              measureReal_mono (Set.singleton_subset_iff.mpr hz_mem)
            have hz0 : (μ i j).real {z} = 0 := le_antisymm (hzero ▸ hle_z) measureReal_nonneg
            simp [hz0]
          · simp [htp]
        · simp [PairObservation.delta_def, hobs]
      rw [hint0 (fun a b ↦ binarySign (fStar i j a b)),
        hint0 (fun a b ↦ binarySign (bayesPairScore (μ i j) a b))]
  rw [heq]
  exact bayesDecision_le_multistageMisclassError w μ (fun p hp ↦ le_of_lt (hw p hp)) hchain φ

/-- Specialization of Lemma 2 to the support-vector hinge loss $V(u) = \max(0, 1 - u)$. -/
theorem multistage_fisher_consistent_hingeLoss {n m T : ℕ}
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsFiniteMeasure (μ i j)] (hn : 0 < n) (hm : 0 < m)
    {fStar : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ}
    (hmin : ∀ f, populationSurrogateCost Optimization.hingeLoss w μ fStar ≤
      populationSurrogateCost Optimization.hingeLoss w μ f)
    {i : Fin n} {j : Fin m} {p : Fin (T + 1) × Fin (T + 1)} (hp : p ∈ stagePairs T)
    (hw : 0 < w p.1 p.2) (hpos : 0 < (μ i j).real (obsStagePosEvent p.1))
    (hne : condStagePosProb (μ i j) p.1 p.2 ≠ 1 / 2) :
    binarySign (fStar i j p.1 p.2) = binarySign (bayesPairScore (μ i j) p.1 p.2) :=
  multistage_fisher_consistent Statistics.isFisherConsistent_hingeLoss w μ hn hm hmin hp hw hpos hne

/-- Specialization of Lemma 2 to the $\psi$-loss $V(u) = \min(1, \max(0, 1 - u))$. -/
theorem multistage_fisher_consistent_psiLoss {n m T : ℕ}
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsFiniteMeasure (μ i j)] (hn : 0 < n) (hm : 0 < m)
    {fStar : Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ}
    (hmin : ∀ f, populationSurrogateCost Statistics.psiLoss w μ fStar ≤
      populationSurrogateCost Statistics.psiLoss w μ f)
    {i : Fin n} {j : Fin m} {p : Fin (T + 1) × Fin (T + 1)} (hp : p ∈ stagePairs T)
    (hw : 0 < w p.1 p.2) (hpos : 0 < (μ i j).real (obsStagePosEvent p.1))
    (hne : condStagePosProb (μ i j) p.1 p.2 ≠ 1 / 2) :
    binarySign (fStar i j p.1 p.2) = binarySign (bayesPairScore (μ i j) p.1 p.2) :=
  multistage_fisher_consistent Statistics.isFisherConsistent_psiLoss w μ hn hm hmin hp hw hpos hne

/-! ### 4. Section 2.3 & Table 1: Standard and Ordinal Frameworks -/

/-- Total parameter count $\Lambda K T (T + 1) / 2$ of the standard framework (`\eqref{eqn:indv}`,
Table 1), which fits a separate rank-$K$ factor model for each ordered stage pair $(t', t)$. -/
@[expose] def standardParamDim (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) : ℕ :=
  featureDim p₁ p₂ d₁ d₂ nCat mCat * K * (T * (T + 1) / 2)

lemma standardParamDim_def (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) :
    standardParamDim p₁ p₂ d₁ d₂ nCat mCat T K =
      featureDim p₁ p₂ d₁ d₂ nCat mCat * K * (T * (T + 1) / 2) := rfl

/-- Standard pairwise empirical objective
$(nm)^{-1} \sum_{(i,j) \in \Omega_{t'}} V(y^t_{ij} f^{t't}_{ij}(\bm{x}_{ij})) +
J_\lambda(\mathbf{f}^{t't})$ (`\eqref{eqn:indv}`, line 339) for fixed stage pair $(t', t)$,
summing over $\Omega_{t'}$ with target outcome $y^t_{ij}$. -/
noncomputable def standardPairEmpiricalLoss {n m T : ℕ} (V : ℝ → ℝ)
    (Z : Fin n → Fin m → PairObservation T) (t' t : Fin (T + 1))
    (fij : Fin n → Fin m → ℝ) (reg : ℝ) : ℝ :=
  ((n * m : ℕ) : ℝ)⁻¹ *
    ∑ ij ∈ positiveIndexSet Z t', V ((Z ij.1 ij.2).outcome t * fij ij.1 ij.2) + reg

/-- Total parameter count $\Lambda K T$ of the ordinal framework (`\eqref{eqn:ord}`, Table 1),
which fits a separate rank-$K$ stagewise ordered model for each conditioning stage $t'$. -/
@[expose] def ordinalParamDim (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) : ℕ :=
  featureDim p₁ p₂ d₁ d₂ nCat mCat * K * T

lemma ordinalParamDim_def (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) :
    ordinalParamDim p₁ p₂ d₁ d₂ nCat mCat T K =
      featureDim p₁ p₂ d₁ d₂ nCat mCat * K * T := rfl

/-- Ordinal stagewise empirical objective (`\eqref{eqn:ord}`, line 347) for fixed conditioning
stage $t' < T$. -/
noncomputable def ordinalStageEmpiricalLoss {n m T : ℕ} (V : ℝ → ℝ)
    (w : Fin (T + 1) → Fin (T + 1) → ℝ) (Z : Fin n → Fin m → PairObservation T)
    (t' : Fin T) (ft' : Fin n → Fin m → Fin (T + 1) → ℝ) (reg : ℝ) : ℝ :=
  ((n * m : ℕ) : ℝ)⁻¹ *
    ∑ ij ∈ positiveIndexSet Z t'.castSucc, ∑ t : Fin (T + 1),
      (if t'.castSucc < t then
        w t'.castSucc t * V ((Z ij.1 ij.2).outcome t * ft' ij.1 ij.2 t)
      else 0) + reg

/-- Ordinal stagewise ordering constraint $f^{t'(t'+1)} \ge f^{t'(t'+2)} \ge \cdots \ge f^{t'T}$
(`arXiv:2110.06116v1`, line 350). -/
def IsOrdinalDecreasing {T : ℕ} (f : Fin (T + 1) → Fin (T + 1) → ℝ) : Prop :=
  ∀ (t' : Fin (T + 1)) (t : Fin T), t' < t.castSucc → f t' t.succ ≤ f t' t.castSucc

@[simp]
theorem isOrdinalDecreasing_iff {T : ℕ} {f : Fin (T + 1) → Fin (T + 1) → ℝ} :
    IsOrdinalDecreasing f ↔
      ∀ (t' : Fin (T + 1)) (t : Fin T), t' < t.castSucc → f t' t.succ ≤ f t' t.castSucc := Iff.rfl

/-- Ordinal decreasing scores automatically satisfy forward monotonicity (Table 1, row 3). -/
theorem IsOrdinalDecreasing.isForwardMonotonic {T : ℕ} {f : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hord : IsOrdinalDecreasing f) : IsForwardMonotonic f := by
  rw [isForwardMonotonic_iff]
  intro t' t hlt hneg
  rw [binarySign_eq_neg_one_iff] at hneg ⊢
  exact le_trans (isOrdinalDecreasing_iff.mp hord t' t hlt) hneg

/-- Separate pairwise predictors in the standard framework (`\eqref{eqn:indv}`, Table 1, row 2)
can violate both forward and backward monotonicity simultaneously. -/
theorem exists_not_forward_not_backward_monotonic :
    ∃ f : Fin 3 → Fin 3 → ℝ, ¬ IsForwardMonotonic f ∧ ¬ IsBackwardMonotonic f := by
  let f : Fin 3 → Fin 3 → ℝ := fun a b ↦
    if a = 0 ∧ b = 1 then -1 else if a = 0 ∧ b = 2 then 1 else -1
  refine ⟨f, fun hfwd ↦ ?_, fun hbwd ↦ ?_⟩
  · rw [isForwardMonotonic_iff] at hfwd
    have h1 := hfwd 0 ⟨1, by decide⟩ (by decide)
      (by rw [binarySign_eq_neg_one_iff]; simp [f])
    rw [binarySign_eq_neg_one_iff] at h1
    simp [f] at h1
    linarith
  · rw [isBackwardMonotonic_iff] at hbwd
    have h2 := hbwd ⟨0, by decide⟩ 2 (by decide)
      (by rw [binarySign_eq_neg_one_iff]; simp [f])
    rw [binarySign_eq_neg_one_iff] at h2
    simp [f] at h2
    linarith

/-- Ordinal predictors (`\eqref{eqn:ord}`, Table 1, row 3) satisfy forward monotonicity yet can
violate backward monotonicity. -/
theorem exists_ordinalDecreasing_not_backwardMonotonic :
    ∃ f : Fin 3 → Fin 3 → ℝ,
      IsOrdinalDecreasing f ∧ IsForwardMonotonic f ∧ ¬ IsBackwardMonotonic f := by
  let f : Fin 3 → Fin 3 → ℝ := fun a _ ↦ if a = 0 then 1 else -1
  have hord : IsOrdinalDecreasing f := by
    rw [isOrdinalDecreasing_iff]
    intro t' t hlt
    fin_cases t' <;> fin_cases t <;> simp at hlt
    simp [f]
  refine ⟨f, hord, hord.isForwardMonotonic, fun hbwd ↦ ?_⟩
  rw [isBackwardMonotonic_iff] at hbwd
  have h1 := hbwd ⟨0, by decide⟩ 2 (by decide)
    (by rw [binarySign_eq_neg_one_iff]; simp [f])
  rw [binarySign_eq_neg_one_iff] at h1
  simp [f] at h1
  linarith

/-- Table 1 parameter comparison (`\Lambda K T \le \Lambda K T (T + 1) / 2` for $T \ge 1$): the
ordinal framework uses at most as many parameters as the standard framework. -/
theorem ordinalParamDim_le_standardParamDim (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ)
    (mCat : Fin d₂ → ℕ) {T : ℕ} (hT : 1 ≤ T) (K : ℕ) :
    ordinalParamDim p₁ p₂ d₁ d₂ nCat mCat T K ≤
      standardParamDim p₁ p₂ d₁ d₂ nCat mCat T K := by
  rw [ordinalParamDim_def, standardParamDim_def]
  refine Nat.mul_le_mul_left _ ?_
  have hmul : T * 2 ≤ T * (T + 1) := Nat.mul_le_mul_left T (by omega)
  exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr hmul

/-- Table 1 & Section 4 parameter reduction (`(\Lambda + T) K \le \Lambda K T` for $T \ge 2$ and
$\Lambda \ge 2$): two-level monotonicity reduces parameter dimension relative to the ordinal
framework. -/
theorem paramDim_le_ordinalParamDim (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    {T : ℕ} (hT : 2 ≤ T) (K : ℕ) (hΛ : 2 ≤ featureDim p₁ p₂ d₁ d₂ nCat mCat) :
    paramDim p₁ p₂ d₁ d₂ nCat mCat T K ≤ ordinalParamDim p₁ p₂ d₁ d₂ nCat mCat T K := by
  rw [paramDim_def, ordinalParamDim_def, Nat.mul_right_comm]
  refine Nat.mul_le_mul_right K ?_
  nlinarith

/-- Strict parameter reduction $(\Lambda + T) K < \Lambda K T$ (`arXiv:2110.06116v1`, line 523)
whenever $K > 0$, $T \ge 2$, $\Lambda \ge 2$, and $\Lambda + T > 4$. -/
theorem paramDim_lt_ordinalParamDim (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    {T : ℕ} (hT : 2 ≤ T) {K : ℕ} (hK : 0 < K)
    (hΛ : 2 ≤ featureDim p₁ p₂ d₁ d₂ nCat mCat)
    (hgt : 4 < featureDim p₁ p₂ d₁ d₂ nCat mCat + T) :
    paramDim p₁ p₂ d₁ d₂ nCat mCat T K < ordinalParamDim p₁ p₂ d₁ d₂ nCat mCat T K := by
  rw [paramDim_def, ordinalParamDim_def, Nat.mul_right_comm]
  refine Nat.mul_lt_mul_of_pos_right ?_ hK
  nlinarith

end Papers.arxiv_2110_06116
