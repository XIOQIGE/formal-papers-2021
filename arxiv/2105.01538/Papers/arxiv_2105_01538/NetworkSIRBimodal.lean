module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Giacomo Como, Fabio
   Fagnani, "On SIR epidemic models with feedback-controlled interactions and network effects",
   arXiv:2105.01538 (v2), https://arxiv.org/abs/2105.01538. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2105_01538.NetworkSIRBasic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2105_01538.SmoothSIRThreshold

/-!
# Multimodal Infection Curves in the Two-Node Network SIR Model

Bonus formalization preserving archived `v1` two-node bimodality results beyond active Section IV
("Network effects") of Alutto, Como, and Fagnani (`arXiv:2105.01538v2`), where the authors removed
the two-node bimodality lemma and perturbation proposition.

1. **Multimodality and unimodality predicates**: `HasTwoMonotonicityChanges`, `IsUnimodalOnIci`,
   mutual exclusion (`not_isUnimodalOnIci_of_hasTwoMonotonicityChanges`), existence of strict
   interior local extrema (`exists_localMin_localMax_of_hasTwoMonotonicityChanges`), and stability
   under uniform approximation (`hasTwoMonotonicityChanges_of_close`).
2. **All-ones contact matrix and critical threshold**: `allOnesMatrix`, `networkEpsBar`,
   positivity and upper bound (`networkEpsBar_pos`, `networkEpsBar_lt_one`), fixed-point equation
   and uniqueness (`networkEpsBar_eq`, `networkEpsBar_unique`), strict subthreshold inequality
   (`lt_rhs_of_lt_networkEpsBar`), and explicit lower bound (`tenth_lt_networkEpsBar`).
3. **Two-node invariants and bimodality**: aggregate motion invariant
   (`networkSIR_aggregate_invariant`), susceptible ratio invariant (`networkSIR_ratio_invariant`),
   and two-node bimodal infection curve (`networkSIR_two_node_bimodal`).
4. **Symmetric unimodal check, open-neighborhood bimodality, and concrete intended-domain
   witness**: `networkSIR_symmetric_unimodal_counterexample`,
   `networkSIR_two_node_open_bimodal`, and `networkSIR_intended_domain_witness`.

## Main declarations

- `Papers.arxiv_2105_01538.HasTwoMonotonicityChanges`,
  `Papers.arxiv_2105_01538.IsUnimodalOnIci`,
  `Papers.arxiv_2105_01538.not_isUnimodalOnIci_of_hasTwoMonotonicityChanges`,
  `Papers.arxiv_2105_01538.exists_localMin_localMax_of_hasTwoMonotonicityChanges`,
  `Papers.arxiv_2105_01538.hasTwoMonotonicityChanges_of_close`.
- `Papers.arxiv_2105_01538.allOnesMatrix`,
  `Papers.arxiv_2105_01538.networkEpsBar`,
  `Papers.arxiv_2105_01538.networkEpsBar_pos`,
  `Papers.arxiv_2105_01538.networkEpsBar_lt_one`,
  `Papers.arxiv_2105_01538.networkEpsBar_eq`,
  `Papers.arxiv_2105_01538.networkEpsBar_unique`,
  `Papers.arxiv_2105_01538.lt_rhs_of_lt_networkEpsBar`,
  `Papers.arxiv_2105_01538.tenth_lt_networkEpsBar`.
- `Papers.arxiv_2105_01538.networkSIR_aggregate_invariant`,
  `Papers.arxiv_2105_01538.networkSIR_ratio_invariant`,
  `Papers.arxiv_2105_01538.networkSIR_two_node_bimodal`.
- `Papers.arxiv_2105_01538.networkSIR_symmetric_unimodal_counterexample`,
  `Papers.arxiv_2105_01538.networkSIR_two_node_open_bimodal`,
  `Papers.arxiv_2105_01538.networkSIR_intended_domain_witness`.

## Source correspondence

- Archived `v1` Section IV two-node bimodality bonus results (removed by the authors in
  `arXiv:2105.01538v2`):
  - Two-node complete-graph invariants and bimodal infection trajectory: `allOnesMatrix`,
    `networkEpsBar`, `networkSIR_aggregate_invariant`, `networkSIR_ratio_invariant`,
    `networkSIR_two_node_bimodal`.
  - Open-neighborhood bimodality around asymmetric initial conditions and symmetric-trajectory
    unimodality check: `networkSIR_two_node_open_bimodal`,
    `networkSIR_symmetric_unimodal_counterexample`, and `networkSIR_intended_domain_witness`.

## Formalization notes

- These results are preserved as bonus theorems beyond the active text of `arXiv:2105.01538v2`.
  For `A = \mathbf{1}\mathbf{1}'` and `\beta = \gamma = 1`, symmetric small initial conditions
  `y_1(0) = y_2(0) = \min(\bar\varepsilon / 2, 1 / 4)` produce a strictly decreasing susceptible
  curve `x_1(t)` and a strictly unimodal infected curve `y_1(t)`
  (`networkSIR_symmetric_unimodal_counterexample`), whereas bimodality persists on an open
  neighborhood of `(A, \beta, \gamma) = (\mathbf{1}\mathbf{1}', 1, 1)` and asymmetric initial
  conditions near `(1 - \varepsilon_0, \varepsilon_0, 0; 1, 0, 0)` with
  `0 < \varepsilon_0 < \bar\varepsilon` (`networkSIR_two_node_open_bimodal`).
-/

public section

open Filter Function Matrix Metric Real Set
open scoped Topology

namespace Papers.arxiv_2105_01538

/-! ### 1. Multimodality and Unimodality Predicates -/

/-- A curve `g : ℝ → ℝ` **changes monotonicity at least twice** on `[0, ∞)` if there exist
`0 < t₁ < t₂ < t₃` with `g t₁ < g 0`, `g t₁ < g t₂`, and `g t₃ < g t₂`. -/
def HasTwoMonotonicityChanges (g : ℝ → ℝ) : Prop :=
  ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ g t₁ < g 0 ∧ g t₁ < g t₂ ∧ g t₃ < g t₂

/-- Defining equality for `HasTwoMonotonicityChanges`. -/
theorem hasTwoMonotonicityChanges_def (g : ℝ → ℝ) :
    HasTwoMonotonicityChanges g =
      ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ g t₁ < g 0 ∧ g t₁ < g t₂ ∧ g t₃ < g t₂ := by
  rfl

@[simp, grind =]
theorem hasTwoMonotonicityChanges_iff {g : ℝ → ℝ} :
    HasTwoMonotonicityChanges g ↔
      ∃ t₁ t₂ t₃ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ g t₁ < g 0 ∧ g t₁ < g t₂ ∧ g t₃ < g t₂ :=
  Iff.rfl

/-- A curve `g : ℝ → ℝ` is **unimodal on `[0, ∞)`** if there exists `tStar ≥ 0` such that `g` is
nondecreasing on `[0, tStar]` and nonincreasing on `[tStar, ∞)`. -/
def IsUnimodalOnIci (g : ℝ → ℝ) : Prop :=
  ∃ tStar : ℝ, 0 ≤ tStar ∧ MonotoneOn g (Icc 0 tStar) ∧ AntitoneOn g (Ici tStar)

/-- Defining equality for `IsUnimodalOnIci`. -/
theorem isUnimodalOnIci_def (g : ℝ → ℝ) :
    IsUnimodalOnIci g =
      ∃ tStar : ℝ, 0 ≤ tStar ∧ MonotoneOn g (Icc 0 tStar) ∧ AntitoneOn g (Ici tStar) := by
  rfl

@[simp, grind =]
theorem isUnimodalOnIci_iff {g : ℝ → ℝ} :
    IsUnimodalOnIci g ↔
      ∃ tStar : ℝ, 0 ≤ tStar ∧ MonotoneOn g (Icc 0 tStar) ∧ AntitoneOn g (Ici tStar) :=
  Iff.rfl

/-- Any curve satisfying `HasTwoMonotonicityChanges` fails to be unimodal on `[0, ∞)`. -/
theorem not_isUnimodalOnIci_of_hasTwoMonotonicityChanges {g : ℝ → ℝ}
    (hg : HasTwoMonotonicityChanges g) : ¬ IsUnimodalOnIci g := by
  obtain ⟨t₁, t₂, -, ht₁, ht₁₂, -, h10, h12, -⟩ := hasTwoMonotonicityChanges_iff.mp hg
  rintro ⟨tStar, htStar, hmono, hanti⟩
  rcases le_or_gt t₁ tStar with hle | hgt
  · have := hmono ⟨le_rfl, htStar⟩ ⟨ht₁.le, hle⟩ ht₁.le
    linarith
  · have := hanti hgt.le (hgt.le.trans ht₁₂.le) ht₁₂.le
    linarith

/-- Any continuous curve on `[0, ∞)` satisfying `HasTwoMonotonicityChanges` possesses a strict
interior local minimum `tMin > 0` followed by a strict interior local maximum `tMax > tMin`, both
with vanishing derivative `deriv g tMin = 0` and `deriv g tMax = 0`. -/
theorem exists_localMin_localMax_of_hasTwoMonotonicityChanges {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Ici 0)) (hg : HasTwoMonotonicityChanges g) :
    ∃ tMin tMax : ℝ,
      0 < tMin ∧ tMin < tMax ∧
      IsLocalMin g tMin ∧ IsLocalMax g tMax ∧
      deriv g tMin = 0 ∧ deriv g tMax = 0 ∧
      g tMin < g 0 ∧ g tMin < g tMax := by
  obtain ⟨t₁, t₂, t₃, ht₁, ht₁₂, ht₂₃, h10, h12, h32⟩ := hasTwoMonotonicityChanges_iff.mp hg
  have ht₂ : 0 < t₂ := ht₁.trans ht₁₂
  obtain ⟨tMin, htMin_Icc, htMin_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr ht₂.le) (hcont.mono (Icc_subset_Ici_self : Icc 0 t₂ ⊆ Ici 0))
  have htMin_le : g tMin ≤ g t₁ := htMin_min ⟨ht₁.le, ht₁₂.le⟩
  have htMin_pos : 0 < tMin := lt_of_le_of_ne htMin_Icc.1 fun h ↦ by linarith [h ▸ htMin_le]
  have htMin_lt : tMin < t₂ := lt_of_le_of_ne htMin_Icc.2 fun h ↦ by linarith [h ▸ htMin_le]
  have hlocMin : IsLocalMin g tMin := htMin_min.isLocalMin (Icc_mem_nhds htMin_pos htMin_lt)
  have hsub₂ : Icc tMin t₃ ⊆ Ici 0 := fun _ hs ↦ htMin_pos.le.trans hs.1
  obtain ⟨tMax, htMax_Icc, htMax_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (htMin_lt.trans ht₂₃).le) (hcont.mono hsub₂)
  have htMax_ge : g t₂ ≤ g tMax := htMax_max ⟨htMin_lt.le, ht₂₃.le⟩
  have htMax_gt : tMin < tMax := lt_of_le_of_ne htMax_Icc.1 fun h ↦ by linarith [h ▸ htMax_ge]
  have htMax_lt : tMax < t₃ := lt_of_le_of_ne htMax_Icc.2 fun h ↦ by linarith [h ▸ htMax_ge]
  have hlocMax : IsLocalMax g tMax := htMax_max.isLocalMax (Icc_mem_nhds htMax_gt htMax_lt)
  exact ⟨tMin, tMax, htMin_pos, htMax_gt, hlocMin, hlocMax, hlocMin.deriv_eq_zero,
    hlocMax.deriv_eq_zero, htMin_le.trans_lt h10, htMin_le.trans_lt (h12.trans_le htMax_ge)⟩

/-- Stability of `HasTwoMonotonicityChanges` under uniform approximation on a compact interval
`[0, T]`. -/
theorem hasTwoMonotonicityChanges_of_close {g : ℝ → ℝ} (hg : HasTwoMonotonicityChanges g) :
    ∃ T > 0, ∃ η > 0, ∀ h : ℝ → ℝ, (∀ t ∈ Icc 0 T, |h t - g t| < η) →
      HasTwoMonotonicityChanges h := by
  obtain ⟨t₁, t₂, t₃, ht₁, ht₁₂, ht₂₃, h10, h12, h32⟩ := hasTwoMonotonicityChanges_iff.mp hg
  let m : ℝ := min (g 0 - g t₁) (min (g t₂ - g t₁) (g t₂ - g t₃))
  have hm : 0 < m := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  refine ⟨t₃, ht₁.trans (ht₁₂.trans ht₂₃), m / 2, half_pos hm, fun h hclose ↦ ?_⟩
  have h0 := abs_lt.mp (hclose 0 ⟨le_rfl, (ht₁.trans (ht₁₂.trans ht₂₃)).le⟩)
  have h1 := abs_lt.mp (hclose t₁ ⟨ht₁.le, (ht₁₂.trans ht₂₃).le⟩)
  have h2 := abs_lt.mp (hclose t₂ ⟨(ht₁.trans ht₁₂).le, ht₂₃.le⟩)
  have h3 := abs_lt.mp (hclose t₃ ⟨(ht₁.trans (ht₁₂.trans ht₂₃)).le, le_rfl⟩)
  have hm1 : m ≤ g 0 - g t₁ := min_le_left _ _
  have hm2 : m ≤ g t₂ - g t₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ g t₂ - g t₃ := (min_le_right _ _).trans (min_le_right _ _)
  exact hasTwoMonotonicityChanges_iff.mpr
    ⟨t₁, t₂, t₃, ht₁, ht₁₂, ht₂₃, by linarith, by linarith, by linarith⟩

/-! ### 2. All-Ones Contact Matrix and Critical Threshold `networkEpsBar` -/

/-- The `2 × 2` **all-ones contact weight matrix** `1 1ᵀ`. -/
def allOnesMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Defining equality for `allOnesMatrix`. -/
theorem allOnesMatrix_def : allOnesMatrix = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem allOnesMatrix_apply (i j : Fin 2) : allOnesMatrix i j = 1 := by
  rfl

@[simp, grind =]
theorem allOnesMatrix_mulVec (v : Fin 2 → ℝ) (i : Fin 2) :
    allOnesMatrix.mulVec v i = v 0 + v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private noncomputable def networkThresholdGap (ε : ℝ) : ℝ :=
  (1 - ε) / (2 - ε) * (1 - Real.log (2 - ε)) - ε

private lemma continuousOn_networkThresholdGap : ContinuousOn networkThresholdGap (Icc 0 1) := by
  have hne : ∀ ε ∈ Icc (0 : ℝ) 1, 2 - ε ≠ 0 := fun _ hε ↦ by linarith [hε.2]
  have hfrac : ContinuousOn (fun ε : ℝ ↦ (1 - ε) / (2 - ε)) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).div (continuousOn_const.sub continuousOn_id) hne
  have hlog : ContinuousOn (fun ε : ℝ ↦ 1 - Real.log (2 - ε)) (Icc 0 1) :=
    continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).log hne)
  exact (hfrac.mul hlog).sub continuousOn_id

private lemma strictAntiOn_networkThresholdGap : StrictAntiOn networkThresholdGap (Icc 0 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1) continuousOn_networkThresholdGap
    (f' := fun ε ↦ (Real.log (2 - ε) - ε - (2 - ε) ^ 2) / (2 - ε) ^ 2)
    (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · rw [interior_Icc] at hε
    have h2 : 0 < 2 - ε := by linarith [hε.2]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ε := by
      simpa using (hasDerivAt_const ε (1 : ℝ)).fun_sub (hasDerivAt_id' ε)
    have hden : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) ε := by
      simpa using (hasDerivAt_const ε (2 : ℝ)).fun_sub (hasDerivAt_id' ε)
    have hfrac : HasDerivAt (fun x : ℝ ↦ (1 - x) / (2 - x)) (-1 / (2 - ε) ^ 2) ε :=
      (h1.div hden h2.ne').congr_deriv (by field_simp [h2.ne']; ring)
    have hlog : HasDerivAt (fun x : ℝ ↦ 1 - Real.log (2 - x)) (1 / (2 - ε)) ε :=
      ((hasDerivAt_const ε (1 : ℝ)).fun_sub (hden.log h2.ne')).congr_deriv
        (by field_simp [h2.ne']; ring)
    exact (((hfrac.mul hlog).fun_sub (hasDerivAt_id' ε)).congr_deriv
      (by field_simp [h2.ne']; ring)).hasDerivWithinAt
  · rw [interior_Icc] at hε
    have h2 : 0 < 2 - ε := by linarith [hε.2]
    have hlog_le : Real.log (2 - ε) ≤ (2 - ε) - 1 := Real.log_le_sub_one_of_pos h2
    have hnum_neg : Real.log (2 - ε) - ε - (2 - ε) ^ 2 < 0 := by nlinarith [sq_nonneg (ε - 1)]
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos h2)

private lemma networkThresholdGap_zero_pos : 0 < networkThresholdGap 0 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    linarith
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  dsimp [networkThresholdGap]
  linarith

private lemma networkThresholdGap_one_neg : networkThresholdGap 1 < 0 := by
  dsimp [networkThresholdGap]
  norm_num

private lemma exists_unique_root_networkThresholdGap :
    ∃! ε ∈ Icc (0 : ℝ) 1, networkThresholdGap ε = 0 := by
  have hmem : (0 : ℝ) ∈ Icc (networkThresholdGap 1) (networkThresholdGap 0) :=
    ⟨networkThresholdGap_one_neg.le, networkThresholdGap_zero_pos.le⟩
  obtain ⟨ε, hε_Icc, hε_eq⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
    continuousOn_networkThresholdGap hmem
  exact ⟨ε, ⟨hε_Icc, hε_eq⟩, fun ε' ⟨hε'_Icc, hε'_eq⟩ ↦
    strictAntiOn_networkThresholdGap.injOn hε'_Icc hε_Icc (hε'_eq.trans hε_eq.symm)⟩

/-- The **critical initial-infection threshold** for two-node bimodality, defined as the infimum
(and unique solution in `[0, 1]`) of `ε = (1 - ε) / (2 - ε) * (1 - log (2 - ε))`. -/
noncomputable def networkEpsBar : ℝ :=
  sInf {ε ∈ Icc (0 : ℝ) 1 | ε = (1 - ε) / (2 - ε) * (1 - Real.log (2 - ε))}

/-- Defining equality for `networkEpsBar`. -/
theorem networkEpsBar_def :
    networkEpsBar =
      sInf {ε ∈ Icc (0 : ℝ) 1 | ε = (1 - ε) / (2 - ε) * (1 - Real.log (2 - ε))} := by
  rfl

private lemma networkEpsBar_mem_and_eq :
    networkEpsBar ∈ Icc (0 : ℝ) 1 ∧ networkThresholdGap networkEpsBar = 0 := by
  obtain ⟨ε₀, ⟨hε₀_Icc, hε₀_gap⟩, huniq⟩ := exists_unique_root_networkThresholdGap
  have hset : {ε ∈ Icc (0 : ℝ) 1 | ε = (1 - ε) / (2 - ε) * (1 - Real.log (2 - ε))} = {ε₀} := by
    ext ε
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hIcc, heq⟩
      exact huniq ε ⟨hIcc, by dsimp [networkThresholdGap]; linarith⟩
    · rintro rfl
      exact ⟨hε₀_Icc, by dsimp [networkThresholdGap] at hε₀_gap; linarith⟩
  have hval : networkEpsBar = ε₀ := by rw [networkEpsBar_def, hset, csInf_singleton]
  rw [hval]
  exact ⟨hε₀_Icc, hε₀_gap⟩

/-- The critical threshold `networkEpsBar` satisfies its defining fixed-point equation. -/
theorem networkEpsBar_eq :
    networkEpsBar =
      (1 - networkEpsBar) / (2 - networkEpsBar) * (1 - Real.log (2 - networkEpsBar)) := by
  have h := networkEpsBar_mem_and_eq.2
  dsimp [networkThresholdGap] at h
  linarith

/-- The critical threshold `networkEpsBar` is strictly positive. -/
theorem networkEpsBar_pos : 0 < networkEpsBar := by
  have h := networkEpsBar_mem_and_eq
  exact lt_of_le_of_ne h.1.1 fun h0 ↦ by
    rw [← h0] at h
    linarith [h.2, networkThresholdGap_zero_pos]

/-- The critical threshold `networkEpsBar` is strictly less than `1`. -/
theorem networkEpsBar_lt_one : networkEpsBar < 1 := by
  have h := networkEpsBar_mem_and_eq
  exact lt_of_le_of_ne h.1.2 fun h1 ↦ by
    rw [h1] at h
    linarith [h.2, networkThresholdGap_one_neg]

/-- Uniqueness of the solution to `ε = (1 - ε) / (2 - ε) * (1 - log (2 - ε))` in `[0, 1]`. -/
theorem networkEpsBar_unique {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (heq : ε = (1 - ε) / (2 - ε) * (1 - Real.log (2 - ε))) : ε = networkEpsBar :=
  strictAntiOn_networkThresholdGap.injOn hε networkEpsBar_mem_and_eq.1
    (by dsimp [networkThresholdGap]; linarith [networkEpsBar_eq])

/-- Strict subthreshold inequality: for every `ε ∈ [0, networkEpsBar)`,
`ε < (1 - ε) / (2 - ε) * (1 - log (2 - ε))`. -/
theorem lt_rhs_of_lt_networkEpsBar {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) networkEpsBar) :
    ε < (1 - ε) / (2 - ε) * (1 - Real.log (2 - ε)) := by
  have hIcc : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1, hε.2.le.trans networkEpsBar_lt_one.le⟩
  have hgt := strictAntiOn_networkThresholdGap hIcc networkEpsBar_mem_and_eq.1 hε.2
  rw [networkEpsBar_mem_and_eq.2] at hgt
  dsimp [networkThresholdGap] at hgt
  linarith

/-- Explicit numerical lower bound `1 / 10 < networkEpsBar`. -/
theorem tenth_lt_networkEpsBar : (1 / 10 : ℝ) < networkEpsBar := by
  have hexp : (19 / 10 : ℝ) < Real.exp (7 / 10) := by
    have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num)
    linarith
  have hlog : Real.log (19 / 10) < 7 / 10 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  have hgap_pos : 0 < networkThresholdGap (1 / 10) := by
    dsimp [networkThresholdGap]
    have h2 : (2 : ℝ) - 1 / 10 = 19 / 10 := by norm_num
    rw [h2]
    nlinarith
  by_contra hle
  push Not at hle
  have hanti : networkThresholdGap (1 / 10) ≤ networkThresholdGap networkEpsBar :=
    strictAntiOn_networkThresholdGap.antitoneOn networkEpsBar_mem_and_eq.1
      ⟨by norm_num, by norm_num⟩ hle
  linarith [networkEpsBar_mem_and_eq.2]

/-! ### 3. Two-Node Invariants and Bimodal Infection Curve -/

private lemma eq_const_on_Ici_of_hasDerivAt_zero {g : ℝ → ℝ}
    (hc : ContinuousOn g (Ici 0)) (hd : ∀ t > 0, HasDerivAt g 0 t) :
    ∀ t ∈ Ici (0 : ℝ), g t = g 0 := fun t ht ↦ by
  have hd' : ∀ s ∈ interior (Icc (0 : ℝ) t), HasDerivWithinAt g 0 (interior (Icc 0 t)) s :=
    fun s hs ↦ (hd s (by rw [interior_Icc] at hs; exact hs.1)).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) (f' := fun _ ↦ 0)
    (hc.mono Icc_subset_Ici_self) hd' (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) (f' := fun _ ↦ 0)
    (hc.mono Icc_subset_Ici_self) hd' (fun _ _ ↦ le_rfl)
  exact le_antisymm (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

private lemma aggregate_isSIRModifiedSolFrom
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hq : IsNetworkSIRSolFrom allOnesMatrix 1 1 0 q) :
    IsSIRModifiedSolFrom (fun _ ↦ 2) 1 0
      (fun t ↦ (((q t).1 0 + (q t).1 1) / 2, ((q t).2.1 0 + (q t).2.1 1) / 2,
        ((q t).2.2 0 + (q t).2.2 1) / 2)) := by
  intro t ht
  have hx := ((hq.hasDerivWithinAt_fst ht 0).add (hq.hasDerivWithinAt_fst ht 1)).div_const 2
  have hy := ((hq.hasDerivWithinAt_snd_fst ht 0).add
    (hq.hasDerivWithinAt_snd_fst ht 1)).div_const 2
  have hz := ((hq.hasDerivWithinAt_snd_snd ht 0).add
    (hq.hasDerivWithinAt_snd_snd ht 1)).div_const 2
  exact (hx.prodMk (hy.prodMk hz)).congr_deriv (by
    ext <;> simp [sirModifiedField_fst, sirModifiedField_snd_fst, sirModifiedField_snd_snd] <;>
      ring)

/-- **Aggregate motion invariant** for the two-node complete-graph network SIR model with
`A = allOnesMatrix` and `β = γ = 1`: along any forward solution with strictly positive initial
aggregate susceptible fraction `x₁(0) + x₂(0) > 0`, the sum `x₁(t) + x₂(t)` stays strictly positive
and `(x₁ + x₂) + (y₁ + y₂) - log (x₁ + x₂)` stays constant for all `t ≥ 0`. -/
theorem networkSIR_aggregate_invariant
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hx0 : 0 < (q 0).1 0 + (q 0).1 1)
    (hq : IsNetworkSIRSolFrom allOnesMatrix 1 1 0 q) :
    ∀ t ∈ Ici (0 : ℝ),
      0 < (q t).1 0 + (q t).1 1 ∧
      ((q t).1 0 + (q t).1 1) + ((q t).2.1 0 + (q t).2.1 1) -
        Real.log ((q t).1 0 + (q t).1 1) =
      ((q 0).1 0 + (q 0).1 1) + ((q 0).2.1 0 + (q 0).2.1 1) -
        Real.log ((q 0).1 0 + (q 0).1 1) := by
  have hagg := aggregate_isSIRModifiedSolFrom hq
  have hx_pos : ∀ t ∈ Ici (0 : ℝ), 0 < (q t).1 0 + (q t).1 1 := fun t ht ↦ by
    have hp := fst_pos_of_init_pos continuous_const (by dsimp; linarith) hagg t ht
    dsimp at hp; linarith
  have hcont : ContinuousOn (fun t ↦ ((q t).1 0 + (q t).1 1) + ((q t).2.1 0 + (q t).2.1 1) -
      Real.log ((q t).1 0 + (q t).1 1)) (Ici 0) := by
    have hxc : ContinuousOn (fun t ↦ (q t).1 0 + (q t).1 1) (Ici 0) :=
      (((continuous_apply 0).comp continuous_fst).comp_continuousOn hq.continuousOn).add
        (((continuous_apply 1).comp continuous_fst).comp_continuousOn hq.continuousOn)
    have hyc : ContinuousOn (fun t ↦ (q t).2.1 0 + (q t).2.1 1) (Ici 0) :=
      (((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).comp_continuousOn
        hq.continuousOn).add
        (((continuous_apply 1).comp (continuous_fst.comp continuous_snd)).comp_continuousOn
          hq.continuousOn)
    exact (hxc.add hyc).sub (hxc.log fun t ht ↦ (hx_pos t ht).ne')
  have hconst := eq_const_on_Ici_of_hasDerivAt_zero hcont fun t ht ↦ by
    have hxd := (hq.hasDerivAt_fst_of_gt ht 0).fun_add (hq.hasDerivAt_fst_of_gt ht 1)
    have hyd := (hq.hasDerivAt_snd_fst_of_gt ht 0).fun_add (hq.hasDerivAt_snd_fst_of_gt ht 1)
    have hxt_ne : (q t).1 0 + (q t).1 1 ≠ 0 := (hx_pos t ht.le).ne'
    refine ((hxd.fun_add hyd).fun_sub (hxd.log hxt_ne)).congr_deriv ?_
    simp only [allOnesMatrix_mulVec]
    field_simp [hxt_ne]
    ring
  exact fun t ht ↦ ⟨hx_pos t ht, hconst t ht⟩

/-- **Susceptible ratio invariant** for the two-node complete-graph network SIR model with
`A = allOnesMatrix` and `β = γ = 1`: if `0 ≤ (q 0).1 1`, then
`(q t).1 i * ((q 0).1 0 + (q 0).1 1) = (q 0).1 i * ((q t).1 0 + (q t).1 1)` for all `t ≥ 0` and
`i : Fin 2`. -/
theorem networkSIR_ratio_invariant
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hx1 : 0 ≤ (q 0).1 1) (hq : IsNetworkSIRSolFrom allOnesMatrix 1 1 0 q) :
    ∀ t ∈ Ici (0 : ℝ), ∀ i : Fin 2,
      (q t).1 i * ((q 0).1 0 + (q 0).1 1) = (q 0).1 i * ((q t).1 0 + (q t).1 1) := by
  have hcross : ∀ t ∈ Ici (0 : ℝ), (q t).1 0 * (q 0).1 1 = (q 0).1 0 * (q t).1 1 := by
    rcases eq_or_lt_of_le hx1 with hx1_zero | hx1_pos
    · intro t ht
      have h1 := fst_eq_zero_of_init_eq_zero_network 1 hx1_zero.symm hq t ht
      rw [← hx1_zero, h1]; ring
    · have hpos := fst_pos_of_init_pos_network 1 hx1_pos hq
      have hcont : ContinuousOn (fun t ↦ (q t).1 0 / (q t).1 1) (Ici 0) :=
        (((continuous_apply 0).comp continuous_fst).comp_continuousOn hq.continuousOn).div
          (((continuous_apply 1).comp continuous_fst).comp_continuousOn hq.continuousOn)
          (fun t ht ↦ (hpos t ht).ne')
      have hrat := eq_const_on_Ici_of_hasDerivAt_zero hcont fun t ht ↦ by
        have h1_ne := (hpos t ht.le).ne'
        refine ((hq.hasDerivAt_fst_of_gt ht 0).div (hq.hasDerivAt_fst_of_gt ht 1) h1_ne)
          |>.congr_deriv ?_
        simp only [allOnesMatrix_mulVec]
        field_simp [h1_ne]
        ring
      intro t ht
      have heq := hrat t ht
      have h1t_ne := (hpos t ht).ne'
      have h10_ne := hx1_pos.ne'
      field_simp [h1t_ne, h10_ne] at heq
      linarith
  intro t ht
  exact Fin.forall_fin_two.mpr ⟨by linarith [hcross t ht], by linarith [hcross t ht]⟩

/-- **Two-node network SIR bimodal infection curve**: for `A = allOnesMatrix`, `β = γ = 1`, and
initial condition `x₁(0) = 1 - ε`, `y₁(0) = ε`, `z₁(0) = 0`, `x₂(0) = 1`, `y₂(0) = 0`,
`z₂(0) = 0` with `0 < ε < networkEpsBar`, the first subpopulation's infected fraction
`y₁(t) = (q t).2.1 0` starts with negative right derivative `-ε ^ 2`, achieves a strictly positive
derivative at some time `tBar > 0`, changes monotonicity at least twice, is not unimodal, attains a
strict interior local minimum followed by a strict interior local maximum, and converges to `0` as
`t → ∞`. -/
theorem networkSIR_two_node_bimodal {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < networkEpsBar)
    {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hx0 : (q 0).1 0 = 1 - ε) (hy0 : (q 0).2.1 0 = ε) (hz0 : (q 0).2.2 0 = 0)
    (hx1 : (q 0).1 1 = 1) (hy1 : (q 0).2.1 1 = 0) (hz1 : (q 0).2.2 1 = 0)
    (hq : IsNetworkSIRSolFrom allOnesMatrix 1 1 0 q) :
    HasDerivWithinAt (fun t ↦ (q t).2.1 0) (-(ε ^ 2)) (Ici 0) 0 ∧
    derivWithin (fun t ↦ (q t).2.1 0) (Ici 0) 0 = -(ε ^ 2) ∧
    (HasDerivAt q (networkSIRField allOnesMatrix 1 1 (q 0)) 0 →
      deriv (fun t ↦ (q t).2.1 0) 0 = -(ε ^ 2)) ∧
    (∃ tBar > 0, 0 < deriv (fun t ↦ (q t).2.1 0) tBar) ∧
    HasTwoMonotonicityChanges (fun t ↦ (q t).2.1 0) ∧
    ¬ IsUnimodalOnIci (fun t ↦ (q t).2.1 0) ∧
    (∃ tMin tMax : ℝ,
      0 < tMin ∧ tMin < tMax ∧
      IsLocalMin (fun t ↦ (q t).2.1 0) tMin ∧ IsLocalMax (fun t ↦ (q t).2.1 0) tMax ∧
      deriv (fun t ↦ (q t).2.1 0) tMin = 0 ∧ deriv (fun t ↦ (q t).2.1 0) tMax = 0 ∧
      (q tMin).2.1 0 < (q 0).2.1 0 ∧ (q tMin).2.1 0 < (q tMax).2.1 0) ∧
    Tendsto (fun t ↦ (q t).2.1 0) atTop (𝓝 0) := by
  have hε1 : ε < 1 := hε_lt.trans networkEpsBar_lt_one
  have hq0_mem : q 0 ∈ networkSIRSimplex (Fin 2) := by
    rw [mem_networkSIRSimplex_iff]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [mem_sirSimplex_iff, hx0, hy0, hz0]
      exact ⟨by linarith, hε0.le, le_rfl, by ring⟩
    · simp only [mem_sirSimplex_iff, hx1, hy1, hz1]
      exact ⟨by norm_num, le_rfl, le_rfl, by norm_num⟩
  have hA_nn : ∀ i j : Fin 2, 0 ≤ allOnesMatrix i j := fun _ _ ↦ by simp
  have hmem := mem_networkSIRSimplex_of_isNetworkSIRSolFrom hA_nn zero_le_one zero_le_one hq0_mem hq
  have hy1_cont : ContinuousOn (fun t ↦ (q t).2.1 0) (Ici 0) :=
    ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).comp_continuousOn
      hq.continuousOn
  have hy1_tend : Tendsto (fun t ↦ (q t).2.1 0) atTop (𝓝 0) :=
    tendsto_snd_fst_zero_network hA_nn zero_le_one zero_lt_one hq0_mem hq 0
  have hd0_within : HasDerivWithinAt (fun t ↦ (q t).2.1 0) (-(ε ^ 2)) (Ici 0) 0 := by
    refine (hq.hasDerivWithinAt_snd_fst le_rfl 0).congr_deriv ?_
    simp only [allOnesMatrix_mulVec, hx0, hy0, hy1]; ring
  have hd0_eq : derivWithin (fun t ↦ (q t).2.1 0) (Ici 0) 0 = -(ε ^ 2) :=
    hd0_within.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hd0_two : HasDerivAt q (networkSIRField allOnesMatrix 1 1 (q 0)) 0 →
      deriv (fun t ↦ (q t).2.1 0) 0 = -(ε ^ 2) := fun hd ↦ by
    have hcomp : HasDerivAt (fun t ↦ (q t).2.1 0) (-(ε ^ 2)) 0 := by
      have hproj : HasDerivAt (fun t ↦ (q t).2.1 0)
          ((networkSIRField allOnesMatrix 1 1 (q 0)).2.1 0) 0 :=
        hasDerivAt_pi.mp
          ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt 0
            ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ)
              ((Fin 2 → ℝ) × (Fin 2 → ℝ))).hasFDerivAt.comp_hasDerivAt 0 hd)) 0
      refine hproj.congr_deriv ?_
      simp only [networkSIRField_snd_fst, allOnesMatrix_mulVec, hx0, hy0, hy1]; ring
    exact hcomp.deriv
  -- Aggregate classical SIR peak time t* > 0 with x₁(t*) + x₂(t*) = 1
  let qAgg : ℝ → ℝ × ℝ × ℝ := fun t ↦
    (((q t).1 0 + (q t).1 1) / 2, ((q t).2.1 0 + (q t).2.1 1) / 2, ((q t).2.2 0 + (q t).2.2 1) / 2)
  have hagg_sol : IsSIRModifiedSolFrom (fun _ ↦ 2) 1 0 qAgg := aggregate_isSIRModifiedSolFrom hq
  have hagg0_mem : qAgg 0 ∈ sirSimplex := by
    simp only [qAgg, mem_sirSimplex_iff, hx0, hy0, hz0, hx1, hy1, hz1]
    exact ⟨by linarith, by linarith, by norm_num, by ring⟩
  obtain ⟨tStar, htStar_pos, hxtStar_half, -, -, -, -, -, -⟩ :=
    sirClassical_peak_of_init (by norm_num : (0 : ℝ) < 2) zero_lt_one hagg0_mem
      (by dsimp [qAgg]; rw [hy0, hy1]; linarith)
      (by dsimp [qAgg]; rw [hx0, hx1]; linarith) hagg_sol
  have hxBar_tStar : (q tStar).1 0 + (q tStar).1 1 = 1 := by
    dsimp [qAgg] at hxtStar_half; linarith
  have hinv := (networkSIR_aggregate_invariant (by rw [hx0, hx1]; linarith) hq tStar
    htStar_pos.le).2
  have hyBar_tStar : (q tStar).2.1 0 + (q tStar).2.1 1 = 1 - Real.log (2 - ε) := by
    rw [hxBar_tStar, Real.log_one, hx0, hx1, hy0, hy1] at hinv
    have h2 : 1 - ε + 1 = 2 - ε := by ring
    rw [h2] at hinv
    linarith
  have hrat := networkSIR_ratio_invariant (by rw [hx1]; norm_num) hq tStar htStar_pos.le 1
  have hx2_tStar : (q tStar).1 1 = 1 / (2 - ε) := by
    rw [hxBar_tStar, hx0, hx1] at hrat
    have hne : (2 : ℝ) - ε ≠ 0 := by linarith
    field_simp [hne]; linarith
  -- Contradiction from y₁'(t) ≤ 0 everywhere on (0, ∞)
  have htBar_ex : ∃ tBar > 0, 0 < deriv (fun t ↦ (q t).2.1 0) tBar := by
    by_contra hnone
    push Not at hnone
    have hy1_anti : AntitoneOn (fun t ↦ (q t).2.1 0) (Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hy1_cont
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          exact (hq.hasDerivAt_snd_fst_of_gt hs 0).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          have hds := (hq.hasDerivAt_snd_fst_of_gt hs 0).deriv
          linarith [hnone s hs])
    have hy1_le_eps : (q tStar).2.1 0 ≤ ε := by
      simpa [hy0] using hy1_anti le_rfl htStar_pos.le htStar_pos.le
    have hy2_ge : (q tStar).2.1 0 + (q tStar).2.1 1 - ε ≤ (q tStar).2.1 1 := by linarith
    have hd1_tStar : (q tStar).1 0 * ((q tStar).2.1 0 + (q tStar).2.1 1) - (q tStar).2.1 0 ≤ 0 := by
      have hds := (hq.hasDerivAt_snd_fst_of_gt htStar_pos 0).deriv
      simp only [one_mul, allOnesMatrix_mulVec] at hds
      linarith [hnone tStar htStar_pos]
    have hd2_nonneg :
        0 ≤ (q tStar).1 1 * ((q tStar).2.1 0 + (q tStar).2.1 1) - (q tStar).2.1 1 := by
      have hsum_zero : ((q tStar).1 0 * ((q tStar).2.1 0 + (q tStar).2.1 1) - (q tStar).2.1 0) +
          ((q tStar).1 1 * ((q tStar).2.1 0 + (q tStar).2.1 1) - (q tStar).2.1 1) = 0 := by
        linear_combination ((q tStar).2.1 0 + (q tStar).2.1 1) * hxBar_tStar
      linarith
    have heps_ge : (1 - (q tStar).1 1) * ((q tStar).2.1 0 + (q tStar).2.1 1) ≤ ε := by nlinarith
    have hident : (1 - (q tStar).1 1) * ((q tStar).2.1 0 + (q tStar).2.1 1) =
        (1 - ε) / (2 - ε) * (1 - Real.log (2 - ε)) := by
      rw [hx2_tStar, hyBar_tStar]
      have hne : (2 : ℝ) - ε ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith [lt_rhs_of_lt_networkEpsBar ⟨hε0.le, hε_lt⟩]
  -- Construct 0 < t₁ < t₂ < t₃ witnessing HasTwoMonotonicityChanges
  obtain ⟨tBar, htBar_pos, hd_tBar_pos⟩ := htBar_ex
  have htwo : HasTwoMonotonicityChanges (fun t ↦ (q t).2.1 0) := by
    have hslope0 : Tendsto (slope (fun t ↦ (q t).2.1 0) 0) (𝓝[>] 0) (𝓝 (-(ε ^ 2))) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd0_within).mono_left
        (nhdsWithin_mono 0 fun _ h ↦ ⟨le_of_lt h, ne_of_gt h⟩)
    obtain ⟨s₀, hs₀_slope, hs₀_Ioo⟩ :=
      ((hslope0.eventually (Iio_mem_nhds (by nlinarith : -(ε ^ 2) < 0))).and
        (Ioo_mem_nhdsGT htBar_pos)).exists
    rw [slope_def_field, sub_zero] at hs₀_slope
    have hs₀_lt : (q s₀).2.1 0 < (q 0).2.1 0 := by
      have hmul := mul_neg_of_neg_of_pos hs₀_slope hs₀_Ioo.1
      rw [div_mul_cancel₀ _ hs₀_Ioo.1.ne'] at hmul; linarith
    have hd_tBar : HasDerivAt (fun t ↦ (q t).2.1 0) (deriv (fun t ↦ (q t).2.1 0) tBar) tBar :=
      (hq.hasDerivAt_snd_fst_of_gt htBar_pos 0).deriv ▸ (hq.hasDerivAt_snd_fst_of_gt htBar_pos 0)
    have hslopeBar : Tendsto (slope (fun t ↦ (q t).2.1 0) tBar) (𝓝[>] tBar)
        (𝓝 (deriv (fun t ↦ (q t).2.1 0) tBar)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd_tBar).mono_left
        (nhdsWithin_mono tBar fun _ h ↦ ne_of_gt h)
    obtain ⟨t₂, ht₂_slope, ht₂_gt⟩ :=
      ((hslopeBar.eventually (Ioi_mem_nhds hd_tBar_pos)).and self_mem_nhdsWithin).exists
    rw [slope_def_field] at ht₂_slope
    have ht₂_val : (q tBar).2.1 0 < (q t₂).2.1 0 := by
      have hsub_pos : 0 < t₂ - tBar := sub_pos.mpr ht₂_gt
      have hmul := mul_pos ht₂_slope hsub_pos
      rw [div_mul_cancel₀ _ hsub_pos.ne'] at hmul; linarith
    obtain ⟨t₁, ht₁_Icc, ht₁_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr htBar_pos.le) (hy1_cont.mono Icc_subset_Ici_self)
    have ht₁_lt0 : (q t₁).2.1 0 < (q 0).2.1 0 :=
      (ht₁_min ⟨hs₀_Ioo.1.le, hs₀_Ioo.2.le⟩).trans_lt hs₀_lt
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_Icc.1 fun h ↦ by linarith [h ▸ ht₁_lt0]
    have ht₁_lt_t₂ : t₁ < t₂ := ht₁_Icc.2.trans_lt ht₂_gt
    have ht₁_val_lt : (q t₁).2.1 0 < (q t₂).2.1 0 :=
      (ht₁_min ⟨htBar_pos.le, le_rfl⟩).trans_lt ht₂_val
    have ht₂_val_pos : 0 < (q t₂).2.1 0 :=
      (mem_networkSIRSimplex_iff.mp (hmem t₁ ht₁_Icc.1) 0).2.1.trans_lt ht₁_val_lt
    obtain ⟨T₃, hT₃⟩ := (hy1_tend.eventually (Iio_mem_nhds ht₂_val_pos)).exists_forall_of_atTop
    let t₃ : ℝ := max (t₂ + 1) T₃
    exact hasTwoMonotonicityChanges_iff.mpr
      ⟨t₁, t₂, t₃, ht₁_pos, ht₁_lt_t₂, lt_of_lt_of_le (by linarith) (le_max_left _ _),
        ht₁_lt0, ht₁_val_lt, hT₃ t₃ (le_max_right _ _)⟩
  exact ⟨hd0_within, hd0_eq, hd0_two, ⟨tBar, htBar_pos, hd_tBar_pos⟩, htwo,
    not_isUnimodalOnIci_of_hasTwoMonotonicityChanges htwo,
    exists_localMin_localMax_of_hasTwoMonotonicityChanges hy1_cont htwo, hy1_tend⟩

/-! ### 4. Symmetric Unimodal Check, Open-Neighborhood Bimodality, and Witness -/

/-- **Symmetric unimodal counterexample to unrestricted small-infection bimodality**: for any
`εBar > 0`, `βLo < 1 < βHi`, `γLo < 1 < γHi`, and set `M` of `2 × 2` matrices containing
`allOnesMatrix`, the parameters `A = allOnesMatrix ∈ M`, `β = 1`, `γ = 1` with symmetric initial
condition `y₁(0) = y₂(0) = min (εBar / 2) (1 / 4)` satisfy `0 < y_i(0) = 1 - x_i(0) < εBar` for
`i = 0, 1`, yet the unique network SIR solution has a strictly decreasing susceptible curve
`x₁(t)` and a strictly unimodal infected curve `y₁(t)` (neither changes monotonicity twice). -/
theorem networkSIR_symmetric_unimodal_counterexample {εBar βLo βHi γLo γHi : ℝ}
    (hεBar : 0 < εBar) (hβLo : βLo < 1) (hβHi : 1 < βHi) (hγLo : γLo < 1) (hγHi : 1 < γHi)
    {M : Set (Matrix (Fin 2) (Fin 2) ℝ)} (hM : allOnesMatrix ∈ M) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (β γ : ℝ)
      (p₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ))
      (q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) (tStar : ℝ),
      A ∈ M ∧ β ∈ Ioo βLo βHi ∧ γ ∈ Ioo γLo γHi ∧
      p₀ ∈ networkSIRSimplex (Fin 2) ∧
      (∀ i : Fin 2, 0 < p₀.2.1 i ∧ p₀.2.1 i = 1 - p₀.1 i ∧ p₀.2.1 i < εBar) ∧
      q 0 = p₀ ∧ IsNetworkSIRSolFrom A β γ 0 q ∧
      (∀ q', q' 0 = p₀ → IsNetworkSIRSolFrom A β γ 0 q' → EqOn q' q (Ici 0)) ∧
      0 < tStar ∧
      StrictAntiOn (fun t ↦ (q t).1 0) (Ici 0) ∧
      ¬ HasTwoMonotonicityChanges (fun t ↦ (q t).1 0) ∧
      StrictMonoOn (fun t ↦ (q t).2.1 0) (Icc 0 tStar) ∧
      StrictAntiOn (fun t ↦ (q t).2.1 0) (Ici tStar) ∧
      IsUnimodalOnIci (fun t ↦ (q t).2.1 0) ∧
      ¬ HasTwoMonotonicityChanges (fun t ↦ (q t).2.1 0) := by
  let ε : ℝ := min (εBar / 2) (1 / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hεBar) (by norm_num)
  have hε_lt_bar : ε < εBar := (min_le_left _ _).trans_lt (half_lt_self hεBar)
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_right _ _
  let pS : ℝ × ℝ × ℝ := (1 - ε, ε, 0)
  have hpS : pS ∈ sirSimplex := by
    simp only [pS, mem_sirSimplex_iff]; exact ⟨by linarith, hε_pos.le, le_rfl, by ring⟩
  obtain ⟨qS, hqS0, -, hqS_deriv, hqS_sol, -⟩ :=
    existsUnique_sirModifiedSol (f := fun _ ↦ 2) zero_lt_one contDiff_const hpS
  let p₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (fun _ ↦ 1 - ε, fun _ ↦ ε, fun _ ↦ 0)
  have hp₀ : p₀ ∈ networkSIRSimplex (Fin 2) := mem_networkSIRSimplex_iff.mpr fun _ ↦ hpS
  let q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    fun t ↦ (fun _ ↦ (qS t).1, fun _ ↦ (qS t).2.1, fun _ ↦ (qS t).2.2)
  have hq0 : q 0 = p₀ := by simp [q, p₀, hqS0, pS]
  have hq_sol : IsNetworkSIRSolFrom allOnesMatrix 1 1 0 q := by
    rw [isNetworkSIRSolFrom_iff]
    intro t ht
    have hd := hqS_deriv t ht
    have hd1 : HasDerivAt (fun s ↦ (qS s).1) (-2 * (qS t).1 * (qS t).2.1) t :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
        (by simp; ring)
    have hd2 : HasDerivAt (fun s ↦ (qS s).2.1) (2 * (qS t).1 * (qS t).2.1 - (qS t).2.1) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd)).congr_deriv
        (by simp; ring)
    have hd3 : HasDerivAt (fun s ↦ (qS s).2.2) ((qS t).2.1) t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hd)).congr_deriv
        (by simp)
    have hq_d : HasDerivAt q (networkSIRField allOnesMatrix 1 1 (q t)) t := by
      have h1 : HasDerivAt (fun s ↦ (q s).1) (networkSIRField allOnesMatrix 1 1 (q t)).1 t :=
        hasDerivAt_pi.mpr fun i ↦ hd1.congr_deriv (by simp [q]; ring)
      have h2 : HasDerivAt (fun s ↦ (q s).2.1) (networkSIRField allOnesMatrix 1 1 (q t)).2.1 t :=
        hasDerivAt_pi.mpr fun i ↦ hd2.congr_deriv (by simp [q]; ring)
      have h3 : HasDerivAt (fun s ↦ (q s).2.2) (networkSIRField allOnesMatrix 1 1 (q t)).2.2 t :=
        hasDerivAt_pi.mpr fun i ↦ hd3.congr_deriv (by simp [q])
      exact h1.prodMk (h2.prodMk h3)
    exact hq_d.hasDerivWithinAt
  have huniq :
      ∀ q', q' 0 = p₀ → IsNetworkSIRSolFrom allOnesMatrix 1 1 0 q' → EqOn q' q (Ici 0) := by
    obtain ⟨qU, -, -, -, -, hU_uniq⟩ := existsUnique_networkSIRSol (A := allOnesMatrix)
      (fun _ _ ↦ by simp) zero_le_one zero_le_one hp₀
    intro q' hq'0 hq'
    exact (hU_uniq q' hq'0 hq').trans (hU_uniq q hq0 hq_sol).symm
  obtain ⟨tStar, htStar, -, -, hsmono, hsanti, hx_santi, -, -⟩ :=
    sirClassical_peak_of_init (by norm_num : (0 : ℝ) < 2) zero_lt_one (hqS0 ▸ hpS)
      (by rw [hqS0]; exact hε_pos) (by rw [hqS0]; dsimp [pS]; linarith) hqS_sol
  have hy_uni : IsUnimodalOnIci (fun t ↦ (q t).2.1 0) :=
    ⟨tStar, htStar.le, hsmono.monotoneOn, hsanti.antitoneOn⟩
  have hx_not_two : ¬ HasTwoMonotonicityChanges (fun t ↦ (q t).1 0) := fun htwo ↦ by
    obtain ⟨t₁, t₂, -, ht₁, ht₁₂, -, -, h12, -⟩ := hasTwoMonotonicityChanges_iff.mp htwo
    have := hx_santi ht₁.le (ht₁.trans ht₁₂).le ht₁₂
    dsimp [q] at h12; linarith
  exact ⟨allOnesMatrix, 1, 1, p₀, q, tStar, hM, ⟨hβLo, hβHi⟩, ⟨hγLo, hγHi⟩, hp₀,
    fun _ ↦ ⟨hε_pos, by dsimp [p₀]; ring, hε_lt_bar⟩, hq0, hq_sol, huniq, htStar, hx_santi,
    hx_not_two, hsmono, hsanti, hy_uni,
    fun htwo ↦ not_isUnimodalOnIci_of_hasTwoMonotonicityChanges htwo hy_uni⟩

/-- **Open-neighborhood two-node bimodality**: for every `0 < ε₀ < networkEpsBar`, there exist
`0 < βLo < 1 < βHi`, `0 < γLo < 1 < γHi`, an open set `M ⊆ Matrix (Fin 2) (Fin 2) ℝ` of strictly
positive matrices containing `allOnesMatrix`, and radii `δ₁, δ₂ > 0` (with `0 < ε₀ - δ₁`,
`ε₀ + δ₁ < networkEpsBar`, `δ₂ < networkEpsBar`) such that for every `A ∈ M`, `β ∈ Ioo βLo βHi`,
`γ ∈ Ioo γLo γHi`, and every initial state `p₀ ∈ networkSIRSimplex (Fin 2)` with
`p₀.2.1 0 = 1 - p₀.1 0 ∈ Ioo (ε₀ - δ₁) (ε₀ + δ₁)` and `p₀.2.1 1 = 1 - p₀.1 1 ∈ Ico 0 δ₂`, every
forward network SIR solution from `p₀` has bimodal first-node infection curve `y₁(t) = (q t).2.1 0`
(satisfying `HasTwoMonotonicityChanges`, `¬ IsUnimodalOnIci`, and possessing strict interior local
min and max). -/
theorem networkSIR_two_node_open_bimodal {ε₀ : ℝ} (hε₀_pos : 0 < ε₀)
    (hε₀_lt : ε₀ < networkEpsBar) :
    ∃ (βLo βHi γLo γHi : ℝ) (M : Set (Matrix (Fin 2) (Fin 2) ℝ)) (δ₁ δ₂ : ℝ),
      0 < βLo ∧ βLo < 1 ∧ 1 < βHi ∧
      0 < γLo ∧ γLo < 1 ∧ 1 < γHi ∧
      IsOpen M ∧ allOnesMatrix ∈ M ∧ (∀ A ∈ M, ∀ i j, 0 < A i j) ∧
      0 < δ₁ ∧ 0 < δ₂ ∧ 0 < ε₀ - δ₁ ∧ ε₀ + δ₁ < networkEpsBar ∧ δ₂ < networkEpsBar ∧
      ∀ {A : Matrix (Fin 2) (Fin 2) ℝ} {β γ : ℝ}
        {p₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)}
        {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)},
        A ∈ M → β ∈ Ioo βLo βHi → γ ∈ Ioo γLo γHi →
        p₀ ∈ networkSIRSimplex (Fin 2) →
        p₀.2.1 0 = 1 - p₀.1 0 → p₀.2.1 1 = 1 - p₀.1 1 →
        p₀.2.1 0 ∈ Ioo (ε₀ - δ₁) (ε₀ + δ₁) → p₀.2.1 1 ∈ Ico 0 δ₂ →
        q 0 = p₀ → IsNetworkSIRSolFrom A β γ 0 q →
        HasTwoMonotonicityChanges (fun t ↦ (q t).2.1 0) ∧
        ¬ IsUnimodalOnIci (fun t ↦ (q t).2.1 0) ∧
        (∃ tMin tMax : ℝ,
          0 < tMin ∧ tMin < tMax ∧
          IsLocalMin (fun t ↦ (q t).2.1 0) tMin ∧ IsLocalMax (fun t ↦ (q t).2.1 0) tMax ∧
          deriv (fun t ↦ (q t).2.1 0) tMin = 0 ∧ deriv (fun t ↦ (q t).2.1 0) tMax = 0 ∧
          (q tMin).2.1 0 < (q 0).2.1 0 ∧ (q tMin).2.1 0 < (q tMax).2.1 0) := by
  have hε₀_lt1 : ε₀ < 1 := hε₀_lt.trans networkEpsBar_lt_one
  let pStar : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1 - ε₀, 1], ![ε₀, 0], ![0, 0])
  have hpStar : pStar ∈ networkSIRSimplex (Fin 2) := by
    rw [mem_networkSIRSimplex_iff]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [pStar, mem_sirSimplex_iff, Matrix.cons_val_zero]
      exact ⟨by linarith, hε₀_pos.le, le_rfl, by ring⟩
    · simp only [pStar, mem_sirSimplex_iff, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by norm_num, le_rfl, le_rfl, by norm_num⟩
  have hA₀_nn : ∀ i j : Fin 2, 0 ≤ allOnesMatrix i j := fun _ _ ↦ by simp
  obtain ⟨q₀, hq₀0, -, -, hq₀_sol, -⟩ :=
    existsUnique_networkSIRSol hA₀_nn zero_le_one zero_le_one hpStar
  have hbim₀ := networkSIR_two_node_bimodal hε₀_pos hε₀_lt
    (by simp [hq₀0, pStar]) (by simp [hq₀0, pStar]) (by simp [hq₀0, pStar])
    (by simp [hq₀0, pStar]) (by simp [hq₀0, pStar]) (by simp [hq₀0, pStar]) hq₀_sol
  obtain ⟨T, hT_pos, η, hη_pos, hclose_two⟩ :=
    hasTwoMonotonicityChanges_of_close hbim₀.2.2.2.2.1
  obtain ⟨δA, hδA, δβ, hδβ, δγ, hδγ, δp, hδp, hnhds⟩ :=
    exists_nhds_networkSIRSol_close hA₀_nn zero_lt_one zero_lt_one hpStar T hη_pos hq₀0 hq₀_sol
  let rA : ℝ := min δA (1 / 2)
  have hrA : 0 < rA := lt_min hδA (by norm_num)
  let M : Set (Matrix (Fin 2) (Fin 2) ℝ) := (Ioo (1 - rA) (1 + rA)).matrix
  let rβ : ℝ := min δβ (1 / 2)
  have hrβ : 0 < rβ := lt_min hδβ (by norm_num)
  let rγ : ℝ := min δγ (1 / 2)
  have hrγ : 0 < rγ := lt_min hδγ (by norm_num)
  let δ₁ : ℝ := min (min (ε₀ / 2) ((networkEpsBar - ε₀) / 2)) δp
  have hδ₁ : 0 < δ₁ := lt_min (lt_min (half_pos hε₀_pos) (half_pos (by linarith))) hδp
  have hδ₁_le_half : δ₁ ≤ ε₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁_le_gap : δ₁ ≤ (networkEpsBar - ε₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  let δ₂ : ℝ := min (networkEpsBar / 2) δp
  have hδ₂ : 0 < δ₂ := lt_min (half_pos networkEpsBar_pos) hδp
  have hM_open : IsOpen M := isOpen_Ioo.matrix
  have hM_one : allOnesMatrix ∈ M := fun _ _ ↦ ⟨by simp; linarith, by simp; linarith⟩
  have hM_pos : ∀ A ∈ M, ∀ i j, 0 < A i j := fun A hA i j ↦ by
    have h1 := (hA i j).1
    have hrA_le : rA ≤ 1 / 2 := min_le_right _ _
    linarith
  refine ⟨1 - rβ, 1 + rβ, 1 - rγ, 1 + rγ, M, δ₁, δ₂,
    by linarith [min_le_right δβ (1 / 2)], by linarith, by linarith,
    by linarith [min_le_right δγ (1 / 2)], by linarith, by linarith,
    hM_open, hM_one, hM_pos, hδ₁, hδ₂, by linarith, by linarith,
    (min_le_left _ _).trans_lt (half_lt_self networkEpsBar_pos), ?_⟩
  intro A β γ p₀ q hA hβ hγ hp₀ hy0_eq hy1_eq hy0_mem hy1_mem hq0 hq
  have hA_close : ∀ i j : Fin 2, |A i j - allOnesMatrix i j| < δA := fun i j ↦ by
    have hij := hA i j
    simp only [allOnesMatrix_apply]
    exact (abs_lt.mpr ⟨by linarith [hij.1], by linarith [hij.2]⟩).trans_le (min_le_left _ _)
  have hβ_close : |β - 1| < δβ :=
    (abs_lt.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩).trans_le (min_le_left _ _)
  have hγ_close : |γ - 1| < δγ :=
    (abs_lt.mpr ⟨by linarith [hγ.1], by linarith [hγ.2]⟩).trans_le (min_le_left _ _)
  have hp₀_close : dist p₀ pStar < δp := by
    have hpc := mem_networkSIRSimplex_iff.mp hp₀
    have hz0 : p₀.2.2 0 = 0 := by linarith [(hpc 0).2.2.2, hy0_eq]
    have hz1 : p₀.2.2 1 = 0 := by linarith [(hpc 1).2.2.2, hy1_eq]
    have hδ₁_le : δ₁ ≤ δp := min_le_right _ _
    have hδ₂_le : δ₂ ≤ δp := min_le_right _ _
    simp only [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδp, Real.dist_eq]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp only [pStar, Matrix.cons_val_zero]
      exact (abs_lt.mpr ⟨by linarith [hy0_mem.2, hy0_eq],
        by linarith [hy0_mem.1, hy0_eq]⟩).trans_le hδ₁_le
    · simp only [pStar, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (abs_lt.mpr ⟨by linarith [hy1_mem.2, hy1_eq],
        by linarith [hy1_mem.1, hy1_eq]⟩).trans_le hδ₂_le
    · simp only [pStar, Matrix.cons_val_zero]
      exact (abs_lt.mpr ⟨by linarith [hy0_mem.1], by linarith [hy0_mem.2]⟩).trans_le hδ₁_le
    · simp only [pStar, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (abs_lt.mpr ⟨by linarith [hy1_mem.1], by linarith [hy1_mem.2]⟩).trans_le hδ₂_le
    · simp [pStar, hz0, hδp]
    · simp [pStar, hz1, hδp]
  have htraj := hnhds (fun i j ↦ (hM_pos A hA i j).le) hA_close hβ_close hγ_close hp₀ hp₀_close
    hq0 hq
  have hy_close : ∀ t ∈ Icc 0 T, |(q t).2.1 0 - (q₀ t).2.1 0| < η := fun t ht ↦ by
    have hdist := htraj t ht
    have hcoord : dist ((q t).2.1 0) ((q₀ t).2.1 0) ≤ dist (q t) (q₀ t) :=
      (dist_le_pi_dist (q t).2.1 (q₀ t).2.1 0).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    simpa only [Real.dist_eq] using hcoord.trans_lt hdist
  have htwo := hclose_two (fun t ↦ (q t).2.1 0) hy_close
  have hy_cont : ContinuousOn (fun t ↦ (q t).2.1 0) (Ici 0) :=
    ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).comp_continuousOn
      hq.continuousOn
  exact ⟨htwo, not_isUnimodalOnIci_of_hasTwoMonotonicityChanges htwo,
    exists_localMin_localMax_of_hasTwoMonotonicityChanges hy_cont htwo⟩

/-- **Concrete intended-domain witness** instantiating the open-neighborhood two-node bimodality
theorem at `ε₀ = 1 / 10` with a genuinely perturbed strictly positive contact matrix
`A ≠ allOnesMatrix`, perturbed rates `β ≠ 1`, `γ ≠ 1`, and strictly positive initial infections
`0 < y₁(0), y₂(0) < networkEpsBar`. -/
theorem networkSIR_intended_domain_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (β γ : ℝ)
      (p₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ))
      (q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)),
      A ≠ allOnesMatrix ∧ (∀ i j, 0 < A i j) ∧
      0 < β ∧ β ≠ 1 ∧ 0 < γ ∧ γ ≠ 1 ∧
      p₀ ∈ networkSIRSimplex (Fin 2) ∧
      (∀ i : Fin 2, 0 < p₀.2.1 i ∧ p₀.2.1 i = 1 - p₀.1 i ∧ p₀.2.1 i < networkEpsBar) ∧
      q 0 = p₀ ∧ IsNetworkSIRSolFrom A β γ 0 q ∧
      HasTwoMonotonicityChanges (fun t ↦ (q t).2.1 0) ∧
      ¬ IsUnimodalOnIci (fun t ↦ (q t).2.1 0) := by
  obtain ⟨βLo, βHi, γLo, γHi, M, δ₁, δ₂, hβLo_pos, hβLo, hβHi, hγLo_pos, hγLo, hγHi, hM_open,
    hM_one, hM_pos, hδ₁, hδ₂, -, -, hδ₂_lt, hprop⟩ :=
    networkSIR_two_node_open_bimodal (ε₀ := 1 / 10) (by norm_num) tenth_lt_networkEpsBar
  let pert : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 + r else 1
  have hpert_cont : Continuous pert := continuous_matrix fun i j ↦ by
    by_cases h : i = 0 ∧ j = 1
    · simp only [pert, Matrix.of_apply, ite_eq_left h]; exact continuous_const.add continuous_id
    · simp only [pert, Matrix.of_apply, ite_eq_right h]; exact continuous_const
  have hpert0 : pert 0 = allOnesMatrix := by
    ext i j; by_cases h : i = 0 ∧ j = 1 <;> simp [pert, h]
  have hpre_open : IsOpen (pert ⁻¹' M) := hM_open.preimage hpert_cont
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hpre_open 0 (by simpa [hpert0] using hM_one)
  let A : Matrix (Fin 2) (Fin 2) ℝ := pert (r / 2)
  have hA_mem : A ∈ M := hr_ball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos)
  have hA_ne : A ≠ allOnesMatrix := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, pert] at h01
    linarith
  let β : ℝ := (1 + βHi) / 2
  let γ : ℝ := (1 + γHi) / 2
  have hβ_mem : β ∈ Ioo βLo βHi := ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
  have hγ_mem : γ ∈ Ioo γLo γHi := ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
  let y₁₀ : ℝ := 1 / 10
  let y₂₀ : ℝ := δ₂ / 2
  have hy₂₀_pos : 0 < y₂₀ := half_pos hδ₂
  have hy₂₀_lt_bar : y₂₀ < networkEpsBar := (half_lt_self hδ₂).trans hδ₂_lt
  have hy₁₀_lt1 : y₁₀ < 1 := tenth_lt_networkEpsBar.trans networkEpsBar_lt_one
  have hy₂₀_lt1 : y₂₀ < 1 := hy₂₀_lt_bar.trans networkEpsBar_lt_one
  let p₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1 - y₁₀, 1 - y₂₀], ![y₁₀, y₂₀], ![0, 0])
  have hp₀ : p₀ ∈ networkSIRSimplex (Fin 2) := by
    rw [mem_networkSIRSimplex_iff]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [p₀, mem_sirSimplex_iff, Matrix.cons_val_zero]
      exact ⟨by linarith, by norm_num [y₁₀], le_rfl, by ring⟩
    · simp only [p₀, mem_sirSimplex_iff, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by linarith, hy₂₀_pos.le, le_rfl, by ring⟩
  obtain ⟨q, hq0, -, -, hq_sol, -⟩ := existsUnique_networkSIRSol
    (fun i j ↦ (hM_pos A hA_mem i j).le) (hβLo_pos.trans hβ_mem.1).le
    (hγLo_pos.trans hγ_mem.1).le hp₀
  have hres := hprop hA_mem hβ_mem hγ_mem hp₀
    (by simp [p₀]) (by simp [p₀])
    (by simp [p₀, y₁₀, hδ₁])
    (by
      simp only [p₀, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Ico]
      exact ⟨hy₂₀_pos.le, half_lt_self hδ₂⟩)
    hq0 hq_sol
  refine ⟨A, β, γ, p₀, q, hA_ne, hM_pos A hA_mem, hβLo_pos.trans hβ_mem.1, by dsimp [β]; linarith,
    hγLo_pos.trans hγ_mem.1, by dsimp [γ]; linarith, hp₀, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, hq0,
    hq_sol, hres.1, hres.2.1⟩
  · exact ⟨by norm_num [p₀, y₁₀], by simp [p₀], tenth_lt_networkEpsBar⟩
  · exact ⟨by simpa [p₀] using hy₂₀_pos, by simp [p₀], by simpa [p₀] using hy₂₀_lt_bar⟩

end Papers.arxiv_2105_01538
