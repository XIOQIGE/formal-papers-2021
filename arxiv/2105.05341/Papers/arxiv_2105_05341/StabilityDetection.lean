module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Stability Change Point Analysis

This module formalizes Section 4 (Stability Change Point Analysis) of Xiaodong Wang and
Fushing Hsieh, *"An Encoding Approach for Stable Change Point Detection"* (`arXiv:2105.05341v1`),
in Lean with standard Lean axioms:

- **Subsample selection probabilities and aggregate proportion**: per-sequence detection
  probability `selectionProb` (`p^{(j)}(t)`), aggregate selection proportion
  `selectionProportion` (`\Pi^V(t)`), and stability selection set `stabilitySelectedSet`
  (`\mathcal{S}^V_\pi`).
- **Admissive and noisy time windows**: neighborhood sets `admissiveWindowSet` (`\mathcal{A}`)
  and exterior sets `noisyWindowSet` (`\mathcal{N}`) around true change points, together with
  the inclusion `\mathcal{A} \subseteq \mathcal{N}^c` whenever admissive widths do not exceed
  noisy widths (`admissiveWindowSet_subset_compl_noisyWindowSet`).
- **Finite-sample false positive and false negative rate bounds**: exponential tail bounds on the
  expected false positive proportion (`stability_false_positive_rate_le`) and expected false
  negative proportion (`stability_false_negative_rate_le`) via multiplicative Chernoff bounds,
  together with the unified Theorem 3 statement (`stability_error_control`) and shared-parameter
  corollary (`stability_error_control_joint`).
- **Concrete intended-domain witness**: an explicit product-Bernoulli model
  (`exists_stability_detection_witness`) on `Measure.pi` with `V = 2`, `N = 6`, `k = 1`, and
  `\tau^* = 3` satisfying all hypotheses of both error bounds simultaneously.

## Main declarations

- `Papers.arxiv_2105_05341.selectionProb`,
  `Papers.arxiv_2105_05341.selectionProportion`,
  `Papers.arxiv_2105_05341.stabilitySelectedSet`: per-subsample selection probability, aggregate
  selection proportion, and thresholded stability selection set.
- `Papers.arxiv_2105_05341.admissiveWindowSet`,
  `Papers.arxiv_2105_05341.noisyWindowSet`,
  `Papers.arxiv_2105_05341.admissiveWindowSet_subset_compl_noisyWindowSet`: admissive and noisy
  time windows around true change points and their complement inclusion.
- `Papers.arxiv_2105_05341.stability_false_positive_rate_le`: finite-sample upper bound on the
  expected false positive proportion.
- `Papers.arxiv_2105_05341.stability_false_negative_rate_le`: finite-sample upper bound on the
  expected false negative proportion.
- `Papers.arxiv_2105_05341.stability_error_control`: Theorem 3 simultaneous false-positive and
  false-negative expected rate upper bounds over independent `ξ` ranges.
- `Papers.arxiv_2105_05341.stability_error_control_joint`: shared-`ξ` corollary under threshold
  separation `(1 + ξ) * pVN < π₀ < (1 - ξ) * pVA`.
- `Papers.arxiv_2105_05341.exists_stability_detection_witness`: concrete product-Bernoulli
  witness satisfying all hypotheses of both error bounds simultaneously.

## Source correspondence

- `main.tex`, Section 4
  (`\section{Stability Change Point Analysis}`):
  - Eq. (12) (`\Pi^V(t)`): `Papers.arxiv_2105_05341.selectionProportion`.
  - Eq. (13) (`\mathcal{S}^V_\pi`): `Papers.arxiv_2105_05341.stabilitySelectedSet`.
  - Section 4.2 (`\mathcal{A}`, `\mathcal{N}`, and `\mathcal{A} \subset \mathcal{N}^C`):
    `Papers.arxiv_2105_05341.admissiveWindowSet`,
    `Papers.arxiv_2105_05341.noisyWindowSet`,
    `Papers.arxiv_2105_05341.admissiveWindowSet_subset_compl_noisyWindowSet`.
  - Theorem 3, Inequality (14) (`main.tex:410`):
    `Papers.arxiv_2105_05341.stability_false_positive_rate_le`.
  - Theorem 3, Inequality (15) (`main.tex:415`):
    `Papers.arxiv_2105_05341.stability_false_negative_rate_le`.
  - Theorem 3, Inequalities (14)–(15) (`main.tex:406–418`, full independent `ξ` ranges):
    `Papers.arxiv_2105_05341.stability_error_control`.
  - Section 4.2 threshold-separation remark
    (`(1 + ξ) p^V_{\mathcal{N}} < \pi < (1 - ξ) p^V_{\mathcal{A}}`):
    `Papers.arxiv_2105_05341.stability_error_control_joint`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval

namespace Papers.arxiv_2105_05341

/-! ### Aggregate selection proportion and stability selection set -/

section Definitions

/-- Selection probability of time point `t` in the `j`-th subsample sequence. -/
@[nolint defsWithUnderscore, expose]
noncomputable def selectionProb {Ω : Type*} [MeasurableSpace Ω] {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (P : Measure Ω) (j : Fin V) (t : ℕ) : ℝ :=
  P.real {ω | t ∈ S j ω}

/-- Definitional unfolding of `selectionProb`. -/
theorem selectionProb_def {Ω : Type*} [MeasurableSpace Ω] {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (P : Measure Ω) (j : Fin V) (t : ℕ) :
    selectionProb S P j t = P.real {ω | t ∈ S j ω} :=
  rfl

/-- `selectionProb` vanishes under the zero measure. -/
@[simp]
theorem selectionProb_zero {Ω : Type*} [MeasurableSpace Ω] {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (j : Fin V) (t : ℕ) :
    selectionProb S (0 : Measure Ω) j t = 0 := by
  simp [selectionProb_def]

/-- `selectionProb` is nonnegative. -/
theorem selectionProb_nonneg {Ω : Type*} [MeasurableSpace Ω] {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (P : Measure Ω) (j : Fin V) (t : ℕ) :
    0 ≤ selectionProb S P j t :=
  measureReal_nonneg

/-- `selectionProb` is at most `1` under a probability measure. -/
theorem selectionProb_le_one {Ω : Type*} [MeasurableSpace Ω] {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (P : Measure Ω) [IsProbabilityMeasure P] (j : Fin V) (t : ℕ) :
    selectionProb S P j t ≤ 1 :=
  measureReal_le_one

/-- Aggregate selection proportion of time point `t` across `V` subsample change-point sets. -/
@[nolint defsWithUnderscore, expose] noncomputable def selectionProportion {Ω : Type*} {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (t : ℕ) (ω : Ω) : ℝ :=
  (∑ j : Fin V, if t ∈ S j ω then (1 : ℝ) else 0) / (V : ℝ)

/-- Definitional unfolding of `selectionProportion`. -/
theorem selectionProportion_def {Ω : Type*} {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (t : ℕ) (ω : Ω) :
    selectionProportion S t ω = (∑ j : Fin V, if t ∈ S j ω then (1 : ℝ) else 0) / (V : ℝ) :=
  rfl

/-- `selectionProportion` vanishes when `V = 0`. -/
@[simp]
theorem selectionProportion_zero_trials {Ω : Type*}
    (S : Fin 0 → Ω → Finset ℕ) (t : ℕ) (ω : Ω) :
    selectionProportion S t ω = 0 := by
  simp [selectionProportion_def]

/-- `selectionProportion` is nonnegative. -/
theorem selectionProportion_nonneg {Ω : Type*} {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (t : ℕ) (ω : Ω) :
    0 ≤ selectionProportion S t ω := by
  rw [selectionProportion_def]
  positivity

/-- `selectionProportion` is at most `1`. -/
theorem selectionProportion_le_one {Ω : Type*} {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (t : ℕ) (ω : Ω) :
    selectionProportion S t ω ≤ 1 := by
  rw [selectionProportion_def]
  rcases Nat.eq_zero_or_pos V with rfl | hV
  · simp
  · have hsum : (∑ j : Fin V, if t ∈ S j ω then (1 : ℝ) else 0) ≤ (V : ℝ) := by
      calc
        (∑ j : Fin V, if t ∈ S j ω then (1 : ℝ) else 0)
          ≤ ∑ _j : Fin V, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs <;> norm_num
        _ = (V : ℝ) := by simp
    exact (div_le_one (by exact_mod_cast hV)).mpr hsum

/-- Stability selection set of time points in `{1, ..., N}` whose aggregate selection proportion
is at least the threshold `π₀`. -/
@[nolint defsWithUnderscore, expose] noncomputable def stabilitySelectedSet {Ω : Type*} {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (π₀ : ℝ) (N : ℕ) (ω : Ω) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun t ↦ π₀ ≤ selectionProportion S t ω

/-- Definitional unfolding of `stabilitySelectedSet`. -/
theorem stabilitySelectedSet_def {Ω : Type*} {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (π₀ : ℝ) (N : ℕ) (ω : Ω) :
    stabilitySelectedSet S π₀ N ω =
      (Finset.Icc 1 N).filter fun t ↦ π₀ ≤ selectionProportion S t ω :=
  rfl

/-- Membership characterization for `stabilitySelectedSet`. -/
@[simp]
theorem mem_stabilitySelectedSet_iff {Ω : Type*} {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (π₀ : ℝ) (N t : ℕ) (ω : Ω) :
    t ∈ stabilitySelectedSet S π₀ N ω ↔
      (1 ≤ t ∧ t ≤ N) ∧ π₀ ≤ selectionProportion S t ω := by
  simp [stabilitySelectedSet_def]

/-- `stabilitySelectedSet` is a subset of `{1, ..., N}`. -/
theorem stabilitySelectedSet_subset_Icc {Ω : Type*} {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (π₀ : ℝ) (N : ℕ) (ω : Ω) :
    stabilitySelectedSet S π₀ N ω ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

/-- `stabilitySelectedSet` is empty when `N = 0`. -/
@[simp]
theorem stabilitySelectedSet_zero_horizon {Ω : Type*} {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (π₀ : ℝ) (ω : Ω) :
    stabilitySelectedSet S π₀ 0 ω = ∅ := by
  ext t
  simp only [mem_stabilitySelectedSet_iff, Finset.notMem_empty, iff_false, not_and]
  intro h _
  omega

end Definitions

/-! ### Admissive and noisy time-point windows -/

section WindowSets

/-- Admissive set of time points in `{1, ..., N}` lying within open window width `wA i` of at
least one true change point `τStar i`. -/
@[nolint defsWithUnderscore, expose]
def admissiveWindowSet {k : ℕ} (τStar : Fin k → ℕ) (wA : Fin k → ℕ) (N : ℕ) :
    Finset ℕ :=
  (Finset.Icc 1 N).filter fun t ↦ ∃ i : Fin k, τStar i < t + wA i ∧ t < τStar i + wA i

/-- Definitional unfolding of `admissiveWindowSet`. -/
theorem admissiveWindowSet_def {k : ℕ} (τStar : Fin k → ℕ) (wA : Fin k → ℕ) (N : ℕ) :
    admissiveWindowSet τStar wA N =
      (Finset.Icc 1 N).filter fun t ↦ ∃ i : Fin k, τStar i < t + wA i ∧ t < τStar i + wA i :=
  rfl

/-- Membership characterization for `admissiveWindowSet`. -/
@[simp]
theorem mem_admissiveWindowSet_iff {k : ℕ} (τStar : Fin k → ℕ) (wA : Fin k → ℕ) (N t : ℕ) :
    t ∈ admissiveWindowSet τStar wA N ↔
      (1 ≤ t ∧ t ≤ N) ∧ ∃ i : Fin k, τStar i < t + wA i ∧ t < τStar i + wA i := by
  simp [admissiveWindowSet_def]

/-- `admissiveWindowSet` is a subset of `{1, ..., N}`. -/
theorem admissiveWindowSet_subset_Icc {k : ℕ} (τStar : Fin k → ℕ) (wA : Fin k → ℕ) (N : ℕ) :
    admissiveWindowSet τStar wA N ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

/-- `admissiveWindowSet` is empty when `N = 0`. -/
@[simp]
theorem admissiveWindowSet_zero_horizon {k : ℕ} (τStar : Fin k → ℕ) (wA : Fin k → ℕ) :
    admissiveWindowSet τStar wA 0 = ∅ := by
  ext t
  simp only [mem_admissiveWindowSet_iff, Finset.notMem_empty, iff_false, not_and]
  intro h _
  omega

/-- Noisy set of time points in `{1, ..., N}` lying outside the open window width `wN i` around
every true change point `τStar i`. -/
@[nolint defsWithUnderscore, expose]
def noisyWindowSet {k : ℕ} (τStar : Fin k → ℕ) (wN : Fin k → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun t ↦ ∀ i : Fin k, ¬ (τStar i < t + wN i ∧ t < τStar i + wN i)

/-- Definitional unfolding of `noisyWindowSet`. -/
theorem noisyWindowSet_def {k : ℕ} (τStar : Fin k → ℕ) (wN : Fin k → ℕ) (N : ℕ) :
    noisyWindowSet τStar wN N =
      (Finset.Icc 1 N).filter fun t ↦ ∀ i : Fin k, ¬ (τStar i < t + wN i ∧ t < τStar i + wN i) :=
  rfl

/-- Membership characterization for `noisyWindowSet`. -/
@[simp]
theorem mem_noisyWindowSet_iff {k : ℕ} (τStar : Fin k → ℕ) (wN : Fin k → ℕ) (N t : ℕ) :
    t ∈ noisyWindowSet τStar wN N ↔
      (1 ≤ t ∧ t ≤ N) ∧ ∀ i : Fin k, τStar i < t + wN i → τStar i + wN i ≤ t := by
  simp [noisyWindowSet_def]

/-- `noisyWindowSet` is a subset of `{1, ..., N}`. -/
theorem noisyWindowSet_subset_Icc {k : ℕ} (τStar : Fin k → ℕ) (wN : Fin k → ℕ) (N : ℕ) :
    noisyWindowSet τStar wN N ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

/-- `noisyWindowSet` is empty when `N = 0`. -/
@[simp]
theorem noisyWindowSet_zero_horizon {k : ℕ} (τStar : Fin k → ℕ) (wN : Fin k → ℕ) :
    noisyWindowSet τStar wN 0 = ∅ := by
  ext t
  simp only [mem_noisyWindowSet_iff, Finset.notMem_empty, iff_false, not_and]
  intro h _
  omega

/-- When admissive window widths do not exceed noisy window widths (`wA i ≤ wN i`), the admissive
set is contained in the complement of the noisy set. -/
theorem admissiveWindowSet_subset_compl_noisyWindowSet {k : ℕ} (τStar : Fin k → ℕ)
    (wA wN : Fin k → ℕ) (N : ℕ) (hw : ∀ i : Fin k, wA i ≤ wN i) :
    (admissiveWindowSet τStar wA N : Set ℕ) ⊆ (noisyWindowSet τStar wN N : Set ℕ)ᶜ := by
  intro t htA htN
  simp only [Finset.mem_coe, mem_admissiveWindowSet_iff, mem_noisyWindowSet_iff] at htA htN
  rcases htA with ⟨_, i, hlt1, hlt2⟩
  have hi := hw i
  have hle := htN.2 i (by omega)
  omega

/-- When `wA i ≤ wN i`, `admissiveWindowSet` and `noisyWindowSet` are disjoint. -/
theorem disjoint_admissiveWindowSet_noisyWindowSet {k : ℕ} (τStar : Fin k → ℕ)
    (wA wN : Fin k → ℕ) (N : ℕ) (hw : ∀ i : Fin k, wA i ≤ wN i) :
    Disjoint (admissiveWindowSet τStar wA N) (noisyWindowSet τStar wN N) :=
  Finset.disjoint_coe.mp
    (Set.subset_compl_iff_disjoint_right.mp
      (admissiveWindowSet_subset_compl_noisyWindowSet τStar wA wN N hw))

end WindowSets

/-! ### Finite-sample false positive and false negative rate bounds -/

section ErrorControl

private lemma measurable_indicator_mem {Ω : Type*} [MeasurableSpace Ω] {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (hmeas : ∀ j t, MeasurableSet {ω | t ∈ S j ω})
    (j : Fin V) (t : ℕ) :
    Measurable (fun ω ↦ if t ∈ S j ω then (1 : ℝ) else 0) :=
  Measurable.ite (hmeas j t) measurable_const measurable_const

private lemma measurable_selectionProportion {Ω : Type*} [MeasurableSpace Ω] {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (hmeas : ∀ j t, MeasurableSet {ω | t ∈ S j ω}) (t : ℕ) :
    Measurable (selectionProportion S t) := by
  unfold selectionProportion
  exact (Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_indicator_mem S hmeas j t).div_const (V : ℝ)

private lemma integral_indicator_mem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {V : ℕ}
    (S : Fin V → Ω → Finset ℕ) (hmeas : ∀ j t, MeasurableSet {ω | t ∈ S j ω})
    (j : Fin V) (t : ℕ) :
    (∫ ω, (if t ∈ S j ω then (1 : ℝ) else 0) ∂P) = selectionProb S P j t := by
  have hind : (fun ω ↦ if t ∈ S j ω then (1 : ℝ) else 0) =
      {ω | t ∈ S j ω}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp [Set.indicator]
  rw [hind, integral_indicator_const (1 : ℝ) (hmeas j t), smul_eq_mul, mul_one,
    selectionProb_def]

private lemma integral_card_filter_eq_sum_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Finset ℕ) (p : ℕ → Ω → Prop)
    [∀ t ω, Decidable (p t ω)] (hp : ∀ t ∈ s, MeasurableSet {ω | p t ω}) :
    ∫ ω, ((s.filter fun t ↦ p t ω).card : ℝ) ∂P = ∑ t ∈ s, P.real {ω | p t ω} := by
  have hcard : ∀ ω, ((s.filter fun t ↦ p t ω).card : ℝ) =
      ∑ t ∈ s, {ω' | p t ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [Set.indicator]
  simp_rw [hcard]
  have hint : ∀ t ∈ s, Integrable ({ω | p t ω}.indicator (fun _ ↦ (1 : ℝ))) P := fun t ht ↦
    (integrable_const (1 : ℝ)).indicator (hp t ht)
  rw [integral_finsetSum s hint]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [integral_indicator_const (1 : ℝ) (hp t ht), smul_eq_mul, mul_one]

/-- Finite-sample upper bound on the expected false positive rate of stability change-point
selection over a nonempty noisy set `𝒩 ⊆ {1, ..., N}` with constant average subsample selection
probability `pVN`, deviation parameter `ξ > 0`, and selection threshold
`(1 + ξ) * pVN < π₀ < 1`. -/
theorem stability_false_positive_rate_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V N : ℕ) (hV : 0 < V)
    (S : Fin V → Ω → Finset ℕ) (hmeas : ∀ j t, MeasurableSet {ω | t ∈ S j ω})
    (hindep : ∀ t, ProbabilityTheory.iIndepFun
      (fun j : Fin V ↦ fun ω ↦ if t ∈ S j ω then (1 : ℝ) else 0) P)
    (𝒩 : Finset ℕ) (h𝒩_ne : 𝒩.Nonempty) (h𝒩_sub : 𝒩 ⊆ Finset.Icc 1 N)
    (pVN : ℝ)
    (hpVN : ∀ t ∈ 𝒩, (∑ j : Fin V, selectionProb S P j t) / V = pVN)
    (ξ π₀ : ℝ) (hξ0 : 0 < ξ) (hπ1 : π₀ < 1) (hπ_gt : (1 + ξ) * pVN < π₀) :
    (∫ ω, ((stabilitySelectedSet S π₀ N ω ∩ 𝒩).card : ℝ) ∂P) / (𝒩.card : ℝ) ≤
      (1 - (1 + ξ) * pVN) / (π₀ - (1 + ξ) * pVN) *
        Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVN) := by
  classical
  have hV_pos : (0 : ℝ) < V := by exact_mod_cast hV
  have hpVN_nn : 0 ≤ pVN := by
    rcases h𝒩_ne with ⟨t₀, ht₀⟩
    rw [← hpVN t₀ ht₀]
    exact div_nonneg (Finset.sum_nonneg fun j _ ↦ selectionProb_nonneg S P j t₀) hV_pos.le
  set C : ℝ := (1 - (1 + ξ) * pVN) / (π₀ - (1 + ξ) * pVN) *
    Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVN)
  have hpt : ∀ t ∈ 𝒩, P.real {ω | π₀ ≤ selectionProportion S t ω} ≤ C := by
    intro t ht
    rcases eq_or_lt_of_le hpVN_nn with hpVN_zero | _hpVN_pos
    · have hsum_zero : ∑ j : Fin V, selectionProb S P j t = 0 := by
        have h := hpVN t ht
        rw [← hpVN_zero, div_eq_zero_iff] at h
        exact h.resolve_right hV_pos.ne'
      have hj_zero : ∀ j : Fin V, P.real {ω | t ∈ S j ω} = 0 := by
        intro j
        have hle : selectionProb S P j t ≤ ∑ j' : Fin V, selectionProb S P j' t :=
          Finset.single_le_sum (fun j' _ ↦ selectionProb_nonneg S P j' t) (Finset.mem_univ j)
        rw [hsum_zero] at hle
        exact le_antisymm hle (selectionProb_nonneg S P j t)
      have hπ0 : 0 < π₀ := by nlinarith
      have hsub : {ω | π₀ ≤ selectionProportion S t ω} ⊆ ⋃ j : Fin V, {ω | t ∈ S j ω} := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
        have hprop0 : selectionProportion S t ω = 0 := by
          rw [selectionProportion_def,
            Finset.sum_eq_zero (fun j _ ↦ by simp [hnot j]), zero_div]
        rw [Set.mem_ofPred_eq, hprop0] at hω
        linarith
      have hp_zero : P.real {ω | π₀ ≤ selectionProportion S t ω} = 0 := by
        refine le_antisymm ?_ measureReal_nonneg
        calc
          P.real {ω | π₀ ≤ selectionProportion S t ω}
            ≤ P.real (⋃ j ∈ (Finset.univ : Finset (Fin V)), {ω | t ∈ S j ω}) :=
              measureReal_mono (by simpa using hsub) (measure_ne_top P _)
          _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin V)), P.real {ω | t ∈ S j ω} :=
              measureReal_biUnion_finset_le _ _
          _ = 0 := by simp [hj_zero]
      rw [hp_zero]
      dsimp only [C]
      refine mul_nonneg (div_nonneg ?_ (sub_pos.mpr hπ_gt).le) (Real.exp_pos _).le
      linarith
    · let X : Fin V → Ω → ℝ := fun j ω ↦ if t ∈ S j ω then (1 : ℝ) else 0
      have hX_meas : ∀ j ∈ (Finset.univ : Finset (Fin V)), AEMeasurable (X j) P :=
        fun j _ ↦ (measurable_indicator_mem S hmeas j t).aemeasurable
      have hX_01 : ∀ j ∈ (Finset.univ : Finset (Fin V)), ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1 :=
        fun j _ ↦ ae_of_all P fun ω ↦ by
          dsimp only [X]
          split_ifs <;> norm_num
      have hmean_sum : (∑ j ∈ Finset.univ, P[X j]) = (V : ℝ) * pVN := by
        have hsub : (∑ j : Fin V, P[X j]) = ∑ j : Fin V, selectionProb S P j t :=
          Finset.sum_congr rfl fun j _ ↦ integral_indicator_mem P S hmeas j t
        rw [hsub]
        exact (div_eq_iff hV_pos.ne').mp (hpVN t ht) |>.trans (mul_comm _ _)
      have hchernoff := (hindep t).measureReal_sum_ge_one_add_mul_le_exp
        (s := Finset.univ) hX_meas hX_01 hξ0.le
      rw [hmean_sum] at hchernoff
      have hevent_eq : {ω | (1 + ξ) * ((V : ℝ) * pVN) ≤ ∑ j ∈ Finset.univ, X j ω} =
          {ω | (1 + ξ) * pVN ≤ selectionProportion S t ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, selectionProportion_def]
        rw [le_div_iff₀ hV_pos]
        have hmul : (1 + ξ) * pVN * (V : ℝ) = (1 + ξ) * ((V : ℝ) * pVN) := by ring
        rw [hmul]
      rw [hevent_eq] at hchernoff
      have hexp_le : Real.exp (-((V : ℝ) * pVN) * ξ ^ 2 / (2 + 2 * ξ / 3)) ≤
          Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVN) := by
        refine Real.exp_le_exp.mpr ?_
        have hden1 : 0 < 2 + 2 * ξ / 3 := by positivity
        have hden2 : 0 < ξ + 2 := by positivity
        have hden_le : 2 + 2 * ξ / 3 ≤ ξ + 2 := by linarith
        have hnum_nn : 0 ≤ ξ ^ 2 * (V : ℝ) * pVN := by positivity
        have hdiv : ξ ^ 2 * (V : ℝ) * pVN / (ξ + 2) ≤
            ξ ^ 2 * (V : ℝ) * pVN / (2 + 2 * ξ / 3) :=
          div_le_div_of_nonneg_left hnum_nn hden1 hden_le
        have h1 : -((V : ℝ) * pVN) * ξ ^ 2 / (2 + 2 * ξ / 3) =
            -(ξ ^ 2 * (V : ℝ) * pVN / (2 + 2 * ξ / 3)) := by ring
        have h2 : - (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVN =
            -(ξ ^ 2 * (V : ℝ) * pVN / (ξ + 2)) := by ring
        linarith
      have hsub_set : {ω | π₀ ≤ selectionProportion S t ω} ⊆
          {ω | (1 + ξ) * pVN ≤ selectionProportion S t ω} :=
        fun _ hω ↦ hπ_gt.le.trans hω
      have hmono : P.real {ω | π₀ ≤ selectionProportion S t ω} ≤
          P.real {ω | (1 + ξ) * pVN ≤ selectionProportion S t ω} :=
        measureReal_mono hsub_set
      have hcoeff_ge : 1 ≤ (1 - (1 + ξ) * pVN) / (π₀ - (1 + ξ) * pVN) := by
        rw [le_div_iff₀ (sub_pos.mpr hπ_gt)]
        linarith
      have htail_le : P.real {ω | π₀ ≤ selectionProportion S t ω} ≤
          Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVN) :=
        hmono.trans (hchernoff.trans hexp_le)
      calc
        P.real {ω | π₀ ≤ selectionProportion S t ω}
          = 1 * P.real {ω | π₀ ≤ selectionProportion S t ω} := (one_mul _).symm
        _ ≤ (1 - (1 + ξ) * pVN) / (π₀ - (1 + ξ) * pVN) *
            P.real {ω | π₀ ≤ selectionProportion S t ω} :=
          mul_le_mul_of_nonneg_right hcoeff_ge measureReal_nonneg
        _ ≤ (1 - (1 + ξ) * pVN) / (π₀ - (1 + ξ) * pVN) *
            Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVN) :=
          mul_le_mul_of_nonneg_left htail_le (by linarith)
  have hinter_eq : ∀ ω, stabilitySelectedSet S π₀ N ω ∩ 𝒩 =
      𝒩.filter fun t ↦ π₀ ≤ selectionProportion S t ω := fun ω ↦ by
    ext t
    simp only [Finset.mem_inter, mem_stabilitySelectedSet_iff, Finset.mem_filter]
    exact ⟨fun ⟨⟨_, hπ⟩, ht⟩ ↦ ⟨ht, hπ⟩, fun ⟨ht, hπ⟩ ↦ ⟨⟨Finset.mem_Icc.mp (h𝒩_sub ht), hπ⟩, ht⟩⟩
  simp_rw [hinter_eq]
  rw [integral_card_filter_eq_sum_measureReal P 𝒩 (fun t ω ↦ π₀ ≤ selectionProportion S t ω)
    fun t _ ↦ measurableSet_Ici.preimage (measurable_selectionProportion S hmeas t)]
  have h𝒩_pos : (0 : ℝ) < (𝒩.card : ℝ) := by exact_mod_cast h𝒩_ne.card_pos
  rw [div_le_iff₀ h𝒩_pos]
  calc
    ∑ t ∈ 𝒩, P.real {ω | π₀ ≤ selectionProportion S t ω}
      ≤ ∑ _t ∈ 𝒩, C := Finset.sum_le_sum hpt
    _ = C * (𝒩.card : ℝ) := by simp [mul_comm]

/-- Finite-sample upper bound on the expected false negative rate of stability change-point
selection over a nonempty admissive set `𝒜 ⊆ {1, ..., N}` with constant average subsample
selection probability `pVA`, deviation parameter `0 < ξ < 1`, and selection threshold
`0 < π₀ < (1 - ξ) * pVA` (which automatically implies `π₀ < 1`). -/
theorem stability_false_negative_rate_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V N : ℕ) (hV : 0 < V)
    (S : Fin V → Ω → Finset ℕ) (hmeas : ∀ j t, MeasurableSet {ω | t ∈ S j ω})
    (hindep : ∀ t, ProbabilityTheory.iIndepFun
      (fun j : Fin V ↦ fun ω ↦ if t ∈ S j ω then (1 : ℝ) else 0) P)
    (𝒜 : Finset ℕ) (h𝒜_ne : 𝒜.Nonempty) (h𝒜_sub : 𝒜 ⊆ Finset.Icc 1 N)
    (pVA : ℝ) (hpVA : ∀ t ∈ 𝒜, (∑ j : Fin V, selectionProb S P j t) / V = pVA)
    (ξ π₀ : ℝ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hπ0 : 0 < π₀) (hπ_lt : π₀ < (1 - ξ) * pVA) :
    (∫ ω, (((𝒜 \ stabilitySelectedSet S π₀ N ω).card : ℝ)) ∂P) / (𝒜.card : ℝ) ≤
      ((1 - ξ) * pVA) / ((1 - ξ) * pVA - π₀) *
        Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVA) := by
  classical
  have hV_pos : (0 : ℝ) < V := by exact_mod_cast hV
  have hpVA_pos : 0 < pVA :=
    pos_of_mul_pos_right (hπ0.trans hπ_lt) (sub_nonneg.mpr hξ1.le)
  set C : ℝ := ((1 - ξ) * pVA) / ((1 - ξ) * pVA - π₀) *
    Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVA)
  have hpt : ∀ t ∈ 𝒜, P.real {ω | selectionProportion S t ω < π₀} ≤ C := by
    intro t ht
    let X : Fin V → Ω → ℝ := fun j ω ↦ if t ∈ S j ω then (1 : ℝ) else 0
    have hX_meas : ∀ j ∈ (Finset.univ : Finset (Fin V)), AEMeasurable (X j) P :=
      fun j _ ↦ (measurable_indicator_mem S hmeas j t).aemeasurable
    have hX_01 : ∀ j ∈ (Finset.univ : Finset (Fin V)), ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1 :=
      fun j _ ↦ ae_of_all P fun ω ↦ by
        dsimp only [X]
        split_ifs <;> norm_num
    have hmean_sum : (∑ j ∈ Finset.univ, P[X j]) = (V : ℝ) * pVA := by
      have hsub : (∑ j : Fin V, P[X j]) = ∑ j : Fin V, selectionProb S P j t :=
        Finset.sum_congr rfl fun j _ ↦ integral_indicator_mem P S hmeas j t
      rw [hsub]
      exact (div_eq_iff hV_pos.ne').mp (hpVA t ht) |>.trans (mul_comm _ _)
    have hchernoff := (hindep t).measureReal_sum_le_one_sub_mul_le_exp
      (s := Finset.univ) hX_meas hX_01 hξ0.le
    rw [hmean_sum] at hchernoff
    have hevent_eq : {ω | ∑ j ∈ Finset.univ, X j ω ≤ (1 - ξ) * ((V : ℝ) * pVA)} =
        {ω | selectionProportion S t ω ≤ (1 - ξ) * pVA} := by
      ext ω
      simp only [Set.mem_ofPred_eq, selectionProportion_def]
      rw [div_le_iff₀ hV_pos]
      have hmul : (1 - ξ) * pVA * (V : ℝ) = (1 - ξ) * ((V : ℝ) * pVA) := by ring
      rw [hmul]
    rw [hevent_eq] at hchernoff
    have hexp_le : Real.exp (-((V : ℝ) * pVA) * ξ ^ 2 / 2) ≤
        Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVA) := by
      refine Real.exp_le_exp.mpr ?_
      have hden1 : (0 : ℝ) < 2 := by norm_num
      have hden2 : 0 < ξ + 2 := by positivity
      have hden_le : 2 ≤ ξ + 2 := by linarith
      have hnum_nn : 0 ≤ ξ ^ 2 * (V : ℝ) * pVA := by positivity
      have hdiv : ξ ^ 2 * (V : ℝ) * pVA / (ξ + 2) ≤ ξ ^ 2 * (V : ℝ) * pVA / 2 :=
        div_le_div_of_nonneg_left hnum_nn hden1 hden_le
      have h1 : -((V : ℝ) * pVA) * ξ ^ 2 / 2 = -(ξ ^ 2 * (V : ℝ) * pVA / 2) := by ring
      have h2 : - (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVA =
          -(ξ ^ 2 * (V : ℝ) * pVA / (ξ + 2)) := by ring
      linarith
    have hsub_set : {ω | selectionProportion S t ω < π₀} ⊆
        {ω | selectionProportion S t ω ≤ (1 - ξ) * pVA} :=
      fun _ hω ↦ (hω.trans hπ_lt).le
    have hmono : P.real {ω | selectionProportion S t ω < π₀} ≤
        P.real {ω | selectionProportion S t ω ≤ (1 - ξ) * pVA} :=
      measureReal_mono hsub_set
    have hcoeff_ge : 1 ≤ ((1 - ξ) * pVA) / ((1 - ξ) * pVA - π₀) := by
      rw [le_div_iff₀ (sub_pos.mpr hπ_lt)]
      linarith
    have htail_le : P.real {ω | selectionProportion S t ω < π₀} ≤
        Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVA) :=
      hmono.trans (hchernoff.trans hexp_le)
    calc
      P.real {ω | selectionProportion S t ω < π₀}
        = 1 * P.real {ω | selectionProportion S t ω < π₀} := (one_mul _).symm
      _ ≤ ((1 - ξ) * pVA) / ((1 - ξ) * pVA - π₀) *
          P.real {ω | selectionProportion S t ω < π₀} :=
        mul_le_mul_of_nonneg_right hcoeff_ge measureReal_nonneg
      _ ≤ ((1 - ξ) * pVA) / ((1 - ξ) * pVA - π₀) *
          Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVA) :=
        mul_le_mul_of_nonneg_left htail_le (by linarith)
  have hsdiff_eq : ∀ ω, 𝒜 \ stabilitySelectedSet S π₀ N ω =
      𝒜.filter fun t ↦ selectionProportion S t ω < π₀ := fun ω ↦ by
    ext t
    simp only [Finset.mem_sdiff, mem_stabilitySelectedSet_iff, Finset.mem_filter]
    refine ⟨fun ⟨ht, hnot⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, hlt⟩ ↦ ⟨ht, fun ⟨_, hπ⟩ ↦ by linarith⟩⟩
    by_contra hle
    exact hnot ⟨Finset.mem_Icc.mp (h𝒜_sub ht), not_lt.mp hle⟩
  simp_rw [hsdiff_eq]
  rw [integral_card_filter_eq_sum_measureReal P 𝒜 (fun t ω ↦ selectionProportion S t ω < π₀)
    fun t _ ↦ measurableSet_Iio.preimage (measurable_selectionProportion S hmeas t)]
  have h𝒜_pos : (0 : ℝ) < (𝒜.card : ℝ) := by exact_mod_cast h𝒜_ne.card_pos
  rw [div_le_iff₀ h𝒜_pos]
  calc
    ∑ t ∈ 𝒜, P.real {ω | selectionProportion S t ω < π₀}
      ≤ ∑ _t ∈ 𝒜, C := Finset.sum_le_sum hpt
    _ = C * (𝒜.card : ℝ) := by simp [mul_comm]

/-- Simultaneous finite-sample upper bounds on the expected false positive and false negative
proportions of stability change-point selection over independent deviation parameters `ξ` for any
selection threshold `π₀ ∈ (0, 1)`. -/
theorem stability_error_control {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V N : ℕ) (hV : 0 < V)
    (S : Fin V → Ω → Finset ℕ) (hmeas : ∀ j t, MeasurableSet {ω | t ∈ S j ω})
    (hindep : ∀ t, ProbabilityTheory.iIndepFun
      (fun j : Fin V ↦ fun ω ↦ if t ∈ S j ω then (1 : ℝ) else 0) P)
    (𝒜 : Finset ℕ) (h𝒜_ne : 𝒜.Nonempty) (h𝒜_sub : 𝒜 ⊆ Finset.Icc 1 N)
    (𝒩 : Finset ℕ) (h𝒩_ne : 𝒩.Nonempty) (h𝒩_sub : 𝒩 ⊆ Finset.Icc 1 N)
    (pVN : ℝ)
    (hpVN : ∀ t ∈ 𝒩, (∑ j : Fin V, selectionProb S P j t) / V = pVN)
    (pVA : ℝ) (hpVA : ∀ t ∈ 𝒜, (∑ j : Fin V, selectionProb S P j t) / V = pVA)
    (π₀ : ℝ) (hπ0 : 0 < π₀) (hπ1 : π₀ < 1) :
    (∀ ξ : ℝ, 0 < ξ → ξ < 1 / pVN - 1 → (1 + ξ) * pVN < π₀ →
      (∫ ω, ((stabilitySelectedSet S π₀ N ω ∩ 𝒩).card : ℝ) ∂P) / (𝒩.card : ℝ) ≤
        (1 - (1 + ξ) * pVN) / (π₀ - (1 + ξ) * pVN) *
          Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVN)) ∧
    (∀ ξ : ℝ, 0 < ξ → ξ < 1 → π₀ < (1 - ξ) * pVA →
      (∫ ω, (((𝒜 \ stabilitySelectedSet S π₀ N ω).card : ℝ)) ∂P) / (𝒜.card : ℝ) ≤
        ((1 - ξ) * pVA) / ((1 - ξ) * pVA - π₀) *
          Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVA)) :=
  ⟨fun ξ hξ0 _ hπ_gt ↦
    stability_false_positive_rate_le P V N hV S hmeas hindep 𝒩 h𝒩_ne h𝒩_sub
      pVN hpVN ξ π₀ hξ0 hπ1 hπ_gt,
   fun ξ hξ0 hξ1 hπ_lt ↦
    stability_false_negative_rate_le P V N hV S hmeas hindep 𝒜 h𝒜_ne h𝒜_sub
      pVA hpVA ξ π₀ hξ0 hξ1 hπ0 hπ_lt⟩

/-- Joint finite-sample upper bounds on the expected false positive and false negative proportions
of stability change-point selection under simultaneous threshold separation
`(1 + ξ) * pVN < π₀ < (1 - ξ) * pVA` for a shared deviation parameter `0 < ξ < 1`. -/
theorem stability_error_control_joint {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V N : ℕ) (hV : 0 < V)
    (S : Fin V → Ω → Finset ℕ) (hmeas : ∀ j t, MeasurableSet {ω | t ∈ S j ω})
    (hindep : ∀ t, ProbabilityTheory.iIndepFun
      (fun j : Fin V ↦ fun ω ↦ if t ∈ S j ω then (1 : ℝ) else 0) P)
    (𝒜 : Finset ℕ) (h𝒜_ne : 𝒜.Nonempty) (h𝒜_sub : 𝒜 ⊆ Finset.Icc 1 N)
    (𝒩 : Finset ℕ) (h𝒩_ne : 𝒩.Nonempty) (h𝒩_sub : 𝒩 ⊆ Finset.Icc 1 N)
    (pVN : ℝ)
    (hpVN : ∀ t ∈ 𝒩, (∑ j : Fin V, selectionProb S P j t) / V = pVN)
    (pVA : ℝ) (hpVA : ∀ t ∈ 𝒜, (∑ j : Fin V, selectionProb S P j t) / V = pVA)
    (ξ π₀ : ℝ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hπ_gt : (1 + ξ) * pVN < π₀) (hπ_lt : π₀ < (1 - ξ) * pVA) :
    (∫ ω, ((stabilitySelectedSet S π₀ N ω ∩ 𝒩).card : ℝ) ∂P) / (𝒩.card : ℝ) ≤
      (1 - (1 + ξ) * pVN) / (π₀ - (1 + ξ) * pVN) *
        Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVN) ∧
    (∫ ω, (((𝒜 \ stabilitySelectedSet S π₀ N ω).card : ℝ)) ∂P) / (𝒜.card : ℝ) ≤
      ((1 - ξ) * pVA) / ((1 - ξ) * pVA - π₀) *
        Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVA) := by
  have hpVN_nn : 0 ≤ pVN := by
    rcases h𝒩_ne with ⟨t₀, ht₀⟩
    have hV_pos : (0 : ℝ) < V := by exact_mod_cast hV
    rw [← hpVN t₀ ht₀]
    exact div_nonneg (Finset.sum_nonneg fun j _ ↦ selectionProb_nonneg S P j t₀) hV_pos.le
  have hπ0 : 0 < π₀ := by nlinarith
  have hpVA_le : pVA ≤ 1 := by
    rcases h𝒜_ne with ⟨t₀, ht₀⟩
    have hV_pos : (0 : ℝ) < V := by exact_mod_cast hV
    have hsum : (∑ j : Fin V, selectionProb S P j t₀) ≤ (V : ℝ) := by
      calc
        (∑ j : Fin V, selectionProb S P j t₀)
          ≤ ∑ _j : Fin V, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ selectionProb_le_one S P j t₀
        _ = (V : ℝ) := by simp
    rw [← hpVA t₀ ht₀, div_le_one hV_pos]
    exact hsum
  have hπ1 : π₀ < 1 := by nlinarith
  exact ⟨stability_false_positive_rate_le P V N hV S hmeas hindep 𝒩 h𝒩_ne h𝒩_sub
      pVN hpVN ξ π₀ hξ0 hπ1 hπ_gt,
    stability_false_negative_rate_le P V N hV S hmeas hindep 𝒜 h𝒜_ne h𝒜_sub
      pVA hpVA ξ π₀ hξ0 hξ1 hπ0 hπ_lt⟩

end ErrorControl

/-! ### Concrete product-Bernoulli intended-domain witness -/

section Witness

private noncomputable def witnessSeqMeasure (q : Fin 6 → unitInterval) : Measure (Fin 6 → ℕ) :=
  Measure.pi fun s : Fin 6 ↦ Ber((1 : ℕ), 0, q s)

private lemma isProbabilityMeasure_witnessSeqMeasure (q : Fin 6 → unitInterval) :
    IsProbabilityMeasure (witnessSeqMeasure q) := by
  dsimp only [witnessSeqMeasure]
  infer_instance

private def witnessSeqSelected (x : Fin 6 → ℕ) : Finset ℕ :=
  ((Finset.univ : Finset (Fin 6)).filter fun s ↦ x s = 1).image fun s ↦ s.val + 1

private lemma mem_witnessSeqSelected_succ (x : Fin 6 → ℕ) (s : Fin 6) :
    s.val + 1 ∈ witnessSeqSelected x ↔ x s = 1 := by
  simp only [witnessSeqSelected, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨s', hs', hval⟩ ↦ ?_, fun hs ↦ ⟨s, hs, rfl⟩⟩
  have heq : s' = s := Fin.ext (by omega)
  rwa [heq] at hs'

private lemma measurableSet_witnessSeqSelected (t : ℕ) :
    MeasurableSet {x : Fin 6 → ℕ | t ∈ witnessSeqSelected x} := by
  by_cases h : ∃ s : Fin 6, s.val + 1 = t
  · rcases h with ⟨s, rfl⟩
    have heq : {x : Fin 6 → ℕ | s.val + 1 ∈ witnessSeqSelected x} = {x : Fin 6 → ℕ | x s = 1} := by
      ext x
      exact mem_witnessSeqSelected_succ x s
    rw [heq]
    exact (measurable_pi_apply s) (measurableSet_singleton 1)
  · have heq : {x : Fin 6 → ℕ | t ∈ witnessSeqSelected x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, witnessSeqSelected,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro s _ hs
      exact h ⟨s, hs⟩
    rw [heq]
    exact MeasurableSet.empty

/-- Concrete intended-domain witness on a product-Bernoulli space (`Measure.pi`) with `V = 2`,
`N = 6`, `k = 1`, and true change point `τ* = 3`, simultaneously satisfying all hypotheses and
conclusions of both the false positive and false negative finite-sample rate bounds. -/
theorem exists_stability_detection_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (V N k : ℕ) (τStar wA wN : Fin k → ℕ)
      (S : Fin V → Ω → Finset ℕ) (pVN pVA ξ π₀ : ℝ),
      Nontrivial Ω ∧ 0 < V ∧ (∀ i : Fin k, wA i ≤ wN i) ∧
      (∀ j t, MeasurableSet {ω | t ∈ S j ω}) ∧
      (∀ t, ProbabilityTheory.iIndepFun
        (fun j : Fin V ↦ fun ω ↦ if t ∈ S j ω then (1 : ℝ) else 0) P) ∧
      (admissiveWindowSet τStar wA N).Nonempty ∧
      (noisyWindowSet τStar wN N).Nonempty ∧
      (admissiveWindowSet τStar wA N : Set ℕ) ⊆ (noisyWindowSet τStar wN N : Set ℕ)ᶜ ∧
      0 < pVN ∧ pVN < pVA ∧
      (∀ t ∈ noisyWindowSet τStar wN N, (∑ j : Fin V, selectionProb S P j t) / V = pVN) ∧
      (∀ t ∈ admissiveWindowSet τStar wA N, (∑ j : Fin V, selectionProb S P j t) / V = pVA) ∧
      0 < ξ ∧ ξ < 1 / pVN - 1 ∧ ξ < 1 ∧
      0 < π₀ ∧ π₀ < 1 ∧ (1 + ξ) * pVN < π₀ ∧ π₀ < (1 - ξ) * pVA ∧
      (∫ ω, ((stabilitySelectedSet S π₀ N ω ∩ noisyWindowSet τStar wN N).card : ℝ) ∂P) /
        ((noisyWindowSet τStar wN N).card : ℝ) ≤
        (1 - (1 + ξ) * pVN) / (π₀ - (1 + ξ) * pVN) *
          Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVN) ∧
      (∫ ω, (((admissiveWindowSet τStar wA N \ stabilitySelectedSet S π₀ N ω).card : ℝ)) ∂P) /
        ((admissiveWindowSet τStar wA N).card : ℝ) ≤
        ((1 - ξ) * pVA) / ((1 - ξ) * pVA - π₀) *
          Real.exp (- (ξ ^ 2 * (V : ℝ) / (ξ + 2)) * pVA) := by
  let uN : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
  let uA : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
  let q : Fin 6 → unitInterval := fun s ↦ if s.val + 1 = 3 then uA else uN
  let P₀ : Measure (Fin 6 → ℕ) := witnessSeqMeasure q
  have hP₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_witnessSeqMeasure q
  let Ω : Type := Fin 2 → (Fin 6 → ℕ)
  let P : Measure Ω := Measure.pi fun _ : Fin 2 ↦ P₀
  have hP : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  let τStar : Fin 1 → ℕ := fun _ ↦ 3
  let wA : Fin 1 → ℕ := fun _ ↦ 1
  let wN : Fin 1 → ℕ := fun _ ↦ 2
  let S : Fin 2 → Ω → Finset ℕ := fun j ω ↦ witnessSeqSelected (ω j)
  have hmeas : ∀ j t, MeasurableSet {ω : Ω | t ∈ S j ω} := by
    intro j t
    change MeasurableSet ((fun ω : Ω ↦ ω j) ⁻¹' {x : Fin 6 → ℕ | t ∈ witnessSeqSelected x})
    exact measurable_pi_apply j (measurableSet_witnessSeqSelected t)
  have hindep : ∀ t, ProbabilityTheory.iIndepFun
      (fun j : Fin 2 ↦ fun ω : Ω ↦ if t ∈ S j ω then (1 : ℝ) else 0) P := fun t ↦
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ P₀)
      (X := fun _ : Fin 2 ↦ fun x : Fin 6 → ℕ ↦ if t ∈ witnessSeqSelected x then (1 : ℝ) else 0)
      fun _ ↦ (Measurable.ite (measurableSet_witnessSeqSelected t)
        measurable_const measurable_const).aemeasurable
  have hprob_succ : ∀ (j : Fin 2) (s : Fin 6), selectionProb S P j (s.val + 1) = (q s : ℝ) := by
    intro j s
    rw [selectionProb_def]
    have heq : {ω : Ω | s.val + 1 ∈ S j ω} = {ω : Ω | ω j s = 1} := by
      ext ω
      exact mem_witnessSeqSelected_succ (ω j) s
    rw [heq]
    have hmp1 : MeasurePreserving (fun ω : Ω ↦ ω j) P P₀ :=
      measurePreserving_eval (fun _ : Fin 2 ↦ P₀) j
    have hmp2 : MeasurePreserving (fun x : Fin 6 → ℕ ↦ x s) P₀ Ber((1 : ℕ), 0, q s) :=
      measurePreserving_eval (fun s : Fin 6 ↦ Ber((1 : ℕ), 0, q s)) s
    exact ProbabilityTheory.measureReal_eq_one_of_hasLaw_bernoulliMeasure (hmp2.comp hmp1).hasLaw
  have h𝒜_ne : (admissiveWindowSet τStar wA 6).Nonempty := ⟨3, by simp [τStar, wA]⟩
  have h𝒩_ne : (noisyWindowSet τStar wN 6).Nonempty := ⟨1, by simp [τStar, wN]⟩
  have hw : ∀ i : Fin 1, wA i ≤ wN i := fun _ ↦ by norm_num [wA, wN]
  have hcomp : (admissiveWindowSet τStar wA 6 : Set ℕ) ⊆
      (noisyWindowSet τStar wN 6 : Set ℕ)ᶜ :=
    admissiveWindowSet_subset_compl_noisyWindowSet τStar wA wN 6 hw
  have hpVN : ∀ t ∈ noisyWindowSet τStar wN 6,
      (∑ j : Fin 2, selectionProb S P j t) / 2 = (1 / 10 : ℝ) := by
    intro t ht
    rw [mem_noisyWindowSet_iff] at ht
    rcases ht with ⟨⟨ht1, ht6⟩, hnot⟩
    have hnot3 : t ≠ 3 := by
      intro h3
      have hlt := hnot 0 (by dsimp [τStar, wN]; omega)
      dsimp [τStar, wN] at hlt
      omega
    let s : Fin 6 := ⟨t - 1, by omega⟩
    have hs_val : s.val + 1 = t := by dsimp [s]; omega
    have hq_val : (q s : ℝ) = 1 / 10 := by
      dsimp only [q]
      split_ifs with h3
      · exact False.elim (hnot3 (hs_val ▸ h3))
      · rfl
    rw [Fin.sum_univ_two, ← hs_val, hprob_succ 0 s, hprob_succ 1 s, hq_val]
    norm_num
  have hpVA : ∀ t ∈ admissiveWindowSet τStar wA 6,
      (∑ j : Fin 2, selectionProb S P j t) / 2 = (9 / 10 : ℝ) := by
    intro t ht
    rw [mem_admissiveWindowSet_iff] at ht
    rcases ht with ⟨⟨ht1, ht6⟩, ⟨i, hi1, hi2⟩⟩
    have ht3 : t = 3 := by dsimp [τStar, wA] at hi1 hi2; omega
    subst ht3
    let s : Fin 6 := ⟨2, by norm_num⟩
    have hq_val : (q s : ℝ) = 9 / 10 := by dsimp only [q, s]; norm_num
    rw [Fin.sum_univ_two, show (3 : ℕ) = s.val + 1 from rfl, hprob_succ 0 s, hprob_succ 1 s,
      hq_val]
    norm_num
  have ⟨hfpAll, hfnAll⟩ := stability_error_control P 2 6 (by norm_num) S hmeas hindep
    (admissiveWindowSet τStar wA 6) h𝒜_ne (admissiveWindowSet_subset_Icc τStar wA 6)
    (noisyWindowSet τStar wN 6) h𝒩_ne (noisyWindowSet_subset_Icc τStar wN 6)
    (1 / 10) hpVN (9 / 10) hpVA (3 / 10) (by norm_num) (by norm_num)
  have hfp := hfpAll (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hfn := hfnAll (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Ω, inferInstance, P, hP, 2, 6, 1, τStar, wA, wN, S, 1 / 10, 9 / 10, 1 / 2, 3 / 10,
    inferInstance, by norm_num, hw, hmeas, hindep, h𝒜_ne, h𝒩_ne, hcomp, by norm_num, by norm_num,
    hpVN, hpVA, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hfp, hfn⟩

end Witness

end Papers.arxiv_2105_05341
