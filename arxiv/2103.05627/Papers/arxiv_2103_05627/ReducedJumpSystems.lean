module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Basarik, Jana Borzová, Lenka
   Halčinová, "Survival functions versus conditional aggregation-based survival functions
   on discrete space", arXiv:2103.05627v2, https://arxiv.org/abs/2103.05627v2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2103_05627.Defs
public import Papers.arxiv_2103_05627.JumpSystems

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Measure-Reduced Jump Systems and Pointwise Comparison Conditions

This module formalizes the measure-reduced jump system $\Psi_{\mathbf{x}}^*$, merged block
intervals $[x_{(k)}, x_{(l_k + 1)})$, reduced step-function survival representation, and the
comparison conditions `(C1)`–`(C4)`, `(\widetilde{\mathrm{C}}1)`–`(\widetilde{\mathrm{C}}3)`, and
`(C1*)`–`(C4*)` from Section 3 and Subsection 3.1 of Basarik, Borzová, and Halčinová
(`arXiv:2103.05627v2`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.05627».psiStarSet`, `Papers.«arxiv-2103.05627».psiBlockEnd`,
  `Papers.«arxiv-2103.05627».psiBlockStart`, `Papers.«arxiv-2103.05627».psiStarInterval`
- `Papers.«arxiv-2103.05627».ordStat_min'_psiStarSet_eq_zero`,
  `Papers.«arxiv-2103.05627».psiStarInterval_eq_biUnion`,
  `Papers.«arxiv-2103.05627».pairwiseDisjoint_psiStarSet_psiStarInterval`,
  `Papers.«arxiv-2103.05627».biUnion_psiStarSet_psiStarInterval`,
  `Papers.«arxiv-2103.05627».exists_lt_mem_psiStarSet_ordStat_eq`,
  `Papers.«arxiv-2103.05627».psiSet_eq_psiStarSet_of_isStrictlyMonotoneOn`,
  `Papers.«arxiv-2103.05627».survivalFun_eq_sum_psiStarSet`
- `Papers.«arxiv-2103.05627».example38Measure`, `Papers.«arxiv-2103.05627».example38Vec`,
  `Papers.«arxiv-2103.05627».psiSet_example38Vec`,
  `Papers.«arxiv-2103.05627».psiStarSet_example38`
- `Papers.«arxiv-2103.05627».condC1`, `Papers.«arxiv-2103.05627».condC2`,
  `Papers.«arxiv-2103.05627».condC3`, `Papers.«arxiv-2103.05627».condC4`,
  `Papers.«arxiv-2103.05627».permCondC1Tilde`, `Papers.«arxiv-2103.05627».permCondC2Tilde`,
  `Papers.«arxiv-2103.05627».permCondC3Tilde`, `Papers.«arxiv-2103.05627».condC1Tilde`,
  `Papers.«arxiv-2103.05627».condC2Tilde`, `Papers.«arxiv-2103.05627».condC3Tilde`,
  `Papers.«arxiv-2103.05627».condC1Star`, `Papers.«arxiv-2103.05627».condC2Star`,
  `Papers.«arxiv-2103.05627».condC3Star`, `Papers.«arxiv-2103.05627».condC4Star`

## Source correspondence

Compiled source `main_rev_clear.tex` (Section 3 & Subsection 3.1):
- `\label{example}` (measure & vector setup), `\label{pi*}`, `\label{l_k}`: `example38Measure`,
  `example38Vec`, `psiStarSet`, `psiBlockEnd`, `psiBlockStart`, `psiStarInterval`,
  `psiSet_example38Vec`, `psiStarSet_example38`.
- `\label{vlastnoti_pi_s_hviezdickou}`: `ordStat_min'_psiStarSet_eq_zero`,
  `psiStarInterval_eq_biUnion`, `psiStarInterval_nonempty_of_mem_psiStarSet`,
  `pairwiseDisjoint_psiStarSet_psiStarInterval`, `biUnion_psiStarSet_psiStarInterval`,
  `exists_lt_mem_psiStarSet_ordStat_eq`, `psiSet_eq_psiStarSet_of_isStrictlyMonotoneOn`,
  `psiSet_eq_psiStarSet_iff_isStrictlyMonotoneOn`.
- `\label{LM=SLM_max2}` part i) (`\label{Pi*LM_form}`):
  `survivalFun_eq_of_mem_psiStarSet_of_mem_psiStarInterval`,
  `survivalFun_ordStat_of_mem_psiStarSet`, `survivalFun_eq_sum_psiStarSet`.
- Section 3 conditions `(C1)`–`(C4)`, `\label{remark_i}` `(\widetilde{\mathrm{C}}1)`–
  `(\widetilde{\mathrm{C}}3)`, and Subsection 3.1 `(C1*)`–`(C4*)`: `condC1`–`condC4`,
  `permCondC1Tilde`–`permCondC3Tilde`, `condC1Tilde`–`condC3Tilde`, `condC1Star`–`condC4Star`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05627

open PaperLib.MeasureTheory Set
open scoped NNReal ENNReal

/-! ### 1. Measure-Reduced Jump System $\Psi_{\mathbf{x}}^*$ and Merged Intervals -/

section PsiStarSet

variable {n : ℕ}

/-- Measure-reduced jump system $\Psi_{\mathbf{x}}^* \subseteq \Psi_{\mathbf{x}}$ of
`x : Fin n → ℝ≥0` with respect to `μ : MonotoneMeasure (Fin n)`, retaining the minimum of
`psiSet x` together with those jump indices `k ∈ psiSet x` where `μ (upperTailSet x (k + 1))`
strictly drops below `μ (upperTailSet x (j + 1))` for all `j ∈ psiSet x` with `j < k`. -/
noncomputable def psiStarSet (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) : Finset ℕ :=
  ((psiSet x).erase ((psiSet x).min' (psiSet_nonempty x))).filter
    (fun k ↦ ∀ j ∈ psiSet x, j < k →
      μ (upperTailSet x (k + 1)) < μ (upperTailSet x (j + 1))) ∪
    {(psiSet x).min' (psiSet_nonempty x)}

lemma psiStarSet_def (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    psiStarSet μ x =
      ((psiSet x).erase ((psiSet x).min' (psiSet_nonempty x))).filter
        (fun k ↦ ∀ j ∈ psiSet x, j < k →
          μ (upperTailSet x (k + 1)) < μ (upperTailSet x (j + 1))) ∪
        {(psiSet x).min' (psiSet_nonempty x)} := rfl

/-- Membership characterization of `psiStarSet`: `k ∈ psiStarSet μ x` if and only if
`k ∈ psiSet x` and `μ (upperTailSet x (k + 1)) < μ (upperTailSet x (j + 1))` for every
`j ∈ psiSet x` with `j < k`. -/
@[grind =] theorem mem_psiStarSet_iff {μ : MonotoneMeasure (Fin n)} {x : Fin n → ℝ≥0} {k : ℕ} :
    k ∈ psiStarSet μ x ↔
      k ∈ psiSet x ∧
        ∀ j ∈ psiSet x, j < k → μ (upperTailSet x (k + 1)) < μ (upperTailSet x (j + 1)) := by
  rw [psiStarSet_def, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
  let m := (psiSet x).min' (psiSet_nonempty x)
  change ((k ≠ m ∧ k ∈ psiSet x) ∧ _) ∨ k = m ↔ _
  rcases eq_or_ne k m with rfl | hne
  · simp only [ne_eq, not_true_eq_false, false_and, or_true, true_iff]
    exact ⟨Finset.min'_mem _ _, fun j hj hjk ↦ absurd hjk (not_lt_of_ge (Finset.min'_le _ j hj))⟩
  · simp [hne]

/-- `psiStarSet μ x` is a subset of `psiSet x`. -/
lemma psiStarSet_subset_psiSet (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    psiStarSet μ x ⊆ psiSet x := fun _ hk ↦ (mem_psiStarSet_iff.mp hk).1

lemma le_of_mem_psiStarSet {μ : MonotoneMeasure (Fin n)} {x : Fin n → ℝ≥0} {k : ℕ}
    (hk : k ∈ psiStarSet μ x) : k ≤ n := le_of_mem_psiSet (psiStarSet_subset_psiSet μ x hk)

@[simp] lemma min'_psiSet_mem_psiStarSet (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    (psiSet x).min' (psiSet_nonempty x) ∈ psiStarSet μ x := by simp [psiStarSet_def]

/-- `psiStarSet μ x` is always nonempty since it contains `(psiSet x).min' (psiSet_nonempty x)`. -/
theorem psiStarSet_nonempty (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    (psiStarSet μ x).Nonempty :=
  ⟨(psiSet x).min' (psiSet_nonempty x), min'_psiSet_mem_psiStarSet μ x⟩

@[simp] theorem min'_psiStarSet_eq_min'_psiSet (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    (psiStarSet μ x).min' (psiStarSet_nonempty μ x) = (psiSet x).min' (psiSet_nonempty x) :=
  le_antisymm (Finset.min'_le _ _ (min'_psiSet_mem_psiStarSet μ x))
    (Finset.min'_le _ _ (psiStarSet_subset_psiSet μ x (Finset.min'_mem _ _)))

lemma strictAntiOn_apply_upperTailSet_psiStarSet (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    StrictAntiOn (fun k ↦ μ (upperTailSet x (k + 1))) (psiStarSet μ x : Set ℕ) :=
  fun j hj _ hk hjk ↦ (mem_psiStarSet_iff.mp hk).2 j (psiStarSet_subset_psiSet μ x hj) hjk

lemma injOn_apply_upperTailSet_psiStarSet (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    Set.InjOn (fun k ↦ μ (upperTailSet x (k + 1))) (psiStarSet μ x : Set ℕ) :=
  (strictAntiOn_apply_upperTailSet_psiStarSet μ x).injOn

/-- Upper block endpoint $l_k = \max \{j \in \Psi_{\mathbf{x}} \mid
\mu(E_{(j+1)}) = \mu(E_{(k+1)})\}$ of the constant tail-measure block of `k` in `psiSet x`,
defaulting to `k` when the fiber in `psiSet x` is empty. -/
noncomputable def psiBlockEnd (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (k : ℕ) : ℕ :=
  if hk : ((psiSet x).filter
      (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (k + 1)))).Nonempty then
    ((psiSet x).filter (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (k + 1)))).max' hk
  else k

lemma psiBlockEnd_def (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (k : ℕ) :
    psiBlockEnd μ x k =
      if hk : ((psiSet x).filter
          (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (k + 1)))).Nonempty then
        ((psiSet x).filter
          (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (k + 1)))).max' hk
      else k := rfl

/-- Lower block endpoint $j_k = \min \{j \in \Psi_{\mathbf{x}} \mid
\mu(E_{(j+1)}) = \mu(E_{(k+1)})\}$ of the constant tail-measure block of `k` in `psiSet x`,
defaulting to `k` when the fiber in `psiSet x` is empty. -/
noncomputable def psiBlockStart (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (k : ℕ) : ℕ :=
  if hk : ((psiSet x).filter
      (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (k + 1)))).Nonempty then
    ((psiSet x).filter (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (k + 1)))).min' hk
  else k

lemma psiBlockStart_def (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (k : ℕ) :
    psiBlockStart μ x k =
      if hk : ((psiSet x).filter
          (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (k + 1)))).Nonempty then
        ((psiSet x).filter
          (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (k + 1)))).min' hk
      else k := rfl

@[simp] lemma apply_upperTailSet_psiBlockStart (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0)
    (k : ℕ) : μ (upperTailSet x (psiBlockStart μ x k + 1)) = μ (upperTailSet x (k + 1)) := by
  rw [psiBlockStart_def]; split_ifs with hne
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · rfl

@[simp] lemma apply_upperTailSet_psiBlockEnd (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0)
    (k : ℕ) : μ (upperTailSet x (psiBlockEnd μ x k + 1)) = μ (upperTailSet x (k + 1)) := by
  rw [psiBlockEnd_def]; split_ifs with hne
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  · rfl

lemma psiBlockStart_mem_psiSet (μ : MonotoneMeasure (Fin n)) {x : Fin n → ℝ≥0} {k : ℕ}
    (hk : k ∈ psiSet x) : psiBlockStart μ x k ∈ psiSet x := by
  rw [psiBlockStart_def]; split_ifs with hne
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
  · exact hk

lemma psiBlockStart_le (μ : MonotoneMeasure (Fin n)) {x : Fin n → ℝ≥0} {k : ℕ}
    (hk : k ∈ psiSet x) : psiBlockStart μ x k ≤ k := by
  let B := (psiSet x).filter (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (k + 1)))
  rw [psiBlockStart_def]; split_ifs with hne
  · exact Finset.min'_le B k (Finset.mem_filter.mpr ⟨hk, rfl⟩)
  · exact le_rfl

/-- For `k ∈ psiSet x`, `psiBlockStart μ x k` belongs to the reduced jump system
`psiStarSet μ x`. -/
theorem psiBlockStart_mem_psiStarSet (μ : MonotoneMeasure (Fin n)) {x : Fin n → ℝ≥0} {k : ℕ}
    (hk : k ∈ psiSet x) : psiBlockStart μ x k ∈ psiStarSet μ x := by
  let B := (psiSet x).filter (fun m ↦ μ (upperTailSet x (m + 1)) = μ (upperTailSet x (k + 1)))
  refine mem_psiStarSet_iff.mpr ⟨psiBlockStart_mem_psiSet μ hk, fun j hj hlt ↦ ?_⟩
  refine lt_of_le_of_ne (μ.apply_mono (upperTailSet_antitone x (by omega))) fun heq ↦ ?_
  rw [apply_upperTailSet_psiBlockStart] at heq
  have hjB : j ∈ B := Finset.mem_filter.mpr ⟨hj, heq.symm⟩
  have hmin_le : psiBlockStart μ x k ≤ j := by
    rw [psiBlockStart_def]; split_ifs with hne
    · exact Finset.min'_le B j hjB
    · exact False.elim (hne ⟨j, hjB⟩)
  exact not_le_of_gt hlt hmin_le

lemma psiBlockStart_eq_self_of_mem_psiStarSet {μ : MonotoneMeasure (Fin n)} {x : Fin n → ℝ≥0}
    {k : ℕ} (hk : k ∈ psiStarSet μ x) : psiBlockStart μ x k = k :=
  injOn_apply_upperTailSet_psiStarSet μ x
    (psiBlockStart_mem_psiStarSet μ (psiStarSet_subset_psiSet μ x hk)) hk
    (apply_upperTailSet_psiBlockStart μ x k)

lemma psiBlockEnd_mem_psiSet (μ : MonotoneMeasure (Fin n)) {x : Fin n → ℝ≥0} {k : ℕ}
    (hk : k ∈ psiSet x) : psiBlockEnd μ x k ∈ psiSet x := by
  rw [psiBlockEnd_def]; split_ifs with hne
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
  · exact hk

lemma le_psiBlockEnd (μ : MonotoneMeasure (Fin n)) {x : Fin n → ℝ≥0} {k : ℕ}
    (hk : k ∈ psiSet x) : k ≤ psiBlockEnd μ x k := by
  let B := (psiSet x).filter (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (k + 1)))
  rw [psiBlockEnd_def]; split_ifs with hne
  · exact Finset.le_max' B k (Finset.mem_filter.mpr ⟨hk, rfl⟩)
  · exact le_rfl

lemma psiBlockEnd_le_self (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (k : ℕ) :
    psiBlockEnd μ x k ≤ n := by
  rw [psiBlockEnd_def]; split_ifs with hne
  · exact le_of_mem_psiSet (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
  · by_contra hgt
    refine hne ⟨n, Finset.mem_filter.mpr ⟨self_mem_psiSet x, ?_⟩⟩
    rw [upperTailSet_succ_self, upperTailSet_of_gt x (by omega : n < k + 1)]

@[simp] lemma psiBlockEnd_psiBlockStart (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (k : ℕ) :
    psiBlockEnd μ x (psiBlockStart μ x k) = psiBlockEnd μ x k := by
  have heq_set :
      (psiSet x).filter
          (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (psiBlockStart μ x k + 1))) =
        (psiSet x).filter
          (fun j ↦ μ (upperTailSet x (j + 1)) = μ (upperTailSet x (k + 1))) := by
    ext j; simp [apply_upperTailSet_psiBlockStart]
  rw [psiBlockEnd_def, psiBlockEnd_def]; simp_rw [heq_set]; split_ifs with hne
  · rfl
  · rw [psiBlockStart_def]; split_ifs; rfl

lemma le_psiBlockEnd_psiBlockStart (μ : MonotoneMeasure (Fin n)) {x : Fin n → ℝ≥0} {k : ℕ}
    (hk : k ∈ psiSet x) : k ≤ psiBlockEnd μ x (psiBlockStart μ x k) := by
  rw [psiBlockEnd_psiBlockStart]; exact le_psiBlockEnd μ hk

lemma psiBlockEnd_lt_of_mem_psiStarSet {μ : MonotoneMeasure (Fin n)} {x : Fin n → ℝ≥0} {r k : ℕ}
    (hr : r ∈ psiStarSet μ x) (hk : k ∈ psiStarSet μ x) (hrk : r < k) :
    psiBlockEnd μ x r < k := by
  have hlt_mu : μ (upperTailSet x (k + 1)) < μ (upperTailSet x (psiBlockEnd μ x r + 1)) := by
    rw [apply_upperTailSet_psiBlockEnd]
    exact (mem_psiStarSet_iff.mp hk).2 r (psiStarSet_subset_psiSet μ x hr) hrk
  by_contra hge
  exact not_lt_of_ge (μ.apply_mono (upperTailSet_antitone x (by omega))) hlt_mu

/-- The `k`-th merged half-open *reduced order-statistic interval* `[x_{(k)}, x_{(l_k + 1)})`
associated with `μ`, `x`, and `k`. -/
noncomputable def psiStarInterval (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (k : ℕ) :
    Set ℝ≥0 :=
  {t : ℝ≥0 | extOrdStat x k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x k + 1)}

lemma psiStarInterval_def (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (k : ℕ) :
    psiStarInterval μ x k =
      {t : ℝ≥0 |
        extOrdStat x k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x k + 1)} := rfl

@[simp, grind =] lemma mem_psiStarInterval_iff {μ : MonotoneMeasure (Fin n)} {x : Fin n → ℝ≥0}
    {k : ℕ} {t : ℝ≥0} :
    t ∈ psiStarInterval μ x k ↔
      extOrdStat x k ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x k + 1) := Iff.rfl

lemma ordStat_mem_psiStarInterval_of_mem_psiStarSet {μ : MonotoneMeasure (Fin n)}
    {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ∈ psiStarSet μ x) :
    ordStat x k ∈ psiStarInterval μ x k := by
  have hk_psi : k ∈ psiSet x := psiStarSet_subset_psiSet μ x hk
  rw [mem_psiStarInterval_iff, ← extOrdStat_of_le x (le_of_mem_psiSet hk_psi)]
  exact ⟨le_rfl, (extOrdStat_mono x (le_psiBlockEnd μ hk_psi)).trans_lt
    (extOrdStat_lt_succ_of_mem_psiSet (psiBlockEnd_mem_psiSet μ hk_psi))⟩

/-! ### 2. Properties of $\Psi_{\mathbf{x}}^*$ and Reduced Survival Representation -/

/-- At the minimum element of `psiStarSet μ x`, `ordStat x` vanishes. -/
theorem ordStat_min'_psiStarSet_eq_zero (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    ordStat x ((psiStarSet μ x).min' (psiStarSet_nonempty μ x)) = 0 := by
  rw [min'_psiStarSet_eq_min'_psiSet, ordStat_min'_psiSet_eq_zero]

/-- Decomposition of the merged interval `psiStarInterval μ x k` as the union of `ordInterval x j`
over all `j ∈ psiSet x` with `k ≤ j ≤ psiBlockEnd μ x k`. -/
theorem psiStarInterval_eq_biUnion (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (k : ℕ) :
    psiStarInterval μ x k =
      ⋃ j ∈ (psiSet x).filter (fun j ↦ k ≤ j ∧ j ≤ psiBlockEnd μ x k), ordInterval x j := by
  ext t; simp only [mem_psiStarInterval_iff, mem_iUnion, Finset.mem_filter, mem_ordInterval_iff]
  refine ⟨fun ⟨ht_lo, ht_hi⟩ ↦ ?_, fun ⟨j, ⟨_, hkj, hjl⟩, htj_lo, htj_hi⟩ ↦
    ⟨(extOrdStat_mono x hkj).trans htj_lo,
      htj_hi.trans_le (extOrdStat_mono x (Nat.add_le_add_right hjl 1))⟩⟩
  rcases mem_iUnion₂.mp (biUnion_psiSet_ordInterval x ▸ mem_univ t) with ⟨j, hj_psi, htj⟩
  rw [mem_ordInterval_iff] at htj
  have hkj : k ≤ j := by
    by_contra hlt; exact not_le_of_gt htj.2 ((extOrdStat_mono x (by omega)).trans ht_lo)
  have hjl : j ≤ psiBlockEnd μ x k := by
    by_contra hgt; exact not_le_of_gt ht_hi ((extOrdStat_mono x (by omega)).trans htj.1)
  exact ⟨j, ⟨hj_psi, hkj, hjl⟩, htj⟩

/-- Every merged interval `psiStarInterval μ x k` indexed by `k ∈ psiStarSet μ x` is nonempty. -/
theorem psiStarInterval_nonempty_of_mem_psiStarSet {μ : MonotoneMeasure (Fin n)}
    {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ∈ psiStarSet μ x) : (psiStarInterval μ x k).Nonempty :=
  ⟨ordStat x k, ordStat_mem_psiStarInterval_of_mem_psiStarSet hk⟩

/-- The merged intervals `psiStarInterval μ x k` (`k ∈ psiStarSet μ x`) are pairwise disjoint. -/
theorem pairwiseDisjoint_psiStarSet_psiStarInterval (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : (psiStarSet μ x : Set ℕ).PairwiseDisjoint (psiStarInterval μ x) := by
  have haux : ∀ {i j : ℕ}, i ∈ psiStarSet μ x → j ∈ psiStarSet μ x → i < j →
      Disjoint (psiStarInterval μ x i) (psiStarInterval μ x j) := fun hi hj hij ↦ by
    have hlt_end := psiBlockEnd_lt_of_mem_psiStarSet hi hj hij
    exact Set.disjoint_left.mpr fun _ hti htj ↦
      not_le_of_gt hti.2 ((extOrdStat_mono x (by omega)).trans htj.1)
  intro i hi j hj hij
  exact (lt_trichotomy i j).elim (haux hi hj) fun h ↦
    h.elim (fun heq ↦ absurd heq hij) fun hgt ↦ (haux hj hi hgt).symm

/-- The merged intervals `psiStarInterval μ x k` (`k ∈ psiStarSet μ x`) cover `ℝ≥0`. -/
theorem biUnion_psiStarSet_psiStarInterval (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    (⋃ k ∈ psiStarSet μ x, psiStarInterval μ x k) = Set.univ := by
  refine eq_univ_of_forall fun t ↦ ?_
  rcases mem_iUnion₂.mp (biUnion_psiSet_ordInterval x ▸ mem_univ t) with ⟨j, hj_psi, htj⟩
  refine mem_iUnion₂.mpr ⟨psiBlockStart μ x j, psiBlockStart_mem_psiStarSet μ hj_psi, ?_⟩
  rw [psiStarInterval_eq_biUnion]
  exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr
    ⟨hj_psi, psiBlockStart_le μ hj_psi, le_psiBlockEnd_psiBlockStart μ hj_psi⟩, htj⟩

/-- Every non-minimal reduced jump index `k ∈ psiStarSet μ x` has an immediate predecessor
`r ∈ psiStarSet μ x` satisfying `r < k`, `psiBlockEnd μ x r < k`,
`ordStat x k = ordStat x (psiBlockEnd μ x r + 1)`,
`extOrdStat x k = extOrdStat x (psiBlockEnd μ x r + 1)`, and
`μ (upperTailSet x (k + 1)) < μ (upperTailSet x (psiBlockEnd μ x r + 1))`. -/
theorem exists_lt_mem_psiStarSet_ordStat_eq {μ : MonotoneMeasure (Fin n)} {x : Fin n → ℝ≥0}
    {k : ℕ} (hk : k ∈ psiStarSet μ x)
    (hne : k ≠ (psiStarSet μ x).min' (psiStarSet_nonempty μ x)) :
    ∃ r ∈ psiStarSet μ x, r < k ∧ psiBlockEnd μ x r < k ∧
      ordStat x k = ordStat x (psiBlockEnd μ x r + 1) ∧
      extOrdStat x k = extOrdStat x (psiBlockEnd μ x r + 1) ∧
      μ (upperTailSet x (k + 1)) < μ (upperTailSet x (psiBlockEnd μ x r + 1)) := by
  have hm₀_lt : (psiStarSet μ x).min' (psiStarSet_nonempty μ x) < k :=
    lt_of_le_of_ne (Finset.min'_le _ k hk) hne.symm
  let S := (psiStarSet μ x).filter (· < k)
  have hS : S.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨Finset.min'_mem _ _, hm₀_lt⟩⟩
  let r := S.max' hS
  rcases Finset.mem_filter.mp (Finset.max'_mem S hS) with ⟨hr_star, hrk⟩
  have hlr_lt : psiBlockEnd μ x r < k := psiBlockEnd_lt_of_mem_psiStarSet hr_star hk hrk
  have hk_psi : k ∈ psiSet x := psiStarSet_subset_psiSet μ x hk
  have hr_psi : r ∈ psiSet x := psiStarSet_subset_psiSet μ x hr_star
  have hgap : ∀ j ∈ psiSet x, ¬ (psiBlockEnd μ x r < j ∧ j < k) := fun j hj ⟨hlj, hjk⟩ ↦ by
    let s := psiBlockStart μ x j
    have hs_star : s ∈ psiStarSet μ x := psiBlockStart_mem_psiStarSet μ hj
    have hsr : s ≤ r := Finset.le_max' S s
      (Finset.mem_filter.mpr ⟨hs_star, (psiBlockStart_le μ hj).trans_lt hjk⟩)
    have hjl : j ≤ psiBlockEnd μ x r := (eq_or_lt_of_le hsr).elim
      (fun hse ↦ (le_psiBlockEnd_psiBlockStart μ hj).trans_eq (congrArg (psiBlockEnd μ x) hse))
      fun hslt ↦ (le_psiBlockEnd_psiBlockStart μ hj).trans <|
        (psiBlockEnd_lt_of_mem_psiStarSet hs_star hr_star hslt).le.trans (le_psiBlockEnd μ hr_psi)
    exact not_le_of_gt hlj hjl
  have hord_eq : ordStat x k = ordStat x (psiBlockEnd μ x r + 1) :=
    (ordStat_succ_eq_of_forall_not_mem_psiSet hk_psi hlr_lt hgap).symm
  have hkn : k ≤ n := le_of_mem_psiSet hk_psi
  have hext_eq : extOrdStat x k = extOrdStat x (psiBlockEnd μ x r + 1) := by
    rw [extOrdStat_of_le x hkn, extOrdStat_of_le x ((Nat.succ_le_of_lt hlr_lt).trans hkn), hord_eq]
  have hmu_lt : μ (upperTailSet x (k + 1)) < μ (upperTailSet x (psiBlockEnd μ x r + 1)) := by
    rw [apply_upperTailSet_psiBlockEnd]; exact (mem_psiStarSet_iff.mp hk).2 r hr_psi hrk
  exact ⟨r, hr_star, hrk, hlr_lt, hord_eq, hext_eq, hmu_lt⟩

/-- If `μ` is strictly monotone on `{upperTailSet x (k + 1) | k ∈ psiSet x}`, then
`psiSet x = psiStarSet μ x`. -/
theorem psiSet_eq_psiStarSet_of_isStrictlyMonotoneOn {μ : MonotoneMeasure (Fin n)}
    {x : Fin n → ℝ≥0} (hμ : μ.IsStrictlyMonotoneOn {upperTailSet x (k + 1) | k ∈ psiSet x}) :
    psiSet x = psiStarSet μ x :=
  Finset.Subset.antisymm (fun k hk ↦ mem_psiStarSet_iff.mpr ⟨hk, fun j hj hjk ↦
      hμ.lt_of_ssubset ⟨k, hk, rfl⟩ ⟨j, hj, rfl⟩
        (upperTailSet_ssubset_of_lt x hjk (le_of_mem_psiSet hk))⟩)
    (psiStarSet_subset_psiSet μ x)

/-- `psiSet x = psiStarSet μ x` if and only if `μ` is strictly monotone on
`{upperTailSet x (k + 1) | k ∈ psiSet x}`. -/
theorem psiSet_eq_psiStarSet_iff_isStrictlyMonotoneOn {μ : MonotoneMeasure (Fin n)}
    {x : Fin n → ℝ≥0} :
    psiSet x = psiStarSet μ x ↔
      μ.IsStrictlyMonotoneOn {upperTailSet x (k + 1) | k ∈ psiSet x} := by
  refine ⟨fun heq ↦ ?_, psiSet_eq_psiStarSet_of_isStrictlyMonotoneOn⟩
  rw [MonotoneMeasure.isStrictlyMonotoneOn_iff]
  rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ hmu
  rw [heq] at hk₁ hk₂; rw [injOn_apply_upperTailSet_psiStarSet μ x hk₁ hk₂ hmu]

/-- At any reduced jump point `k ∈ psiStarSet μ x`,
`μ.survivalFun x (ordStat x k) = μ (upperTailSet x (k + 1))`. -/
theorem survivalFun_ordStat_of_mem_psiStarSet {μ : MonotoneMeasure (Fin n)} {x : Fin n → ℝ≥0}
    {k : ℕ} (hk : k ∈ psiStarSet μ x) :
    μ.survivalFun x (ordStat x k) = μ (upperTailSet x (k + 1)) :=
  survivalFun_ordStat_of_mem_psiSet μ (psiStarSet_subset_psiSet μ x hk)

/-- On `psiStarInterval μ x k` for `k ∈ psiStarSet μ x`, `μ.survivalFun x t` equals the constant
value `μ (upperTailSet x (k + 1))`. -/
theorem survivalFun_eq_of_mem_psiStarSet_of_mem_psiStarInterval {μ : MonotoneMeasure (Fin n)}
    {x : Fin n → ℝ≥0} {k : ℕ} {t : ℝ≥0} (hk : k ∈ psiStarSet μ x)
    (ht : t ∈ psiStarInterval μ x k) :
    μ.survivalFun x t = μ (upperTailSet x (k + 1)) := by
  have htle : ordStat x k ≤ t := by
    have h₁ := ht.1; rwa [extOrdStat_of_le x (le_of_mem_psiStarSet hk), ENNReal.coe_le_coe] at h₁
  refine le_antisymm
    ((μ.survivalFun_antitone x htle).trans_eq (survivalFun_ordStat_of_mem_psiStarSet hk)) ?_
  rw [← apply_upperTailSet_psiBlockEnd μ x k, MonotoneMeasure.survivalFun_apply]
  refine μ.apply_mono fun i hi ↦ ?_
  rw [upperTailSet_succ_eq, mem_ofPred_eq] at hi
  have hlt_n : psiBlockEnd μ x k < n := hi.trans_lt ((Tuple.sort x).symm i).isLt
  have ht_lt : t < ordStat x (psiBlockEnd μ x k + 1) := by
    have h₂ := ht.2; rwa [extOrdStat_of_le x hlt_n, ENNReal.coe_lt_coe] at h₂
  have hm_le : (⟨psiBlockEnd μ x k, hlt_n⟩ : Fin n) ≤ (Tuple.sort x).symm i := hi
  exact ht_lt.trans_le <| (ordStat_succ_of_lt x hlt_n).trans_le <|
    (Tuple.monotone_sort x hm_le).trans_eq (congrArg x ((Tuple.sort x).apply_symm_apply i))

/-- Reduced step-function representation of `μ.survivalFun x` over `psiStarSet μ x` using the
merged intervals `psiStarInterval μ x k`. -/
theorem survivalFun_eq_sum_psiStarSet (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (t : ℝ≥0) :
    μ.survivalFun x t =
      ∑ k ∈ psiStarSet μ x,
        μ (upperTailSet x (k + 1)) * (psiStarInterval μ x k).indicator 1 t := by
  rcases mem_iUnion₂.mp (biUnion_psiStarSet_psiStarInterval μ x ▸ mem_univ t) with ⟨k₀, hk₀, htk₀⟩
  rw [Finset.sum_eq_single k₀]
  · rw [indicator_of_mem htk₀, Pi.one_apply, mul_one,
      survivalFun_eq_of_mem_psiStarSet_of_mem_psiStarInterval hk₀ htk₀]
  · intro k hk hne
    rw [indicator_of_notMem (Set.disjoint_left.mp
        (pairwiseDisjoint_psiStarSet_psiStarInterval μ x hk₀ hk hne.symm) htk₀), mul_zero]
  · exact fun hk₀_not ↦ absurd hk₀ hk₀_not

end PsiStarSet

/-! ### 3. Sample Measure and Reduced Jump System on `Fin 3` -/

section Example38Setup

/-- Sample normalized monotone set measure on `Fin 3` assigning `0` to `∅, {0}, {1}, {0, 1}`,
`7 / 10` to `{2}, {1, 2}`, `4 / 5` to `{0, 2}`, and `1` to `Set.univ`. -/
noncomputable def example38Measure : MonotoneMeasure (Fin 3) where
  toFun E := by
    classical
    exact if (2 : Fin 3) ∈ E then
      if (0 : Fin 3) ∈ E then if (1 : Fin 3) ∈ E then 1 else 4 / 5 else 7 / 10
    else 0
  empty' := by simp
  mono' E F hEF := by
    classical
    dsimp only; split_ifs with h2E h0E h1E h2F h0F h1F
    all_goals try exact False.elim (by tauto)
    all_goals try exact le_rfl
    all_goals try exact zero_le
    all_goals rw [← NNReal.coe_le_coe]; push_cast; norm_num

/-- Pointwise evaluation formula for `example38Measure`. -/
lemma example38Measure_apply (E : Set (Fin 3)) [DecidablePred (· ∈ E)] :
    example38Measure E =
      if (2 : Fin 3) ∈ E then
        if (0 : Fin 3) ∈ E then
          if (1 : Fin 3) ∈ E then 1 else 4 / 5
        else 7 / 10
      else 0 := by
  change @ite ℝ≥0 ((2 : Fin 3) ∈ E) (Classical.propDecidable _) _ 0 = _
  refine ite_congr rfl (fun _ ↦ ?_) (fun _ ↦ rfl)
  exact ite_congr rfl (fun _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)) (fun _ ↦ rfl)

/-- `example38Measure` vanishes on every subset of `Fin 3` not containing `2`. -/
lemma example38Measure_of_notMem_two {E : Set (Fin 3)} (h : (2 : Fin 3) ∉ E) :
    example38Measure E = 0 := by classical rw [example38Measure_apply]; simp [h]

@[simp] lemma example38Measure_univ : example38Measure Set.univ = 1 := by
  classical rw [example38Measure_apply]; simp

/-- `example38Measure` is a normalized monotone set measure (`example38Measure Set.univ = 1`). -/
theorem isNormalized_example38Measure : example38Measure.IsNormalized := by
  rw [MonotoneMeasure.isNormalized_iff, example38Measure_univ]

@[simp] lemma example38Measure_singleton_zero : example38Measure {0} = 0 :=
  example38Measure_of_notMem_two (by decide)
@[simp] lemma example38Measure_singleton_one : example38Measure {1} = 0 :=
  example38Measure_of_notMem_two (by decide)
@[simp] lemma example38Measure_singleton_two : example38Measure {2} = 7 / 10 := by
  classical rw [example38Measure_apply]; simp
@[simp] lemma example38Measure_pair_zero_one : example38Measure {0, 1} = 0 :=
  example38Measure_of_notMem_two (by decide)
@[simp] lemma example38Measure_pair_zero_two : example38Measure {0, 2} = 4 / 5 := by
  classical rw [example38Measure_apply]; simp
@[simp] lemma example38Measure_pair_one_two : example38Measure {1, 2} = 7 / 10 := by
  classical rw [example38Measure_apply]; simp

/-- Sample input vector `![2, 3, 4] : Fin 3 → ℝ≥0` accompanying `example38Measure`. -/
def example38Vec : Fin 3 → ℝ≥0 := ![2, 3, 4]

lemma example38Vec_def : example38Vec = ![2, 3, 4] := rfl
@[simp] lemma example38Vec_zero : example38Vec 0 = 2 := rfl
@[simp] lemma example38Vec_one : example38Vec 1 = 3 := rfl
@[simp] lemma example38Vec_two : example38Vec 2 = 4 := rfl

lemma monotone_example38Vec : Monotone example38Vec :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> norm_num [example38Vec]

/-- Verification that `psiSet example38Vec = {0, 1, 2, 3}`. -/
theorem psiSet_example38Vec : psiSet example38Vec = ({0, 1, 2, 3} : Finset ℕ) := by
  have hmono : Monotone (example38Vec ∘ Equiv.refl (Fin 3)) := monotone_example38Vec
  rw [← permPsiSet_eq_psiSet hmono]; ext k
  simp only [mem_permPsiSet_iff, Finset.mem_insert, Finset.mem_singleton]
  rcases k with _ | _ | _ | _ | k
  · simp [permOrdStat_def]
  · norm_num [permOrdStat_def]
  · norm_num [permOrdStat_def]
  · simp
  · omega

/-- Verification that `psiStarSet example38Measure example38Vec = {0, 1, 3}`, dropping index `2`
because `example38Measure {1, 2} = example38Measure {2} = 7 / 10`. -/
theorem psiStarSet_example38 :
    psiStarSet example38Measure example38Vec = ({0, 1, 3} : Finset ℕ) := by
  have hmono : Monotone (example38Vec ∘ Equiv.refl (Fin 3)) := monotone_example38Vec
  have hu1 : upperTailSet example38Vec 1 = Set.univ := upperTailSet_one example38Vec
  have hu2 : upperTailSet example38Vec 2 = {1, 2} := by
    rw [← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hmono (by rw [psiSet_example38Vec]; simp)]
    ext i; fin_cases i <;> simp
  have hu3 : upperTailSet example38Vec 3 = {2} := by
    rw [← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hmono (by rw [psiSet_example38Vec]; simp)]
    ext i; fin_cases i <;> simp
  have hu4 : upperTailSet example38Vec 4 = ∅ := upperTailSet_succ_self example38Vec
  ext k; rw [mem_psiStarSet_iff, psiSet_example38Vec]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases k with _ | _ | _ | _ | k
  · simp
  · refine iff_of_true ⟨by simp, fun j hj hlt ↦ ?_⟩ (by simp)
    rcases hj with rfl | rfl | rfl | rfl <;> try omega
    change example38Measure (upperTailSet example38Vec 2) <
      example38Measure (upperTailSet example38Vec 1)
    rw [hu2, hu1, example38Measure_pair_one_two, example38Measure_univ, ← NNReal.coe_lt_coe]
    push_cast; norm_num
  · refine iff_of_false (fun ⟨_, hall⟩ ↦ ?_) (by simp)
    have hlt : example38Measure (upperTailSet example38Vec 3) <
        example38Measure (upperTailSet example38Vec 2) := hall 1 (Or.inr (Or.inl rfl)) (by omega)
    rw [hu3, hu2, example38Measure_singleton_two, example38Measure_pair_one_two] at hlt
    exact lt_irrefl _ hlt
  · refine iff_of_true ⟨by simp, fun j hj hlt ↦ ?_⟩ (by simp)
    change example38Measure (upperTailSet example38Vec 4) < _
    rw [hu4, MonotoneMeasure.apply_empty]; rcases hj with rfl | rfl | rfl | rfl
    · rw [hu1, example38Measure_univ]; exact zero_lt_one
    · rw [hu2, example38Measure_pair_one_two, ← NNReal.coe_lt_coe]; push_cast; norm_num
    · rw [hu3, example38Measure_singleton_two, ← NNReal.coe_lt_coe]; push_cast; norm_num
    · omega
  · omega

end Example38Setup

/-! ### 4. Pointwise Comparison Conditions -/

section ComparisonConditions

variable {n : ℕ} {𝒜 : CondAggregationFamily (Fin n)} {μ : MonotoneMeasure (Fin n)}
  {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}

/-- Condition `(C1)`: for every jump index `k ∈ psiSet x`, there exists `G ∈ 𝒜.sets` with
`𝒜.op G x = ordStat x k` and `μ Gᶜ = μ (upperTailSet x (k + 1))`. -/
def condC1 (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : Prop :=
  ∀ k ∈ psiSet x, ∃ G ∈ 𝒜.sets, 𝒜.op G x = ordStat x k ∧ μ Gᶜ = μ (upperTailSet x (k + 1))

lemma condC1_def (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : condC1 𝒜 μ x ↔
      ∀ k ∈ psiSet x, ∃ G ∈ 𝒜.sets, 𝒜.op G x = ordStat x k ∧ μ Gᶜ = μ (upperTailSet x (k + 1)) :=
  Iff.rfl

@[simp, grind =] lemma condC1_iff : condC1 𝒜 μ x ↔
    ∀ k ∈ psiSet x, ∃ G ∈ 𝒜.sets, 𝒜.op G x = ordStat x k ∧ μ Gᶜ = μ (upperTailSet x (k + 1)) :=
  Iff.rfl

/-- Condition `(C2)`: for every jump index `k ∈ psiSet x` and every `E ∈ 𝒜.sets`,
`(𝒜.op E x : ℝ≥0∞) < extOrdStat x (k + 1)` implies `μ (upperTailSet x (k + 1)) ≤ μ Eᶜ`. -/
def condC2 (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : Prop :=
  ∀ k ∈ psiSet x, ∀ E ∈ 𝒜.sets,
    (𝒜.op E x : ℝ≥0∞) < extOrdStat x (k + 1) → μ (upperTailSet x (k + 1)) ≤ μ Eᶜ

lemma condC2_def (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : condC2 𝒜 μ x ↔ ∀ k ∈ psiSet x, ∀ E ∈ 𝒜.sets,
      (𝒜.op E x : ℝ≥0∞) < extOrdStat x (k + 1) → μ (upperTailSet x (k + 1)) ≤ μ Eᶜ := Iff.rfl

@[simp, grind =] lemma condC2_iff : condC2 𝒜 μ x ↔ ∀ k ∈ psiSet x, ∀ E ∈ 𝒜.sets,
    (𝒜.op E x : ℝ≥0∞) < extOrdStat x (k + 1) → μ (upperTailSet x (k + 1)) ≤ μ Eᶜ := Iff.rfl

/-- Condition `(C3)`: for every jump index `k ∈ psiSet x`, there exists `F ∈ 𝒜.sets` with
`𝒜.op F x ≤ ordStat x k` and `μ Fᶜ ≤ μ (upperTailSet x (k + 1))`. -/
def condC3 (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : Prop :=
  ∀ k ∈ psiSet x, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ ≤ μ (upperTailSet x (k + 1))

lemma condC3_def (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : condC3 𝒜 μ x ↔
      ∀ k ∈ psiSet x, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ ≤ μ (upperTailSet x (k + 1)) :=
  Iff.rfl

@[simp, grind =] lemma condC3_iff : condC3 𝒜 μ x ↔
    ∀ k ∈ psiSet x, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ ≤ μ (upperTailSet x (k + 1)) :=
  Iff.rfl

/-- Condition `(C4)`: for every jump index `k ∈ psiSet x`, there exists `F ∈ 𝒜.sets` with
`𝒜.op F x ≤ ordStat x k` and `μ Fᶜ = μ (upperTailSet x (k + 1))`. -/
def condC4 (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : Prop :=
  ∀ k ∈ psiSet x, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ = μ (upperTailSet x (k + 1))

lemma condC4_def (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : condC4 𝒜 μ x ↔
      ∀ k ∈ psiSet x, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ = μ (upperTailSet x (k + 1)) :=
  Iff.rfl

@[simp, grind =] lemma condC4_iff : condC4 𝒜 μ x ↔
    ∀ k ∈ psiSet x, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ = μ (upperTailSet x (k + 1)) :=
  Iff.rfl

/-- Unreduced condition `(\widetilde{\mathrm{C}}1)` along a permutation `σ : Equiv.Perm (Fin n)`. -/
def permCondC1Tilde (σ : Equiv.Perm (Fin n)) (𝒜 : CondAggregationFamily (Fin n))
    (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) : Prop :=
  ∀ i ≤ n, ∃ G ∈ 𝒜.sets, 𝒜.op G x = ordStat x i ∧ μ Gᶜ = μ (permUpperSet σ (i + 1))

lemma permCondC1Tilde_def (σ : Equiv.Perm (Fin n)) (𝒜 : CondAggregationFamily (Fin n))
    (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) : permCondC1Tilde σ 𝒜 μ x ↔
      ∀ i ≤ n, ∃ G ∈ 𝒜.sets, 𝒜.op G x = ordStat x i ∧ μ Gᶜ = μ (permUpperSet σ (i + 1)) := Iff.rfl

@[simp, grind =] lemma permCondC1Tilde_iff : permCondC1Tilde σ 𝒜 μ x ↔
    ∀ i ≤ n, ∃ G ∈ 𝒜.sets, 𝒜.op G x = ordStat x i ∧ μ Gᶜ = μ (permUpperSet σ (i + 1)) := Iff.rfl

/-- Unreduced condition `(\widetilde{\mathrm{C}}2)` along a permutation `σ : Equiv.Perm (Fin n)`. -/
def permCondC2Tilde (σ : Equiv.Perm (Fin n)) (𝒜 : CondAggregationFamily (Fin n))
    (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) : Prop :=
  ∀ i ≤ n, ∀ E ∈ 𝒜.sets,
    (𝒜.op E x : ℝ≥0∞) < extOrdStat x (i + 1) → μ (permUpperSet σ (i + 1)) ≤ μ Eᶜ

lemma permCondC2Tilde_def (σ : Equiv.Perm (Fin n)) (𝒜 : CondAggregationFamily (Fin n))
    (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) : permCondC2Tilde σ 𝒜 μ x ↔
      ∀ i ≤ n, ∀ E ∈ 𝒜.sets,
        (𝒜.op E x : ℝ≥0∞) < extOrdStat x (i + 1) → μ (permUpperSet σ (i + 1)) ≤ μ Eᶜ := Iff.rfl

@[simp, grind =] lemma permCondC2Tilde_iff : permCondC2Tilde σ 𝒜 μ x ↔
    ∀ i ≤ n, ∀ E ∈ 𝒜.sets,
      (𝒜.op E x : ℝ≥0∞) < extOrdStat x (i + 1) → μ (permUpperSet σ (i + 1)) ≤ μ Eᶜ := Iff.rfl

/-- Unreduced condition `(\widetilde{\mathrm{C}}3)` along a permutation `σ : Equiv.Perm (Fin n)`. -/
def permCondC3Tilde (σ : Equiv.Perm (Fin n)) (𝒜 : CondAggregationFamily (Fin n))
    (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) : Prop :=
  ∀ i ≤ n, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x i ∧ μ Fᶜ ≤ μ (permUpperSet σ (i + 1))

lemma permCondC3Tilde_def (σ : Equiv.Perm (Fin n)) (𝒜 : CondAggregationFamily (Fin n))
    (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) : permCondC3Tilde σ 𝒜 μ x ↔
      ∀ i ≤ n, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x i ∧ μ Fᶜ ≤ μ (permUpperSet σ (i + 1)) := Iff.rfl

@[simp, grind =] lemma permCondC3Tilde_iff : permCondC3Tilde σ 𝒜 μ x ↔
    ∀ i ≤ n, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x i ∧ μ Fᶜ ≤ μ (permUpperSet σ (i + 1)) := Iff.rfl

/-- Canonical unreduced condition `(\widetilde{\mathrm{C}}1)` along `Tuple.sort x`. -/
def condC1Tilde (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : Prop := permCondC1Tilde (Tuple.sort x) 𝒜 μ x

lemma condC1Tilde_def (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : condC1Tilde 𝒜 μ x ↔ permCondC1Tilde (Tuple.sort x) 𝒜 μ x := Iff.rfl

@[simp, grind =] lemma condC1Tilde_iff : condC1Tilde 𝒜 μ x ↔
    ∀ i ≤ n, ∃ G ∈ 𝒜.sets, 𝒜.op G x = ordStat x i ∧ μ Gᶜ = μ (upperTailSet x (i + 1)) := by
  simp [condC1Tilde, upperTailSet_def]

/-- Canonical unreduced condition `(\widetilde{\mathrm{C}}2)` along `Tuple.sort x`. -/
def condC2Tilde (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : Prop := permCondC2Tilde (Tuple.sort x) 𝒜 μ x

lemma condC2Tilde_def (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : condC2Tilde 𝒜 μ x ↔ permCondC2Tilde (Tuple.sort x) 𝒜 μ x := Iff.rfl

@[simp, grind =] lemma condC2Tilde_iff : condC2Tilde 𝒜 μ x ↔ ∀ i ≤ n, ∀ E ∈ 𝒜.sets,
    (𝒜.op E x : ℝ≥0∞) < extOrdStat x (i + 1) → μ (upperTailSet x (i + 1)) ≤ μ Eᶜ := by
  simp [condC2Tilde, upperTailSet_def]

/-- Canonical unreduced condition `(\widetilde{\mathrm{C}}3)` along `Tuple.sort x`. -/
def condC3Tilde (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : Prop := permCondC3Tilde (Tuple.sort x) 𝒜 μ x

lemma condC3Tilde_def (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : condC3Tilde 𝒜 μ x ↔ permCondC3Tilde (Tuple.sort x) 𝒜 μ x := Iff.rfl

@[simp, grind =] lemma condC3Tilde_iff : condC3Tilde 𝒜 μ x ↔
    ∀ i ≤ n, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x i ∧ μ Fᶜ ≤ μ (upperTailSet x (i + 1)) := by
  simp [condC3Tilde, upperTailSet_def]

/-- Reduced condition `(C1*)` indexed over `psiStarSet μ x`. -/
def condC1Star (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : Prop :=
  ∀ k ∈ psiStarSet μ x, ∃ G ∈ 𝒜.sets, 𝒜.op G x = ordStat x k ∧ μ Gᶜ = μ (upperTailSet x (k + 1))

lemma condC1Star_def (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : condC1Star 𝒜 μ x ↔ ∀ k ∈ psiStarSet μ x,
      ∃ G ∈ 𝒜.sets, 𝒜.op G x = ordStat x k ∧ μ Gᶜ = μ (upperTailSet x (k + 1)) := Iff.rfl

@[simp, grind =] lemma condC1Star_iff : condC1Star 𝒜 μ x ↔ ∀ k ∈ psiStarSet μ x,
    ∃ G ∈ 𝒜.sets, 𝒜.op G x = ordStat x k ∧ μ Gᶜ = μ (upperTailSet x (k + 1)) := Iff.rfl

/-- Reduced condition `(C2*)` indexed over `psiStarSet μ x` and block endpoints `psiBlockEnd`. -/
def condC2Star (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : Prop :=
  ∀ k ∈ psiStarSet μ x, ∀ E ∈ 𝒜.sets,
    (𝒜.op E x : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x k + 1) →
      μ (upperTailSet x (psiBlockEnd μ x k + 1)) ≤ μ Eᶜ

lemma condC2Star_def (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : condC2Star 𝒜 μ x ↔ ∀ k ∈ psiStarSet μ x, ∀ E ∈ 𝒜.sets,
      (𝒜.op E x : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x k + 1) →
        μ (upperTailSet x (psiBlockEnd μ x k + 1)) ≤ μ Eᶜ := Iff.rfl

@[simp, grind =] lemma condC2Star_iff : condC2Star 𝒜 μ x ↔ ∀ k ∈ psiStarSet μ x, ∀ E ∈ 𝒜.sets,
    (𝒜.op E x : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x k + 1) →
      μ (upperTailSet x (psiBlockEnd μ x k + 1)) ≤ μ Eᶜ := Iff.rfl

/-- Reduced condition `(C3*)` indexed over `psiStarSet μ x`. -/
def condC3Star (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : Prop :=
  ∀ k ∈ psiStarSet μ x, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ ≤ μ (upperTailSet x (k + 1))

lemma condC3Star_def (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : condC3Star 𝒜 μ x ↔ ∀ k ∈ psiStarSet μ x,
      ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ ≤ μ (upperTailSet x (k + 1)) := Iff.rfl

@[simp, grind =] lemma condC3Star_iff : condC3Star 𝒜 μ x ↔ ∀ k ∈ psiStarSet μ x,
    ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ ≤ μ (upperTailSet x (k + 1)) := Iff.rfl

/-- Reduced condition `(C4*)` indexed over `psiStarSet μ x`. -/
def condC4Star (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : Prop :=
  ∀ k ∈ psiStarSet μ x, ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ = μ (upperTailSet x (k + 1))

lemma condC4Star_def (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) : condC4Star 𝒜 μ x ↔ ∀ k ∈ psiStarSet μ x,
      ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ = μ (upperTailSet x (k + 1)) := Iff.rfl

@[simp, grind =] lemma condC4Star_iff : condC4Star 𝒜 μ x ↔ ∀ k ∈ psiStarSet μ x,
    ∃ F ∈ 𝒜.sets, 𝒜.op F x ≤ ordStat x k ∧ μ Fᶜ = μ (upperTailSet x (k + 1)) := Iff.rfl

end ComparisonConditions

end Papers.arxiv_2103_05627
