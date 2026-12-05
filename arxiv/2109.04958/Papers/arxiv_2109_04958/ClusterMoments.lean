module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Chiaradonna, Nicolas Lanchier,
   "Bidirectional bond percolation model for the spread of information in financial markets",
   arXiv:2109.04958 (v1), https://arxiv.org/abs/2109.04958. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04958.SubtreeIndependence

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration

/-!
# First and Second Cluster Size Moments (Theorems 1 and 2)

Formalizes the closed-form first and second cluster size moments and their corollaries from
Chiaradonna and Lanchier (`arXiv:2109.04958v1`, Sections 2, 4, and 5):

1. **Theorem 1 (`\label{th:first}`) and corollaries**:
   `integral_truncClusterSize_eq`, boundary cases `integral_truncClusterSize_eq_of_mul_eq_one`
   ($\mu p = 1$) and `integral_truncClusterSize_eq_of_mul_mul_eq_one` ($\mu p q = 1$),
   `condIntegral_truncClusterSize_eq`, symmetric $p = q$ specializations
   `integral_truncClusterSize_symmetric_eq` and
   `integral_truncClusterSize_symmetric_eq_of_mul_sq_eq_one` (recovering Jevtić and Lanchier 2020,
   Theorem 4), `truncClusterSize_singularities_erratum_counterexample`,
   `lintegral_infClusterSize_eq` and `integral_infClusterSize_toReal_eq` (subcritical
   infinite-tree limit $\mu p < 1$), and `lintegral_infClusterSize_eq_top_of_supercritical`
   (supercritical divergence $\mu p > 1$).
2. **Theorem 2 (`\label{th:second}`) and quadratic tail decay**:
   `lintegral_infClusterSize_sq_eq` and `integral_infClusterSize_sq_toReal_eq` (exact closed-form
   second moment on the infinite Galton–Watson tree for $\mu p < 1$), `prob_infClusterSize_gt_le`,
   and `exists_quadratic_tail_bound_infClusterSize` ($\mathbb{P}_r(S > n) \le C / n^2$).

## Main declarations

- `integral_truncClusterSize_eq`, `integral_truncClusterSize_eq_of_mul_eq_one`,
  `integral_truncClusterSize_eq_of_mul_mul_eq_one`, `condIntegral_truncClusterSize_eq`,
  `integral_truncClusterSize_symmetric_eq`,
  `integral_truncClusterSize_symmetric_eq_of_mul_sq_eq_one`,
  `truncClusterSize_singularities_erratum_counterexample`, `lintegral_infClusterSize_eq`,
  `integral_infClusterSize_toReal_eq`, `lintegral_infClusterSize_eq_top_of_supercritical`:
  Theorem 1 (`\label{th:first}`) and its finite-radius, boundary, symmetric, subcritical, and
  supercritical corollaries.
- `lintegral_infClusterSize_sq_eq`, `integral_infClusterSize_sq_toReal_eq`,
  `prob_infClusterSize_gt_le`, `exists_quadratic_tail_bound_infClusterSize`: Theorem 2
  (`\label{th:second}`) and quadratic tail decay.

## Source correspondence

- `percolation.tex` (`arXiv:2109.04958v1`):
  - Section 2 (`\label{th:first}`, lines 133–144) & Section 4 (lines 291–341).
  - Section 2 (`\label{th:second}`, lines 150–166) & Section 5 (lines 345–415).

## Formalization notes

In Theorem 1 (`percolation.tex`, line 137) and its symmetric $p = q$
specialization (`percolation.tex`, line 142), the closed-form expressions divide by $1 - \mu p$,
$1 - \mu p q$, and $1 - \mu p^2$ without excluding the removable-singularity loci $\mu p = 1$,
$\mu p q = 1$, and $\mu p^2 = 1$ inside $p, q \in (0, 1)$, $\mu(\{0\}) = 0$, $r \le R$ (where
Lean's totalized division yields $0$, $-7/6$, and $-5/4$ respectively while the true expectations
equal $3/2$, $13/6$, and $9/4$; see `truncClusterSize_singularities_erratum_counterexample` and
`README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2109_04958

/-! ### 0. Private integrability and sum helpers -/

section Helpers

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_natCast_of_sq {μ : Measure ℕ}
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
  h2.mono' (by fun_prop) (Eventually.of_forall fun k ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (show k ≤ k * k by cases k <;> simp [Nat.mul_succ]))

private lemma integrable_natCast_shiftedMinusOne {μ : Measure ℕ}
    (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (shiftedMinusOneLaw μ) := by
  rw [shiftedMinusOneLaw_def,
    integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
  refine hμ1.mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
  simp only [Function.comp_apply, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Nat.sub_le k 1)

private lemma integrable_sq_shiftedMinusOne {μ : Measure ℕ}
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (shiftedMinusOneLaw μ) := by
  rw [shiftedMinusOneLaw_def,
    integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
  refine hμ2.mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
  simp only [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
  nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)]

private lemma integrable_natCast_compoundBernoulli (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν1 : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (p : ℝ) :
    Integrable (fun k : ℕ ↦ (k : ℝ))
      (compoundRandomSumMeasure ν
        (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p))) := by
  have : HasFiniteOffspringMean ν := ⟨inferInstance, hν1⟩
  have : HasFiniteOffspringMean
      (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)) :=
    ⟨inferInstance, ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _⟩
  exact (instHasFiniteOffspringMeanCompoundRandomSumMeasure
    ν (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p))).integrable_natCast

private lemma integrable_sq_compoundBernoulli (ν : Measure ℕ)
    (hν2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) (p : ℝ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2)
      (compoundRandomSumMeasure ν
        (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p))) :=
  integrable_sq_compoundRandomSumMeasure ν
    (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)) hν2
    (ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _)

private lemma integrable_natCast_totalProgeny (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν1 : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (totalProgenyLaw ν m) := by
  have : HasFiniteOffspringMean ν := ⟨inferInstance, hν1⟩
  induction m with
  | zero => rw [totalProgenyLaw_zero]; exact integrable_dirac (by simp)
  | succ m ih =>
    have := instIsProbabilityMeasureTotalProgenyLaw ν m
    have : HasFiniteOffspringMean (totalProgenyLaw ν m) := ⟨inferInstance, ih⟩
    rw [totalProgenyLaw_succ,
      integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
    simpa [Function.comp_def] using
      (instHasFiniteOffspringMeanCompoundRandomSumMeasure
        ν (totalProgenyLaw ν m)).integrable_natCast.add (integrable_const (1 : ℝ))

private lemma integrable_sq_totalProgeny (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (totalProgenyLaw ν m) := by
  induction m with
  | zero => rw [totalProgenyLaw_zero]; exact integrable_dirac (by simp)
  | succ m ih =>
    have := instIsProbabilityMeasureTotalProgenyLaw ν m
    rw [totalProgenyLaw_succ,
      integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
    have h2 := integrable_sq_compoundRandomSumMeasure ν (totalProgenyLaw ν m) hν2 ih
    rw [show ((fun k : ℕ ↦ (k : ℝ) ^ 2) ∘ (· + 1)) =
        fun k : ℕ ↦ (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 from funext fun k ↦ by
      simp only [Function.comp_apply]; push_cast; ring]
    exact (h2.add ((integrable_natCast_of_sq h2).const_mul 2)).add (integrable_const (1 : ℝ))

private lemma integrable_natCast_diffProgeny (ν₁ ν₂ : Measure ℕ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (hν₁ : Integrable (fun k : ℕ ↦ (k : ℝ)) ν₁)
    (hν₂ : Integrable (fun k : ℕ ↦ (k : ℝ)) ν₂) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (diffProgenyLaw ν₁ ν₂ m) := by
  cases m with
  | zero => rw [diffProgenyLaw_zero]; exact integrable_dirac (by simp)
  | succ m =>
    have := instIsProbabilityMeasureTotalProgenyLaw ν₂ m
    have : HasFiniteOffspringMean ν₁ := ⟨inferInstance, hν₁⟩
    have : HasFiniteOffspringMean (totalProgenyLaw ν₂ m) :=
      ⟨inferInstance, integrable_natCast_totalProgeny ν₂ hν₂ m⟩
    rw [diffProgenyLaw_succ,
      integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
    simpa [Function.comp_def] using
      (instHasFiniteOffspringMeanCompoundRandomSumMeasure
        ν₁ (totalProgenyLaw ν₂ m)).integrable_natCast.add (integrable_const (1 : ℝ))

private lemma integrable_sq_diffProgeny (ν₁ ν₂ : Measure ℕ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (hν₁2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν₁)
    (hν₂2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν₂) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (diffProgenyLaw ν₁ ν₂ m) := by
  cases m with
  | zero => rw [diffProgenyLaw_zero]; exact integrable_dirac (by simp)
  | succ m =>
    have := instIsProbabilityMeasureTotalProgenyLaw ν₂ m
    rw [diffProgenyLaw_succ,
      integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
    have h2 := integrable_sq_compoundRandomSumMeasure
      ν₁ (totalProgenyLaw ν₂ m) hν₁2 (integrable_sq_totalProgeny ν₂ hν₂2 m)
    rw [show ((fun k : ℕ ↦ (k : ℝ) ^ 2) ∘ (· + 1)) =
        fun k : ℕ ↦ (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 from funext fun k ↦ by
      simp only [Function.comp_apply]; push_cast; ring]
    exact (h2.add ((integrable_natCast_of_sq h2).const_mul 2)).add (integrable_const (1 : ℝ))

private lemma lintegral_iSup_shift_add_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : ℕ → Ω → ℝ≥0∞} (hmono : Monotone f) (r : ℕ) :
    (⨆ R : ℕ, ∫⁻ c, f R c ∂P) = ⨆ k : ℕ, ∫⁻ c, f (r + k) c ∂P :=
  le_antisymm (iSup_le fun R ↦ (lintegral_mono (hmono (Nat.le_add_right R r))).trans
      (by rw [add_comm]; exact le_iSup (fun k ↦ ∫⁻ c, f (r + k) c ∂P) R))
    (iSup_le fun k ↦ le_iSup (fun m ↦ ∫⁻ c, f m c ∂P) (r + k))

end Helpers

/-! ### 1. Theorem 1 (`\label{th:first}`) and its corollaries -/

section FirstMoment

private lemma truncatedGeomLaw_real_Ici {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {r i : ℕ} (hir : i ≤ r) :
    (truncatedGeomLaw q r).real (Set.Ici i) = q ^ i := by
  induction r, hir using Nat.le_induction with
  | base =>
    have hunion : Set.Ici i = ({i} : Set ℕ) ∪ Set.Ioi i := by
      ext k; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]; omega
    have heq : (truncatedGeomLaw q i) (Set.Ici i) = (truncatedGeomLaw q i) {i} := by
      rw [hunion, measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioi,
        truncatedGeomLaw_Ioi, add_zero]
    rw [Measure.real, heq, truncatedGeomLaw_singleton_eq, ENNReal.toReal_ofReal (pow_nonneg hq0 i)]
  | succ r hir ih =>
    have hstep : (truncatedGeomLaw q (r + 1)) (Set.Ici i) = (truncatedGeomLaw q r) (Set.Ici i) := by
      rw [truncatedGeomLaw_apply, truncatedGeomLaw_apply, Finset.sum_range_succ, add_assoc]
      refine congrArg (_ + ·) ?_
      rw [indicator_of_mem (Set.mem_Ici.mpr hir) (1 : ℕ → ℝ≥0∞),
        indicator_of_mem (Set.mem_Ici.mpr (Nat.le_succ_of_le hir)) (1 : ℕ → ℝ≥0∞),
        Pi.one_apply, Pi.one_apply, mul_one, mul_one,
        ← ENNReal.ofReal_add (mul_nonneg (pow_nonneg hq0 r) (sub_nonneg.mpr hq1))
          (pow_nonneg hq0 (r + 1))]
      rw [mul_one]; refine congrArg ENNReal.ofReal ?_; rw [pow_succ']; ring
    rw [Measure.real, hstep, ← Measure.real, ih]

private lemma isProbabilityMeasure_thinnedOffspringPlusLaw (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (p : ℝ) :
    IsProbabilityMeasure (thinnedOffspringPlusLaw μ p) := by
  rw [thinnedOffspringPlusLaw_def]; infer_instance

private lemma isProbabilityMeasure_thinnedOffspringMinusLaw (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (p : ℝ) :
    IsProbabilityMeasure (thinnedOffspringMinusLaw μ p) := by
  rw [thinnedOffspringMinusLaw_def]; infer_instance

private lemma integrable_ind_highestWetDist (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p q : ℝ) (x : List ℕ) (k : ℕ) :
    Integrable (fun c : BidirGWConfig ↦ if k ≤ highestWetDist c x then (1 : ℝ) else 0)
      (bidirGWMeasure μ p q) :=
  (integrable_const (1 : ℝ)).mono'
    (Measurable.ite (measurableSet_le measurable_const (measurable_highestWetDist x))
      measurable_const measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun c ↦ by split_ifs <;> norm_num)

private lemma integral_ind_highestWetDist (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (p : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {r k : ℕ} (hkr : k ≤ r) :
    ∫ c : BidirGWConfig,
      (if k ≤ highestWetDist c (List.replicate r 0) then (1 : ℝ) else 0)
      ∂bidirGWMeasure μ p q = q ^ k := by
  have heq : (fun c : BidirGWConfig ↦
      if k ≤ highestWetDist c (List.replicate r 0) then (1 : ℝ) else 0) =
      ((fun c : BidirGWConfig ↦ highestWetDist c (List.replicate r 0)) ⁻¹' Set.Ici k).indicator
        (fun _ ↦ (1 : ℝ)) := funext fun c ↦ by simp [Set.indicator]
  rw [heq, integral_indicator_const (1 : ℝ) ((measurable_highestWetDist _) measurableSet_Ici),
    smul_eq_mul, mul_one, Measure.real,
    ← Measure.map_apply (measurable_highestWetDist _) measurableSet_Ici,
    map_highestWetDist_bidirGWMeasure μ p hq0 hq1, List.length_replicate]
  exact truncatedGeomLaw_real_Ici hq0 hq1 hkr

private lemma integrable_subtreeWetSize_real (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (p q : ℝ) (m : ℕ) (u : List ℕ) :
    Integrable (fun c : BidirGWConfig ↦ (subtreeWetSize c m u : ℝ)) (bidirGWMeasure μ p q) := by
  have := isProbabilityMeasure_thinnedOffspringPlusLaw μ p
  have hm := integrable_natCast_totalProgeny (thinnedOffspringPlusLaw μ p)
    (integrable_natCast_compoundBernoulli μ hμ1 p) m
  rwa [← map_subtreeWetSize_bidirGWMeasure μ p q m u,
    integrable_map_measure (by fun_prop) (measurable_subtreeWetSize m u).aemeasurable] at hm

private lemma integrable_subtreeDiffWetSize_real (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (p q : ℝ) (m : ℕ) (u : List ℕ) :
    Integrable (fun c : BidirGWConfig ↦ (subtreeDiffWetSize c m u 0 : ℝ))
      (bidirGWMeasure μ p q) := by
  have := isProbabilityMeasure_thinnedOffspringPlusLaw μ p
  have := isProbabilityMeasure_thinnedOffspringMinusLaw μ p
  have hm := integrable_natCast_diffProgeny (thinnedOffspringMinusLaw μ p)
    (thinnedOffspringPlusLaw μ p)
    (integrable_natCast_compoundBernoulli _ (integrable_natCast_shiftedMinusOne hμ1) p)
    (integrable_natCast_compoundBernoulli μ hμ1 p) m
  rwa [← map_subtreeDiffWetSize_zero_bidirGWMeasure μ hμ0 p q m u,
    integrable_map_measure (by fun_prop) (measurable_subtreeDiffWetSize m u 0).aemeasurable] at hm

private lemma integrable_ind_mul_subtreeDiffWetSize (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (p q : ℝ) {r R i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    Integrable (fun c : BidirGWConfig ↦
      (if i ≤ highestWetDist c (List.replicate r 0) then (1 : ℝ) else 0) *
        (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ))
      (bidirGWMeasure μ p q) :=
  ((indepFun_highestWetDist_subtreeDiffWetSize μ p q R r i hi1 hir).comp
    (measurable_of_countable (fun d : ℕ ↦ if i ≤ d then (1 : ℝ) else 0))
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ)))).integrable_mul
    (integrable_ind_highestWetDist μ p q (List.replicate r 0) i)
    (integrable_subtreeDiffWetSize_real μ hμ0 hμ1 p q
      (R - (r - i)) (List.replicate (r - i) 0))

private lemma truncClusterSize_ae_eq_sum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (p q : ℝ) {r R : ℕ} (hrR : r ≤ R) :
    (fun c : BidirGWConfig ↦ (truncClusterSize c R (List.replicate r 0) : ℝ)) =ᵐ[
        bidirGWMeasure μ p q]
      fun c ↦ (subtreeWetSize c (R - r) (List.replicate r 0) : ℝ) +
        ∑ i ∈ Finset.Icc 1 r,
          (if i ≤ highestWetDist c (List.replicate r 0) then (1 : ℝ) else 0) *
            (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ) := by
  filter_upwards [ae_replicate_zero_mem_ulamHarrisAliveSet μ hμ0 p q r] with c hc
  have hlen : (List.replicate r 0).length = r := List.length_replicate
  have hD : highestWetDist c (List.replicate r 0) ≤ r := by
    simpa [hlen] using highestWetDist_le_length c (List.replicate r 0)
  rw [truncClusterSize_eq_sum hc (by rw [hlen]; exact hrR), Nat.cast_add, Nat.cast_sum]
  congr 1
  · rw [hlen]
  · have hsub : Finset.Icc 1 (highestWetDist c (List.replicate r 0)) =
        (Finset.Icc 1 r).filter (fun i ↦ i ≤ highestWetDist c (List.replicate r 0)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hsub, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htake : (List.replicate r 0).take ((List.replicate r 0).length - i) =
        List.replicate (r - i) 0 := by
      rw [hlen, List.take_replicate, Nat.min_eq_left (Nat.sub_le r i)]
    have hget : (List.replicate r 0).getD ((List.replicate r 0).length - i) 0 = 0 := by
      rw [hlen, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
    rw [htake, hget]; split_ifs <;> simp

private lemma integral_truncClusterSize_eq_sum_geom (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r R : ℕ} (hrR : r ≤ R) (hν1 : offspringMean μ * p ≠ 1) :
    ∫ c, (truncClusterSize c R (List.replicate r 0) : ℝ) ∂bidirGWMeasure μ p q =
      (1 - (offspringMean μ * p) ^ (R - r + 1)) / (1 - offspringMean μ * p) +
        ((1 + (offspringMean μ - 1) * p / (1 - offspringMean μ * p)) *
            (q * ((1 - q ^ r) / (1 - q))) -
          ((offspringMean μ - 1) * p / (1 - offspringMean μ * p)) *
            (q * (offspringMean μ * p) ^ (R - r + 1)) *
            ∑ j ∈ Finset.range r, (q * (offspringMean μ * p)) ^ j) := by
  let P := bidirGWMeasure μ p q
  let nuPlus := thinnedOffspringPlusLaw μ p
  let nuMinus := thinnedOffspringMinusLaw μ p
  have : IsProbabilityMeasure nuPlus := isProbabilityMeasure_thinnedOffspringPlusLaw μ p
  have : IsProbabilityMeasure nuMinus := isProbabilityMeasure_thinnedOffspringMinusLaw μ p
  have hplus_mean : offspringMean nuPlus = offspringMean μ * p :=
    offspringMean_thinnedOffspringPlusLaw μ hμ1 hp0 hp1
  have hminus_mean : offspringMean nuMinus = (offspringMean μ - 1) * p :=
    offspringMean_thinnedOffspringMinusLaw μ hμ0 hμ1 hp0 hp1
  have hplus_int := integrable_natCast_compoundBernoulli μ hμ1 p
  have hminus_int :=
    integrable_natCast_compoundBernoulli _ (integrable_natCast_shiftedMinusOne hμ1) p
  have hterm_int : ∀ i ∈ Finset.Icc 1 r,
      Integrable (fun c : BidirGWConfig ↦
        (if i ≤ highestWetDist c (List.replicate r 0) then (1 : ℝ) else 0) *
          (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ)) P := fun i hi ↦
    integrable_ind_mul_subtreeDiffWetSize μ hμ0 hμ1 p q
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  rw [integral_congr_ae (truncClusterSize_ae_eq_sum μ hμ0 p q hrR),
    integral_add (integrable_subtreeWetSize_real μ hμ1 p q _ _)
      (integrable_finset_sum_real _ hterm_int),
    integral_finset_sum_real _ hterm_int]
  have hE_S₀ : ∫ c, (subtreeWetSize c (R - r) (List.replicate r 0) : ℝ) ∂P =
      (1 - (offspringMean μ * p) ^ (R - r + 1)) / (1 - offspringMean μ * p) := by
    rw [← integral_map (measurable_subtreeWetSize _ _).aemeasurable
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable,
      map_subtreeWetSize_bidirGWMeasure μ p q,
      integral_totalProgenyLaw nuPlus hplus_int (hplus_mean ▸ hν1), hplus_mean]
  have hE_term : ∀ i ∈ Finset.Icc 1 r,
      ∫ c, (if i ≤ highestWetDist c (List.replicate r 0) then (1 : ℝ) else 0) *
        (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ) ∂P =
      q ^ i * (1 + (offspringMean μ - 1) * p *
        ((1 - (offspringMean μ * p) ^ (R - r + i)) / (1 - offspringMean μ * p))) := by
    intro i hi; have hi_b := Finset.mem_Icc.mp hi
    let ind : BidirGWConfig → ℝ :=
      fun c ↦ if i ≤ highestWetDist c (List.replicate r 0) then 1 else 0
    have hind_meas : Measurable ind :=
      Measurable.ite (measurableSet_le measurable_const (measurable_highestWetDist _))
        measurable_const measurable_const
    have hSi_meas : Measurable (fun c : BidirGWConfig ↦
        (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_subtreeDiffWetSize _ _ _)
    have hindep : IndepFun ind
        (fun c : BidirGWConfig ↦
          (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ)) P :=
      (indepFun_highestWetDist_subtreeDiffWetSize μ p q R r i hi_b.1 hi_b.2).comp
        (measurable_of_countable (fun d : ℕ ↦ if i ≤ d then (1 : ℝ) else 0))
        (measurable_of_countable (fun n : ℕ ↦ (n : ℝ)))
    change ∫ c, (ind * fun c ↦
      (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ)) c ∂P = _
    rw [hindep.integral_mul_eq_mul_integral
      hind_meas.aestronglyMeasurable hSi_meas.aestronglyMeasurable,
      integral_ind_highestWetDist μ p hq0 hq1.le hi_b.2]
    have hm_eq : R - (r - i) = (R - r + i - 1) + 1 := by omega
    have hm_eq2 : (R - r + i - 1) + 1 = R - r + i := by omega
    rw [← integral_map (measurable_subtreeDiffWetSize _ _ _).aemeasurable
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable,
      map_subtreeDiffWetSize_zero_bidirGWMeasure μ hμ0 p q, hm_eq,
      integral_diffProgenyLaw nuMinus nuPlus hminus_int hplus_int,
      integral_totalProgenyLaw nuPlus hplus_int (hplus_mean ▸ hν1), hminus_mean, hplus_mean, hm_eq2]
  rw [hE_S₀, Finset.sum_congr rfl hE_term]
  have hIcc : Finset.Icc 1 r = (Finset.range r).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    cases k with | zero => simp | succ j => simp
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  set m := offspringMean μ
  have h1 : 1 - m * p ≠ 0 := sub_ne_zero.mpr hν1.symm
  have hsplit_sum : (∑ j ∈ Finset.range r, q ^ (j + 1) * (1 + (m - 1) * p *
        ((1 - (m * p) ^ (R - r + (j + 1))) / (1 - m * p)))) =
      (1 + (m - 1) * p / (1 - m * p)) * (q * ∑ j ∈ Finset.range r, q ^ j) -
        ((m - 1) * p / (1 - m * p)) * (q * (m * p) ^ (R - r + 1)) *
          ∑ j ∈ Finset.range r, (q * (m * p)) ^ j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (m * p) ^ (R - r + (j + 1)) = (m * p) ^ (R - r + 1) * (m * p) ^ j := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, pow_succ', mul_pow]; field_simp [h1]; ring
  rw [hsplit_sum, geom_sum_eq hq1.ne,
    ← neg_div_neg_eq (q ^ r - 1) (q - 1), neg_sub, neg_sub]

/-- **Theorem 1 (`\label{th:first}`)**: for $\mu(\{0\}) = 0$, $p \in [0, 1]$, $q \in [0, 1)$,
$r \le R$, $\mu p \ne 1$, and $\mu p q \ne 1$, the first moment of the truncated wet cluster size
starting at distance $r$ from the root equals
$$E_r(S) = \frac{1}{1 - \mu p} \left(1 + q\left(\frac{1 - q^r}{1 - q}\right)(1 - p) -
(\mu p)^{R - r + 1}\left(\frac{1 - pq(1 + (\mu - 1)(\mu pq)^r)}{1 - \mu pq}\right)\right).$$ -/
theorem integral_truncClusterSize_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r R : ℕ} (hrR : r ≤ R)
    (hν1 : offspringMean μ * p ≠ 1) (hνq1 : offspringMean μ * p * q ≠ 1) :
    ∫ c, (truncClusterSize c R (List.replicate r 0) : ℝ) ∂bidirGWMeasure μ p q =
      (1 / (1 - offspringMean μ * p)) *
        (1 + q * ((1 - q ^ r) / (1 - q)) * (1 - p) -
          (offspringMean μ * p) ^ (R - r + 1) *
            ((1 - p * q * (1 + (offspringMean μ - 1) * (offspringMean μ * p * q) ^ r)) /
              (1 - offspringMean μ * p * q))) := by
  have h1 : 1 - offspringMean μ * p ≠ 0 := sub_ne_zero.mpr hν1.symm
  have hq_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hmq_ne : 1 - offspringMean μ * p * q ≠ 0 := sub_ne_zero.mpr hνq1.symm
  have hqmp_ne : q * (offspringMean μ * p) ≠ 1 := fun heq ↦ hνq1 (by linarith)
  rw [integral_truncClusterSize_eq_sum_geom μ hμ0 hμ1 hp0 hp1 hq0 hq1 hrR hν1,
    geom_sum_eq hqmp_ne,
    ← neg_div_neg_eq ((q * (offspringMean μ * p)) ^ r - 1) (q * (offspringMean μ * p) - 1),
    neg_sub, neg_sub, show q * (offspringMean μ * p) = offspringMean μ * p * q by ring]
  field_simp [h1, hq_ne, hmq_ne]; ring

/-- **Theorem 1 critical boundary ($\mu p = 1$)** (`\label{th:first}`): when $\mu p = 1$ and
$q \in [0, 1)$, the expected truncated cluster size is
$$E_r(S) = (R - r + 1) + \sum_{i = 1}^r q^i\bigl(1 + (\mu - 1)p(R - r + i)\bigr).$$ -/
theorem integral_truncClusterSize_eq_of_mul_eq_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r R : ℕ} (hrR : r ≤ R) (hν1 : offspringMean μ * p = 1) :
    ∫ c, (truncClusterSize c R (List.replicate r 0) : ℝ) ∂bidirGWMeasure μ p q =
      ((R - r : ℕ) : ℝ) + 1 +
        ∑ i ∈ Finset.Icc 1 r,
          q ^ i * (1 + (offspringMean μ - 1) * p * (((R - r + i - 1 : ℕ) : ℝ) + 1)) := by
  let P := bidirGWMeasure μ p q
  let nuPlus := thinnedOffspringPlusLaw μ p
  let nuMinus := thinnedOffspringMinusLaw μ p
  have : IsProbabilityMeasure nuPlus := isProbabilityMeasure_thinnedOffspringPlusLaw μ p
  have : IsProbabilityMeasure nuMinus := isProbabilityMeasure_thinnedOffspringMinusLaw μ p
  have hplus_mean : offspringMean nuPlus = 1 :=
    (offspringMean_thinnedOffspringPlusLaw μ hμ1 hp0 hp1).trans hν1
  have hminus_mean : offspringMean nuMinus = (offspringMean μ - 1) * p :=
    offspringMean_thinnedOffspringMinusLaw μ hμ0 hμ1 hp0 hp1
  have hplus_int := integrable_natCast_compoundBernoulli μ hμ1 p
  have hminus_int :=
    integrable_natCast_compoundBernoulli _ (integrable_natCast_shiftedMinusOne hμ1) p
  have hterm_int : ∀ i ∈ Finset.Icc 1 r,
      Integrable (fun c : BidirGWConfig ↦
        (if i ≤ highestWetDist c (List.replicate r 0) then (1 : ℝ) else 0) *
          (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ)) P := fun i hi ↦
    integrable_ind_mul_subtreeDiffWetSize μ hμ0 hμ1 p q
      (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  rw [integral_congr_ae (truncClusterSize_ae_eq_sum μ hμ0 p q hrR),
    integral_add (integrable_subtreeWetSize_real μ hμ1 p q _ _)
      (integrable_finset_sum_real _ hterm_int),
    integral_finset_sum_real _ hterm_int]
  congr 1
  · rw [← integral_map (measurable_subtreeWetSize _ _).aemeasurable
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable,
      map_subtreeWetSize_bidirGWMeasure μ p q,
      integral_totalProgenyLaw_of_eq_one nuPlus hplus_int hplus_mean]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_b := Finset.mem_Icc.mp hi
    let ind : BidirGWConfig → ℝ :=
      fun c ↦ if i ≤ highestWetDist c (List.replicate r 0) then 1 else 0
    have hind_meas : Measurable ind :=
      Measurable.ite (measurableSet_le measurable_const (measurable_highestWetDist _))
        measurable_const measurable_const
    have hSi_meas : Measurable (fun c : BidirGWConfig ↦
        (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ)) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_subtreeDiffWetSize _ _ _)
    have hindep : IndepFun ind
        (fun c : BidirGWConfig ↦
          (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ)) P :=
      (indepFun_highestWetDist_subtreeDiffWetSize μ p q R r i hi_b.1 hi_b.2).comp
        (measurable_of_countable (fun d : ℕ ↦ if i ≤ d then (1 : ℝ) else 0))
        (measurable_of_countable (fun n : ℕ ↦ (n : ℝ)))
    change ∫ c, (ind * fun c ↦
      (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ)) c ∂P = _
    rw [hindep.integral_mul_eq_mul_integral
      hind_meas.aestronglyMeasurable hSi_meas.aestronglyMeasurable,
      integral_ind_highestWetDist μ p hq0 hq1.le hi_b.2]
    have hm_eq : R - (r - i) = (R - r + i - 1) + 1 := by omega
    rw [← integral_map (measurable_subtreeDiffWetSize _ _ _).aemeasurable
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable,
      map_subtreeDiffWetSize_zero_bidirGWMeasure μ hμ0 p q, hm_eq,
      integral_diffProgenyLaw nuMinus nuPlus hminus_int hplus_int,
      integral_totalProgenyLaw_of_eq_one nuPlus hplus_int hplus_mean, hminus_mean]

/-- **Theorem 1 removable-singularity boundary ($\mu p q = 1$, $\mu p \ne 1$)**
(`\label{th:first}`): when $\mu p \ne 1$, $\mu p q = 1$, and $q \in [0, 1)$,
$$E_r(S) = \frac{1}{1 - \mu p}\Bigl(1 + q\frac{1 - q^r}{1 - q}(1 - p) -
(\mu p)^{R - r + 1}\bigl(1 + r(\mu - 1)pq\bigr)\Bigr).$$ -/
theorem integral_truncClusterSize_eq_of_mul_mul_eq_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r R : ℕ} (hrR : r ≤ R)
    (hν1 : offspringMean μ * p ≠ 1) (hνq1 : offspringMean μ * p * q = 1) :
    ∫ c, (truncClusterSize c R (List.replicate r 0) : ℝ) ∂bidirGWMeasure μ p q =
      (1 / (1 - offspringMean μ * p)) *
        (1 + q * ((1 - q ^ r) / (1 - q)) * (1 - p) -
          (offspringMean μ * p) ^ (R - r + 1) *
            (1 + (r : ℝ) * (offspringMean μ - 1) * p * q)) := by
  have h1 : 1 - offspringMean μ * p ≠ 0 := sub_ne_zero.mpr hν1.symm
  have hq_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hqmp_eq : q * (offspringMean μ * p) = 1 := by linarith
  rw [integral_truncClusterSize_eq_sum_geom μ hμ0 hμ1 hp0 hp1 hq0 hq1 hrR hν1]
  simp only [hqmp_eq, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp [h1, hq_ne]; ring

/-- Conditional expectation form of Theorem 1 given that the source vertex `List.replicate r 0`
is alive in the Galton–Watson tree (`\label{th:first}`). -/
theorem condIntegral_truncClusterSize_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r R : ℕ} (hrR : r ≤ R)
    (hν1 : offspringMean μ * p ≠ 1) (hνq1 : offspringMean μ * p * q ≠ 1) :
    ((bidirGWMeasure μ p q).real {c | List.replicate r 0 ∈ ulamHarrisAliveSet c.1})⁻¹ *
        ∫ c in {c | List.replicate r 0 ∈ ulamHarrisAliveSet c.1},
          (truncClusterSize c R (List.replicate r 0) : ℝ) ∂bidirGWMeasure μ p q =
      (1 / (1 - offspringMean μ * p)) *
        (1 + q * ((1 - q ^ r) / (1 - q)) * (1 - p) -
          (offspringMean μ * p) ^ (R - r + 1) *
            ((1 - p * q * (1 + (offspringMean μ - 1) * (offspringMean μ * p * q) ^ r)) /
              (1 - offspringMean μ * p * q))) := by
  have hcompl : (bidirGWMeasure μ p q)
      {c | List.replicate r 0 ∈ ulamHarrisAliveSet c.1}ᶜ = 0 :=
    ae_iff.mp (ae_replicate_zero_mem_ulamHarrisAliveSet μ hμ0 p q r)
  rw [bidirGWMeasure_real_replicate_zero_mem_ulamHarrisAliveSet μ hμ0 p q r, inv_one, one_mul,
    setIntegral_congr_set (ae_eq_univ.mpr hcompl), setIntegral_univ,
    integral_truncClusterSize_eq μ hμ0 hμ1 hp0 hp1 hq0 hq1 hrR hν1 hνq1]

/-- **Symmetric specialization $p = q$ of Theorem 1** (`percolation.tex`, line 142), recovering
Jevtić and Lanchier (2020, Theorem 4). -/
theorem integral_truncClusterSize_symmetric_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {r R : ℕ} (hrR : r ≤ R)
    (hν1 : offspringMean μ * p ≠ 1) (hν2 : offspringMean μ * p ^ 2 ≠ 1) :
    ∫ c, (truncClusterSize c R (List.replicate r 0) : ℝ) ∂bidirGWMeasure μ p p =
      (1 / (1 - offspringMean μ * p)) *
        (1 + p * (1 - p ^ r) -
          (offspringMean μ * p) ^ (R - r + 1) *
            ((1 - p ^ 2 * (1 + (offspringMean μ - 1) * (offspringMean μ * p ^ 2) ^ r)) /
              (1 - offspringMean μ * p ^ 2))) := by
  have hνpp : offspringMean μ * p * p ≠ 1 := by convert hν2 using 1; ring
  rw [integral_truncClusterSize_eq μ hμ0 hμ1 hp0 hp1.le hp0 hp1 hrR hν1 hνpp]
  field_simp [sub_ne_zero.mpr hp1.ne', sub_ne_zero.mpr hν1.symm,
    sub_ne_zero.mpr hν2.symm, sub_ne_zero.mpr hνpp.symm]

/-- **Symmetric specialization $p = q$ boundary ($\mu p \ne 1$, $\mu p^2 = 1$)**
(`percolation.tex`, line 142). -/
theorem integral_truncClusterSize_symmetric_eq_of_mul_sq_eq_one (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {r R : ℕ} (hrR : r ≤ R)
    (hν1 : offspringMean μ * p ≠ 1) (hν2 : offspringMean μ * p ^ 2 = 1) :
    ∫ c, (truncClusterSize c R (List.replicate r 0) : ℝ) ∂bidirGWMeasure μ p p =
      (1 / (1 - offspringMean μ * p)) *
        (1 + p * (1 - p ^ r) -
          (offspringMean μ * p) ^ (R - r + 1) *
            (1 + (r : ℝ) * (offspringMean μ - 1) * p ^ 2)) := by
  have hνpp : offspringMean μ * p * p = 1 := by convert hν2 using 1; ring
  rw [integral_truncClusterSize_eq_of_mul_mul_eq_one μ hμ0 hμ1 hp0 hp1.le hp0 hp1 hrR hν1 hνpp]
  field_simp [sub_ne_zero.mpr hp1.ne', sub_ne_zero.mpr hν1.symm]

/-- **Source discrepancy counterexamples (`\label{th:first}` and line 142 removable
singularities)**:
under the standing assumptions $p, q \in (0, 1)$, $\mu(\{0\}) = 0$, $r \le R$, the literal
closed-form expressions in Theorem 1 and its $p = q$ specialization divide by $0$ (evaluating to
$0$, $-7/6$, and $-5/4$ in Lean) while the true expected cluster sizes equal $3/2$, $13/6$, and
$9/4$ respectively. -/
theorem truncClusterSize_singularities_erratum_counterexample :
    (let μ : Measure ℕ := Measure.dirac 2; let p : ℝ := 1 / 2; let q : ℝ := 1 / 3
      IsProbabilityMeasure μ ∧ μ {0} = 0 ∧ 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
        offspringMean μ * p = 1 ∧
        (1 / (1 - offspringMean μ * p)) *
          (1 + q * ((1 - q ^ 1) / (1 - q)) * (1 - p) -
            (offspringMean μ * p) ^ (1 - 1 + 1) *
              ((1 - p * q * (1 + (offspringMean μ - 1) * (offspringMean μ * p * q) ^ 1)) /
                (1 - offspringMean μ * p * q))) = 0 ∧
        ∫ c, (truncClusterSize c 1 (List.replicate 1 0) : ℝ) ∂bidirGWMeasure μ p q = 3 / 2) ∧
    (let μ : Measure ℕ := Measure.dirac 3; let p : ℝ := 2 / 3; let q : ℝ := 1 / 2
      IsProbabilityMeasure μ ∧ μ {0} = 0 ∧ 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
        offspringMean μ * p ≠ 1 ∧ offspringMean μ * p * q = 1 ∧
        (1 / (1 - offspringMean μ * p)) *
          (1 + q * ((1 - q ^ 1) / (1 - q)) * (1 - p) -
            (offspringMean μ * p) ^ (1 - 1 + 1) *
              ((1 - p * q * (1 + (offspringMean μ - 1) * (offspringMean μ * p * q) ^ 1)) /
                (1 - offspringMean μ * p * q))) = -7 / 6 ∧
        ∫ c, (truncClusterSize c 1 (List.replicate 1 0) : ℝ) ∂bidirGWMeasure μ p q = 13 / 6) ∧
    (let μ : Measure ℕ := Measure.dirac 4; let p : ℝ := 1 / 2
      IsProbabilityMeasure μ ∧ μ {0} = 0 ∧ 0 < p ∧ p < 1 ∧
        offspringMean μ * p ≠ 1 ∧ offspringMean μ * p ^ 2 = 1 ∧
        (1 / (1 - offspringMean μ * p)) *
          (1 + p * (1 - p ^ 1) -
            (offspringMean μ * p) ^ (1 - 1 + 1) *
              ((1 - p ^ 2 * (1 + (offspringMean μ - 1) * (offspringMean μ * p ^ 2) ^ 1)) /
                (1 - offspringMean μ * p ^ 2))) = -5 / 4 ∧
        ∫ c, (truncClusterSize c 1 (List.replicate 1 0) : ℝ) ∂bidirGWMeasure μ p p = 9 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ p q
    have hmean : offspringMean μ = 2 := by dsimp [μ]; rw [offspringMean_dirac]; norm_num
    have htrue : ∫ c, (truncClusterSize c 1 (List.replicate 1 0) : ℝ) ∂bidirGWMeasure μ p q =
        3 / 2 := by
      rw [integral_truncClusterSize_eq_of_mul_eq_one μ (by simp [μ]) (integrable_dirac (by simp))
        (by norm_num [p]) (by norm_num [p]) (by norm_num [q]) (by norm_num [q]) le_rfl
        (by rw [hmean]; norm_num [p])]
      simp [hmean, p, q]; norm_num
    refine ⟨inferInstance, by simp [μ], by norm_num [p], by norm_num [p], by norm_num [q],
      by norm_num [q], by rw [hmean]; norm_num [p], ?_, htrue⟩
    rw [hmean]; norm_num [p, q]
  · intro μ p q
    have hmean : offspringMean μ = 3 := by dsimp [μ]; rw [offspringMean_dirac]; norm_num
    have htrue : ∫ c, (truncClusterSize c 1 (List.replicate 1 0) : ℝ) ∂bidirGWMeasure μ p q =
        13 / 6 := by
      rw [integral_truncClusterSize_eq_of_mul_mul_eq_one μ (by simp [μ])
        (integrable_dirac (by simp)) (by norm_num [p]) (by norm_num [p]) (by norm_num [q])
        (by norm_num [q]) le_rfl (by rw [hmean]; norm_num [p]) (by rw [hmean]; norm_num [p, q])]
      rw [hmean]; norm_num [p, q]
    refine ⟨inferInstance, by simp [μ], by norm_num [p], by norm_num [p], by norm_num [q],
      by norm_num [q], by rw [hmean]; norm_num [p], by rw [hmean]; norm_num [p, q], ?_, htrue⟩
    rw [hmean]; norm_num [p, q]
  · intro μ p
    have hmean : offspringMean μ = 4 := by dsimp [μ]; rw [offspringMean_dirac]; norm_num
    have htrue : ∫ c, (truncClusterSize c 1 (List.replicate 1 0) : ℝ) ∂bidirGWMeasure μ p p =
        9 / 4 := by
      rw [integral_truncClusterSize_symmetric_eq_of_mul_sq_eq_one μ (by simp [μ])
        (integrable_dirac (by simp)) (by norm_num [p]) (by norm_num [p]) le_rfl
        (by rw [hmean]; norm_num [p]) (by rw [hmean]; norm_num [p])]
      rw [hmean]; norm_num [p]
    refine ⟨inferInstance, by simp [μ], by norm_num [p], by norm_num [p],
      by rw [hmean]; norm_num [p], by rw [hmean]; norm_num [p], ?_, htrue⟩
    rw [hmean]; norm_num [p]

private lemma monotone_truncClusterSize (c : BidirGWConfig) (x : List ℕ) :
    Monotone (fun R : ℕ ↦ truncClusterSize c R x) := by
  intro R₁ R₂ hR; refine Finset.card_le_card fun y hy ↦ ?_; classical
  simp only [truncWetFinset_def, Finset.mem_filter, mem_ulamHarrisBallFinset] at hy ⊢
  exact ⟨⟨hy.1.1.trans hR, hy.1.2⟩, truncBidirReachable_mono_radius hR hy.2⟩

/-- **Subcritical infinite-tree first moment (`ℝ≥0∞`-valued)** (`percolation.tex`, line 140):
when $\mu p < 1$,
$$\mathbb{E}_r[\mathrm{card}(\mathscr{C})] =
\frac{1}{1 - \mu p}\left(1 + q\left(\frac{1 - q^r}{1 - q}\right)(1 - p)\right).$$ -/
theorem lintegral_infClusterSize_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsub : offspringMean μ * p < 1) (r : ℕ) :
    ∫⁻ c, infClusterSize c (List.replicate r 0) ∂bidirGWMeasure μ p q =
      ENNReal.ofReal
        ((1 / (1 - offspringMean μ * p)) * (1 + q * ((1 - q ^ r) / (1 - q)) * (1 - p))) := by
  let P := bidirGWMeasure μ p q
  let x := List.replicate r 0
  have hae_sup : (fun c : BidirGWConfig ↦ infClusterSize c x) =ᵐ[P]
      fun c ↦ ⨆ R : ℕ, (truncClusterSize c R x : ℝ≥0∞) := by
    filter_upwards [ae_replicate_zero_mem_ulamHarrisAliveSet μ hμ0 p q r] with c hc
    exact infClusterSize_eq_iSup_truncClusterSize hc
  have hmono : Monotone (fun R : ℕ ↦ fun c : BidirGWConfig ↦ (truncClusterSize c R x : ℝ≥0∞)) :=
    fun R₁ R₂ hR c ↦ Nat.cast_le.mpr (monotone_truncClusterSize c x hR)
  have hmeas : ∀ R : ℕ, Measurable (fun c : BidirGWConfig ↦ (truncClusterSize c R x : ℝ≥0∞)) :=
    fun R ↦ (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_truncClusterSize R x)
  rw [lintegral_congr_ae hae_sup, lintegral_iSup hmeas hmono]
  have hsub_nn : 0 ≤ offspringMean μ * p := mul_nonneg (offspringMean_nonneg μ) hp0
  have hνq1 : offspringMean μ * p * q ≠ 1 :=
    (calc offspringMean μ * p * q ≤ offspringMean μ * p * 1 :=
          mul_le_mul_of_nonneg_left hq1.le hsub_nn
      _ < 1 := by linarith).ne
  let L := (1 / (1 - offspringMean μ * p)) * (1 + q * ((1 - q ^ r) / (1 - q)) * (1 - p))
  have ht_real : Tendsto (fun k : ℕ ↦ ∫ c, (truncClusterSize c (r + k) x : ℝ) ∂P) atTop (𝓝 L) := by
    have heq_k : (fun k : ℕ ↦ ∫ c, (truncClusterSize c (r + k) x : ℝ) ∂P) =
        fun k : ℕ ↦ L - (1 / (1 - offspringMean μ * p)) *
          ((1 - p * q * (1 + (offspringMean μ - 1) * (offspringMean μ * p * q) ^ r)) /
            (1 - offspringMean μ * p * q)) * (offspringMean μ * p) ^ (k + 1) := by
      funext k
      rw [integral_truncClusterSize_eq μ hμ0 hμ1 hp0 hp1 hq0 hq1
        (Nat.le_add_right r k) hsub.ne hνq1, Nat.add_sub_cancel_left]
      dsimp [L]; ring
    rw [heq_k]
    simpa using tendsto_const_nhds.sub (((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one hsub_nn hsub)).const_mul _)
  have ht_enn : Tendsto (fun k : ℕ ↦ ∫⁻ c, (truncClusterSize c (r + k) x : ℝ≥0∞) ∂P) atTop
      (𝓝 (ENNReal.ofReal L)) := by
    have heq_enn : (fun k : ℕ ↦ ∫⁻ c, (truncClusterSize c (r + k) x : ℝ≥0∞) ∂P) =
        fun k : ℕ ↦ ENNReal.ofReal (∫ c, (truncClusterSize c (r + k) x : ℝ) ∂P) := by
      funext k
      have hint : Integrable (fun c : BidirGWConfig ↦ (truncClusterSize c (r + k) x : ℝ)) P := by
        rw [integrable_congr (truncClusterSize_ae_eq_sum μ hμ0 p q (Nat.le_add_right r k))]
        exact (integrable_subtreeWetSize_real μ hμ1 p q _ _).add
          (integrable_finset_sum_real _ fun i hi ↦
            integrable_ind_mul_subtreeDiffWetSize μ hμ0 hμ1 p q
              (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      dsimp [x, P]; simp
    rw [heq_enn]; exact (ENNReal.continuous_ofReal.tendsto L).comp ht_real
  rw [lintegral_iSup_shift_add_left P hmono r]
  exact tendsto_nhds_unique
    (tendsto_atTop_iSup fun k₁ k₂ hk ↦ lintegral_mono (hmono (Nat.add_le_add_left hk r))) ht_enn

/-- **Subcritical infinite-tree first moment (`ℝ`-valued)** (`percolation.tex`, line 140). -/
theorem integral_infClusterSize_toReal_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsub : offspringMean μ * p < 1) (r : ℕ) :
    ∫ c, (infClusterSize c (List.replicate r 0)).toReal ∂bidirGWMeasure μ p q =
      (1 / (1 - offspringMean μ * p)) * (1 + q * ((1 - q ^ r) / (1 - q)) * (1 - p)) := by
  have hlint := lintegral_infClusterSize_eq μ hμ0 hμ1 hp0 hp1 hq0 hq1 hsub r
  have hae_fin : ∀ᵐ c ∂bidirGWMeasure μ p q, infClusterSize c (List.replicate r 0) < ∞ :=
    ae_lt_top (measurable_infClusterSize _) (hlint ▸ ENNReal.ofReal_ne_top)
  rw [integral_toReal (measurable_infClusterSize _).aemeasurable hae_fin, hlint]
  have h1 : 0 < 1 - offspringMean μ * p := sub_pos.mpr hsub
  have hq_nn : 0 ≤ (1 - q ^ r) / (1 - q) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)) (sub_nonneg.mpr hq1.le)
  have hp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  exact ENNReal.toReal_ofReal (by positivity)

/-- **Supercritical infinite-tree first moment divergence** (`percolation.tex`, line 138): when
$\mu p > 1$, the expected cluster size on the infinite Galton–Watson tree is $\infty$. -/
theorem lintegral_infClusterSize_eq_top_of_supercritical (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℝ)
    (hsup : 1 < offspringMean μ * p) (r : ℕ) :
    ∫⁻ c, infClusterSize c (List.replicate r 0) ∂bidirGWMeasure μ p q = ⊤ := by
  let P := bidirGWMeasure μ p q
  let x := List.replicate r 0
  let nuPlus := thinnedOffspringPlusLaw μ p
  have : IsProbabilityMeasure nuPlus := isProbabilityMeasure_thinnedOffspringPlusLaw μ p
  have hplus_mean : offspringMean nuPlus = offspringMean μ * p :=
    offspringMean_thinnedOffspringPlusLaw μ hμ1 hp0 hp1
  have hplus_int := integrable_natCast_compoundBernoulli μ hμ1 p
  have hle_inf : ∀ k : ℕ,
      ENNReal.ofReal (((offspringMean μ * p) ^ (k + 1) - 1) / (offspringMean μ * p - 1)) ≤
        ∫⁻ c, infClusterSize c x ∂P := by
    intro k
    have hE_sub : ∫ c, (subtreeWetSize c k x : ℝ) ∂P =
        ((offspringMean μ * p) ^ (k + 1) - 1) / (offspringMean μ * p - 1) := by
      rw [← integral_map (measurable_subtreeWetSize k x).aemeasurable
          (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable,
        map_subtreeWetSize_bidirGWMeasure μ p q,
        integral_totalProgenyLaw nuPlus hplus_int (hplus_mean ▸ hsup.ne'), hplus_mean,
        ← neg_div_neg_eq (1 - (offspringMean μ * p) ^ (k + 1)) (1 - offspringMean μ * p),
        neg_sub, neg_sub]
    have hae_le : (fun c : BidirGWConfig ↦ (subtreeWetSize c k x : ℝ≥0∞)) ≤ᵐ[P]
        fun c ↦ infClusterSize c x := by
      filter_upwards [ae_replicate_zero_mem_ulamHarrisAliveSet μ hμ0 p q r] with c hc
      have hsub_le : subtreeWetSize c k x ≤ truncClusterSize c (r + k) x := by
        have hsum := truncClusterSize_eq_sum hc
          (by simp [x] : x.length ≤ r + k)
        simp only [List.length_replicate, Nat.add_sub_cancel_left] at hsum
        exact hsum ▸ Nat.le_add_right _ _
      calc (subtreeWetSize c k x : ℝ≥0∞)
          ≤ (truncClusterSize c (r + k) x : ℝ≥0∞) := Nat.cast_le.mpr hsub_le
        _ ≤ ⨆ R : ℕ, (truncClusterSize c R x : ℝ≥0∞) :=
            le_iSup (fun R ↦ (truncClusterSize c R x : ℝ≥0∞)) (r + k)
        _ = infClusterSize c x := (infClusterSize_eq_iSup_truncClusterSize hc).symm
    rw [← hE_sub,
      ofReal_integral_eq_lintegral_ofReal (integrable_subtreeWetSize_real μ hμ1 p q k x)
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    simpa using lintegral_mono_ae hae_le
  have ht_pow : Tendsto (fun k : ℕ ↦ (offspringMean μ * p) ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hsup).comp (tendsto_add_atTop_nat 1)
  have ht_real : Tendsto
      (fun k : ℕ ↦ ((offspringMean μ * p) ^ (k + 1) - 1) / (offspringMean μ * p - 1))
      atTop atTop :=
    (ht_pow.atTop_add tendsto_const_nhds).atTop_div_const (sub_pos.mpr hsup)
  have ht_enn : Tendsto
      (fun k : ℕ ↦
        ENNReal.ofReal (((offspringMean μ * p) ^ (k + 1) - 1) / (offspringMean μ * p - 1)))
      atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp ht_real
  exact le_antisymm le_top
    (le_of_tendsto' ht_enn fun k ↦ hle_inf k)

end FirstMoment

/-! ### 2. Theorem 2 (`\label{th:second}`) and quadratic tail decay -/

section SecondMoment

private lemma integrable_sq_subtreeWetSize_real (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) (p q : ℝ) (m : ℕ) (u : List ℕ) :
    Integrable (fun c : BidirGWConfig ↦ (subtreeWetSize c m u : ℝ) ^ 2) (bidirGWMeasure μ p q) := by
  have := isProbabilityMeasure_thinnedOffspringPlusLaw μ p
  have hm2 := integrable_sq_totalProgeny (thinnedOffspringPlusLaw μ p)
    (integrable_sq_compoundBernoulli μ hμ2 p) m
  rwa [← map_subtreeWetSize_bidirGWMeasure μ p q m u,
    integrable_map_measure (by fun_prop) (measurable_subtreeWetSize m u).aemeasurable] at hm2

private lemma integrable_sq_subtreeDiffWetSize_real (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (p q : ℝ) (m : ℕ) (u : List ℕ) :
    Integrable (fun c : BidirGWConfig ↦ (subtreeDiffWetSize c m u 0 : ℝ) ^ 2)
      (bidirGWMeasure μ p q) := by
  have := isProbabilityMeasure_thinnedOffspringPlusLaw μ p
  have := isProbabilityMeasure_thinnedOffspringMinusLaw μ p
  have hm2 := integrable_sq_diffProgeny (thinnedOffspringMinusLaw μ p) (thinnedOffspringPlusLaw μ p)
    (integrable_sq_compoundBernoulli _ (integrable_sq_shiftedMinusOne hμ2) p)
    (integrable_sq_compoundBernoulli μ hμ2 p) m
  rwa [← map_subtreeDiffWetSize_zero_bidirGWMeasure μ hμ0 p q m u,
    integrable_map_measure (by fun_prop) (measurable_subtreeDiffWetSize m u 0).aemeasurable] at hm2

private lemma sum_Icc_pow_eq_integral_truncatedGeomLaw {q : ℝ} (hq1 : q < 1) (r : ℕ) :
    (∑ i ∈ Finset.Icc 1 r, q ^ i) = q * ((1 - q ^ r) / (1 - q)) := by
  have hIcc : Finset.Icc 1 r = (Finset.range r).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    cases k with | zero => simp | succ j => simp
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  simp_rw [pow_succ']
  rw [← Finset.mul_sum, geom_sum_eq hq1.ne, ← neg_div_neg_eq (q ^ r - 1) (q - 1), neg_sub, neg_sub]

private lemma sum_Icc_pairs_max_pow_eq_integral_truncatedGeomLaw {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (r : ℕ) :
    (∑ i ∈ Finset.Icc 1 r, ∑ j ∈ (Finset.Icc 1 r).erase i, q ^ (max i j)) =
      2 * q ^ 2 * (1 - (r : ℝ) * q ^ (r - 1) + ((r : ℝ) - 1) * q ^ r) / (1 - q) ^ 2 := by
  have hdet : ∀ d : ℕ, d ≤ r →
      (∑ i ∈ Finset.Icc 1 r, ∑ j ∈ (Finset.Icc 1 r).erase i,
        if max i j ≤ d then (1 : ℝ) else 0) = (d : ℝ) * ((d : ℝ) - 1) := by
    intro d hd
    have hsplit_i : Finset.Icc 1 r = Finset.Icc 1 d ∪ Finset.Ioc d r := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj_i : Disjoint (Finset.Icc 1 d) (Finset.Ioc d r) := by
      rw [Finset.disjoint_left]; intro i hi₁ hi₂
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi₁ hi₂; omega
    have hzero_hi : ∀ i ∈ Finset.Ioc d r,
        (∑ j ∈ (Finset.Icc 1 d ∪ Finset.Ioc d r).erase i,
          if max i j ≤ d then (1 : ℝ) else 0) = 0 := fun i hi ↦
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by
        simp only [Nat.max_le] at h; have := (Finset.mem_Ioc.mp hi).1; omega
    rw [hsplit_i, Finset.sum_union hdisj_i, Finset.sum_eq_zero hzero_hi, add_zero]
    have hrow : ∀ i ∈ Finset.Icc 1 d,
        (∑ j ∈ (Finset.Icc 1 d ∪ Finset.Ioc d r).erase i,
          if max i j ≤ d then (1 : ℝ) else 0) = (d : ℝ) - 1 := by
      intro i hi; have hi_b := Finset.mem_Icc.mp hi
      have hsplit_j : (Finset.Icc 1 d ∪ Finset.Ioc d r).erase i =
          (Finset.Icc 1 d).erase i ∪ Finset.Ioc d r := by
        ext j; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisj_j : Disjoint ((Finset.Icc 1 d).erase i) (Finset.Ioc d r) := by
        rw [Finset.disjoint_left]; intro j hj₁ hj₂
        simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ioc] at hj₁ hj₂; omega
      have hall : ∀ j ∈ (Finset.Icc 1 d).erase i, max i j ≤ d := fun j hj ↦ by
        have hj_b := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj); omega
      have hzero_j : (∑ j ∈ Finset.Ioc d r, if max i j ≤ d then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
          simp only [Nat.max_le] at h; have := (Finset.mem_Ioc.mp hj).1; omega
      rw [hsplit_j, Finset.sum_union hdisj_j,
        Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ (h (hall j hj)).elim,
        Finset.sum_const, Finset.card_erase_of_mem hi, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one, Nat.cast_sub (hi_b.1.trans hi_b.2), Nat.cast_one, hzero_j, add_zero]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [← integral_mul_sub_one_truncatedGeomLaw hq0 hq1 r]
  have hae_le : ∀ᵐ d : ℕ ∂truncatedGeomLaw q r, d ≤ r := by
    rw [ae_iff, show {d : ℕ | ¬ d ≤ r} = Set.Ioi r by ext d; simp]; exact truncatedGeomLaw_Ioi q r
  have hint_term : ∀ i ∈ Finset.Icc 1 r, ∀ j ∈ (Finset.Icc 1 r).erase i,
      Integrable (fun d : ℕ ↦ if max i j ≤ d then (1 : ℝ) else 0) (truncatedGeomLaw q r) :=
    fun i _ j _ ↦ (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun d ↦ by split_ifs <;> norm_num)
  rw [← integral_congr_ae (by filter_upwards [hae_le] with d hd using hdet d hd),
    integral_finset_sum_real _ fun i hi ↦ integrable_finset_sum_real _ (hint_term i hi)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finset_sum_real _ (hint_term i hi)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hi_b := Finset.mem_Icc.mp hi
  have hj_b := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)
  rw [show (fun d : ℕ ↦ if max i j ≤ d then (1 : ℝ) else 0) =
      (Set.Ici (max i j)).indicator (fun _ ↦ (1 : ℝ)) from funext fun d ↦ by simp [Set.indicator],
    integral_indicator_const (1 : ℝ) measurableSet_Ici, smul_eq_mul, mul_one]
  exact (truncatedGeomLaw_real_Ici hq0 hq1.le (max_le hi_b.2 hj_b.2)).symm

private lemma indepFun_ind_highestWetDist_mul (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {p q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {r k : ℕ} (hkr : k ≤ r)
    {f : BidirGWConfig → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable f (bidirGWMeasure μ p q))
    (hind : IndepFun (fun c ↦ highestWetDist c (List.replicate r 0)) f (bidirGWMeasure μ p q)) :
    let ind : BidirGWConfig → ℝ :=
      fun c ↦ if k ≤ highestWetDist c (List.replicate r 0) then 1 else 0
    Integrable (fun c ↦ ind c * f c) (bidirGWMeasure μ p q) ∧
      (∫ c, ind c * f c ∂bidirGWMeasure μ p q) = q ^ k * (∫ c, f c ∂bidirGWMeasure μ p q) := by
  intro ind
  have hind_meas : Measurable ind :=
    Measurable.ite (measurableSet_le measurable_const (measurable_highestWetDist _))
      measurable_const measurable_const
  have hindep : IndepFun ind f (bidirGWMeasure μ p q) :=
    hind.comp (measurable_of_countable (fun d : ℕ ↦ if k ≤ d then (1 : ℝ) else 0)) measurable_id
  refine ⟨hindep.integrable_mul (integrable_ind_highestWetDist μ p q _ k) hf_int, ?_⟩
  change ∫ c, (ind * f) c ∂bidirGWMeasure μ p q = _
  rw [hindep.integral_mul_eq_mul_integral
    hind_meas.aestronglyMeasurable hf_meas.aestronglyMeasurable,
    integral_ind_highestWetDist μ p hq0 hq1 hkr]

private lemma indepFun_ind_highestWetDist_pair_mul (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {p q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {r k : ℕ} (hkr : k ≤ r)
    {f g : BidirGWConfig → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_int : Integrable f (bidirGWMeasure μ p q)) (hg_int : Integrable g (bidirGWMeasure μ p q))
    (hind₁ : IndepFun (fun c ↦ highestWetDist c (List.replicate r 0)) f (bidirGWMeasure μ p q))
    (hind₂ : IndepFun (fun c ↦ (highestWetDist c (List.replicate r 0), f c)) g
      (bidirGWMeasure μ p q)) :
    let ind : BidirGWConfig → ℝ :=
      fun c ↦ if k ≤ highestWetDist c (List.replicate r 0) then 1 else 0
    Integrable (fun c ↦ ind c * (f c * g c)) (bidirGWMeasure μ p q) ∧
      (∫ c, ind c * (f c * g c) ∂bidirGWMeasure μ p q) =
        q ^ k * (∫ c, f c ∂bidirGWMeasure μ p q) * (∫ c, g c ∂bidirGWMeasure μ p q) := by
  intro ind
  have hind_meas : Measurable ind :=
    Measurable.ite (measurableSet_le measurable_const (measurable_highestWetDist _))
      measurable_const measurable_const
  obtain ⟨h12_int, h12_eq⟩ := indepFun_ind_highestWetDist_mul μ hq0 hq1 hkr hf_meas hf_int hind₁
  have hpair : IndepFun (fun c ↦ ind c * f c) g (bidirGWMeasure μ p q) :=
    hind₂.comp (((measurable_of_countable (fun d : ℕ ↦ if k ≤ d then (1 : ℝ) else 0)).comp
      measurable_fst).mul measurable_snd) measurable_id
  have hmul_fn : (fun c ↦ ind c * (f c * g c)) = (fun c ↦ ind c * f c) * g :=
    funext fun c ↦ by simp [mul_assoc]
  refine ⟨hmul_fn ▸ hpair.integrable_mul h12_int hg_int, ?_⟩
  rw [hmul_fn, hpair.integral_mul_eq_mul_integral
    (hind_meas.mul hf_meas).aestronglyMeasurable hg_meas.aestronglyMeasurable, h12_eq]

private lemma integral_truncClusterSize_sq_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (p : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r R : ℕ} (hrR : r ≤ R) :
    let P := bidirGWMeasure μ p q
    let nuPlus := thinnedOffspringPlusLaw μ p
    let nuMinus := thinnedOffspringMinusLaw μ p
    ∫ c, (truncClusterSize c R (List.replicate r 0) : ℝ) ^ 2 ∂P =
      (∫ z : ℕ, (z : ℝ) ^ 2 ∂totalProgenyLaw nuPlus (R - r)) +
        2 * (∫ z : ℕ, (z : ℝ) ∂totalProgenyLaw nuPlus (R - r)) *
          (∑ i ∈ Finset.Icc 1 r, q ^ i *
            (∫ z : ℕ, (z : ℝ) ∂diffProgenyLaw nuMinus nuPlus (R - (r - i)))) +
        (∑ i ∈ Finset.Icc 1 r, q ^ i *
          (∫ z : ℕ, (z : ℝ) ^ 2 ∂diffProgenyLaw nuMinus nuPlus (R - (r - i)))) +
        ∑ i ∈ Finset.Icc 1 r, ∑ j ∈ (Finset.Icc 1 r).erase i,
          q ^ (max i j) *
            (∫ z : ℕ, (z : ℝ) ∂diffProgenyLaw nuMinus nuPlus (R - (r - i))) *
            (∫ z : ℕ, (z : ℝ) ∂diffProgenyLaw nuMinus nuPlus (R - (r - j))) := by
  intro P nuPlus nuMinus
  have hμ1 := integrable_natCast_of_sq hμ2
  let x := List.replicate r 0
  let S₀ : BidirGWConfig → ℝ := fun c ↦ (subtreeWetSize c (R - r) x : ℝ)
  let ind : ℕ → BidirGWConfig → ℝ := fun i c ↦ if i ≤ highestWetDist c x then 1 else 0
  let S : ℕ → BidirGWConfig → ℝ := fun i c ↦
    (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ)
  have hS₀_meas : Measurable S₀ :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_subtreeWetSize _ _)
  have hS_meas : ∀ i, Measurable (S i) := fun i ↦
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_subtreeDiffWetSize _ _ _)
  have hae_sq : (fun c : BidirGWConfig ↦ (truncClusterSize c R x : ℝ) ^ 2) =ᵐ[P]
      fun c ↦ S₀ c ^ 2 +
        ((2 : ℝ) * ∑ i ∈ Finset.Icc 1 r, ind i c * (S₀ c * S i c)) +
        (∑ i ∈ Finset.Icc 1 r, ind i c * S i c ^ 2) +
        ∑ i ∈ Finset.Icc 1 r, ∑ j ∈ (Finset.Icc 1 r).erase i,
          ind (max i j) c * (S i c * S j c) := by
    filter_upwards [truncClusterSize_ae_eq_sum μ hμ0 p q hrR] with c hc
    rw [hc]
    have hsq_sum : (∑ i ∈ Finset.Icc 1 r, ind i c * S i c) ^ 2 =
        (∑ i ∈ Finset.Icc 1 r, ind i c * S i c ^ 2) +
          ∑ i ∈ Finset.Icc 1 r, ∑ j ∈ (Finset.Icc 1 r).erase i,
            ind (max i j) c * (S i c * S j c) := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have hrow : ∀ i ∈ Finset.Icc 1 r,
          (∑ j ∈ Finset.Icc 1 r, (ind i c * S i c) * (ind j c * S j c)) =
            ind i c * S i c ^ 2 +
              ∑ j ∈ (Finset.Icc 1 r).erase i, ind (max i j) c * (S i c * S j c) := by
        intro i hi; rw [← Finset.add_sum_erase _ _ hi]; congr 1
        · dsimp [ind]; split_ifs <;> simp [sq]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [ind]; split_ifs with h1 h2 h3 <;> try omega
          all_goals ring
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
    have hlin : S₀ c * ∑ i ∈ Finset.Icc 1 r, ind i c * S i c =
        ∑ i ∈ Finset.Icc 1 r, ind i c * (S₀ c * S i c) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc (S₀ c + ∑ i ∈ Finset.Icc 1 r, ind i c * S i c) ^ 2
        = S₀ c ^ 2 + 2 * (S₀ c * ∑ i ∈ Finset.Icc 1 r, ind i c * S i c) +
            (∑ i ∈ Finset.Icc 1 r, ind i c * S i c) ^ 2 := by ring
      _ = _ := by rw [hlin, hsq_sum]; ring
  have hind_01 : IndepFun (fun c ↦ highestWetDist c x) S₀ P := by
    have h01 := (iIndepFun_subtreePartitionObs_bidirGWMeasure μ p q R r).indepFun
      (show (⟨0, by omega⟩ : Fin (r + 2)) ≠ ⟨1, by omega⟩ by simp)
    exact h01.comp measurable_id (measurable_of_countable (fun n : ℕ ↦ (n : ℝ)))
  have ht1 : ∀ i ∈ Finset.Icc 1 r,
      Integrable (fun c ↦ ind i c * (S₀ c * S i c)) P ∧
        (∫ c, ind i c * (S₀ c * S i c) ∂P) = q ^ i * (∫ c, S₀ c ∂P) * (∫ c, S i c ∂P) := by
    intro i hi; have hi_b := Finset.mem_Icc.mp hi
    have hpair_raw := indepFun_pair_subtreePartitionObs μ p q R r
      (a₀ := ⟨0, by omega⟩) (a₁ := ⟨1, by omega⟩) (b := ⟨i + 1, by omega⟩)
      (by simp) (by simp; omega)
    have hpair : IndepFun (fun c ↦ (highestWetDist c x, subtreeWetSize c (R - r) x))
        (fun c ↦ subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0) P := by
      convert hpair_raw using 2
      · rfl
      · exact (subtreePartitionObs_of_two_le R r ⟨i + 1, by omega⟩ (by simp; omega) _).symm
    exact indepFun_ind_highestWetDist_pair_mul μ hq0 hq1.le hi_b.2
      hS₀_meas (hS_meas i) (integrable_subtreeWetSize_real μ hμ1 p q (R - r) x)
      (integrable_subtreeDiffWetSize_real μ hμ0 hμ1 p q (R - (r - i)) _)
      hind_01
      (hpair.comp (measurable_id.prodMap (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))))
        (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))))
  have ht2 : ∀ i ∈ Finset.Icc 1 r,
      Integrable (fun c ↦ ind i c * S i c ^ 2) P ∧
        (∫ c, ind i c * S i c ^ 2 ∂P) = q ^ i * (∫ c, S i c ^ 2 ∂P) := by
    intro i hi; have hi_b := Finset.mem_Icc.mp hi
    exact indepFun_ind_highestWetDist_mul μ hq0 hq1.le hi_b.2 ((hS_meas i).pow_const 2)
      (integrable_sq_subtreeDiffWetSize_real μ hμ0 hμ2 p q (R - (r - i)) _)
      ((indepFun_highestWetDist_subtreeDiffWetSize μ p q R r i hi_b.1 hi_b.2).comp
        measurable_id (measurable_of_countable (fun n : ℕ ↦ (n : ℝ) ^ 2)))
  have ht3 : ∀ i ∈ Finset.Icc 1 r, ∀ j ∈ (Finset.Icc 1 r).erase i,
      Integrable (fun c ↦ ind (max i j) c * (S i c * S j c)) P ∧
        (∫ c, ind (max i j) c * (S i c * S j c) ∂P) =
          q ^ (max i j) * (∫ c, S i c ∂P) * (∫ c, S j c ∂P) := by
    intro i hi j hj
    have hi_b := Finset.mem_Icc.mp hi
    have hj_b := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hpair_raw := indepFun_pair_subtreePartitionObs μ p q R r
      (a₀ := ⟨0, by omega⟩) (a₁ := ⟨i + 1, by omega⟩) (b := ⟨j + 1, by omega⟩)
      (by simp) (by simp; omega)
    have hpair : IndepFun
        (fun c ↦ (highestWetDist c x,
          subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0))
        (fun c ↦ subtreeDiffWetSize c (R - (r - j)) (List.replicate (r - j) 0) 0) P := by
      convert hpair_raw using 2
      · congr 1
        exact (subtreePartitionObs_of_two_le R r ⟨i + 1, by omega⟩ (by simp; omega) _).symm
      · exact (subtreePartitionObs_of_two_le R r ⟨j + 1, by omega⟩ (by simp; omega) _).symm
    exact indepFun_ind_highestWetDist_pair_mul μ hq0 hq1.le (max_le hi_b.2 hj_b.2)
      (hS_meas i) (hS_meas j)
      (integrable_subtreeDiffWetSize_real μ hμ0 hμ1 p q (R - (r - i)) _)
      (integrable_subtreeDiffWetSize_real μ hμ0 hμ1 p q (R - (r - j)) _)
      ((indepFun_highestWetDist_subtreeDiffWetSize μ p q R r i hi_b.1 hi_b.2).comp
        measurable_id (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))))
      (hpair.comp (measurable_id.prodMap (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))))
        (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))))
  have hint1 := (integrable_finset_sum_real (Finset.Icc 1 r) fun i hi ↦ (ht1 i hi).1).const_mul 2
  have hint2 := integrable_finset_sum_real (Finset.Icc 1 r) fun i hi ↦ (ht2 i hi).1
  have hint3 := integrable_finset_sum_real (Finset.Icc 1 r) fun i hi ↦
    integrable_finset_sum_real ((Finset.Icc 1 r).erase i) fun j hj ↦ (ht3 i hi j hj).1
  have hS₀_sq_int := integrable_sq_subtreeWetSize_real μ hμ2 p q (R - r) x
  rw [integral_congr_ae hae_sq,
    integral_add (f := fun c ↦ S₀ c ^ 2 +
        ((2 : ℝ) * ∑ i ∈ Finset.Icc 1 r, ind i c * (S₀ c * S i c)) +
        (∑ i ∈ Finset.Icc 1 r, ind i c * S i c ^ 2))
      (g := fun c ↦ ∑ i ∈ Finset.Icc 1 r, ∑ j ∈ (Finset.Icc 1 r).erase i,
        ind (max i j) c * (S i c * S j c)) ((hS₀_sq_int.add hint1).add hint2) hint3,
    integral_add (f := fun c ↦ S₀ c ^ 2 +
        ((2 : ℝ) * ∑ i ∈ Finset.Icc 1 r, ind i c * (S₀ c * S i c)))
      (g := fun c ↦ ∑ i ∈ Finset.Icc 1 r, ind i c * S i c ^ 2) (hS₀_sq_int.add hint1) hint2,
    integral_add (f := fun c ↦ S₀ c ^ 2)
      (g := fun c ↦ (2 : ℝ) * ∑ i ∈ Finset.Icc 1 r, ind i c * (S₀ c * S i c)) hS₀_sq_int hint1,
    integral_const_mul,
    integral_finset_sum_real (Finset.Icc 1 r) fun i hi ↦ (ht1 i hi).1,
    integral_finset_sum_real (Finset.Icc 1 r) fun i hi ↦ (ht2 i hi).1,
    integral_finset_sum_real (Finset.Icc 1 r) fun i hi ↦
      integrable_finset_sum_real ((Finset.Icc 1 r).erase i) fun j hj ↦ (ht3 i hi j hj).1]
  have hE_S₀_sq : ∫ c, S₀ c ^ 2 ∂P = ∫ z : ℕ, (z : ℝ) ^ 2 ∂totalProgenyLaw nuPlus (R - r) := by
    rw [← integral_map (measurable_subtreeWetSize _ _).aemeasurable
        (measurable_of_countable (fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable,
      map_subtreeWetSize_bidirGWMeasure μ p q]
  have hE_S₀ : ∫ c, S₀ c ∂P = ∫ z : ℕ, (z : ℝ) ∂totalProgenyLaw nuPlus (R - r) := by
    rw [← integral_map (measurable_subtreeWetSize _ _).aemeasurable
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable,
      map_subtreeWetSize_bidirGWMeasure μ p q]
  have hE_Si : ∀ i, ∫ c, S i c ∂P =
      ∫ z : ℕ, (z : ℝ) ∂diffProgenyLaw nuMinus nuPlus (R - (r - i)) := fun i ↦ by
    rw [← integral_map (measurable_subtreeDiffWetSize _ _ _).aemeasurable
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable,
      map_subtreeDiffWetSize_zero_bidirGWMeasure μ hμ0 p q]
  have hE_Si_sq : ∀ i, ∫ c, S i c ^ 2 ∂P =
      ∫ z : ℕ, (z : ℝ) ^ 2 ∂diffProgenyLaw nuMinus nuPlus (R - (r - i)) := fun i ↦ by
    rw [← integral_map (measurable_subtreeDiffWetSize _ _ _).aemeasurable
        (measurable_of_countable (fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable,
      map_subtreeDiffWetSize_zero_bidirGWMeasure μ hμ0 p q]
  have hmul_sum : ∀ (a : ℝ) (f : ℕ → ℝ),
      a * ∑ i ∈ Finset.Icc 1 r, f i = ∑ i ∈ Finset.Icc 1 r, a * f i :=
    fun a f ↦ Finset.mul_sum _ _ _
  rw [hE_S₀_sq]; congr 1
  · congr 1
    · rw [hmul_sum (2 : ℝ) (fun i ↦ ∫ c, ind i c * (S₀ c * S i c) ∂P),
        hmul_sum (2 * ∫ z : ℕ, (z : ℝ) ∂totalProgenyLaw nuPlus (R - r))
          (fun i ↦ q ^ i * ∫ z : ℕ, (z : ℝ) ∂diffProgenyLaw nuMinus nuPlus (R - (r - i)))]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
      rw [(ht1 i hi).2, hE_S₀, hE_Si i]; ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(ht2 i hi).2, hE_Si_sq i]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finset_sum_real ((Finset.Icc 1 r).erase i) fun j hj ↦ (ht3 i hi j hj).1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(ht3 i hi j hj).2, hE_Si i, hE_Si j]

private lemma integrable_sq_truncClusterSize_real (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    (p q : ℝ) {r R : ℕ} (hrR : r ≤ R) :
    Integrable (fun c : BidirGWConfig ↦ (truncClusterSize c R (List.replicate r 0) : ℝ) ^ 2)
      (bidirGWMeasure μ p q) := by
  let P := bidirGWMeasure μ p q
  let x := List.replicate r 0
  have hae2 : (fun c : BidirGWConfig ↦ (truncClusterSize c R x : ℝ) ^ 2) =ᵐ[P]
      fun c ↦ ((subtreeWetSize c (R - r) x : ℝ) +
        ∑ i ∈ Finset.Icc 1 r,
          (if i ≤ highestWetDist c x then (1 : ℝ) else 0) *
            (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ)) ^ 2 := by
    filter_upwards [truncClusterSize_ae_eq_sum μ hμ0 p q hrR] with c hc; rw [hc]
  rw [integrable_congr hae2]
  have hmeas_sum : Measurable (fun c : BidirGWConfig ↦
      ((subtreeWetSize c (R - r) x : ℝ) +
        ∑ i ∈ Finset.Icc 1 r,
          (if i ≤ highestWetDist c x then (1 : ℝ) else 0) *
            (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ)) ^ 2) :=
    (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_subtreeWetSize _ _)).add
      (Finset.measurable_sum (Finset.Icc 1 r) fun i _ ↦
        (Measurable.ite (measurableSet_le measurable_const (measurable_highestWetDist _))
          measurable_const measurable_const).mul
          ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
            (measurable_subtreeDiffWetSize _ _ _)))).pow_const 2
  have hdom : Integrable (fun c : BidirGWConfig ↦
      ((r : ℝ) + 1) * ((subtreeWetSize c (R - r) x : ℝ) ^ 2 +
        ∑ i ∈ Finset.Icc 1 r,
          (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ) ^ 2)) P :=
    ((integrable_sq_subtreeWetSize_real μ hμ2 p q _ _).add
      (integrable_finset_sum_real _ fun i _ ↦
        integrable_sq_subtreeDiffWetSize_real μ hμ0 hμ2 p q _ _)).const_mul _
  refine hdom.mono' hmeas_sum.aestronglyMeasurable (Eventually.of_forall fun c ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  let f : ℕ → ℝ := fun m ↦ if m = 0 then (subtreeWetSize c (R - r) x : ℝ)
    else (if m ≤ highestWetDist c x then (1 : ℝ) else 0) *
      (subtreeDiffWetSize c (R - (r - m)) (List.replicate (r - m) 0) 0 : ℝ)
  have hIcc : Finset.Icc 1 r = (Finset.range r).image (· + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    cases m with | zero => simp | succ j => simp
  have hf_sum : (subtreeWetSize c (R - r) x : ℝ) +
      ∑ i ∈ Finset.Icc 1 r,
        (if i ≤ highestWetDist c x then (1 : ℝ) else 0) *
          (subtreeDiffWetSize c (R - (r - i)) (List.replicate (r - i) 0) 0 : ℝ) =
      ∑ m ∈ Finset.range (r + 1), f m := by
    rw [Finset.sum_range_succ', add_comm, hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    simp [f]
  rw [hf_sum]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (r + 1)) (f := f)
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Finset.sum_range_succ', add_comm, hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  simp only [f, ↓reduceIte]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  split_ifs <;> nlinarith [sq_nonneg
    (subtreeDiffWetSize c (R - (r - (j + 1))) (List.replicate (r - (j + 1)) 0) 0 : ℝ)]

/-- **Theorem 2 (`\label{th:second}`, `ℝ≥0∞`-valued)**: in the subcritical regime $\mu p < 1$
with finite offspring second moment,
$$\mathbb{E}_r[\mathrm{card}(\mathscr{C})^2] = \cdots$$
(exact formula from `percolation.tex`, lines 155–160). -/
theorem lintegral_infClusterSize_sq_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsub : offspringMean μ * p < 1) (r : ℕ) :
    ∫⁻ c, (infClusterSize c (List.replicate r 0)) ^ 2 ∂bidirGWMeasure μ p q =
      ENNReal.ofReal
        ((1 / (1 - offspringMean μ * p) ^ 2) *
            (1 + (p * (1 - p) * offspringMean μ +
                p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ) /
              (1 - offspringMean μ * p)) +
          (1 + 2 * (1 + (offspringMean μ - 1) * p) / (1 - offspringMean μ * p) +
            (2 * (offspringMean μ - 1) * p + p * (1 - p) * (offspringMean μ - 1) +
              p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ +
              (offspringMean μ - 1) ^ 2 * p ^ 2) /
              (1 - offspringMean μ * p) ^ 2 +
            (p * (1 - p) * offspringMean μ +
                p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ) *
              (offspringMean μ - 1) * p / (1 - offspringMean μ * p) ^ 3) *
            (q * ((1 - q ^ r) / (1 - q))) +
          (1 + (offspringMean μ - 1) * p / (1 - offspringMean μ * p)) ^ 2 *
            (2 * q ^ 2 * (1 - (r : ℝ) * q ^ (r - 1) + ((r : ℝ) - 1) * q ^ r) / (1 - q) ^ 2)) := by
  let P := bidirGWMeasure μ p q
  let x := List.replicate r 0
  let nuPlus := thinnedOffspringPlusLaw μ p
  let nuMinus := thinnedOffspringMinusLaw μ p
  have : IsProbabilityMeasure nuPlus := isProbabilityMeasure_thinnedOffspringPlusLaw μ p
  have : IsProbabilityMeasure nuMinus := isProbabilityMeasure_thinnedOffspringMinusLaw μ p
  have hμ1 := integrable_natCast_of_sq hμ2
  have hplus2 := integrable_sq_compoundBernoulli μ hμ2 p
  have hminus2 := integrable_sq_compoundBernoulli _ (integrable_sq_shiftedMinusOne hμ2) p
  have hplus_mean : offspringMean nuPlus = offspringMean μ * p :=
    offspringMean_thinnedOffspringPlusLaw μ hμ1 hp0 hp1
  have hminus_mean : offspringMean nuMinus = (offspringMean μ - 1) * p :=
    offspringMean_thinnedOffspringMinusLaw μ hμ0 hμ1 hp0 hp1
  have hplus_var : ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) nuPlus =
      p * (1 - p) * offspringMean μ +
        p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ :=
    variance_thinnedOffspringPlusLaw μ hμ2 hp0 hp1
  have hminus_var : ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) nuMinus =
      p * (1 - p) * (offspringMean μ - 1) +
        p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ :=
    variance_thinnedOffspringMinusLaw μ hμ0 hμ2 hp0 hp1
  have hsub' : offspringMean nuPlus < 1 := hplus_mean ▸ hsub
  have hae_sup : (fun c : BidirGWConfig ↦ (infClusterSize c x) ^ 2) =ᵐ[P]
      fun c ↦ ⨆ R : ℕ, ((truncClusterSize c R x : ℝ≥0∞) ^ 2) := by
    filter_upwards [ae_replicate_zero_mem_ulamHarrisAliveSet μ hμ0 p q r] with c hc
    rw [infClusterSize_eq_iSup_truncClusterSize hc]
    exact (show Monotone (fun a : ℝ≥0∞ ↦ a ^ 2) from
      fun a b hab ↦ pow_le_pow_left' hab 2).map_iSup_of_continuousAt
      (ENNReal.continuous_pow 2).continuousAt (by simp)
  have hmono : Monotone (fun R : ℕ ↦ fun c : BidirGWConfig ↦ (truncClusterSize c R x : ℝ≥0∞) ^ 2) :=
    fun R₁ R₂ hR c ↦ pow_le_pow_left' (Nat.cast_le.mpr (monotone_truncClusterSize c x hR)) 2
  have hmeas : ∀ R : ℕ,
      Measurable (fun c : BidirGWConfig ↦ (truncClusterSize c R x : ℝ≥0∞) ^ 2) :=
    fun R ↦ ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
      (measurable_truncClusterSize R x)).pow_const 2
  rw [lintegral_congr_ae hae_sup, lintegral_iSup hmeas hmono]
  let A₁ := 1 / (1 - offspringMean nuPlus)
  let A₂ := (1 / (1 - offspringMean nuPlus) ^ 2) *
    (1 + ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) nuPlus / (1 - offspringMean nuPlus))
  let B₁ := 1 + offspringMean nuMinus / (1 - offspringMean nuPlus)
  let B₂ := 1 + 2 * offspringMean nuMinus / (1 - offspringMean nuPlus) +
    (ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) nuMinus + (offspringMean nuMinus) ^ 2) /
      (1 - offspringMean nuPlus) ^ 2 +
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) nuPlus * offspringMean nuMinus /
      (1 - offspringMean nuPlus) ^ 3
  let L₂ := A₂ + 2 * A₁ * B₁ * (∑ i ∈ Finset.Icc 1 r, q ^ i) +
    B₂ * (∑ i ∈ Finset.Icc 1 r, q ^ i) +
    B₁ ^ 2 * (∑ i ∈ Finset.Icc 1 r, ∑ j ∈ (Finset.Icc 1 r).erase i, q ^ (max i j))
  have ht_A₁ := tendsto_integral_totalProgenyLaw nuPlus (integrable_natCast_of_sq hplus2) hsub'
  have ht_A₂ := tendsto_integral_sq_totalProgenyLaw nuPlus hplus2 hsub'
  have ht_B₁ : ∀ i ∈ Finset.Icc 1 r,
      Tendsto (fun k : ℕ ↦ ∫ z : ℕ, (z : ℝ) ∂diffProgenyLaw nuMinus nuPlus (r + k - (r - i)))
        atTop (𝓝 B₁) := by
    intro i hi; have hi_b := Finset.mem_Icc.mp hi
    simp_rw [show ∀ k : ℕ, r + k - (r - i) = (k + (i - 1)) + 1 from fun k ↦ by omega]
    exact (tendsto_integral_diffProgenyLaw nuMinus nuPlus
      (integrable_natCast_of_sq hminus2) (integrable_natCast_of_sq hplus2) hsub').comp
      (tendsto_add_atTop_nat (i - 1))
  have ht_B₂ : ∀ i ∈ Finset.Icc 1 r,
      Tendsto (fun k : ℕ ↦ ∫ z : ℕ, (z : ℝ) ^ 2 ∂diffProgenyLaw nuMinus nuPlus (r + k - (r - i)))
        atTop (𝓝 B₂) := by
    intro i hi; have hi_b := Finset.mem_Icc.mp hi
    simp_rw [show ∀ k : ℕ, r + k - (r - i) = (k + (i - 1)) + 1 from fun k ↦ by omega]
    exact (tendsto_integral_sq_diffProgenyLaw nuMinus nuPlus hminus2 hplus2 hsub').comp
      (tendsto_add_atTop_nat (i - 1))
  have ht_real : Tendsto (fun k : ℕ ↦ ∫ c, (truncClusterSize c (r + k) x : ℝ) ^ 2 ∂P) atTop
      (𝓝 L₂) := by
    have heq_k : (fun k : ℕ ↦ ∫ c, (truncClusterSize c (r + k) x : ℝ) ^ 2 ∂P) =
        fun k : ℕ ↦
          (∫ z : ℕ, (z : ℝ) ^ 2 ∂totalProgenyLaw nuPlus k) +
            2 * (∫ z : ℕ, (z : ℝ) ∂totalProgenyLaw nuPlus k) *
              (∑ i ∈ Finset.Icc 1 r, q ^ i *
                (∫ z : ℕ, (z : ℝ) ∂diffProgenyLaw nuMinus nuPlus (r + k - (r - i)))) +
            (∑ i ∈ Finset.Icc 1 r, q ^ i *
              (∫ z : ℕ, (z : ℝ) ^ 2 ∂diffProgenyLaw nuMinus nuPlus (r + k - (r - i)))) +
            ∑ i ∈ Finset.Icc 1 r, ∑ j ∈ (Finset.Icc 1 r).erase i,
              q ^ (max i j) *
                (∫ z : ℕ, (z : ℝ) ∂diffProgenyLaw nuMinus nuPlus (r + k - (r - i))) *
                (∫ z : ℕ, (z : ℝ) ∂diffProgenyLaw nuMinus nuPlus (r + k - (r - j))) := by
      funext k
      rw [integral_truncClusterSize_sq_eq μ hμ0 hμ2 p hq0 hq1 (Nat.le_add_right r k),
        Nat.add_sub_cancel_left]
    rw [heq_k]
    have hs1 := tendsto_finset_sum_real (Finset.Icc 1 r) fun i hi ↦ (ht_B₁ i hi).const_mul (q ^ i)
    have hs2 := tendsto_finset_sum_real (Finset.Icc 1 r) fun i hi ↦ (ht_B₂ i hi).const_mul (q ^ i)
    have hs3 := tendsto_finset_sum_real (Finset.Icc 1 r) fun i hi ↦
      tendsto_finset_sum_real ((Finset.Icc 1 r).erase i) fun j hj ↦
        ((ht_B₁ i hi).const_mul (q ^ (max i j))).mul (ht_B₁ j (Finset.mem_of_mem_erase hj))
    convert ((ht_A₂.add ((ht_A₁.const_mul 2).mul hs1)).add hs2).add hs3 using 2
    simp only [L₂, ← Finset.sum_mul]; ring
  have ht_enn : Tendsto (fun k : ℕ ↦ ∫⁻ c, ((truncClusterSize c (r + k) x : ℝ≥0∞) ^ 2) ∂P) atTop
      (𝓝 (ENNReal.ofReal L₂)) := by
    have heq_enn : (fun k : ℕ ↦ ∫⁻ c, ((truncClusterSize c (r + k) x : ℝ≥0∞) ^ 2) ∂P) =
        fun k : ℕ ↦ ENNReal.ofReal (∫ c, (truncClusterSize c (r + k) x : ℝ) ^ 2 ∂P) := by
      funext k
      have hint2 := integrable_sq_truncClusterSize_real μ hμ0 hμ2 p q (Nat.le_add_right r k)
      rw [ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      congr 1 with c; dsimp [x]; simp [ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    rw [heq_enn]; exact (ENNReal.continuous_ofReal.tendsto L₂).comp ht_real
  rw [lintegral_iSup_shift_add_left P hmono r,
    tendsto_nhds_unique
      (tendsto_atTop_iSup fun k₁ k₂ hk ↦ lintegral_mono (hmono (Nat.add_le_add_left hk r))) ht_enn]
  congr 1
  simp only [L₂, A₁, A₂, B₁, B₂, hplus_mean, hminus_mean, hplus_var, hminus_var,
    sum_Icc_pow_eq_integral_truncatedGeomLaw hq1 r,
    sum_Icc_pairs_max_pow_eq_integral_truncatedGeomLaw hq0 hq1 r]
  field_simp [sub_ne_zero.mpr hsub.ne', sub_ne_zero.mpr hq1.ne']; ring

/-- **Theorem 2 (`\label{th:second}`, `ℝ`-valued)** (`percolation.tex`, lines 155–160). -/
theorem integral_infClusterSize_sq_toReal_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsub : offspringMean μ * p < 1) (r : ℕ) :
    ∫ c, (infClusterSize c (List.replicate r 0)).toReal ^ 2 ∂bidirGWMeasure μ p q =
      (1 / (1 - offspringMean μ * p) ^ 2) *
          (1 + (p * (1 - p) * offspringMean μ +
              p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ) /
            (1 - offspringMean μ * p)) +
        (1 + 2 * (1 + (offspringMean μ - 1) * p) / (1 - offspringMean μ * p) +
          (2 * (offspringMean μ - 1) * p + p * (1 - p) * (offspringMean μ - 1) +
            p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ +
            (offspringMean μ - 1) ^ 2 * p ^ 2) /
            (1 - offspringMean μ * p) ^ 2 +
          (p * (1 - p) * offspringMean μ +
              p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ) *
            (offspringMean μ - 1) * p / (1 - offspringMean μ * p) ^ 3) *
          (q * ((1 - q ^ r) / (1 - q))) +
        (1 + (offspringMean μ - 1) * p / (1 - offspringMean μ * p)) ^ 2 *
          (2 * q ^ 2 * (1 - (r : ℝ) * q ^ (r - 1) + ((r : ℝ) - 1) * q ^ r) / (1 - q) ^ 2) := by
  have hlint2 := lintegral_infClusterSize_sq_eq μ hμ0 hμ2 hp0 hp1 hq0 hq1 hsub r
  have hae_fin2 : ∀ᵐ c ∂bidirGWMeasure μ p q, (infClusterSize c (List.replicate r 0)) ^ 2 < ∞ :=
    ae_lt_top ((measurable_infClusterSize _).pow_const 2) (hlint2 ▸ ENNReal.ofReal_ne_top)
  rw [show (fun c : BidirGWConfig ↦ (infClusterSize c (List.replicate r 0)).toReal ^ 2) =
      fun c ↦ ((infClusterSize c (List.replicate r 0)) ^ 2).toReal from
      funext fun c ↦ by simp [ENNReal.toReal_pow],
    integral_toReal ((measurable_infClusterSize _).pow_const 2).aemeasurable hae_fin2,
    hlint2, ENNReal.toReal_ofReal]
  have h1 : 0 < 1 - offspringMean μ * p := sub_pos.mpr hsub
  have hv_nn : 0 ≤ ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ :=
    ProbabilityTheory.variance_nonneg _ _
  have hq_nn : 0 ≤ q * ((1 - q ^ r) / (1 - q)) :=
    mul_nonneg hq0 (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 hq1.le)) (sub_nonneg.mpr hq1.le))
  have hfac_nn : 0 ≤ 2 * q ^ 2 * (1 - (r : ℝ) * q ^ (r - 1) + ((r : ℝ) - 1) * q ^ r) /
      (1 - q) ^ 2 := by
    rw [← integral_mul_sub_one_truncatedGeomLaw hq0 hq1 r]
    exact integral_nonneg fun k ↦ by
      cases k with
      | zero => simp
      | succ m =>
        rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring]; positivity
  have hp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hp2_nn : 0 ≤ 2 - p := by linarith
  have hm_nn : 0 ≤ offspringMean μ := offspringMean_nonneg μ
  have ht1_nn : 0 ≤ (1 / (1 - offspringMean μ * p) ^ 2) *
      (1 + (p * (1 - p) * offspringMean μ +
          p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ) /
        (1 - offspringMean μ * p)) := by positivity
  have ht2_nn : 0 ≤ (1 + 2 * (1 + (offspringMean μ - 1) * p) / (1 - offspringMean μ * p) +
      (2 * (offspringMean μ - 1) * p + p * (1 - p) * (offspringMean μ - 1) +
        p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ +
        (offspringMean μ - 1) ^ 2 * p ^ 2) /
        (1 - offspringMean μ * p) ^ 2 +
      (p * (1 - p) * offspringMean μ +
          p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ) *
        (offspringMean μ - 1) * p / (1 - offspringMean μ * p) ^ 3) := by
    rw [show 1 + 2 * (1 + (offspringMean μ - 1) * p) / (1 - offspringMean μ * p) +
        (2 * (offspringMean μ - 1) * p + p * (1 - p) * (offspringMean μ - 1) +
          p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ +
          (offspringMean μ - 1) ^ 2 * p ^ 2) /
          (1 - offspringMean μ * p) ^ 2 +
        (p * (1 - p) * offspringMean μ +
            p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ) *
          (offspringMean μ - 1) * p / (1 - offspringMean μ * p) ^ 3 =
        ((1 - p) ^ 2 + (2 - p) * (1 - p) * (1 - offspringMean μ * p) +
          p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ * (1 - p)) /
          (1 - offspringMean μ * p) ^ 3 by
      field_simp [h1.ne']; ring]
    exact div_nonneg (by positivity) (pow_nonneg h1.le 3)
  have ht3_nn : 0 ≤ (1 + (offspringMean μ - 1) * p / (1 - offspringMean μ * p)) ^ 2 *
      (2 * q ^ 2 * (1 - (r : ℝ) * q ^ (r - 1) + ((r : ℝ) - 1) * q ^ r) / (1 - q) ^ 2) :=
    mul_nonneg (sq_nonneg _) hfac_nn
  linarith [mul_nonneg ht2_nn hq_nn]

/-- **Second-moment tail bound** (`percolation.tex`, lines 161–166): in the subcritical regime
$\mu p < 1$, for all $n > 0$,
$$\mathbb{P}_r(\mathrm{card}(\mathscr{C}) > n) \le \frac{\mathbb{E}_r[S^2]}{n^2}.$$ -/
theorem prob_infClusterSize_gt_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsub : offspringMean μ * p < 1) (r : ℕ) {n : ℕ} (hn : 0 < n) :
    (bidirGWMeasure μ p q).real
        {c | (n : ℝ≥0∞) < infClusterSize c (List.replicate r 0)} ≤
      (∫ c, (infClusterSize c (List.replicate r 0)).toReal ^ 2 ∂bidirGWMeasure μ p q) /
        (n : ℝ) ^ 2 := by
  let P := bidirGWMeasure μ p q
  let S := fun c : BidirGWConfig ↦ infClusterSize c (List.replicate r 0)
  have hsub_set : {c : BidirGWConfig | (n : ℝ≥0∞) < S c} ⊆
      {c : BidirGWConfig | ((n : ℝ≥0∞) ^ 2) ≤ (S c) ^ 2} :=
    fun _ hc ↦ pow_le_pow_left' (le_of_lt (show (n : ℝ≥0∞) < S _ from hc)) 2
  have hle_enn : ((n : ℝ≥0∞) ^ 2) * P {c | (n : ℝ≥0∞) < S c} ≤ ∫⁻ c, (S c) ^ 2 ∂P :=
    (mul_le_mul_right (measure_mono hsub_set) _).trans
      (mul_meas_ge_le_lintegral ((measurable_infClusterSize _).pow_const 2) ((n : ℝ≥0∞) ^ 2))
  have hfin_rhs : ∫⁻ c, (S c) ^ 2 ∂P ≠ ⊤ :=
    (lintegral_infClusterSize_sq_eq μ hμ0 hμ2 hp0 hp1 hq0 hq1 hsub r) ▸ ENNReal.ofReal_ne_top
  have htr := ENNReal.toReal_mono hfin_rhs hle_enn
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ← Measure.real_def] at htr
  rw [show (fun c : BidirGWConfig ↦ (S c).toReal ^ 2) = fun c ↦ ((S c) ^ 2).toReal from
      funext fun c ↦ by simp [ENNReal.toReal_pow],
    integral_toReal ((measurable_infClusterSize _).pow_const 2).aemeasurable
      (ae_lt_top ((measurable_infClusterSize _).pow_const 2) hfin_rhs)]
  rw [le_div_iff₀ (by positivity)]; linarith

/-- **Quadratic tail decay corollary** (`percolation.tex`, lines 161–163): in the subcritical
regime $\mu p < 1$, there exists a finite constant $C \ge 0$ such that
$\mathbb{P}_r(\mathrm{card}(\mathscr{C}) > n) \le C / n^2$ for all $n > 0$. -/
theorem exists_quadratic_tail_bound_infClusterSize (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsub : offspringMean μ * p < 1) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      (bidirGWMeasure μ p q).real
          {c | (n : ℝ≥0∞) < infClusterSize c (List.replicate r 0)} ≤ C / (n : ℝ) ^ 2 :=
  ⟨∫ c, (infClusterSize c (List.replicate r 0)).toReal ^ 2 ∂bidirGWMeasure μ p q,
    integral_nonneg fun _ ↦ sq_nonneg _,
    fun _ hn ↦ prob_infClusterSize_gt_le μ hμ0 hμ2 hp0 hp1 hq0 hq1 hsub r hn⟩

end SecondMoment

end Papers.arxiv_2109_04958
