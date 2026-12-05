module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01594.CacheModel
public import Papers.arxiv_2111_01594.LoadBalancing
public import Papers.arxiv_2111_01594.MeanField
public import Papers.arxiv_2111_01594.RefinedMeanField
public import Papers.arxiv_2111_01594.ReplicaRefinement
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Applications to Cache Replacement, Two-Choice Load Balancing, and Replicated Systems

Corollaries applying the general mean-field (`O(1/n)`), refined mean-field (`O(1/n^2)`), and
partially heterogeneous `C`-replica (`O(1/(n C)^2)`) accuracy theorems to the Section 5
applications of Allmeier and Gast (`arXiv:2111.01594v1`), proved under standard Lean axioms.

## Main declarations

* Section 5.1: `sum_randomCachePop_meanFieldFlow_obj_eq`,
  `sum_randomCachePop_meanFieldFlow_cap_of_isCacheAdmissible`,
  `hasDerivAt_randomCachePop_meanFieldFlow`, `randomCachePop_mean_field_accuracy`,
  `randomCachePop_refined_mean_field_accuracy`, `randomCachePop_cacheMethodError_meanField_le`,
  `randomCachePop_cacheMethodError_refined_le`, `cacheListRequestRate`,
  `abs_ctmcExpect_cacheListRequestRate_sub_meanFieldFlow_le`,
  `abs_ctmcExpect_cacheListRequestRate_sub_refined_le`,
  `sum_cacheStationaryDist_mul_objectStateProb`, and `randomCachePop_heterogeneous_example`.
* Section 5.2: `twoChoicePop_mean_field_accuracy`,
  `twoChoicePop_refined_mean_field_accuracy`, `ctmcExpect_queueTailFrac_eq`,
  `abs_ctmcExpect_queueTailFrac_sub_meanFieldFlow_le`,
  `abs_ctmcExpect_queueTailFrac_sub_refined_le`, `avgQueueLength`,
  `ctmcExpect_avgQueueLength_eq`, `abs_ctmcExpect_avgQueueLength_sub_meanFieldFlow_le`,
  `abs_ctmcExpect_avgQueueLength_sub_refined_le`,
  `abs_deriv_twoChoicePop_meanFieldFlow_sub_meanFieldDrift_le`, `avgServiceRate`,
  `twoChoiceHomogeneousPop`, `twoChoiceHomogeneousPop_drift_comp_perm`,
  `twoChoiceHomogeneousPop_meanFieldFlow_comp_perm`,
  `twoChoiceHomogeneousPop_meanFieldFlow_eq_of_server_invariant`, and
  `twoChoice_heterogeneous_vs_homogeneous_drift_gap`.
* Section 4.3 + Section 5:
  `randomCachePop_replicaClassProb_refined_accuracy` and
  `twoChoicePop_replicaClassProb_refined_accuracy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_01594

open Set
open scoped BigOperators

section Helpers

private lemma app_ctmcExpect_sum {n dMax : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    {ι : Type*} (u : Finset ι) (f : ι → (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ ∑ a ∈ u, f a cfg) =
      ∑ a ∈ u, M.ctmcExpect cfg₀ t (f a) := by
  have hf : (fun cfg ↦ ∑ a ∈ u, f a cfg) = ∑ a ∈ u, f a := by
    ext cfg
    simp [Finset.sum_apply]
  rw [hf, M.ctmcExpect_def, map_sum, Finset.sum_apply]
  simp_rw [← M.ctmcExpect_def]

private lemma cacheMethodError_le_of_pointwise {n ℓ : ℕ} (hn : 0 < n)
    {piMethod piExact : Fin n × Fin (ℓ + 1) → ℝ} {C : ℝ}
    (hpt : ∀ k s, |piMethod (k, s) - piExact (k, s)| ≤ C) :
    cacheMethodError piMethod piExact ≤ ((ℓ + 1 : ℕ) : ℝ) * C := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [cacheMethodError_def]
  calc (1 / (n : ℝ)) * ∑ k : Fin n, ∑ s : Fin (ℓ + 1), |piMethod (k, s) - piExact (k, s)|
      ≤ (1 / (n : ℝ)) * ∑ _k : Fin n, ∑ _s : Fin (ℓ + 1), C :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun s _ ↦ hpt k s) (by positivity)
    _ = ((ℓ + 1 : ℕ) : ℝ) * C := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

private lemma abs_queueTailFrac_sub_le {n b : ℕ} (x : Fin n → Fin (b + 1) → ℝ)
    (y : Fin n × Fin (b + 1) → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hpt : ∀ k s, |x k s - y (k, s)| ≤ C) (m : ℕ) :
    |(1 / (n : ℝ)) * (∑ k : Fin n, ∑ s : Fin (b + 1), if m ≤ s.val then x k s else 0) -
        queueTailFrac y m| ≤
      ((b + 1 : ℕ) : ℝ) * C := by
  rw [queueTailFrac_def]
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, div_zero, zero_mul, sub_self, abs_zero]
    positivity
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)),
      ← Finset.sum_sub_distrib]
    have hsum : |∑ k : Fin n,
        ((∑ s : Fin (b + 1), if m ≤ s.val then x k s else 0) -
          ∑ s : Fin (b + 1), if m ≤ s.val then y (k, s) else 0)| ≤
        ∑ _k : Fin n, ∑ _s : Fin (b + 1), C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      split_ifs
      · exact hpt k s
      · simpa using hC
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end Helpers

/-! ### 1. `RANDOM(m)` Cache Accuracy, Conservation, and Error Metrics (Section 5.1) -/

section RandomCacheApplications

/-- Conservation of per-list occupancy along the `RANDOM(m)` mean-field flow for all initial
vectors `x`, times `t : ℝ`, and states `s : Fin (ℓ + 1)` (Section 5.1). -/
theorem sum_randomCachePop_meanFieldFlow_obj_eq {n ℓ : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ) (x : Fin n × Fin (ℓ + 1) → ℝ) (t : ℝ)
    (s : Fin (ℓ + 1)) :
    ∑ k : Fin n, (randomCachePop lam hlam m).meanFieldFlow x t (k, s) =
      ∑ k : Fin n, x (k, s) := by
  let g : ℝ → ℝ := fun r ↦ ∑ k : Fin n, (randomCachePop lam hlam m).meanFieldFlow x r (k, s)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (randomCachePop lam hlam m).hasDerivAt_meanFieldFlow_cutoff_apply x r (k, s)
    have hzero : (∑ k : Fin n,
        (randomCachePop lam hlam m).cutoffDrift
          ((randomCachePop lam hlam m).meanFieldFlow x r) (k, s)) = 0 := by
      simp_rw [HeterogeneousPopulation.cutoffDrift_apply, ← Finset.mul_sum,
        sum_randomCachePop_drift_obj_eq_zero, mul_zero]
    rwa [hzero] at hsum
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hg_deriv r).differentiableAt)
      (fun r ↦ (hg_deriv r).deriv) t 0
  simpa [g] using hconst

/-- Exact preservation of cache list capacities along the `RANDOM(m)` mean-field flow starting
from any admissible configuration `cfg₀` (Section 5.1). -/
theorem sum_randomCachePop_meanFieldFlow_cap_of_isCacheAdmissible {n ℓ : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} {cfg₀ : Fin n → Fin (ℓ + 1)}
    (hadm : IsCacheAdmissible m cfg₀) (t : ℝ) (j : Fin ℓ) :
    ∑ k : Fin n, (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t (k, j.succ) =
      (m j : ℝ) := by
  rw [sum_randomCachePop_meanFieldFlow_obj_eq]
  have hsum : (∑ k : Fin n, binaryState cfg₀ (k, j.succ)) =
      ((Finset.univ.filter fun k : Fin n ↦ cfg₀ k = j.succ).card : ℝ) := by
    simp [binaryState_apply, Finset.sum_boole]
  rw [hsum, isCacheAdmissible_iff.mp hadm j]

/-- Explicit polynomial mean-field ODE satisfied by the `RANDOM(m)` flow starting from an
admissible configuration `cfg₀` with nonzero list capacities (Section 5.1). -/
theorem hasDerivAt_randomCachePop_meanFieldFlow {n ℓ : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} (hm : ∀ j : Fin ℓ, m j ≠ 0)
    {cfg₀ : Fin n → Fin (ℓ + 1)} (hadm : IsCacheAdmissible m cfg₀) (k : Fin n)
    (s : Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt
      (fun r ↦ (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) r (k, s))
      ((if hs0 : 0 < s.val then
        lam k * (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t
            (k, ⟨s.val - 1, by omega⟩) -
          ∑ k₁ : Fin n, (lam k₁ / (m ⟨s.val - 1, by omega⟩ : ℝ)) *
            (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t
              (k₁, ⟨s.val - 1, by omega⟩) *
            (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t (k, s)
      else 0) +
      (if hsl : s.val < ℓ then
        (∑ k₁ : Fin n, (lam k₁ / (m ⟨s.val, hsl⟩ : ℝ)) *
          (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t (k₁, s) *
          (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t
            (k, ⟨s.val + 1, by omega⟩)) -
          lam k * (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t (k, s)
      else 0)) t := by
  have hx_cap : ∀ j : Fin ℓ,
      ∑ k₁ : Fin n,
        (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t (k₁, j.succ) =
      (m j : ℝ) :=
    fun j ↦ sum_randomCachePop_meanFieldFlow_cap_of_isCacheAdmissible lam hlam hadm t j
  have hd := (randomCachePop lam hlam m).hasDerivAt_meanFieldFlow_apply
    (binaryState_mem_simplexHull cfg₀) ht (k, s)
  rwa [randomCachePop_drift_eq lam hlam m hm hx_cap k s] at hd

/-- `O(1/n)` mean-field marginal accuracy for the `RANDOM(m)` cache replacement model
(Section 5.1). -/
theorem randomCachePop_mean_field_accuracy {n ℓ : ℕ} {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    {m : Fin ℓ → ℕ} {lamMax cMin : ℝ} (hlamMax : 0 ≤ lamMax) (hcMin : 0 < cMin)
    (hlam_le : ∀ k, lam k ≤ lamMax) (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    (cfg₀ : Fin n → Fin (ℓ + 1)) (k : Fin n) (s : Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) :
    (randomCachePop lam hlam m).objectStateProb cfg₀ t k s =
        (randomCachePop lam hlam m).expectedState cfg₀ t (k, s) ∧
      |(randomCachePop lam hlam m).objectStateProb cfg₀ t k s -
          (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t (k, s)| ≤
        mfErrorConst (ℓ + 1) 2 (lamMax / cMin) t / (n : ℝ) := by
  have hacc := (randomCachePop lam hlam m).mean_field_accuracy
    (isRateBounded_randomCachePop hlam hlamMax hcMin hlam_le hm_ge) cfg₀ k s ht
  simpa only [Fintype.card_fin] using hacc

/-- `O(1/n^2)` refined mean-field marginal accuracy for the `RANDOM(m)` cache replacement model
(Section 5.1). -/
theorem randomCachePop_refined_mean_field_accuracy {n ℓ : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} {lamMax cMin : ℝ} (hlamMax : 0 ≤ lamMax)
    (hcMin : 0 < cMin) (hlam_le : ∀ k, lam k ≤ lamMax)
    (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    (cfg₀ : Fin n → Fin (ℓ + 1)) (k : Fin n) (s : Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) :
    (randomCachePop lam hlam m).objectStateProb cfg₀ t k s =
        (randomCachePop lam hlam m).expectedState cfg₀ t (k, s) ∧
      |(randomCachePop lam hlam m).objectStateProb cfg₀ t k s -
          ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t (k, s) +
            (randomCachePop lam hlam m).refinementV (binaryState cfg₀) t (k, s))| ≤
        rmfErrorConst (ℓ + 1) 2 (lamMax / cMin) t / (n : ℝ) ^ 2 := by
  have hacc := (randomCachePop lam hlam m).refined_mean_field_accuracy
    (isRateBounded_randomCachePop hlam hlamMax hcMin hlam_le hm_ge) cfg₀ k s ht
  simpa only [Fintype.card_fin] using hacc

/-- `O(1/n)` bound on the `RANDOM(m)` per-object average error metric `cacheMethodError` for the
mean-field approximation (`\label{eq:cache_error}`, Section 5.1). -/
theorem randomCachePop_cacheMethodError_meanField_le {n ℓ : ℕ} (hn : 0 < n)
    {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} {lamMax cMin : ℝ}
    (hlamMax : 0 ≤ lamMax) (hcMin : 0 < cMin) (hlam_le : ∀ k, lam k ≤ lamMax)
    (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    (cfg₀ : Fin n → Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) :
    cacheMethodError
        (fun p ↦ (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t p)
        (fun p ↦ (randomCachePop lam hlam m).objectStateProb cfg₀ t p.1 p.2) ≤
      ((ℓ + 1 : ℕ) : ℝ) * mfErrorConst (ℓ + 1) 2 (lamMax / cMin) t / (n : ℝ) := by
  refine (cacheMethodError_le_of_pointwise hn fun k s ↦ ?_).trans_eq (mul_div_assoc _ _ _).symm
  rw [abs_sub_comm]
  exact (randomCachePop_mean_field_accuracy hlam hlamMax hcMin hlam_le hm_ge cfg₀ k s ht).2

/-- `O(1/n^2)` bound on the `RANDOM(m)` per-object average error metric `cacheMethodError` for the
refined mean-field approximation (`\label{eq:cache_error}`, Section 5.1). -/
theorem randomCachePop_cacheMethodError_refined_le {n ℓ : ℕ} (hn : 0 < n)
    {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} {lamMax cMin : ℝ}
    (hlamMax : 0 ≤ lamMax) (hcMin : 0 < cMin) (hlam_le : ∀ k, lam k ≤ lamMax)
    (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    (cfg₀ : Fin n → Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) :
    cacheMethodError
        (fun p ↦ (randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t p +
          (randomCachePop lam hlam m).refinementV (binaryState cfg₀) t p)
        (fun p ↦ (randomCachePop lam hlam m).objectStateProb cfg₀ t p.1 p.2) ≤
      ((ℓ + 1 : ℕ) : ℝ) * rmfErrorConst (ℓ + 1) 2 (lamMax / cMin) t / (n : ℝ) ^ 2 := by
  refine (cacheMethodError_le_of_pointwise hn fun k s ↦ ?_).trans_eq (mul_div_assoc _ _ _).symm
  rw [abs_sub_comm]
  exact (randomCachePop_refined_mean_field_accuracy
    hlam hlamMax hcMin hlam_le hm_ge cfg₀ k s ht).2

/-- Total popularity (request rate) $\sum_{k=1}^n \lambda_k x_{(k, s)}$ of objects in cache state
`s : Fin (ℓ + 1)` (Section 5.1). -/
def cacheListRequestRate {n ℓ : ℕ} (lam : Fin n → ℝ) (x : Fin n × Fin (ℓ + 1) → ℝ)
    (s : Fin (ℓ + 1)) : ℝ :=
  ∑ k : Fin n, lam k * x (k, s)

/-- Definitional expansion of `cacheListRequestRate`. -/
theorem cacheListRequestRate_def {n ℓ : ℕ} (lam : Fin n → ℝ) (x : Fin n × Fin (ℓ + 1) → ℝ)
    (s : Fin (ℓ + 1)) :
    cacheListRequestRate lam x s = ∑ k : Fin n, lam k * x (k, s) := by rfl

private lemma ctmcExpect_cacheListRequestRate_eq {n ℓ dMax : ℕ}
    (M : HeterogeneousPopulation n (Fin (ℓ + 1)) dMax) (lam : Fin n → ℝ)
    (cfg₀ : Fin n → Fin (ℓ + 1)) (t : ℝ) (s : Fin (ℓ + 1)) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ cacheListRequestRate lam (binaryState cfg) s) =
      ∑ k : Fin n, lam k * M.objectStateProb cfg₀ t k s := by
  simp_rw [cacheListRequestRate_def, app_ctmcExpect_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [M.objectStateProb_eq_expectedState, M.expectedState_apply]
  simpa [Pi.smul_def] using M.ctmcExpect_smul cfg₀ t (lam k) (fun cfg ↦ binaryState cfg (k, s))

/-- `O(1/n)` mean-field error bound for the cache-list request rate $\sum_{k=1}^n \lambda_k
X_{(k, s)}$ in `RANDOM(m)` (Section 5.1). -/
theorem abs_ctmcExpect_cacheListRequestRate_sub_meanFieldFlow_le {n ℓ : ℕ}
    {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} {lamMax cMin : ℝ}
    (hlamMax : 0 ≤ lamMax) (hcMin : 0 < cMin) (hlam_le : ∀ k, lam k ≤ lamMax)
    (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    (cfg₀ : Fin n → Fin (ℓ + 1)) (s : Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) :
    |(randomCachePop lam hlam m).ctmcExpect cfg₀ t
        (fun cfg ↦ cacheListRequestRate lam (binaryState cfg) s) -
      cacheListRequestRate lam
        ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t) s| ≤
      (∑ k : Fin n, lam k) * (mfErrorConst (ℓ + 1) 2 (lamMax / cMin) t / (n : ℝ)) := by
  rw [ctmcExpect_cacheListRequestRate_eq, cacheListRequestRate_def, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hlam k)]
  exact mul_le_mul_of_nonneg_left
    (randomCachePop_mean_field_accuracy hlam hlamMax hcMin hlam_le hm_ge cfg₀ k s ht).2 (hlam k)

/-- `O(1/n^2)` refined mean-field error bound for the cache-list request rate
$\sum_{k=1}^n \lambda_k X_{(k, s)}$ in `RANDOM(m)` (Section 5.1). -/
theorem abs_ctmcExpect_cacheListRequestRate_sub_refined_le {n ℓ : ℕ}
    {lam : Fin n → ℝ} (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} {lamMax cMin : ℝ}
    (hlamMax : 0 ≤ lamMax) (hcMin : 0 < cMin) (hlam_le : ∀ k, lam k ≤ lamMax)
    (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    (cfg₀ : Fin n → Fin (ℓ + 1)) (s : Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) :
    |(randomCachePop lam hlam m).ctmcExpect cfg₀ t
        (fun cfg ↦ cacheListRequestRate lam (binaryState cfg) s) -
      cacheListRequestRate lam
        ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t +
          (randomCachePop lam hlam m).refinementV (binaryState cfg₀) t) s| ≤
      (∑ k : Fin n, lam k) * (rmfErrorConst (ℓ + 1) 2 (lamMax / cMin) t / (n : ℝ) ^ 2) := by
  rw [ctmcExpect_cacheListRequestRate_eq, cacheListRequestRate_def, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  simp only [Pi.add_apply]
  rw [← mul_sub, abs_mul, abs_of_nonneg (hlam k)]
  exact mul_le_mul_of_nonneg_left
    (randomCachePop_refined_mean_field_accuracy
      hlam hlamMax hcMin hlam_le hm_ge cfg₀ k s ht).2 (hlam k)

/-- Stationarity of `cacheStationaryDist lam m` for the per-object finite-time marginal
`objectStateProb` at all times `t : ℝ` (Section 5.1 & Appendix C.1). -/
theorem sum_cacheStationaryDist_mul_objectStateProb {n ℓ : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (m : Fin ℓ → ℕ) (t : ℝ) (k : Fin n) (s : Fin (ℓ + 1)) :
    (∑ cfg₀ : Fin n → Fin (ℓ + 1),
        cacheStationaryDist lam m cfg₀ *
          (randomCachePop lam hlam m).objectStateProb cfg₀ t k s) =
      ∑ cfg₀ : Fin n → Fin (ℓ + 1),
        if cfg₀ k = s then cacheStationaryDist lam m cfg₀ else 0 := by
  simp_rw [HeterogeneousPopulation.objectStateProb_eq_expectedState,
    HeterogeneousPopulation.expectedState_apply,
    sum_cacheStationaryDist_mul_ctmcExpect hlam m t fun cfg ↦ binaryState cfg (k, s)]
  refine Finset.sum_congr rfl fun cfg₀ _ ↦ ?_
  rw [binaryState_apply]
  split_ifs <;> ring

/-- Concrete non-degenerate heterogeneous `RANDOM(m)` witness ($n = 4$ objects with distinct
popularities $\boldsymbol{\lambda} = (1, 1/2, 1/3, 1/4)$, $\ell = 1$ cache list of size $m = (2)$,
and admissible initial state $\mathrm{cfg}_0 = (1, 1, 0, 0)$), verifying `IsRateBounded 2`,
`IsCacheAdmissible`, nonzero swap transition rate `lam 0 / 2`, and the $O(1/4^2)$ refined
mean-field bound (Section 5.1). -/
theorem randomCachePop_heterogeneous_example :
    let lam : Fin 4 → ℝ := ![1, 1 / 2, 1 / 3, 1 / 4]
    let m : Fin 1 → ℕ := ![2]
    let cfg₀ : Fin 4 → Fin 2 := ![1, 1, 0, 0]
    ∃ hlam : ∀ k, 0 ≤ lam k,
      lam 0 ≠ lam 1 ∧
        IsCacheAdmissible m cfg₀ ∧
        (randomCachePop lam hlam m).IsRateBounded 2 ∧
        (randomCachePop lam hlam m).configRate ![0, 1, 1, 0] cfg₀ = lam 0 / 2 ∧
        lam 0 / 2 ≠ 0 ∧
        ∀ (k : Fin 4) (s : Fin 2) {t : ℝ}, 0 ≤ t →
          |(randomCachePop lam hlam m).objectStateProb cfg₀ t k s -
            ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t (k, s) +
              (randomCachePop lam hlam m).refinementV (binaryState cfg₀) t (k, s))| ≤
            rmfErrorConst 2 2 2 t / (4 : ℝ) ^ 2 := by
  intro lam m cfg₀
  have hlam : ∀ k, 0 ≤ lam k := fun k ↦ by fin_cases k <;> norm_num [lam]
  have hlam_le : ∀ k, lam k ≤ (1 : ℝ) := fun k ↦ by fin_cases k <;> norm_num [lam]
  have hm_ge : ∀ j : Fin 1, (1 / 2 : ℝ) * (4 : ℝ) ≤ (m j : ℝ) := fun j ↦ by
    fin_cases j; norm_num [m]
  have hrb : (randomCachePop lam hlam m).IsRateBounded 2 := by
    have h := isRateBounded_randomCachePop hlam (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 1 / 2) hlam_le hm_ge
    simpa only [show (1 : ℝ) / (1 / 2) = 2 by norm_num] using h
  have hadm : IsCacheAdmissible m cfg₀ := by
    rw [isCacheAdmissible_iff]
    intro j
    fin_cases j
    decide
  have hswap_cfg :
      Function.update (Function.update (![0, 1, 1, 0] : Fin 4 → Fin 2) 0 (0 : Fin 1).succ)
        2 (0 : Fin 1).castSucc = cfg₀ := by
    ext i
    fin_cases i <;> rfl
  have hrate : (randomCachePop lam hlam m).configRate ![0, 1, 1, 0] cfg₀ = lam 0 / 2 := by
    have hr := randomCachePop_configRate_swap lam hlam m ![0, 1, 1, 0] (by decide : (0 : Fin 4) ≠ 2)
      0 rfl rfl
    rw [hswap_cfg] at hr
    simpa [m] using hr
  refine ⟨hlam, by norm_num [lam], hadm, hrb, hrate, by norm_num [lam], fun k s t ht ↦ ?_⟩
  have hacc := randomCachePop_refined_mean_field_accuracy hlam (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) hlam_le hm_ge cfg₀ k s ht
  simpa only [show (1 : ℝ) / (1 / 2) = 2 by norm_num, Nat.cast_ofNat] using hacc.2

end RandomCacheApplications

/-! ### 2. Heterogeneous Two-Choice Load Balancing & Homogeneous Comparison (Section 5.2) -/

section LoadBalancingApplications

/-- `O(1/n)` mean-field marginal accuracy for the heterogeneous two-choice load balancing model
(Section 5.2). -/
theorem twoChoicePop_mean_field_accuracy {n : ℕ} {mu : Fin n → ℝ} (hmu : ∀ k, 0 ≤ mu k)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : ℕ) {muMax : ℝ} (hmuMax : 0 ≤ muMax)
    (hmu_le : ∀ k, mu k ≤ muMax) (cfg₀ : Fin n → Fin (b + 1)) (k : Fin n)
    (s : Fin (b + 1)) {t : ℝ} (ht : 0 ≤ t) :
    (twoChoicePop mu hmu lam hlam b).objectStateProb cfg₀ t k s =
        (twoChoicePop mu hmu lam hlam b).expectedState cfg₀ t (k, s) ∧
      |(twoChoicePop mu hmu lam hlam b).objectStateProb cfg₀ t k s -
          (twoChoicePop mu hmu lam hlam b).meanFieldFlow (binaryState cfg₀) t (k, s)| ≤
        mfErrorConst (b + 1) 2 (max muMax (2 * lam)) t / (n : ℝ) := by
  have hacc := (twoChoicePop mu hmu lam hlam b).mean_field_accuracy
    (isRateBounded_twoChoicePop hmu hlam b hmuMax hmu_le) cfg₀ k s ht
  simpa only [Fintype.card_fin] using hacc

/-- `O(1/n^2)` refined mean-field marginal accuracy for the heterogeneous two-choice load balancing
model (Section 5.2). -/
theorem twoChoicePop_refined_mean_field_accuracy {n : ℕ} {mu : Fin n → ℝ} (hmu : ∀ k, 0 ≤ mu k)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : ℕ) {muMax : ℝ} (hmuMax : 0 ≤ muMax)
    (hmu_le : ∀ k, mu k ≤ muMax) (cfg₀ : Fin n → Fin (b + 1)) (k : Fin n)
    (s : Fin (b + 1)) {t : ℝ} (ht : 0 ≤ t) :
    (twoChoicePop mu hmu lam hlam b).objectStateProb cfg₀ t k s =
        (twoChoicePop mu hmu lam hlam b).expectedState cfg₀ t (k, s) ∧
      |(twoChoicePop mu hmu lam hlam b).objectStateProb cfg₀ t k s -
          ((twoChoicePop mu hmu lam hlam b).meanFieldFlow (binaryState cfg₀) t (k, s) +
            (twoChoicePop mu hmu lam hlam b).refinementV (binaryState cfg₀) t (k, s))| ≤
        rmfErrorConst (b + 1) 2 (max muMax (2 * lam)) t / (n : ℝ) ^ 2 := by
  have hacc := (twoChoicePop mu hmu lam hlam b).refined_mean_field_accuracy
    (isRateBounded_twoChoicePop hmu hlam b hmuMax hmu_le) cfg₀ k s ht
  simpa only [Fintype.card_fin] using hacc

/-- Expected queue-length tail fraction $\mathbb{E}[g_m(\mathbf{X}(t))]$ expressed as the empirical
average of per-server tail probabilities $\frac{1}{n} \sum_{k, s \ge m} \mathbb{P}(S_k(t) = s)$
(Section 5.2). -/
theorem ctmcExpect_queueTailFrac_eq {n dMax b : ℕ}
    (M : HeterogeneousPopulation n (Fin (b + 1)) dMax)
    (cfg₀ : Fin n → Fin (b + 1)) (t : ℝ) (m : ℕ) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ queueTailFrac (binaryState cfg) m) =
      (1 / (n : ℝ)) * ∑ k : Fin n, ∑ s : Fin (b + 1),
        if m ≤ s.val then M.objectStateProb cfg₀ t k s else 0 := by
  have hq : (fun cfg : Fin n → Fin (b + 1) ↦ queueTailFrac (binaryState cfg) m) =
      (1 / (n : ℝ)) • fun cfg ↦
        ∑ k : Fin n, ∑ s : Fin (b + 1), if m ≤ s.val then binaryState cfg (k, s) else 0 := by
    ext cfg
    simp [queueTailFrac_def]
  rw [hq, M.ctmcExpect_smul]
  congr 1
  simp_rw [app_ctmcExpect_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hms : m ≤ s.val
  · simp [hms, M.objectStateProb_eq_expectedState]
  · simp [hms]

/-- `O(1/n)` mean-field accuracy bound for the expected queue-length tail fraction
$\mathbb{E}[g_m(\mathbf{X}(t))]$ in `twoChoicePop` (Section 5.2). -/
theorem abs_ctmcExpect_queueTailFrac_sub_meanFieldFlow_le {n : ℕ} {mu : Fin n → ℝ}
    (hmu : ∀ k, 0 ≤ mu k) {lam : ℝ} (hlam : 0 ≤ lam) (b : ℕ) {muMax : ℝ}
    (hmuMax : 0 ≤ muMax) (hmu_le : ∀ k, mu k ≤ muMax) (cfg₀ : Fin n → Fin (b + 1))
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |(twoChoicePop mu hmu lam hlam b).ctmcExpect cfg₀ t
        (fun cfg ↦ queueTailFrac (binaryState cfg) m) -
      queueTailFrac ((twoChoicePop mu hmu lam hlam b).meanFieldFlow (binaryState cfg₀) t) m| ≤
      ((b + 1 : ℕ) : ℝ) * mfErrorConst (b + 1) 2 (max muMax (2 * lam)) t / (n : ℝ) := by
  rw [ctmcExpect_queueTailFrac_eq]
  have hC : 0 ≤ mfErrorConst (b + 1) 2 (max muMax (2 * lam)) t / (n : ℝ) :=
    div_nonneg (mfErrorConst_nonneg (b + 1) 2 (le_trans hmuMax (le_max_left _ _)) t)
      (Nat.cast_nonneg n)
  have hbound := abs_queueTailFrac_sub_le
    ((twoChoicePop mu hmu lam hlam b).objectStateProb cfg₀ t)
    ((twoChoicePop mu hmu lam hlam b).meanFieldFlow (binaryState cfg₀) t) hC
    (fun k s ↦ (twoChoicePop_mean_field_accuracy hmu hlam b hmuMax hmu_le cfg₀ k s ht).2) m
  exact hbound.trans_eq (mul_div_assoc _ _ _).symm

/-- `O(1/n^2)` refined mean-field accuracy bound for the expected queue-length tail fraction
$\mathbb{E}[g_m(\mathbf{X}(t))]$ in `twoChoicePop` (Section 5.2). -/
theorem abs_ctmcExpect_queueTailFrac_sub_refined_le {n : ℕ} {mu : Fin n → ℝ}
    (hmu : ∀ k, 0 ≤ mu k) {lam : ℝ} (hlam : 0 ≤ lam) (b : ℕ) {muMax : ℝ}
    (hmuMax : 0 ≤ muMax) (hmu_le : ∀ k, mu k ≤ muMax) (cfg₀ : Fin n → Fin (b + 1))
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |(twoChoicePop mu hmu lam hlam b).ctmcExpect cfg₀ t
        (fun cfg ↦ queueTailFrac (binaryState cfg) m) -
      queueTailFrac ((twoChoicePop mu hmu lam hlam b).meanFieldFlow (binaryState cfg₀) t +
        (twoChoicePop mu hmu lam hlam b).refinementV (binaryState cfg₀) t) m| ≤
      ((b + 1 : ℕ) : ℝ) * rmfErrorConst (b + 1) 2 (max muMax (2 * lam)) t / (n : ℝ) ^ 2 := by
  rw [ctmcExpect_queueTailFrac_eq]
  have hC : 0 ≤ rmfErrorConst (b + 1) 2 (max muMax (2 * lam)) t / (n : ℝ) ^ 2 :=
    div_nonneg (rmfErrorConst_nonneg (b + 1) 2 (le_trans hmuMax (le_max_left _ _)) t)
      (sq_nonneg (n : ℝ))
  have hbound := abs_queueTailFrac_sub_le
    ((twoChoicePop mu hmu lam hlam b).objectStateProb cfg₀ t)
    ((twoChoicePop mu hmu lam hlam b).meanFieldFlow (binaryState cfg₀) t +
      (twoChoicePop mu hmu lam hlam b).refinementV (binaryState cfg₀) t) hC
    (fun k s ↦ (twoChoicePop_refined_mean_field_accuracy hmu hlam b hmuMax hmu_le cfg₀ k s ht).2)
    m
  exact hbound.trans_eq (mul_div_assoc _ _ _).symm

/-- Average queue length $\frac{1}{n} \sum_{k=1}^n \sum_{s=0}^b s\, x_{(k, s)}$ across all
$n$ servers (Section 5.2). -/
def avgQueueLength {n b : ℕ} (x : Fin n × Fin (b + 1) → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, ∑ s : Fin (b + 1), (s.val : ℝ) * x (k, s)

/-- Definitional expansion of `avgQueueLength`. -/
theorem avgQueueLength_def {n b : ℕ} (x : Fin n × Fin (b + 1) → ℝ) :
    avgQueueLength x =
      (1 / (n : ℝ)) * ∑ k : Fin n, ∑ s : Fin (b + 1), (s.val : ℝ) * x (k, s) := by rfl

private lemma abs_avgQueueLength_sub_of_pointwise {n b : ℕ} (x : Fin n → Fin (b + 1) → ℝ)
    (y : Fin n × Fin (b + 1) → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hpt : ∀ k s, |x k s - y (k, s)| ≤ C) :
    |(1 / (n : ℝ)) * (∑ k : Fin n, ∑ s : Fin (b + 1), (s.val : ℝ) * x k s) -
        avgQueueLength y| ≤
      (∑ s : Fin (b + 1), (s.val : ℝ)) * C := by
  rw [avgQueueLength_def]
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, div_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun s _ ↦ Nat.cast_nonneg _) hC
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)),
      ← Finset.sum_sub_distrib]
    have hsum : |∑ k : Fin n,
        ((∑ s : Fin (b + 1), (s.val : ℝ) * x k s) -
          ∑ s : Fin (b + 1), (s.val : ℝ) * y (k, s))| ≤
        ∑ _k : Fin n, ∑ s : Fin (b + 1), (s.val : ℝ) * C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hpt k s) (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul]
    field_simp

/-- Expected average queue length expressed in terms of per-server state probabilities
(Section 5.2). -/
theorem ctmcExpect_avgQueueLength_eq {n dMax b : ℕ}
    (M : HeterogeneousPopulation n (Fin (b + 1)) dMax)
    (cfg₀ : Fin n → Fin (b + 1)) (t : ℝ) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ avgQueueLength (binaryState cfg)) =
      (1 / (n : ℝ)) * ∑ k : Fin n, ∑ s : Fin (b + 1),
        (s.val : ℝ) * M.objectStateProb cfg₀ t k s := by
  have ha : (fun cfg : Fin n → Fin (b + 1) ↦ avgQueueLength (binaryState cfg)) =
      (1 / (n : ℝ)) • fun cfg ↦
        ∑ k : Fin n, ∑ s : Fin (b + 1), (s.val : ℝ) * binaryState cfg (k, s) := by
    ext cfg
    simp [avgQueueLength_def]
  rw [ha, M.ctmcExpect_smul]
  congr 1
  simp_rw [app_ctmcExpect_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [M.objectStateProb_eq_expectedState, M.expectedState_apply]
  simpa [Pi.smul_def] using
    M.ctmcExpect_smul cfg₀ t (s.val : ℝ) (fun cfg ↦ binaryState cfg (k, s))

/-- `O(1/n)` mean-field accuracy bound for the expected average queue length in `twoChoicePop`
(Section 5.2). -/
theorem abs_ctmcExpect_avgQueueLength_sub_meanFieldFlow_le {n : ℕ} {mu : Fin n → ℝ}
    (hmu : ∀ k, 0 ≤ mu k) {lam : ℝ} (hlam : 0 ≤ lam) (b : ℕ) {muMax : ℝ}
    (hmuMax : 0 ≤ muMax) (hmu_le : ∀ k, mu k ≤ muMax) (cfg₀ : Fin n → Fin (b + 1))
    {t : ℝ} (ht : 0 ≤ t) :
    |(twoChoicePop mu hmu lam hlam b).ctmcExpect cfg₀ t
        (fun cfg ↦ avgQueueLength (binaryState cfg)) -
      avgQueueLength ((twoChoicePop mu hmu lam hlam b).meanFieldFlow (binaryState cfg₀) t)| ≤
      (∑ s : Fin (b + 1), (s.val : ℝ)) *
        (mfErrorConst (b + 1) 2 (max muMax (2 * lam)) t / (n : ℝ)) := by
  rw [ctmcExpect_avgQueueLength_eq]
  have hC : 0 ≤ mfErrorConst (b + 1) 2 (max muMax (2 * lam)) t / (n : ℝ) :=
    div_nonneg (mfErrorConst_nonneg (b + 1) 2 (le_trans hmuMax (le_max_left _ _)) t)
      (Nat.cast_nonneg n)
  exact abs_avgQueueLength_sub_of_pointwise
    ((twoChoicePop mu hmu lam hlam b).objectStateProb cfg₀ t)
    ((twoChoicePop mu hmu lam hlam b).meanFieldFlow (binaryState cfg₀) t) hC
    fun k s ↦ (twoChoicePop_mean_field_accuracy hmu hlam b hmuMax hmu_le cfg₀ k s ht).2

/-- `O(1/n^2)` refined mean-field accuracy bound for the expected average queue length in
`twoChoicePop` (Section 5.2). -/
theorem abs_ctmcExpect_avgQueueLength_sub_refined_le {n : ℕ} {mu : Fin n → ℝ}
    (hmu : ∀ k, 0 ≤ mu k) {lam : ℝ} (hlam : 0 ≤ lam) (b : ℕ) {muMax : ℝ}
    (hmuMax : 0 ≤ muMax) (hmu_le : ∀ k, mu k ≤ muMax) (cfg₀ : Fin n → Fin (b + 1))
    {t : ℝ} (ht : 0 ≤ t) :
    |(twoChoicePop mu hmu lam hlam b).ctmcExpect cfg₀ t
        (fun cfg ↦ avgQueueLength (binaryState cfg)) -
      avgQueueLength ((twoChoicePop mu hmu lam hlam b).meanFieldFlow (binaryState cfg₀) t +
        (twoChoicePop mu hmu lam hlam b).refinementV (binaryState cfg₀) t)| ≤
      (∑ s : Fin (b + 1), (s.val : ℝ)) *
        (rmfErrorConst (b + 1) 2 (max muMax (2 * lam)) t / (n : ℝ) ^ 2) := by
  rw [ctmcExpect_avgQueueLength_eq]
  have hC : 0 ≤ rmfErrorConst (b + 1) 2 (max muMax (2 * lam)) t / (n : ℝ) ^ 2 :=
    div_nonneg (rmfErrorConst_nonneg (b + 1) 2 (le_trans hmuMax (le_max_left _ _)) t)
      (sq_nonneg (n : ℝ))
  exact abs_avgQueueLength_sub_of_pointwise
    ((twoChoicePop mu hmu lam hlam b).objectStateProb cfg₀ t)
    ((twoChoicePop mu hmu lam hlam b).meanFieldFlow (binaryState cfg₀) t +
      (twoChoicePop mu hmu lam hlam b).refinementV (binaryState cfg₀) t) hC
    fun k s ↦ (twoChoicePop_refined_mean_field_accuracy hmu hlam b hmuMax hmu_le cfg₀ k s ht).2

/-- Combined ODE and $O(1/n)$ queue-tail drift comparison along the `twoChoicePop` mean-field
flow on `simplexHull` for `0 ≤ t` (Section 5.2). -/
theorem abs_deriv_twoChoicePop_meanFieldFlow_sub_meanFieldDrift_le {n : ℕ} {mu : Fin n → ℝ}
    (hmu : ∀ k, 0 ≤ mu k) {lam : ℝ} (hlam : 0 ≤ lam) (b : ℕ)
    {x : Fin n × Fin (b + 1) → ℝ} (hx : x ∈ simplexHull n (Fin (b + 1)))
    (k : Fin n) (s : Fin (b + 1)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun r ↦ (twoChoicePop mu hmu lam hlam b).meanFieldFlow x r (k, s))
        ((twoChoicePop mu hmu lam hlam b).drift
          ((twoChoicePop mu hmu lam hlam b).meanFieldFlow x t) (k, s)) t ∧
      |(twoChoicePop mu hmu lam hlam b).drift
          ((twoChoicePop mu hmu lam hlam b).meanFieldFlow x t) (k, s) -
        twoChoiceMeanFieldDrift mu lam
          ((twoChoicePop mu hmu lam hlam b).meanFieldFlow x t) (k, s)| ≤
        2 * (lam / (n : ℝ)) :=
  ⟨(twoChoicePop mu hmu lam hlam b).hasDerivAt_meanFieldFlow_apply hx ht (k, s),
    abs_twoChoicePop_drift_sub_meanFieldDrift_le hmu hlam b
      ((twoChoicePop mu hmu lam hlam b).meanFieldFlow_mem_simplexHull hx ht) k s⟩

/-- Average server speed $\bar{\mu} = \frac{1}{n} \sum_{k=1}^n \mu_k$ used in the homogeneous
approximation of Section 5.2. -/
def avgServiceRate {n : ℕ} (mu : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, mu k

/-- Definitional expansion of `avgServiceRate`. -/
theorem avgServiceRate_def {n : ℕ} (mu : Fin n → ℝ) :
    avgServiceRate mu = (1 / (n : ℝ)) * ∑ k : Fin n, mu k := by rfl

/-- Nonnegativity of `avgServiceRate mu` when every $\mu_k \ge 0$. -/
theorem avgServiceRate_nonneg {n : ℕ} {mu : Fin n → ℝ} (hmu : ∀ k, 0 ≤ mu k) :
    0 ≤ avgServiceRate mu :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hmu k)

/-- Homogeneous two-choice load balancing model assigning every server the average service rate
`avgServiceRate mu` (Section 5.2). -/
def twoChoiceHomogeneousPop {n : ℕ} (mu : Fin n → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (lam : ℝ) (hlam : 0 ≤ lam) (b : ℕ) :
    HeterogeneousPopulation n (Fin (b + 1)) 2 :=
  twoChoicePop (fun _ ↦ avgServiceRate mu) (fun _ ↦ avgServiceRate_nonneg hmu) lam hlam b

/-- Definitional expansion of `twoChoiceHomogeneousPop`. -/
theorem twoChoiceHomogeneousPop_def {n : ℕ} (mu : Fin n → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (lam : ℝ) (hlam : 0 ≤ lam) (b : ℕ) :
    twoChoiceHomogeneousPop mu hmu lam hlam b =
      twoChoicePop (fun _ ↦ avgServiceRate mu) (fun _ ↦ avgServiceRate_nonneg hmu) lam hlam b := by
  rfl

private lemma twoChoiceHomogeneousPop_rate_comp {n : ℕ} (mu : Fin n → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (lam : ℝ) (hlam : 0 ≤ lam) (b : ℕ) (σ : Equiv.Perm (Fin n)) (d : ℕ) (κ : Fin d → Fin n)
    (st st' : Fin d → Fin (b + 1)) :
    (twoChoiceHomogeneousPop mu hmu lam hlam b).rate d (fun a ↦ σ (κ a)) st st' =
      (twoChoiceHomogeneousPop mu hmu lam hlam b).rate d κ st st' := by
  rw [twoChoiceHomogeneousPop_def]
  match d with
  | 0 => simp [(twoChoicePop _ _ lam hlam b).rate_zero_arity]
  | 1 => simp [twoChoiceRate1_def]
  | 2 => simp only [twoChoicePop_rate_two, twoChoiceRate2_def, σ.apply_eq_iff_eq]
  | _ + 3 => simp [(twoChoicePop _ _ lam hlam b).rate_gt_dMax (by omega : 2 < _ + 3)]

/-- Server-permutation equivariance of the drift vector field of `twoChoiceHomogeneousPop`
(Section 5.2). -/
theorem twoChoiceHomogeneousPop_drift_comp_perm {n : ℕ} (mu : Fin n → ℝ) (hmu : ∀ k, 0 ≤ mu k)
    (lam : ℝ) (hlam : 0 ≤ lam) (b : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n × Fin (b + 1) → ℝ) (k : Fin n) (s : Fin (b + 1)) :
    (twoChoiceHomogeneousPop mu hmu lam hlam b).drift (fun p ↦ x (σ p.1, p.2)) (k, s) =
      (twoChoiceHomogeneousPop mu hmu lam hlam b).drift x (σ k, s) := by
  let M := twoChoiceHomogeneousPop mu hmu lam hlam b
  change M.drift (fun p ↦ x (σ p.1, p.2)) (k, s) = M.drift x (σ k, s)
  rw [HeterogeneousPopulation.drift_apply, HeterogeneousPopulation.drift_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  symm
  rw [← Equiv.sum_comp (Equiv.piCongrRight fun _ : Fin d ↦ σ)]
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun st _ ↦
    Finset.sum_congr rfl fun st' _ ↦ ?_
  have hpi : (Equiv.piCongrRight fun _ : Fin d ↦ σ) κ = fun a ↦ σ (κ a) := rfl
  have hflux : M.channelFlux (fun a ↦ σ (κ a)) st st' x =
      M.channelFlux κ st st' (fun p ↦ x (σ p.1, p.2)) := by
    rw [HeterogeneousPopulation.channelFlux_def, HeterogeneousPopulation.channelFlux_def,
      twoChoiceHomogeneousPop_rate_comp]
  have hdisp : channelDisp (fun a ↦ σ (κ a)) st st' (σ k, s) =
      channelDisp κ st st' (k, s) := by
    simp only [channelDisp_apply, basisVec_apply, Prod.mk.injEq, σ.apply_eq_iff_eq]
  rw [hpi, hflux, hdisp]

/-- Server-permutation equivariance of the mean-field flow of `twoChoiceHomogeneousPop` on
`simplexHull` for `0 ≤ t` (Section 5.2). -/
theorem twoChoiceHomogeneousPop_meanFieldFlow_comp_perm {n : ℕ} (mu : Fin n → ℝ)
    (hmu : ∀ k, 0 ≤ mu k) (lam : ℝ) (hlam : 0 ≤ lam) (b : ℕ) (σ : Equiv.Perm (Fin n))
    {x : Fin n × Fin (b + 1) → ℝ} (hx : x ∈ simplexHull n (Fin (b + 1)))
    {t : ℝ} (ht : 0 ≤ t) (k : Fin n) (s : Fin (b + 1)) :
    (twoChoiceHomogeneousPop mu hmu lam hlam b).meanFieldFlow
        (fun p ↦ x (σ p.1, p.2)) t (k, s) =
      (twoChoiceHomogeneousPop mu hmu lam hlam b).meanFieldFlow x t (σ k, s) := by
  let M := twoChoiceHomogeneousPop mu hmu lam hlam b
  let L : (Fin n × Fin (b + 1) → ℝ) →L[ℝ] (Fin n × Fin (b + 1) → ℝ) :=
    { toFun := fun y p ↦ y (σ p.1, p.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun p ↦ continuous_apply (σ p.1, p.2) }
  let γ : ℝ → Fin n × Fin (b + 1) → ℝ := fun r ↦ L (M.meanFieldFlow x r)
  have hγ_cont : ContinuousOn γ (Icc 0 t) :=
    (L.continuous.comp
      (M.continuous_meanFieldFlow.comp (continuous_const.prodMk continuous_id))).continuousOn
  have hγ0 : γ 0 = fun p ↦ x (σ p.1, p.2) := by
    ext p
    simp [γ, L]
  have hγ_mem : ∀ r ∈ Icc 0 t, γ r ∈ simplexHull n (Fin (b + 1)) := fun r hr ↦ by
    have hm := M.meanFieldFlow_mem_simplexHull hx hr.1
    exact ⟨fun k' s' ↦ hm.1 (σ k') s', fun k' ↦ hm.2 (σ k')⟩
  have hγ_deriv : ∀ r ∈ Ioo 0 t, HasDerivAt γ (M.drift (γ r)) r := fun r hr ↦ by
    have hd : HasDerivAt γ (L (M.drift (M.meanFieldFlow x r))) r :=
      L.hasFDerivAt.comp_hasDerivAt r (M.hasDerivAt_meanFieldFlow hx hr.1.le)
    have hdrift : L (M.drift (M.meanFieldFlow x r)) = M.drift (γ r) := by
      ext ⟨k', s'⟩
      exact (twoChoiceHomogeneousPop_drift_comp_perm mu hmu lam hlam b σ
        (M.meanFieldFlow x r) k' s').symm
    rwa [hdrift] at hd
  have heq := M.eq_meanFieldFlow_of_hasDerivAt ht hγ_cont hγ0 hγ_mem hγ_deriv t ⟨ht, le_rfl⟩
  exact (congrFun heq (k, s)).symm

/-- For server-invariant initial states `x ∈ simplexHull`, all servers share the same
homogeneous mean-field trajectory `meanFieldFlow x t (k, s)` for `0 ≤ t` (Section 5.2). -/
theorem twoChoiceHomogeneousPop_meanFieldFlow_eq_of_server_invariant {n : ℕ} (mu : Fin n → ℝ)
    (hmu : ∀ k, 0 ≤ mu k) (lam : ℝ) (hlam : 0 ≤ lam) (b : ℕ)
    {x : Fin n × Fin (b + 1) → ℝ} (hx : x ∈ simplexHull n (Fin (b + 1)))
    (hx_inv : ∀ k₁ k₂ s, x (k₁, s) = x (k₂, s)) {t : ℝ} (ht : 0 ≤ t)
    (k₁ k₂ : Fin n) (s : Fin (b + 1)) :
    (twoChoiceHomogeneousPop mu hmu lam hlam b).meanFieldFlow x t (k₁, s) =
      (twoChoiceHomogeneousPop mu hmu lam hlam b).meanFieldFlow x t (k₂, s) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap k₁ k₂
  have hinv : (fun p : Fin n × Fin (b + 1) ↦ x (σ p.1, p.2)) = x := by
    ext p
    exact hx_inv (σ p.1) p.1 p.2
  have h := twoChoiceHomogeneousPop_meanFieldFlow_comp_perm mu hmu lam hlam b σ hx ht k₁ s
  rw [hinv] at h
  simpa [σ] using h

/-- Non-vanishing $O(1)$ drift discrepancy between the heterogeneous two-choice model and its
averaged homogeneous approximation for every system size $n = 2 m$ ($m \ge 1$, Section 5.2). -/
theorem twoChoice_heterogeneous_vs_homogeneous_drift_gap {m : ℕ} (hm : 0 < m) :
    let n := 2 * m
    let mu : Fin n → ℝ := fun k ↦ if k.val < m then 1 / 2 else 3 / 2
    let cfg : Fin n → Fin 2 := fun _ ↦ 1
    ∃ hmu : ∀ k, 0 ≤ mu k,
      avgServiceRate mu = 1 ∧
        (1 / (n : ℝ)) * ∑ k : Fin n,
          |(twoChoicePop mu hmu 1 zero_le_one 1).drift (binaryState cfg) (k, 0) -
            (twoChoiceHomogeneousPop mu hmu 1 zero_le_one 1).drift (binaryState cfg) (k, 0)| =
          1 / 2 := by
  intro n mu cfg
  have hmu : ∀ k, 0 ≤ mu k := fun k ↦ by
    dsimp [mu]
    split_ifs <;> norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have havg : avgServiceRate mu = 1 := by
    rw [avgServiceRate_def]
    have hsum : ∑ k : Fin n, mu k = (n : ℝ) := by
      have heq : (∑ k : Fin n, mu k) =
          ∑ k : Fin (m + m), if k.val < m then (1 / 2 : ℝ) else 3 / 2 :=
        Fintype.sum_equiv (finCongr (two_mul m)) _ _ fun k ↦ by
          dsimp [mu]
          rfl
      rw [heq, Fin.sum_univ_add]
      have h1 : (∑ i : Fin m, if (Fin.castAdd m i).val < m then (1 / 2 : ℝ) else 3 / 2) =
          (m : ℝ) * (1 / 2 : ℝ) := by
        simp only [Fin.val_castAdd]
        rw [Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]
        simp
      have h2 : (∑ j : Fin m, if (Fin.natAdd m j).val < m then (1 / 2 : ℝ) else 3 / 2) =
          (m : ℝ) * (3 / 2 : ℝ) := by
        simp only [Fin.val_natAdd]
        rw [Finset.sum_congr rfl fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
        simp
      rw [h1, h2]
      push_cast [n]
      ring
    rw [hsum, one_div, inv_mul_cancel₀ hn_ne]
  have hdrift_het : ∀ k : Fin n,
      (twoChoicePop mu hmu 1 zero_le_one 1).drift (binaryState cfg) (k, 0) = mu k := fun k ↦ by
    rw [twoChoicePop_drift_binaryState]
    have h0lt : (0 : Fin 2).val < 1 := by decide
    have hnot1 : ¬ (1 ≤ (0 : Fin 2).val) := by decide
    have hbin1 : binaryState cfg (k, ⟨(0 : Fin 2).val + 1, by omega⟩) = 1 := by
      simp [cfg, binaryState_apply]
    have hbin0 : binaryState cfg (k, (0 : Fin 2)) = 0 := by
      simp [cfg, binaryState_apply]
    simp only [h0lt, ↓reduceDIte, hnot1, hbin1, hbin0]
    ring
  have hdrift_hom : ∀ k : Fin n,
      (twoChoiceHomogeneousPop mu hmu 1 zero_le_one 1).drift (binaryState cfg) (k, 0) = 1 :=
    fun k ↦ by
      rw [twoChoiceHomogeneousPop_def, twoChoicePop_drift_binaryState]
      have h0lt : (0 : Fin 2).val < 1 := by decide
      have hnot1 : ¬ (1 ≤ (0 : Fin 2).val) := by decide
      have hbin1 : binaryState cfg (k, ⟨(0 : Fin 2).val + 1, by omega⟩) = 1 := by
        simp [cfg, binaryState_apply]
      have hbin0 : binaryState cfg (k, (0 : Fin 2)) = 0 := by
        simp [cfg, binaryState_apply]
      simp only [h0lt, ↓reduceDIte, hnot1, hbin1, hbin0, havg]
      ring
  have hgap : (1 / (n : ℝ)) * ∑ k : Fin n,
      |(twoChoicePop mu hmu 1 zero_le_one 1).drift (binaryState cfg) (k, 0) -
        (twoChoiceHomogeneousPop mu hmu 1 zero_le_one 1).drift (binaryState cfg) (k, 0)| =
      1 / 2 := by
    have hterm : ∀ k : Fin n,
        |(twoChoicePop mu hmu 1 zero_le_one 1).drift (binaryState cfg) (k, 0) -
          (twoChoiceHomogeneousPop mu hmu 1 zero_le_one 1).drift (binaryState cfg) (k, 0)| =
          1 / 2 := fun k ↦ by
      rw [hdrift_het k, hdrift_hom k]
      dsimp [mu]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  exact ⟨hmu, havg, hgap⟩

end LoadBalancingApplications

/-! ### 3. Replicated Model Applications (Section 4.3 + Section 5) -/

section ReplicaApplications

/-- Sharp $O(1 / (n C)^2)$ refined mean-field accuracy for the $C$-replica `RANDOM(m)` cache
replacement system (`0 < C`, `0 ≤ t`, Section 4.3 & Section 5.1). -/
theorem randomCachePop_replicaClassProb_refined_accuracy {n ℓ : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {m : Fin ℓ → ℕ} {C : ℕ} (hC : 0 < C)
    {lamMax cMin : ℝ} (hlamMax : 0 ≤ lamMax) (hcMin : 0 < cMin)
    (hlam_le : ∀ k, lam k ≤ lamMax) (hm_ge : ∀ j : Fin ℓ, cMin * (n : ℝ) ≤ (m j : ℝ))
    (cfg₀ : Fin n → Fin (ℓ + 1)) (k : Fin n) (s : Fin (ℓ + 1)) {t : ℝ} (ht : 0 ≤ t) :
    |replicaClassProb (randomCachePop lam hlam m) C cfg₀ t k s -
      ((randomCachePop lam hlam m).meanFieldFlow (binaryState cfg₀) t (k, s) +
        (1 / (C : ℝ)) *
          (randomCachePop lam hlam m).refinementV (binaryState cfg₀) t (k, s))| ≤
      rmfErrorConst (ℓ + 1) 2 (lamMax / cMin) t / ((n * C : ℕ) : ℝ) ^ 2 := by
  have h := replicaClassProb_refined_accuracy (randomCachePop lam hlam m) hC
    (isRateBounded_randomCachePop hlam hlamMax hcMin hlam_le hm_ge) cfg₀ k s ht
  simpa only [Fintype.card_fin] using h

/-- Sharp $O(1 / (n C)^2)$ refined mean-field accuracy for the $C$-replica two-choice load
balancing system (`0 < C`, `0 ≤ t`, Section 4.3 & Section 5.2). -/
theorem twoChoicePop_replicaClassProb_refined_accuracy {n : ℕ} {mu : Fin n → ℝ}
    (hmu : ∀ k, 0 ≤ mu k) {lam : ℝ} (hlam : 0 ≤ lam) (b : ℕ) {C : ℕ} (hC : 0 < C)
    {muMax : ℝ} (hmuMax : 0 ≤ muMax) (hmu_le : ∀ k, mu k ≤ muMax)
    (cfg₀ : Fin n → Fin (b + 1)) (k : Fin n) (s : Fin (b + 1)) {t : ℝ} (ht : 0 ≤ t) :
    |replicaClassProb (twoChoicePop mu hmu lam hlam b) C cfg₀ t k s -
      ((twoChoicePop mu hmu lam hlam b).meanFieldFlow (binaryState cfg₀) t (k, s) +
        (1 / (C : ℝ)) *
          (twoChoicePop mu hmu lam hlam b).refinementV (binaryState cfg₀) t (k, s))| ≤
      rmfErrorConst (b + 1) 2 (max muMax (2 * lam)) t / ((n * C : ℕ) : ℝ) ^ 2 := by
  have h := replicaClassProb_refined_accuracy (twoChoicePop mu hmu lam hlam b) hC
    (isRateBounded_twoChoicePop hmu hlam b hmuMax hmu_le) cfg₀ k s ht
  simpa only [Fintype.card_fin] using h

end ReplicaApplications

end Papers.arxiv_2111_01594
