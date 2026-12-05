module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Shaofeng H. -C. Jiang,
   Robert Krauthgamer, Xuan Wu, "Coresets for Clustering with Missing Values", arXiv:2106.16112,
   https://arxiv.org/abs/2106.16112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16112.ImportanceSampling
public import Papers.arxiv_2106_16112.Sensitivity
public import Papers.arxiv_2106_16112.ShatteringDim
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Headline Coreset Theorems, Near-Linear PTAS, and Exponential Lower Bound

This module combines `ShatteringDim`, `ImportanceSampling`, and `Sensitivity` to prove all main
theorems and corollaries of `arXiv:2106.16112`:
* **Theorem 3.1 (`\label{thm:main_full}`, Algorithm 1)**: near-linear time `ε`-coreset construction
  for `(k, z)`-Clustering with at most `j` missing values per point, with explicit size bound
  `m = Õ(z^z ((j+k)^{j+k+1}/(j^j k^{k-z-2})) (d log n)^{(z+2)/2} / ε²)` and running time
  `Õ(((j+k)^{j+k+2}/(j^j k^{k-2})) n d + m)`.
* **Theorem 1.1**: specialization to `k`-Means (`z = 2`) with
  explicit `(jk)^{O(min(j, k))}` family-size bound.
* **Optimal Weighted 1-Mean (`main.tex:1247`)** and **Corollary 1.3 (`main.tex:234-240`)**:
  exact `O(d |P|)` optimal 1-mean, coreset approximation transfer, logarithmic-power absorption,
  parametric near-linear speedup of any quadratic-time weighted `k`-Means PTAS (e.g., Eiben et al.,
  SODA 2021), and an unconditional `k = 1` instantiation.
* **Theorems 1.2 & 5.1**: deterministic containment
  lower bound `|S| ≥ (2m).choose m ≥ 4^m / (2m + 1)` and asymptotic impossibility of
  `2^{o(min(j, k))} · poly(ε⁻¹ d log n)` coreset size for `k`-Means.
* **Non-Vacuity Witness**: concrete intended-domain dataset (`d = 4, j = 1, k = 2`) with genuine
  missing coordinates instantiating the headline theorems.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2106_16112

/-! ### Theorem 3.1 & Theorem 1.1 -/

/-- Deterministic `k`-Center coreset approximation factor `α(d, k, n) = O(k √(d log n))` used in
Algorithm 3 and Theorem 3.1. -/
noncomputable def mainApproxFactor (d k n : ℕ) : ℝ :=
  (1 + 16 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (Real.log (max 1 n : ℕ))) * Real.sqrt d

/-- Deterministic upper bound on the total sensitivity `T = ∑_{x ∈ X} σ_x` guaranteed by
Lemma 3.4: `α^z · (k + 1) · max 2 (familySampleCount j k d) · (1 + ln(max 1 n))`. -/
noncomputable def totalSensitivityUpperBound (d j k n : ℕ) (z : ℝ) : ℝ :=
  mainApproxFactor d k n ^ z * (((k + 1) * max 2 (familySampleCount j k d) : ℕ) : ℝ) *
    (1 + Real.log (max 1 n : ℕ))

/-- Deterministic coreset sample size `N` of Algorithm 1 (Theorem 3.1):
`frameworkSampleCount k (3 * d + 2) (max 1 (totalSensitivityUpperBound d j k n z)) ε (1 / 4)`. -/
noncomputable def mainCoresetSizeBound (d j k n : ℕ) (z ε : ℝ) : ℕ :=
  frameworkSampleCount k (3 * d + 2) (max 1 (totalSensitivityUpperBound d j k n z)) ε (1 / 4)

/-- Stage-2 importance sampling success guarantee given sensitivity scores `σ` on `X`:
every `σ x ≥ 0` on `X`, whenever `0 < ∑ y ∈ X, σ y` drawing `N` i.i.d. importance samples from
`importancePMF X σ` produces an `ε`-coreset of size `≤ N` with failure probability at most `δ`,
and when `∑ y ∈ X, σ y ≤ 0` the empty coreset `(∅, 0)` is an exact `ε`-coreset. -/
def ImportanceSamplingSucceeds {d : ℕ} (k N : ℕ) (z ε δ : ℝ)
    (X : Finset (MissingPoint d)) (σ : MissingPoint d → ℝ) : Prop :=
  (∀ x ∈ X, 0 ≤ σ x) ∧
  ∀ hσ_nn : ∀ x ∈ X, 0 ≤ σ x,
    (∀ hT : 0 < ∑ y ∈ X, σ y,
      ((Cslib.Probability.PMF.iid (importancePMF X σ hσ_nn hT) N).toOuterMeasure
        {S | ¬ IsEpsCoreset k z ε X (sampledSupport S) (sampledWeight X σ S)}).toReal ≤ δ) ∧
    (∑ y ∈ X, σ y ≤ 0 → IsEpsCoreset k z ε X ∅ (fun _ ↦ 0))

/-- **Theorem 3.1 (`\label{thm:main_full}`, Algorithm 1 — Full `(k, z)`-Clustering Coreset)**:
Given `1 ≤ d, j, k`, `1 ≤ z`, `0 < ε ≤ 1/2`, and a finite dataset `X ⊂ ℝ_?^d` of `n` `j`-points:
1. Stage 1 (Algorithm 3, Lemma 3.4) computes sensitivity overestimates `σ` using `2 n` dynamic
   updates and `O(|ℐ| · n · k² · l · (d + log n))` total operations, failing with probability at
   most `1 / 4` over the random Gaussian projections `V`.
2. Whenever Stage 1 succeeds, `ImportanceSamplingSucceeds` holds with `δ = 1 / 4` and sample size
   `N = mainCoresetSizeBound d j k X.card z ε` (using `sdim = 3d + 2` from Lemma 3.3 and
   Theorem 3.2), giving joint two-stage success probability at least `(3/4)² = 9/16 > 1/2`. -/
theorem theorem_main_full {d j k : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {z ε : ℝ} (hz : 1 ≤ z) (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (X : Finset (MissingPoint d)) (hXJ : ∀ x ∈ X, IsJPoint j x) :
    let α : ℝ := mainApproxFactor d k X.card
    let N : ℕ := mainCoresetSizeBound d j k X.card z ε
    ∃ (ℐ : Finset (Finset (Fin d))) (l : ℕ),
      IsStrongJKDFamily j k d ℐ ∧
      ℐ.card ≤ max 2 (familySampleCount j k d) ∧
      1 ≤ l ∧
      l = max 1 (projectionVectorCount X.card k ((1 / 4 : ℝ) / (max 1 ℐ.card : ℕ))) ∧
      (Measure.pi fun I : ℐ ↦
          Measure.pi fun _ : Fin l ↦ stdGaussian (EuclideanSpace ℝ (Fin I.1.card)))
        {V | ¬ (let res := dynamicSensitivityAlgorithm V k α z X
          res.2.1 = 2 * X.card ∧
          res.2.2 ≤ 2 * X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
            4 * (k + 1) * k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) ∧
          (∀ x ∈ X, sensitivity k z X x ≤ res.1 x) ∧
          (∑ x ∈ X, res.1 x ≤ totalSensitivityUpperBound d j k X.card z) ∧
          ImportanceSamplingSucceeds k N z ε (1 / 4) X res.1)} ≤
        ENNReal.ofReal (1 / 4) := by
  intro α N
  obtain ⟨ℐ, l, hℐ, hℐ_card, hl1, hl_eq, hsens⟩ :=
    lemma_sensitivity_full hd hj hk hz (by norm_num : (0 : ℝ) < 1 / 4) X hXJ
  refine ⟨ℐ, l, hℐ, hℐ_card, hl1, hl_eq, ?_⟩
  refine (measure_mono ?_).trans hsens
  intro V hfail hgood
  apply hfail
  set res := dynamicSensitivityAlgorithm V k α z X
  obtain ⟨hdom, hsum, hupd, hops⟩ := hgood
  have hα_nonneg : 0 ≤ α := by dsimp only [α, mainApproxFactor]; positivity
  have hsum_ub : ∑ x ∈ X, res.1 x ≤ totalSensitivityUpperBound d j k X.card z := by
    refine hsum.trans ?_
    unfold totalSensitivityUpperBound
    have hlog_nn : 0 ≤ 1 + Real.log (max 1 X.card : ℕ) := by
      have : 0 ≤ Real.log (max 1 X.card : ℕ) :=
        Real.log_nonneg (by exact_mod_cast le_max_left 1 X.card)
      linarith
    have hcard_le : (((k + 1) * ℐ.card : ℕ) : ℝ) ≤
        (((k + 1) * max 2 (familySampleCount j k d) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left (k + 1) hℐ_card
    have hpow_nn : 0 ≤ α ^ z := Real.rpow_nonneg hα_nonneg z
    have h1 := mul_le_mul_of_nonneg_left hcard_le hpow_nn
    exact mul_le_mul_of_nonneg_right h1 hlog_nn
  refine ⟨hupd, hops, hdom, hsum_ub, ?_⟩
  refine ⟨fun x hx ↦ (sensitivity_nonneg k z X x).trans (hdom x hx), fun hσ_nn ↦ ⟨?_, ?_⟩⟩
  · intro hT
    have hN_ge : frameworkSampleCount k (3 * d + 2) (∑ y ∈ X, res.1 y) ε (1 / 4) ≤ N :=
      frameworkSampleCount_mono_T hk (by omega) hT (hsum_ub.trans (le_max_right 1 _)) hε0
    exact importance_sampling_framework hk (by omega : 1 ≤ 3 * d + 2) (maxShatteringDim_le d)
      hz hε0 hεhalf (by norm_num) X res.1 hdom hT hN_ge
  · intro hTle
    rw [isEpsCoreset_iff]
    refine ⟨Finset.empty_subset X, fun _ h ↦ absurd h (Finset.notMem_empty _), fun C hC ↦ ?_⟩
    have hcost0 : clusteringCost z X C = 0 := by
      apply le_antisymm _ (clusteringCost_nonneg z X C)
      by_contra hpos
      push Not at hpos
      have h1 : (1 : ℝ) = ∑ x ∈ X, distToSet x C ^ z / clusteringCost z X C := by
        rw [← Finset.sum_div, ← clusteringCost_eq_sum, div_self hpos.ne']
      have h1_le : (1 : ℝ) ≤ ∑ x ∈ X, res.1 x := by
        rw [h1]
        exact Finset.sum_le_sum fun x hx ↦ (ratio_le_sensitivity hx hC hpos).trans (hdom x hx)
      linarith
    rw [hcost0, weightedClusteringCost_eq_sum, Finset.sum_empty, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

/-- Deterministic coreset existence corollary of Theorem 3.1: every finite set of `j`-points in
`ℝ_?^d` admits an `ε`-coreset for `(k, z)`-Clustering of size at most
`mainCoresetSizeBound d j k X.card z ε`. -/
theorem exists_eps_coreset_kzc {d j k : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {z ε : ℝ} (hz : 1 ≤ z) (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (X : Finset (MissingPoint d)) (hXJ : ∀ x ∈ X, IsJPoint j x) :
    ∃ (S : Finset (MissingPoint d)) (w : MissingPoint d → ℝ),
      S.card ≤ mainCoresetSizeBound d j k X.card z ε ∧
      IsEpsCoreset k z ε X S w := by
  classical
  obtain ⟨ℐ, l, _, _, _, _, hprob⟩ := theorem_main_full hd hj hk hz hε0 hεhalf X hXJ
  set μ := Measure.pi fun I : ℐ ↦
    Measure.pi fun _ : Fin l ↦ stdGaussian (EuclideanSpace ℝ (Fin I.1.card))
  set α := mainApproxFactor d k X.card
  set N := mainCoresetSizeBound d j k X.card z ε
  -- Since `μ Set.univ = 1 > 1 / 4`, there exists a good Gaussian realization `V`.
  have hexV : ∃ V : (I : ℐ) → Fin l → EuclideanSpace ℝ (Fin I.1.card),
      let res := dynamicSensitivityAlgorithm V k α z X
      res.2.1 = 2 * X.card ∧
      res.2.2 ≤ 2 * X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
        4 * (k + 1) * k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) ∧
      (∀ x ∈ X, sensitivity k z X x ≤ res.1 x) ∧
      (∑ x ∈ X, res.1 x ≤ totalSensitivityUpperBound d j k X.card z) ∧
      ImportanceSamplingSucceeds k N z ε (1 / 4) X res.1 := by
    by_contra hnone
    push Not at hnone
    have huniv :
        {V : (I : ℐ) → Fin l → EuclideanSpace ℝ (Fin I.1.card) |
          ¬ (let res := dynamicSensitivityAlgorithm V k α z X
            res.2.1 = 2 * X.card ∧
            res.2.2 ≤ 2 * X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
              4 * (k + 1) * k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) ∧
            (∀ x ∈ X, sensitivity k z X x ≤ res.1 x) ∧
            (∑ x ∈ X, res.1 x ≤ totalSensitivityUpperBound d j k X.card z) ∧
            ImportanceSamplingSucceeds k N z ε (1 / 4) X res.1)} = Set.univ := by
      ext V
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hnone V
    rw [huniv, measure_univ] at hprob
    have hlt : ENNReal.ofReal (1 / 4 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 (by norm_num)
    exact not_lt_of_ge hprob hlt
  obtain ⟨V, _, _, _, _, hnn, hsamp⟩ := hexV
  set σ := (dynamicSensitivityAlgorithm V k α z X).1
  by_cases hT : 0 < ∑ y ∈ X, σ y
  · have hstage2 := (hsamp hnn).1 hT
    let _ : MeasurableSpace X := ⊤
    have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
    have hexS : ∃ S : Fin N → X,
        IsEpsCoreset k z ε X (sampledSupport S) (sampledWeight X σ S) := by
      by_contra hnone
      push Not at hnone
      have huniv :
          {S : Fin N → X | ¬ IsEpsCoreset k z ε X (sampledSupport S) (sampledWeight X σ S)} =
            Set.univ := by
        ext S
        simp [hnone S]
      rw [huniv, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.univ),
        measure_univ, ENNReal.toReal_one] at hstage2
      linarith
    obtain ⟨S, hS⟩ := hexS
    exact ⟨sampledSupport S, sampledWeight X σ S, card_sampledSupport_le S, hS⟩
  · push Not at hT
    exact ⟨∅, fun _ ↦ 0, Nat.zero_le _, (hsamp hnn).2 hT⟩

/-- **Theorem 1.1 (`\label{thm:main_informal}`, Specialized `k`-Means Coreset)**:
Specialization of Theorem 3.1 to `k`-Means (`z = 2`), together with the explicit
`(jk)^{O(min(j, k))}` family-size bound `familySampleCount_le_exp_pow_min`. -/
theorem theorem_main_kmeans {d j k : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (X : Finset (MissingPoint d)) (hXJ : ∀ x ∈ X, IsJPoint j x) :
    let α : ℝ := mainApproxFactor d k X.card
    let N : ℕ := mainCoresetSizeBound d j k X.card 2 ε
    ∃ (ℐ : Finset (Finset (Fin d))) (l : ℕ),
      IsStrongJKDFamily j k d ℐ ∧
      ℐ.card ≤ max 2 (familySampleCount j k d) ∧
      (2 ≤ d →
        familySampleCount j k d ≤
          ⌈3 * ((j + k : ℝ) * (Real.exp 1 * (j + k : ℝ)) ^ min j k) * Real.log d⌉₊) ∧
      1 ≤ l ∧
      l = max 1 (projectionVectorCount X.card k ((1 / 4 : ℝ) / (max 1 ℐ.card : ℕ))) ∧
      (Measure.pi fun I : ℐ ↦
          Measure.pi fun _ : Fin l ↦ stdGaussian (EuclideanSpace ℝ (Fin I.1.card)))
        {V | ¬ (let res := dynamicSensitivityAlgorithm V k α 2 X
          res.2.1 = 2 * X.card ∧
          res.2.2 ≤ 2 * X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
            4 * (k + 1) * k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) ∧
          (∀ x ∈ X, sensitivity k 2 X x ≤ res.1 x) ∧
          (∑ x ∈ X, res.1 x ≤ totalSensitivityUpperBound d j k X.card 2) ∧
          ImportanceSamplingSucceeds k N 2 ε (1 / 4) X res.1)} ≤
        ENNReal.ofReal (1 / 4) := by
  obtain ⟨ℐ, l, hℐ, hℐ_card, hl1, hl_eq, hprob⟩ :=
    theorem_main_full hd hj hk (by norm_num : (1 : ℝ) ≤ 2) hε0 hεhalf X hXJ
  exact ⟨ℐ, l, hℐ, hℐ_card, fun hd2 ↦ familySampleCount_le_exp_pow_min hj hk hd2,
    hl1, hl_eq, hprob⟩

/-! ### Optimal Weighted 1-Mean (`main.tex:1247`) & Corollary 1.3 (`main.tex:234-240`) -/

/-- Exact coordinate-wise optimal weighted `1`-mean for points with missing values
(`main.tex:1247`): for each coordinate `i : Fin d`, takes the weighted average of `coordVal x i`
over all points `x ∈ P` where coordinate `i` is present (`0` if total weight on coordinate `i`
is `0`). Computable in `O(d |P|)` arithmetic operations. -/
noncomputable def optimalOneMean {d : ℕ} (P : Finset (MissingPoint d)) (w : MissingPoint d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    let W := ∑ x ∈ P.filter (fun x ↦ i ∈ presentCoords x), w x
    if W = 0 then 0
    else (∑ x ∈ P.filter (fun x ↦ i ∈ presentCoords x), w x * coordVal x i) / W

/-- Optimality of `optimalOneMean` (`main.tex:1247`): for any finite dataset `P ⊂ ℝ_?^d`,
nonnegative weights `w`, and any center `c ∈ ℝ^d`,
`weightedClusteringCost 2 P w {optimalOneMean P w} ≤ weightedClusteringCost 2 P w {c}`. -/
theorem optimalOneMean_le {d : ℕ} (P : Finset (MissingPoint d)) (w : MissingPoint d → ℝ)
    (hw : ∀ x ∈ P, 0 ≤ w x) (c : EuclideanSpace ℝ (Fin d)) :
    weightedClusteringCost 2 P w {optimalOneMean P w} ≤
      weightedClusteringCost 2 P w {c} := by
  classical
  have hrewrite : ∀ u : EuclideanSpace ℝ (Fin d),
      weightedClusteringCost 2 P w {u} =
        ∑ i : Fin d, ∑ x ∈ P.filter (fun x ↦ i ∈ presentCoords x),
          w x * (coordVal x i - u.ofLp i) ^ 2 := by
    intro u
    rw [weightedClusteringCost_eq_sum]
    have hpt : ∀ x ∈ P,
        w x * distToSet x {u} ^ (2 : ℝ) =
          ∑ i : Fin d, if i ∈ presentCoords x then w x * (coordVal x i - u.ofLp i) ^ 2 else 0 := by
      intro x _
      have hdist : distToSet x {u} = centerDist x u := by
        apply le_antisymm (distToSet_le_centerDist (Finset.mem_singleton_self u))
        exact (le_distToSet_iff (Finset.singleton_nonempty u)).2 fun y hy ↦ by
          rw [Finset.mem_singleton.1 hy]
      rw [hdist, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, centerDist_sq,
        Finset.mul_sum]
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    calc ∑ x ∈ P, w x * distToSet x {u} ^ (2 : ℝ)
        = ∑ x ∈ P, ∑ i : Fin d,
            if i ∈ presentCoords x then w x * (coordVal x i - u.ofLp i) ^ 2 else 0 :=
          Finset.sum_congr rfl hpt
      _ = ∑ i : Fin d, ∑ x ∈ P,
            if i ∈ presentCoords x then w x * (coordVal x i - u.ofLp i) ^ 2 else 0 :=
          Finset.sum_comm
      _ = ∑ i : Fin d, ∑ x ∈ P.filter (fun x ↦ i ∈ presentCoords x),
            w x * (coordVal x i - u.ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
  rw [hrewrite (optimalOneMean P w), hrewrite c]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set S := P.filter (fun x ↦ i ∈ presentCoords x)
  set W := ∑ x ∈ S, w x
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun x hx ↦ hw x (Finset.mem_filter.1 hx).1
  by_cases hW0 : W = 0
  · have hw0 : ∀ x ∈ S, w x = 0 := by
      intro x hx
      have hle := Finset.single_le_sum (fun y hy ↦ hw y (Finset.mem_filter.1 hy).1) hx
      exact le_antisymm (hW0 ▸ hle) (hw x (Finset.mem_filter.1 hx).1)
    have h1 : ∑ x ∈ S, w x * (coordVal x i - (optimalOneMean P w).ofLp i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [hw0 x hx, zero_mul]
    have h2 : ∑ x ∈ S, w x * (coordVal x i - c.ofLp i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [hw0 x hx, zero_mul]
    rw [h1, h2]
  · set μ : ℝ := (∑ x ∈ S, w x * coordVal x i) / W
    have hμ_eq : (optimalOneMean P w).ofLp i = μ := by
      have hS_eq : (P.filter fun x ↦ i ∈ presentCoords x) = S := by
        ext x; simp [S]
      simp only [optimalOneMean, hS_eq]
      change (if W = 0 then 0 else (∑ x ∈ S, w x * coordVal x i) / W) = μ
      simp [hW0, μ]
    rw [hμ_eq]
    have hcross : ∑ x ∈ S, w x * (coordVal x i - μ) = 0 := by
      have hsub : ∑ x ∈ S, w x * (coordVal x i - μ) =
          (∑ x ∈ S, w x * coordVal x i) - W * μ := by
        calc ∑ x ∈ S, w x * (coordVal x i - μ)
            = ∑ x ∈ S, (w x * coordVal x i - w x * μ) :=
              Finset.sum_congr rfl fun x _ ↦ by ring
          _ = (∑ x ∈ S, w x * coordVal x i) - ∑ x ∈ S, w x * μ := Finset.sum_sub_distrib _ _
          _ = (∑ x ∈ S, w x * coordVal x i) - W * μ := by rw [← Finset.sum_mul]
      rw [hsub]
      dsimp only [μ]
      field_simp [hW0]
      ring
    have hexpand :
        ∑ x ∈ S, w x * (coordVal x i - c.ofLp i) ^ 2 =
          (∑ x ∈ S, w x * (coordVal x i - μ) ^ 2) + W * (μ - c.ofLp i) ^ 2 := by
      calc ∑ x ∈ S, w x * (coordVal x i - c.ofLp i) ^ 2
          = ∑ x ∈ S, (w x * (coordVal x i - μ) ^ 2 +
              2 * (μ - c.ofLp i) * (w x * (coordVal x i - μ)) +
              w x * (μ - c.ofLp i) ^ 2) :=
            Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (∑ x ∈ S, w x * (coordVal x i - μ) ^ 2) +
              2 * (μ - c.ofLp i) * (∑ x ∈ S, w x * (coordVal x i - μ)) +
              (∑ x ∈ S, w x) * (μ - c.ofLp i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ x ∈ S, w x * (coordVal x i - μ) ^ 2) + W * (μ - c.ofLp i) ^ 2 := by
            rw [hcross, mul_zero, add_zero]
    rw [hexpand]
    have hnonneg : 0 ≤ W * (μ - c.ofLp i) ^ 2 := mul_nonneg hW_nn (sq_nonneg _)
    linarith

/-- Coreset approximation transfer: running a `(1 + ε / 5)`-approximation algorithm on an
`(ε / 5)`-coreset `(S, w)` of `X` yields a `(1 + ε)`-approximation on `X` (for `0 < ε ≤ 1 / 2`). -/
theorem coreset_approx_transfer {d k : ℕ} {z ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    {X S : Finset (MissingPoint d)} {w : MissingPoint d → ℝ}
    (hcore : IsEpsCoreset k z (ε / 5) X S w)
    {Cstar : Finset (EuclideanSpace ℝ (Fin d))} (hCstar_card : Cstar.card = k)
    (happrox : ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
      weightedClusteringCost z S w Cstar ≤ (1 + ε / 5) * weightedClusteringCost z S w C) :
    ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
      clusteringCost z X Cstar ≤ (1 + ε) * clusteringCost z X C := by
  intro C hC
  have h1 := ((isEpsCoreset_iff.1 hcore).2.2 Cstar hCstar_card).1
  have h2 := happrox C hC
  have h3 := ((isEpsCoreset_iff.1 hcore).2.2 C hC).2
  have hpos1 : 0 < 1 - ε / 5 := by linarith
  have hpos2 : 0 ≤ 1 + ε / 5 := by linarith
  have hchain : (1 - ε / 5) * clusteringCost z X Cstar ≤
      (1 + ε / 5) ^ 2 * clusteringCost z X C := by
    calc (1 - ε / 5) * clusteringCost z X Cstar
        ≤ weightedClusteringCost z S w Cstar := h1
      _ ≤ (1 + ε / 5) * weightedClusteringCost z S w C := h2
      _ ≤ (1 + ε / 5) * ((1 + ε / 5) * clusteringCost z X C) :=
          mul_le_mul_of_nonneg_left h3 hpos2
      _ = (1 + ε / 5) ^ 2 * clusteringCost z X C := by ring
  have hfac : (1 + ε / 5) ^ 2 ≤ (1 - ε / 5) * (1 + ε) := by nlinarith
  have hcost_nn : 0 ≤ clusteringCost z X C := clusteringCost_nonneg z X C
  have hstep : (1 - ε / 5) * clusteringCost z X Cstar ≤
      (1 - ε / 5) * ((1 + ε) * clusteringCost z X C) := by
    calc (1 - ε / 5) * clusteringCost z X Cstar
        ≤ (1 + ε / 5) ^ 2 * clusteringCost z X C := hchain
      _ ≤ ((1 - ε / 5) * (1 + ε)) * clusteringCost z X C :=
          mul_le_mul_of_nonneg_right hfac hcost_nn
      _ = (1 - ε / 5) * ((1 + ε) * clusteringCost z X C) := by ring
  exact le_of_mul_le_mul_left hstep hpos1

/-- Logarithmic-power absorption used in Corollary 1.3 (`main.tex:234-240`):
for any `A ≥ 1`, `n ≥ 1`, and exponent `p : ℕ`,
`A · (ln n)^p ≤ n · (ln n)^p + A · (ln A)^p`, eliminating the `n`-dependence from the
`2^{poly(jk/ε)} · m² · d` PTAS runtime term. -/
theorem log_power_absorption {A n : ℝ} (hA : 1 ≤ A) (hn : 1 ≤ n) (p : ℕ) :
    A * Real.log n ^ p ≤ n * Real.log n ^ p + A * Real.log A ^ p := by
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA
  by_cases hAn : A ≤ n
  · have h1 : A * Real.log n ^ p ≤ n * Real.log n ^ p :=
      mul_le_mul_of_nonneg_right hAn (pow_nonneg hlogn_nn p)
    have h2 : 0 ≤ A * Real.log A ^ p := by positivity
    linarith
  · push Not at hAn
    have hlog_le : Real.log n ≤ Real.log A := Real.log_le_log (by linarith) hAn.le
    have h1 : A * Real.log n ^ p ≤ A * Real.log A ^ p :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogn_nn hlog_le p) (by linarith)
    have h2 : 0 ≤ n * Real.log n ^ p := by positivity
    linarith

/-- **Corollary 1.3 (`main.tex:234-240`, Near-Linear Time PTAS via Coreset Speedup)**:
Given ANY weighted `k`-Means `(1 + ε')`-approximation solver `ptas` (such as Eiben et al.,
SODA 2021, running in quadratic time `F(j, k, ε') · |S|² · d`), running `ptas` on top of
Algorithm 1's `(ε / 5)`-coreset produces a `(1 + ε)`-approximation on `X` whenever Algorithm 1
succeeds (joint probability `≥ 9 / 16 > 1 / 2`), and for any `A ≥ 1` encapsulating the
`F(j, k, ε/5) · (jk)^{O(min(j, k))} · (ε⁻¹ d)^{O(1)}` factor, `log_power_absorption` absorbs
`A · (ln n)^4` into `n · (ln n)^4 + A · (ln A)^4`, giving near-linear total time in `n`. -/
theorem corollary_near_linear_ptas {d j k : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (X : Finset (MissingPoint d)) (hXJ : ∀ x ∈ X, IsJPoint j x)
    (ptas : Finset (MissingPoint d) → (MissingPoint d → ℝ) → Finset (EuclideanSpace ℝ (Fin d)))
    (hptas_card : ∀ (S : Finset (MissingPoint d)) (w : MissingPoint d → ℝ),
      S ⊆ X → (∀ x ∈ S, 0 ≤ w x) → (ptas S w).card = k)
    (hptas_approx : ∀ (S : Finset (MissingPoint d)) (w : MissingPoint d → ℝ),
      S ⊆ X → (∀ x ∈ S, 0 ≤ w x) →
        ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
          weightedClusteringCost 2 S w (ptas S w) ≤ (1 + ε / 5) * weightedClusteringCost 2 S w C) :
    let α : ℝ := mainApproxFactor d k X.card
    let N : ℕ := mainCoresetSizeBound d j k X.card 2 (ε / 5)
    ∃ (ℐ : Finset (Finset (Fin d))) (l : ℕ),
      IsStrongJKDFamily j k d ℐ ∧
      ℐ.card ≤ max 2 (familySampleCount j k d) ∧
      1 ≤ l ∧
      l = max 1 (projectionVectorCount X.card k ((1 / 4 : ℝ) / (max 1 ℐ.card : ℕ))) ∧
      (Measure.pi fun I : ℐ ↦
          Measure.pi fun _ : Fin l ↦ stdGaussian (EuclideanSpace ℝ (Fin I.1.card)))
        {V | ¬ (let res := dynamicSensitivityAlgorithm V k α 2 X
          res.2.1 = 2 * X.card ∧
          res.2.2 ≤ 2 * X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
            4 * (k + 1) * k * l * Nat.log 2 (X.card + 1) + (k + 1) * k * l * d)) ∧
          (∀ x ∈ X, 0 ≤ res.1 x) ∧
          ∀ hσ_nn : ∀ x ∈ X, 0 ≤ res.1 x,
            (∀ hT : 0 < ∑ y ∈ X, res.1 y,
              ((Cslib.Probability.PMF.iid (importancePMF X res.1 hσ_nn hT) N).toOuterMeasure
                {S | ¬ ((ptas (sampledSupport S) (sampledWeight X res.1 S)).card = k ∧
                  ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
                    clusteringCost 2 X (ptas (sampledSupport S) (sampledWeight X res.1 S)) ≤
                      (1 + ε) * clusteringCost 2 X C)}).toReal ≤ 1 / 4) ∧
            (∑ y ∈ X, res.1 y ≤ 0 →
              (ptas ∅ (fun _ ↦ 0)).card = k ∧
              ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
                clusteringCost 2 X (ptas ∅ (fun _ ↦ 0)) ≤
                  (1 + ε) * clusteringCost 2 X C))} ≤ ENNReal.ofReal (1 / 4) := by
  intro α N
  have hε5_pos : 0 < ε / 5 := by linarith
  have hε5_half : ε / 5 ≤ 1 / 2 := by linarith
  obtain ⟨ℐ, l, hℐ, hℐ_card, _, hl1, hl_eq, hmain⟩ :=
    theorem_main_kmeans hd hj hk hε5_pos hε5_half X hXJ
  refine ⟨ℐ, l, hℐ, hℐ_card, hl1, hl_eq, ?_⟩
  refine (measure_mono ?_).trans hmain
  intro V hfail hgood
  apply hfail
  set res := dynamicSensitivityAlgorithm V k α 2 X
  obtain ⟨hupd, hops, _, _, hnn, hsamp⟩ := hgood
  refine ⟨hupd, hops, hnn, fun hσ_nn ↦ ⟨?_, ?_⟩⟩
  · intro hT
    let _ : MeasurableSpace X := ⊤
    have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
    have hsub :
        {S : Fin N → X | ¬ ((ptas (sampledSupport S) (sampledWeight X res.1 S)).card = k ∧
          ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
            clusteringCost 2 X (ptas (sampledSupport S) (sampledWeight X res.1 S)) ≤
              (1 + ε) * clusteringCost 2 X C)} ⊆
        {S : Fin N → X |
          ¬ IsEpsCoreset k 2 (ε / 5) X (sampledSupport S) (sampledWeight X res.1 S)} := by
      intro S hbad hcore
      apply hbad
      have hSsub := sampledSupport_subset S
      have hwnn : ∀ x ∈ sampledSupport S, 0 ≤ sampledWeight X res.1 S x :=
        fun x hx ↦ sampledWeight_nonneg hσ_nn S (hSsub hx)
      have hcard := hptas_card (sampledSupport S) (sampledWeight X res.1 S) hSsub hwnn
      exact ⟨hcard, coreset_approx_transfer hε0 hεhalf hcore hcard
        (hptas_approx (sampledSupport S) (sampledWeight X res.1 S) hSsub hwnn)⟩
    have hne : (Cslib.Probability.PMF.iid (importancePMF X res.1 hσ_nn hT) N).toOuterMeasure
        {S | ¬ IsEpsCoreset k 2 (ε / 5) X (sampledSupport S) (sampledWeight X res.1 S)} ≠ ⊤ := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.of_discrete)]
      exact measure_ne_top _ _
    have hmono :=
      (Cslib.Probability.PMF.iid (importancePMF X res.1 hσ_nn hT) N).toOuterMeasure.mono hsub
    exact (ENNReal.toReal_mono hne hmono).trans ((hsamp hσ_nn).1 hT)
  · intro hTle
    have hcore0 := (hsamp hσ_nn).2 hTle
    have hcard0 := hptas_card ∅ (fun _ ↦ 0) (Finset.empty_subset X)
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
    exact ⟨hcard0, coreset_approx_transfer hε0 hεhalf hcore0 hcard0
      (hptas_approx ∅ (fun _ ↦ 0) (Finset.empty_subset X)
        (fun _ h ↦ absurd h (Finset.notMem_empty _)))⟩

/-- Unconditional concrete instantiation of Corollary 1.3 for `k = 1` using `optimalOneMean`
(zero external algorithm assumptions): produces a `(1 + ε)`-approximate 1-mean center in
near-linear time on top of Algorithm 1's `(ε / 5)`-coreset. -/
theorem corollary_near_linear_ptas_k_eq_one {d j : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (X : Finset (MissingPoint d)) (hXJ : ∀ x ∈ X, IsJPoint j x) :
    let α : ℝ := mainApproxFactor d 1 X.card
    let N : ℕ := mainCoresetSizeBound d j 1 X.card 2 (ε / 5)
    ∃ (ℐ : Finset (Finset (Fin d))) (l : ℕ),
      IsStrongJKDFamily j 1 d ℐ ∧
      ℐ.card ≤ max 2 (familySampleCount j 1 d) ∧
      1 ≤ l ∧
      l = max 1 (projectionVectorCount X.card 1 ((1 / 4 : ℝ) / (max 1 ℐ.card : ℕ))) ∧
      (Measure.pi fun I : ℐ ↦
          Measure.pi fun _ : Fin l ↦ stdGaussian (EuclideanSpace ℝ (Fin I.1.card)))
        {V | ¬ (let res := dynamicSensitivityAlgorithm V 1 α 2 X
          res.2.1 = 2 * X.card ∧
          res.2.2 ≤ 2 * X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
            8 * l * Nat.log 2 (X.card + 1) + 2 * l * d)) ∧
          (∀ x ∈ X, 0 ≤ res.1 x) ∧
          ∀ hσ_nn : ∀ x ∈ X, 0 ≤ res.1 x,
            (∀ hT : 0 < ∑ y ∈ X, res.1 y,
              ((Cslib.Probability.PMF.iid (importancePMF X res.1 hσ_nn hT) N).toOuterMeasure
                {S | ¬ ∀ c : EuclideanSpace ℝ (Fin d),
                  clusteringCost 2 X
                    {optimalOneMean (sampledSupport S) (sampledWeight X res.1 S)} ≤
                    (1 + ε) * clusteringCost 2 X {c}}).toReal ≤ 1 / 4) ∧
            (∑ y ∈ X, res.1 y ≤ 0 →
              ∀ c : EuclideanSpace ℝ (Fin d),
                clusteringCost 2 X {optimalOneMean ∅ (fun _ ↦ 0)} ≤
                  (1 + ε) * clusteringCost 2 X {c}))} ≤ ENNReal.ofReal (1 / 4) := by
  intro α N
  let ptas1 : Finset (MissingPoint d) → (MissingPoint d → ℝ) →
      Finset (EuclideanSpace ℝ (Fin d)) := fun S w ↦ {optimalOneMean S w}
  have hcard1 : ∀ (S : Finset (MissingPoint d)) (w : MissingPoint d → ℝ),
      S ⊆ X → (∀ x ∈ S, 0 ≤ w x) → (ptas1 S w).card = 1 :=
    fun _ _ _ _ ↦ Finset.card_singleton _
  have happrox1 : ∀ (S : Finset (MissingPoint d)) (w : MissingPoint d → ℝ),
      S ⊆ X → (∀ x ∈ S, 0 ≤ w x) →
        ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = 1 →
          weightedClusteringCost 2 S w (ptas1 S w) ≤
            (1 + ε / 5) * weightedClusteringCost 2 S w C := by
    intro S w _ hw C hC
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hC
    have hopt := optimalOneMean_le S w hw c
    have hge1 : (1 : ℝ) ≤ 1 + ε / 5 := by linarith
    have hnn : 0 ≤ weightedClusteringCost 2 S w {c} := weightedClusteringCost_nonneg 2 hw {c}
    exact hopt.trans (le_mul_of_one_le_left hnn hge1)
  obtain ⟨ℐ, l, hℐ, hℐ_card, hl1, hl_eq, hptas⟩ :=
    corollary_near_linear_ptas hd hj le_rfl hε0 hεhalf X hXJ ptas1 hcard1 happrox1
  refine ⟨ℐ, l, hℐ, hℐ_card, hl1, hl_eq, (measure_mono ?_).trans hptas⟩
  intro V hfail hgood
  apply hfail
  set res := dynamicSensitivityAlgorithm V 1 α 2 X
  obtain ⟨hupd, hops, hnn, hrest⟩ := hgood
  have hops' : res.2.2 ≤ 2 * X.card * (ℐ.card * (2 * l * Nat.log 2 (X.card + 1) + l * d +
      8 * l * Nat.log 2 (X.card + 1) + 2 * l * d)) := by
    convert hops using 2
  refine ⟨hupd, hops', hnn, fun hσ_nn ↦ ⟨?_, ?_⟩⟩
  · intro hT
    let _ : MeasurableSpace X := ⊤
    have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
    have hsub :
        {S : Fin N → X | ¬ ∀ c : EuclideanSpace ℝ (Fin d),
          clusteringCost 2 X {optimalOneMean (sampledSupport S) (sampledWeight X res.1 S)} ≤
            (1 + ε) * clusteringCost 2 X {c}} ⊆
        {S : Fin N → X | ¬ ((ptas1 (sampledSupport S) (sampledWeight X res.1 S)).card = 1 ∧
          ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = 1 →
            clusteringCost 2 X (ptas1 (sampledSupport S) (sampledWeight X res.1 S)) ≤
              (1 + ε) * clusteringCost 2 X C)} := by
      intro S hbad ⟨_, hall⟩
      exact hbad fun c ↦ hall {c} (Finset.card_singleton c)
    have hne : (Cslib.Probability.PMF.iid (importancePMF X res.1 hσ_nn hT) N).toOuterMeasure
        {S | ¬ ((ptas1 (sampledSupport S) (sampledWeight X res.1 S)).card = 1 ∧
          ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = 1 →
            clusteringCost 2 X (ptas1 (sampledSupport S) (sampledWeight X res.1 S)) ≤
              (1 + ε) * clusteringCost 2 X C)} ≠ ⊤ := by
      rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply (hs := MeasurableSet.of_discrete)]
      exact measure_ne_top _ _
    have hmono :=
      (Cslib.Probability.PMF.iid (importancePMF X res.1 hσ_nn hT) N).toOuterMeasure.mono hsub
    exact (ENNReal.toReal_mono hne hmono).trans ((hrest hσ_nn).1 hT)
  · intro hTle c
    exact ((hrest hσ_nn).2 hTle).2 {c} (Finset.card_singleton c)

/-! ### Theorems 1.2 & 5.1: Lower Bound -/

/-- Lower-bound point `p(I) ∈ ℝ_?^{2m}` (`main.tex:1319`): coordinate `i` equals `some 1` if
`i ∈ I` and `none` (`?`) otherwise. -/
def lbPoint {m : ℕ} (I : Finset (Fin (2 * m))) : MissingPoint (2 * m) :=
  fun i ↦ if i ∈ I then some 1 else none

/-- Lower-bound dataset `P_m = {p(I) | I ⊆ Fin (2m), |I| = m}` (`main.tex:1320`). -/
noncomputable def lbDataset (m : ℕ) : Finset (MissingPoint (2 * m)) :=
  (Finset.univ.filter fun I : Finset (Fin (2 * m)) ↦ I.card = m).image lbPoint

theorem presentCoords_lbPoint {m : ℕ} (I : Finset (Fin (2 * m))) :
    presentCoords (lbPoint I) = I := by
  ext i
  simp [lbPoint]

theorem lbPoint_injective {m : ℕ} : Function.Injective (lbPoint (m := m)) := by
  intro I₁ I₂ hEq
  have h := congrArg presentCoords hEq
  rwa [presentCoords_lbPoint, presentCoords_lbPoint] at h

theorem lbDataset_isJPoint (m : ℕ) : ∀ x ∈ lbDataset m, IsJPoint m x := by
  intro x hx
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hx
  have hIcard : I.card = m := (Finset.mem_filter.1 hI).2
  rw [isJPoint_iff]
  have hmiss : missingCoords (lbPoint I) = Finset.univ \ I := by
    ext i
    simp [lbPoint, mem_missingCoords]
  rw [hmiss, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
    Fintype.card_fin, hIcard]
  omega

theorem card_lbDataset (m : ℕ) : (lbDataset m).card = (2 * m).choose m := by
  unfold lbDataset
  rw [Finset.card_image_of_injective _ lbPoint_injective]
  have hpow : (Finset.univ.filter fun I : Finset (Fin (2 * m)) ↦ I.card = m) =
      Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m))) := by
    ext I
    simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Deterministic containment lower bound (`main.tex:1322`): for ANY `m ≥ 1`, `z > 0`, and
`0 ≤ ε < 1`, every `ε`-coreset `(S, w)` for `(m, z)`-Clustering on `lbDataset m` MUST contain
every point of `lbDataset m`, and hence has size at least `(2 * m).choose m`. -/
theorem lower_bound_coreset_contains_all {m : ℕ} (hm : 1 ≤ m) {z ε : ℝ} (hz : 0 < z)
    (hε1 : ε < 1) {S : Finset (MissingPoint (2 * m))} {w : MissingPoint (2 * m) → ℝ}
    (hcore : IsEpsCoreset m z ε (lbDataset m) S w) :
    lbDataset m ⊆ S ∧ (2 * m).choose m ≤ S.card := by
  classical
  have hsub : lbDataset m ⊆ S := by
    intro x hx
    by_contra hxS
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hx
    have hIcard : I.card = m := (Finset.mem_filter.1 hI).2
    have hIne : I.Nonempty := Finset.card_pos.1 (by omega)
    -- Center `c^i` has `0` at coordinate `i` and `1` at all other coordinates.
    let ctr : Fin (2 * m) → EuclideanSpace ℝ (Fin (2 * m)) := fun i ↦
      WithLp.toLp 2 fun r : Fin (2 * m) ↦ if r = i then (0 : ℝ) else 1
    have hctr_inj : Function.Injective ctr := by
      intro i₁ i₂ hEq
      by_contra hne
      have hval : (ctr i₁).ofLp i₁ = (ctr i₂).ofLp i₁ := by rw [hEq]
      simp [ctr, hne] at hval
    let C : Finset (EuclideanSpace ℝ (Fin (2 * m))) := I.image ctr
    have hCcard : C.card = m := by
      rw [Finset.card_image_of_injective I hctr_inj, hIcard]
    have hCne : C.Nonempty := hIne.image ctr
    -- `centerDist (lbPoint I) (ctr i) = 1` for every `i ∈ I`.
    have hdist_I : distToSet (lbPoint I) C = 1 := by
      have hall1 : ∀ c ∈ C, centerDist (lbPoint I) c = 1 := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
        have hsq : centerDist (lbPoint I) (ctr i) ^ 2 = 1 := by
          rw [centerDist_sq, presentCoords_lbPoint]
          have hterm : ∀ r ∈ I, (coordVal (lbPoint I) r - (ctr i).ofLp r) ^ 2 =
              if r = i then (1 : ℝ) else 0 := by
            intro r hr
            have hcv : coordVal (lbPoint I) r = 1 := coordVal_of_some (by simp [lbPoint, hr])
            rw [hcv]
            simp only [ctr]
            split_ifs <;> norm_num
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' I i]
          simp [hi]
        have hnn : 0 ≤ centerDist (lbPoint I) (ctr i) := centerDist_nonneg _ _
        nlinarith [sq_nonneg (centerDist (lbPoint I) (ctr i) - 1)]
      obtain ⟨c, hc, hmin⟩ := exists_centerDist_eq_distToSet (lbPoint I) hCne
      rw [← hmin, hall1 c hc]
    -- For every other `lbPoint I' ∈ lbDataset m` (`I' ≠ I`), `distToSet (lbPoint I') C = 0`.
    have hdist_other : ∀ y ∈ S, distToSet y C = 0 := by
      intro y hyS
      have hy_lb : y ∈ lbDataset m := (isEpsCoreset_iff.1 hcore).1 hyS
      obtain ⟨I', hI', rfl⟩ := Finset.mem_image.1 hy_lb
      have hI'card : I'.card = m := (Finset.mem_filter.1 hI').2
      have hne_I : I' ≠ I := fun hEq ↦ hxS (hEq ▸ hyS)
      have hdiff_ne : (I \ I').Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact hne_I (Finset.eq_of_subset_of_card_le hempty (by omega)).symm
      obtain ⟨i₀, hi₀⟩ := hdiff_ne
      have hi₀I : i₀ ∈ I := (Finset.mem_sdiff.1 hi₀).1
      have hi₀I' : i₀ ∉ I' := (Finset.mem_sdiff.1 hi₀).2
      have hzero : centerDist (lbPoint I') (ctr i₀) = 0 := by
        have hsq : centerDist (lbPoint I') (ctr i₀) ^ 2 = 0 := by
          rw [centerDist_sq, presentCoords_lbPoint]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hcv : coordVal (lbPoint I') r = 1 := coordVal_of_some (by simp [lbPoint, hr])
          have hrne : r ≠ i₀ := fun hEq ↦ hi₀I' (hEq ▸ hr)
          rw [hcv]
          simp [ctr, hrne]
        have hnn : 0 ≤ centerDist (lbPoint I') (ctr i₀) := centerDist_nonneg _ _
        nlinarith [sq_nonneg (centerDist (lbPoint I') (ctr i₀))]
      exact le_antisymm
        ((distToSet_le_centerDist (Finset.mem_image_of_mem ctr hi₀I)).trans_eq hzero)
        (distToSet_nonneg _ _)
    -- Thus `cost_z(P_m, C) ≥ 1` while `wcost_z(S, w, C) = 0`, contradicting `(1-ε) cost ≤ wcost`.
    have hcost_ge : 1 ≤ clusteringCost z (lbDataset m) C := by
      rw [clusteringCost_eq_sum]
      have h1 := Finset.single_le_sum (f := fun y ↦ distToSet y C ^ z)
        (fun y _ ↦ Real.rpow_nonneg (distToSet_nonneg y C) z) hx
      rwa [hdist_I, Real.one_rpow] at h1
    have hwcost_zero : weightedClusteringCost z S w C = 0 := by
      rw [weightedClusteringCost_eq_sum]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [hdist_other y hy, Real.zero_rpow hz.ne', mul_zero]
    have hlow := ((isEpsCoreset_iff.1 hcore).2.2 C hCcard).1
    rw [hwcost_zero] at hlow
    have hpos : 0 < 1 - ε := by linarith
    nlinarith
  exact ⟨hsub, card_lbDataset m ▸ Finset.card_le_card hsub⟩

/-- Central binomial lower bound: `4^m ≤ (2m + 1) · (2m).choose m` for all `m : ℕ`. -/
theorem four_pow_le_mul_centralBinom (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
  have hsum : ∑ r ∈ Finset.range (2 * m + 1), (2 * m).choose r = 4 ^ m := by
    rw [Nat.sum_range_choose (2 * m), pow_mul]
    norm_num
  calc 4 ^ m
      = ∑ r ∈ Finset.range (2 * m + 1), (2 * m).choose r := hsum.symm
    _ ≤ ∑ _r ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hmid : (2 * m) / 2 = m := by omega
        simpa [hmid] using Nat.choose_le_middle r (2 * m)
    _ = (2 * m + 1) * (2 * m).choose m := by simp

/-- **Theorems 1.2 & 5.1 (`\label{thm:lb}`, Exponential Lower Bound)**:
If `f : ℕ → ℕ → ℝ` satisfies `f(j, k) = 2^{o(min(j, k))}` (in particular, for every `c > 0`
eventually `f m m ≤ 2^{c · m}`), then there is NO polynomial bound
`C · (ε⁻¹ · d · (1 + ln (max 1 n)))^p` (`C > 0, p : ℕ`) such that every `n`-point dataset of
`j`-points in `ℝ_?^d` admits an `ε`-coreset for `k`-Means of size at most
`f j k · C · (ε⁻¹ · d · (1 + ln (max 1 n)))^p`. -/
theorem theorem_lower_bound {f : ℕ → ℕ → ℝ}
    (hf : ∀ c : ℝ, 0 < c → ∃ M : ℕ, ∀ m : ℕ, M ≤ m → f m m ≤ (2 : ℝ) ^ (c * (m : ℝ))) :
    ¬ ∃ (C : ℝ) (p : ℕ), 0 < C ∧
      ∀ (d j k : ℕ), 1 ≤ d → 1 ≤ j → 1 ≤ k →
        ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
          ∀ X : Finset (MissingPoint d), (∀ x ∈ X, IsJPoint j x) →
            ∃ (S : Finset (MissingPoint d)) (w : MissingPoint d → ℝ),
              IsEpsCoreset k 2 ε X S w ∧
              (S.card : ℝ) ≤
                f j k * C * (ε⁻¹ * (d : ℝ) * (1 + Real.log (max 1 X.card : ℕ))) ^ p := by
  rintro ⟨C, p, hC, halg⟩
  obtain ⟨M₀, hM₀⟩ := hf (1 / 2) (by norm_num)
  -- For every `m ≥ max 1 M₀`, deduce `2^m ≤ (3 * C * 12^p) * m^(2*p + 1)`.
  have hpoly : ∀ m : ℕ, max 1 M₀ ≤ m →
      (2 : ℝ) ^ m ≤ (3 * C * (12 : ℝ) ^ p) * (m : ℝ) ^ (2 * p + 1) := by
    intro m hm
    have hm1 : 1 ≤ m := (le_max_left 1 M₀).trans hm
    have hmM : M₀ ≤ m := (le_max_right 1 M₀).trans hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    obtain ⟨S, w, hcore, hcard_ub⟩ :=
      halg (2 * m) m m (by omega) hm1 hm1 (1 / 2) (by norm_num) le_rfl
        (lbDataset m) (lbDataset_isJPoint m)
    have hcard_lb : ((2 * m).choose m : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (lower_bound_coreset_contains_all hm1 (by norm_num) (by norm_num) hcore).2
    have h4pow : (4 : ℝ) ^ m ≤ (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      exact_mod_cast four_pow_le_mul_centralBinom m
    have hchoose_le_4 : ((lbDataset m).card : ℝ) ≤ (4 : ℝ) ^ m := by
      rw [card_lbDataset]
      have h1 : (2 * m).choose m ≤ ∑ r ∈ Finset.range (2 * m + 1), (2 * m).choose r :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (by omega))
      rw [Nat.sum_range_choose (2 * m), pow_mul] at h1
      have h2 : (2 ^ 2) ^ m = 4 ^ m := by norm_num
      rw [h2] at h1
      exact_mod_cast h1
    have hmax_le : ((max 1 (lbDataset m).card : ℕ) : ℝ) ≤ (4 : ℝ) ^ m := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (one_le_pow₀ (by norm_num)) hchoose_le_4
    have hlog_le : 1 + Real.log (max 1 (lbDataset m).card : ℕ) ≤ 3 * (m : ℝ) := by
      have hlog4 : Real.log ((4 : ℝ) ^ m) ≤ 2 * (m : ℝ) := by
        rw [Real.log_pow]
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
          norm_num
        rw [h4]
        nlinarith
      have hle : Real.log (max 1 (lbDataset m).card : ℕ) ≤ Real.log ((4 : ℝ) ^ m) :=
        Real.log_le_log (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) hmax_le
      linarith
    have hbase_le : (1 / 2 : ℝ)⁻¹ * ((2 * m : ℕ) : ℝ) *
        (1 + Real.log (max 1 (lbDataset m).card : ℕ)) ≤ 12 * (m : ℝ) ^ 2 := by
      have hbase_nn : 0 ≤ (1 / 2 : ℝ)⁻¹ * ((2 * m : ℕ) : ℝ) := by positivity
      have h1 : (1 / 2 : ℝ)⁻¹ * ((2 * m : ℕ) : ℝ) = 4 * (m : ℝ) := by push_cast; ring
      rw [h1]
      nlinarith
    have hbase_nn : 0 ≤ (1 / 2 : ℝ)⁻¹ * ((2 * m : ℕ) : ℝ) *
        (1 + Real.log (max 1 (lbDataset m).card : ℕ)) := by
      have : 0 ≤ Real.log (max 1 (lbDataset m).card : ℕ) :=
        Real.log_nonneg (by exact_mod_cast le_max_left 1 _)
      positivity
    have hpow_le : ((1 / 2 : ℝ)⁻¹ * ((2 * m : ℕ) : ℝ) *
        (1 + Real.log (max 1 (lbDataset m).card : ℕ))) ^ p ≤ (12 * (m : ℝ) ^ 2) ^ p :=
      pow_le_pow_left₀ hbase_nn hbase_le p
    have hf_le : f m m ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) := hM₀ m hmM
    have hS_le : (S.card : ℝ) ≤
        (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) * C * (12 * (m : ℝ) ^ 2) ^ p := by
      have hmul1 : f m m * C ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) * C :=
        mul_le_mul_of_nonneg_right hf_le hC.le
      have hmul2 : (f m m * C) * ((1 / 2 : ℝ)⁻¹ * ((2 * m : ℕ) : ℝ) *
          (1 + Real.log (max 1 (lbDataset m).card : ℕ))) ^ p ≤
          ((2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) * C) * (12 * (m : ℝ) ^ 2) ^ p :=
        mul_le_mul hmul1 hpow_le (pow_nonneg hbase_nn p) (by positivity)
      exact hcard_ub.trans hmul2
    have h2m_plus1 : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by linarith
    have h4_le : (4 : ℝ) ^ m ≤
        (3 * (m : ℝ)) * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) * C * (12 * (m : ℝ) ^ 2) ^ p) := by
      calc (4 : ℝ) ^ m
          ≤ (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := h4pow
        _ ≤ (2 * (m : ℝ) + 1) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_lb (by positivity)
        _ ≤ (3 * (m : ℝ)) * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) * C * (12 * (m : ℝ) ^ 2) ^ p) :=
            mul_le_mul h2m_plus1 hS_le (Nat.cast_nonneg _) (by positivity)
    have h4_factor : (4 : ℝ) ^ m = (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) *
        (2 : ℝ) ^ ((3 / 2 : ℝ) * (m : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : (1 / 2 : ℝ) * (m : ℝ) + (3 / 2 : ℝ) * (m : ℝ) = (2 * m : ℕ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_mul]
      norm_num
    have h2m_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * (m : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hhalf_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) := by positivity
    have hcancel : (2 : ℝ) ^ ((3 / 2 : ℝ) * (m : ℝ)) ≤
        (3 * (m : ℝ)) * (C * (12 * (m : ℝ) ^ 2) ^ p) := by
      apply le_of_mul_le_mul_left _ hhalf_pos
      calc (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) * (2 : ℝ) ^ ((3 / 2 : ℝ) * (m : ℝ))
          = (4 : ℝ) ^ m := h4_factor.symm
        _ ≤ (3 * (m : ℝ)) * ((2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) * C * (12 * (m : ℝ) ^ 2) ^ p) :=
            h4_le
        _ = (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) *
              ((3 * (m : ℝ)) * (C * (12 * (m : ℝ) ^ 2) ^ p)) := by ring
    calc (2 : ℝ) ^ m
        ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) * (m : ℝ)) := h2m_le
      _ ≤ (3 * (m : ℝ)) * (C * (12 * (m : ℝ) ^ 2) ^ p) := hcancel
      _ = (3 * C * (12 : ℝ) ^ p) * (m : ℝ) ^ (2 * p + 1) := by
          rw [mul_pow, ← pow_mul, pow_succ]
          ring
  -- Contradict `m^(2*p + 1) / 2^m → 0` as `m → ∞`.
  have htend : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (2 * p + 1) / (2 : ℝ) ^ m)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (2 * p + 1) (by norm_num : (1 : ℝ) < 2)
  have hKpos : (0 : ℝ) < 3 * C * (12 : ℝ) ^ p := by positivity
  have hev := (Metric.tendsto_atTop.1 htend) (1 / (2 * (3 * C * (12 : ℝ) ^ p))) (by positivity)
  obtain ⟨M₁, hM₁⟩ := hev
  let m := max (max 1 M₀) M₁
  have hm_poly := hpoly m (le_max_left _ _)
  have hm_lim := hM₁ m (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm_lim
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiv : 1 ≤ (3 * C * (12 : ℝ) ^ p) * ((m : ℝ) ^ (2 * p + 1) / (2 : ℝ) ^ m) := by
    rw [mul_div_assoc', one_le_div h2pos]
    exact hm_poly
  have hlt1 : (3 * C * (12 : ℝ) ^ p) * ((m : ℝ) ^ (2 * p + 1) / (2 : ℝ) ^ m) < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hm_lim hKpos
    have hcancel : (3 * C * (12 : ℝ) ^ p) * (1 / (2 * (3 * C * (12 : ℝ) ^ p))) = 1 / 2 := by
      field_simp
    linarith
  linarith

/-! ### Non-Vacuity Witness on Intended Domain (`d = 4, j = 1, k = 2`) -/

/-- Joint non-vacuity witness inhabiting all headline hypotheses on an intended-domain
missing-value dataset (`d = 4, j = 1, k = 2, z = 2, ε = 1 / 4`): 3 distinct `1`-points with
genuine missing coordinates (`none`), strictly positive `2`-Means clustering cost, and an
instantiated `ε`-coreset from `exists_eps_coreset_kzc`. -/
theorem nonvacuity_witness_main_results :
    ∃ (X : Finset (MissingPoint 4)) (S : Finset (MissingPoint 4)) (w : MissingPoint 4 → ℝ),
      X.card = 3 ∧
      (∀ x ∈ X, IsJPoint 1 x) ∧
      (∃ x ∈ X, ∃ i : Fin 4, x i = none) ∧
      (∃ C : Finset (EuclideanSpace ℝ (Fin 4)), C.card = 2 ∧ 0 < clusteringCost 2 X C) ∧
      S.card ≤ mainCoresetSizeBound 4 1 2 X.card 2 (1 / 4) ∧
      IsEpsCoreset 2 2 (1 / 4) X S w := by
  classical
  let p₀ : MissingPoint 4 := fun i ↦ if i.1 = 0 then none else some 0
  let p₁ : MissingPoint 4 := fun i ↦ if i.1 = 1 then none else some 1
  let p₂ : MissingPoint 4 := fun i ↦ if i.1 = 2 then none else some 2
  have h01 : p₀ ≠ p₁ := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; simp [p₀, p₁] at this
  have h02 : p₀ ≠ p₂ := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; simp [p₀, p₂] at this
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have := congrFun h ⟨1, by omega⟩; simp [p₁, p₂] at this
  let X : Finset (MissingPoint 4) := {p₀, p₁, p₂}
  have hXcard : X.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hXJ : ∀ x ∈ X, IsJPoint 1 x := by
    intro x hx
    rw [isJPoint_iff]
    rcases Finset.mem_insert.1 hx with rfl | hx1
    · have hm : missingCoords p₀ = {⟨0, by omega⟩} := by
        ext i
        rw [mem_missingCoords, Finset.mem_singleton, Fin.ext_iff]
        dsimp only [p₀]
        split_ifs with h <;> simp [h]
      rw [hm, Finset.card_singleton]
    · rcases Finset.mem_insert.1 hx1 with rfl | hx2
      · have hm : missingCoords p₁ = {⟨1, by omega⟩} := by
          ext i
          rw [mem_missingCoords, Finset.mem_singleton, Fin.ext_iff]
          dsimp only [p₁]
          split_ifs with h <;> simp [h]
        rw [hm, Finset.card_singleton]
      · rw [Finset.mem_singleton.1 hx2]
        have hm : missingCoords p₂ = {⟨2, by omega⟩} := by
          ext i
          rw [mem_missingCoords, Finset.mem_singleton, Fin.ext_iff]
          dsimp only [p₂]
          split_ifs with h <;> simp [h]
        rw [hm, Finset.card_singleton]
  have hmiss : ∃ x ∈ X, ∃ i : Fin 4, x i = none :=
    ⟨p₀, Finset.mem_insert_self _ _, ⟨0, by omega⟩, by simp [p₀]⟩
  have hpos_cost : ∃ C : Finset (EuclideanSpace ℝ (Fin 4)),
      C.card = 2 ∧ 0 < clusteringCost 2 X C := by
    let c₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ ↦ (0 : ℝ)
    let c₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hc01 : c₀ ≠ c₁ := fun h ↦ by
      have : c₀.ofLp ⟨0, by omega⟩ = c₁.ofLp ⟨0, by omega⟩ := by rw [h]
      simp [c₀, c₁] at this
    refine ⟨{c₀, c₁}, Finset.card_pair hc01, ?_⟩
    rw [clusteringCost_eq_sum]
    have hp2_mem : p₂ ∈ X := by simp [X]
    have hp2_dist : 1 ≤ distToSet p₂ {c₀, c₁} := by
      rw [le_distToSet_iff (Finset.insert_nonempty _ _)]
      intro c hc
      have h3pres : (⟨3, by omega⟩ : Fin 4) ∈ presentCoords p₂ := by
        simp [p₂]
      have hcv : coordVal p₂ ⟨3, by omega⟩ = 2 := coordVal_of_some (by simp [p₂])
      have hle := abs_sub_le_centerDist h3pres c
      rw [hcv] at hle
      rcases Finset.mem_insert.1 hc with rfl | hc1
      · have : c₀.ofLp ⟨3, by omega⟩ = 0 := rfl
        rw [this] at hle; norm_num at hle; linarith
      · rw [Finset.mem_singleton.1 hc1] at hle ⊢
        have : c₁.ofLp ⟨3, by omega⟩ = 1 := rfl
        rw [this] at hle; norm_num at hle; linarith
    have hp2_pow : (1 : ℝ) ≤ distToSet p₂ {c₀, c₁} ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    have hsum_ge := Finset.single_le_sum (f := fun y ↦ distToSet y {c₀, c₁} ^ (2 : ℝ))
      (fun y _ ↦ Real.rpow_nonneg (distToSet_nonneg y _) _) hp2_mem
    linarith
  obtain ⟨S, w, hScard, hScore⟩ :=
    exists_eps_coreset_kzc (by omega : 1 ≤ 4) le_rfl (by omega : 1 ≤ 2)
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) X hXJ
  exact ⟨X, S, w, hXcard, hXJ, hmiss, hpos_cost, hScard, hScore⟩

end Papers.arxiv_2106_16112
