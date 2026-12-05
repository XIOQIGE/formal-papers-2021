module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Kuan, Zhengye Zhou,
   "Three-dimensional Gaussian fluctuations of spectra of overlapping stochastic Wishart
   matrices", arXiv:2112.13728 (v1), https://arxiv.org/abs/2112.13728. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13728.ClusterVanishing

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Pair-Cluster Factorization and Asymptotics for Mixed Wishart Trace Moments

This module decomposes mixed expectations `𝔼[∏_s \widetilde{X}_L(idx s)]` into pure-pair sums
indexed by perfect matchings `D : PerfectMatching (Fin N)` plus the merged-cluster remainder, and
proves that each fixed perfect-matching pair-cluster sum converges to the corresponding product of
pairwise limiting covariances `wishartLimCovMatrix (idx a) (idx (D a))`.

## Main declarations

- `Papers.arxiv_2112_13728.abs_recenteredWishartTraceVector_apply_le`,
  `Papers.arxiv_2112_13728.integrable_inner_recenteredWishartTraceVector_pow`: boundedness and
  moment integrability of linear projections of `\widetilde{X}_L` for fixed `L ≥ 1`.
- `Papers.arxiv_2112_13728.integral_prod_recentered_eq_pairs_add_merged`: decomposition of mixed
  trace moments into perfect-matching pair-clusters and merged clusters.
- `Papers.arxiv_2112_13728.tendsto_matchingPairs_sum`: asymptotic product formula for each fixed
  perfect-matching pair-cluster sum.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): Section 2 (Wick pairing
  asymptotic factorization across disjoint edge-sharing pairs).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology Nat

section PairClusterConvergence

/-- Pointwise bound on each coordinate of `recenteredWishartTraceVector` for `L ≥ 1`. -/
theorem abs_recenteredWishartTraceVector_apply_le {k : ℕ} {p : Fin k → ℕ}
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    (rIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (cIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (i : Fin k) (hpi : 1 ≤ p i) {L : ℕ} (hL : 1 ≤ L) (ω : Ω) :
    |recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i| ≤
      (L : ℝ)⁻¹ ^ (p i) *
        ((walksOn (rowPool (rIdx i L)) (colPool (cIdx i L)) (p i)).card : ℝ) *
        (2 * (2 * (L : ℝ) ^ (truncTau ε)) ^ (2 * p i)) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hAi_bd := (hZ_mom i).norm_recenteredTruncArray_le hL1 (truncTau_pos (hZ_mom i).1).le
  have hAi_meas := fun a b ↦ measurable_recenteredTruncArray (hZ_mom i).2.2.1 P (L : ℝ)
    (truncTau ε) a b
  rw [recenteredWishartTraceVector_apply,
    centeredWishartTraceStat_submatrixArray_eq_walksOn_sum hAi_meas hAi_bd
      (rIdx i L) (cIdx i L) (L : ℝ) (by omega) ω,
    abs_mul, abs_of_nonneg (by positivity)]
  calc
    (L : ℝ)⁻¹ ^ p i * |∑ w ∈ walksOn (rowPool (rIdx i L)) (colPool (cIdx i L)) (p i),
        centeredWalkMonomial P (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε)) w ω|
        ≤ (L : ℝ)⁻¹ ^ p i * ∑ w ∈ walksOn (rowPool (rIdx i L)) (colPool (cIdx i L)) (p i),
          |centeredWalkMonomial P
            (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε)) w ω| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (L : ℝ)⁻¹ ^ p i * ∑ _w ∈ walksOn (rowPool (rIdx i L)) (colPool (cIdx i L)) (p i),
          (2 * (2 * (L : ℝ) ^ (truncTau ε)) ^ (2 * p i)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun w _ ↦ abs_centeredWalkMonomial_le hAi_meas hAi_bd w ω)
            (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Boundedness and integrability of `⟪\widetilde{X}_L, t⟫ ^ N` for all `L ≥ 1` and `N : ℕ`. -/
theorem integrable_inner_recenteredWishartTraceVector_pow {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    (rIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (cIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (t : EuclideanSpace ℝ (Fin k)) (N : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    Integrable (fun ω ↦
      ⟪recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω, t⟫ ^ N) P := by
  have hmeas_vec := measurable_recenteredWishartTraceVector P (fun i ↦ (hZ_mom i).2.2.1)
    (truncTau ε) rIdx cIdx p L
  have hmeas : Measurable (fun ω ↦
      ⟪recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω, t⟫ ^ N) :=
    ((continuous_id.inner continuous_const).measurable.comp hmeas_vec).pow_const N
  let C_i (i : Fin k) : ℝ :=
    |t i| * ((L : ℝ)⁻¹ ^ (p i) *
      ((walksOn (rowPool (rIdx i L)) (colPool (cIdx i L)) (p i)).card : ℝ) *
      (2 * (2 * (L : ℝ) ^ (truncTau ε)) ^ (2 * p i)))
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((∑ i : Fin k, C_i i) ^ N)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, PiLp.inner_apply]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ N
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [RCLike.inner_apply, conj_trivial, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_recenteredWishartTraceVector_apply_le hZ_mom rIdx cIdx i (hp i) hL ω) (abs_nonneg _)

/-- Exact walk-family expansion of `𝔼[∏_{s : Fin N} \widetilde{X}_L(idx s)]` into the pure-pair
contribution (over `D : PerfectMatching (Fin N)`) and the merged-cluster remainder (at least one
component of cardinality `≥ 3`). -/
theorem integral_prod_recentered_eq_pairs_add_merged {k N : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    (rIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (cIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (idx : Fin N → Fin k) {L : ℕ} (hL : 1 ≤ L) :
    let τ := truncTau ε
    let q : Fin N → ℕ := fun s ↦ p (idx s)
    let A : Fin k → ℕ → ℕ → Ω → 𝔽 := fun i ↦ recenteredTruncArray (Z i) P (L : ℝ) τ
    let WAll := Fintype.piFinset fun s : Fin N ↦
      walksOn (rowPool (rIdx (idx s) L)) (colPool (cIdx (idx s) L)) (q s)
    let E_w (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) : ℝ :=
      ∫ ω, (∏ s : Fin N, centeredWalkMonomial P (A (idx s)) (w s) ω) ∂P
    (∫ ω, (∏ s : Fin N, recenteredWishartTraceVector P Z τ rIdx cIdx p L ω (idx s)) ∂P) =
      (L : ℝ)⁻¹ ^ (∑ s : Fin N, q s) *
        (∑ D : TauCeti.PerfectMatching (Fin N),
          ∑ w ∈ WAll.filter (fun w ↦ componentSet w = matchingPairs D), E_w w) +
      (L : ℝ)⁻¹ ^ (∑ s : Fin N, q s) *
        ∑ w ∈ WAll.filter (fun w ↦
            (∀ C ∈ componentSet w, 2 ≤ C.card) ∧ ∃ C ∈ componentSet w, 3 ≤ C.card),
          E_w w := by
  classical
  intro τ q A WAll E_w
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hA_ind : IsJointDysonEntryArray A P :=
    IsJointDysonEntryArray.recenteredTruncArray hZ_ind (L : ℝ) τ
  have hA_bd : ∀ i a b ω, ‖A i a b ω‖ ≤ 2 * (L : ℝ) ^ τ :=
    fun i a b ω ↦ (hZ_mom i).norm_recenteredTruncArray_le hL1 (truncTau_pos (hZ_mom i).1).le a b ω
  have hA_meas : ∀ i a b, Measurable (A i a b) :=
    fun i a b ↦ measurable_recenteredTruncArray (hZ_mom i).2.2.1 P (L : ℝ) τ a b
  -- Expand the product of trace statistics into the sum over `WAll`
  have hpt (ω : Ω) :
      (∏ s : Fin N, recenteredWishartTraceVector P Z τ rIdx cIdx p L ω (idx s)) =
      (L : ℝ)⁻¹ ^ (∑ s : Fin N, q s) *
        ∑ w ∈ WAll, ∏ s : Fin N, centeredWalkMonomial P (A (idx s)) (w s) ω := by
    have hcoord (s : Fin N) :
        recenteredWishartTraceVector P Z τ rIdx cIdx p L ω (idx s) =
        (L : ℝ)⁻¹ ^ (q s) * ∑ w₀ ∈ walksOn (rowPool (rIdx (idx s) L))
            (colPool (cIdx (idx s) L)) (q s),
          centeredWalkMonomial P (A (idx s)) w₀ ω := by
      rw [recenteredWishartTraceVector_apply,
        centeredWishartTraceStat_submatrixArray_eq_walksOn_sum (hA_meas (idx s)) (hA_bd (idx s))
          (rIdx (idx s) L) (cIdx (idx s) L) (L : ℝ) (by have := hp (idx s); omega) ω]
    simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    calc
      (∏ s : Fin N, ∑ w₀ ∈ walksOn (rowPool (rIdx (idx s) L))
          (colPool (cIdx (idx s) L)) (q s),
          centeredWalkMonomial P (A (idx s)) w₀ ω)
          = ∏ s : Fin N, ∑ w₀ : walksOn (rowPool (rIdx (idx s) L))
              (colPool (cIdx (idx s) L)) (q s),
              centeredWalkMonomial P (A (idx s)) w₀.1 ω :=
            Finset.prod_congr rfl fun s _ ↦ (Finset.sum_coe_sort _ _).symm
      _ = ∑ f : ∀ s : Fin N, walksOn (rowPool (rIdx (idx s) L))
              (colPool (cIdx (idx s) L)) (q s),
            ∏ s : Fin N, centeredWalkMonomial P (A (idx s)) (f s).1 ω :=
            Fintype.prod_sum _
      _ = ∑ w ∈ WAll, ∏ s : Fin N, centeredWalkMonomial P (A (idx s)) (w s) ω := by
            refine Finset.sum_bij (fun f _ s ↦ (f s).1)
              (fun f _ ↦ Fintype.mem_piFinset.mpr fun s ↦ (f s).2)
              (fun f₁ _ f₂ _ h ↦ funext fun s ↦ Subtype.ext (congrFun h s))
              (fun g hg ↦ ⟨fun s ↦ ⟨g s, Fintype.mem_piFinset.mp hg s⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
  have hint_w (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) :
      Integrable (fun ω ↦ ∏ s : Fin N, centeredWalkMonomial P (A (idx s)) (w s) ω) P := by
    refine Integrable.of_bound
      (Finset.measurable_prod Finset.univ fun s _ ↦
        measurable_centeredWalkMonomial P (hA_meas (idx s)) (w s)).aestronglyMeasurable
      (∏ s : Fin N, (2 * (2 * (L : ℝ) ^ τ) ^ (2 * q s)))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦
          abs_centeredWalkMonomial_le (hA_meas (idx s)) (hA_bd (idx s)) (w s) ω)
  have hfull :
      (∫ ω, (∏ s : Fin N, recenteredWishartTraceVector P Z τ rIdx cIdx p L ω (idx s)) ∂P) =
      (L : ℝ)⁻¹ ^ (∑ s : Fin N, q s) * ∑ w ∈ WAll, E_w w := by
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum WAll fun w _ ↦ hint_w w]
  rw [hfull, ← mul_add]
  congr 1
  -- Discard walk families having any singleton component (`E_w w = 0`)
  have hzero_sgl (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s))
      (hnot : ¬ ∀ C ∈ componentSet w, 2 ≤ C.card) : E_w w = 0 := by
    push Not at hnot
    rcases hnot with ⟨C, hC, hC_lt2⟩
    have hcomp := isEdgeSharingComponent_of_mem_componentSet w hC
    have hcard1 : C.card = 1 := by
      have hpos : 0 < C.card := hcomp.2.1.card_pos
      omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨s₀, rfl⟩
    dsimp [E_w]
    rw [integral_prod_centeredWalkMonomial_eq_prod_componentSet hA_ind idx w]
    refine Finset.prod_eq_zero hC ?_
    simp only [Finset.prod_singleton]
    exact integral_centeredWalkMonomial_eq_zero (hA_meas (idx s₀)) (hA_bd (idx s₀)) (w s₀)
  have hge2_sum :
      ∑ w ∈ WAll, E_w w =
        ∑ w ∈ WAll.filter (fun w ↦ ∀ C ∈ componentSet w, 2 ≤ C.card), E_w w := by
    rw [← Finset.sum_filter_add_sum_filter_not WAll (fun w ↦ ∀ C ∈ componentSet w, 2 ≤ C.card) E_w]
    have h0 : ∑ w ∈ WAll.filter (fun w ↦ ¬ ∀ C ∈ componentSet w, 2 ≤ C.card), E_w w = 0 :=
      Finset.sum_eq_zero fun w hw ↦ hzero_sgl w (Finset.mem_filter.mp hw).2
    rw [h0, add_zero]
  rw [hge2_sum, ← Finset.sum_filter_add_sum_filter_not
    (WAll.filter fun w ↦ ∀ C ∈ componentSet w, 2 ≤ C.card)
    (fun w ↦ ∀ C ∈ componentSet w, C.card = 2) E_w]
  congr 1
  · -- All-pairs subset decomposes disjointly over `D : PerfectMatching (Fin N)`
    have hdisj_D :
        ((Finset.univ : Finset (TauCeti.PerfectMatching (Fin N))) :
          Set (TauCeti.PerfectMatching (Fin N))).PairwiseDisjoint
          fun D ↦ WAll.filter (fun w ↦ componentSet w = matchingPairs D) := by
      intro D₁ _ D₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hne (matchingPairs_injective
        ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2))
    rw [← Finset.sum_biUnion hdisj_D]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hwAll, _⟩, hcard2⟩
      obtain ⟨D, hD⟩ := exists_perfectMatching_of_all_card_two
        (componentSet_pairwiseDisjoint w) (componentSet_biUnion_eq_univ w) hcard2
      exact ⟨D, hwAll, hD.symm⟩
    · rintro ⟨D, hwAll, hEq⟩
      refine ⟨⟨hwAll, fun C hC ↦ ?_⟩, fun C hC ↦ ?_⟩
      · rw [hEq] at hC; exact (card_eq_two_of_mem_matchingPairs D hC).ge
      · rw [hEq] at hC; exact card_eq_two_of_mem_matchingPairs D hC
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hwAll, hge2⟩, hnot2⟩
      refine ⟨hwAll, hge2, ?_⟩
      push Not at hnot2
      rcases hnot2 with ⟨C, hC, hne2⟩
      exact ⟨C, hC, by have := hge2 C hC; omega⟩
    · rintro ⟨hwAll, hge2, C, hC, hC3⟩
      refine ⟨⟨hwAll, hge2⟩, fun h2 ↦ ?_⟩
      have := h2 C hC
      omega

/-- **Convergence of a fixed perfect-matching pair-cluster sum**: for any perfect matching `D` on
`Fin N` and index tuple `idx : Fin N → Fin k`, the normalized sum over walk families `w` with
`componentSet w = matchingPairs D` converges to the product over pairs `{a, D a} ∈ matchingPairs D`
of `wishartLimCovMatrix (idx a) (idx (D a))`. The difference from the unconstrained product of pair
covariances is supported on walk tuples whose pairs share edges, hence vanishes via
`tendsto_mergedCluster_sum_zero`. -/
theorem tendsto_matchingPairs_sum {k N : ℕ} {p : Fin k → ℕ} (hp : ∀ i, 1 ≤ p i)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : Fin k → Fin k → ℝ} {ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ ρ)
    {μ ν : Fin k → ℝ} {θ : Fin k → Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hm : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 (μ i)))
    (hn : ∀ i, Tendsto (fun L : ℕ ↦ (n i L : ℝ) / L) atTop (𝓝 (ν i)))
    (rIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (cIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (hθ : ∀ i j, Tendsto (fun L : ℕ ↦
      ((rowPool (rIdx i L) ∩ rowPool (rIdx j L)).card : ℝ) *
      ((colPool (cIdx i L) ∩ colPool (cIdx j L)).card : ℝ) * (L : ℝ) ^ 2 /
      ((m i L : ℝ) * (n i L : ℝ) * (m j L : ℝ) * (n j L : ℝ))) atTop (𝓝 (θ i j)))
    (idx : Fin N → Fin k) (D : TauCeti.PerfectMatching (Fin N)) :
    Tendsto (fun L : ℕ ↦
      (L : ℝ)⁻¹ ^ (∑ s : Fin N, p (idx s)) *
        ∑ w ∈ (Fintype.piFinset fun s : Fin N ↦
            walksOn (rowPool (rIdx (idx s) L)) (colPool (cIdx (idx s) L)) (p (idx s))).filter
          (fun w ↦ componentSet w = matchingPairs D),
          ∫ ω, (∏ s : Fin N, centeredWalkMonomial P
            (recenteredTruncArray (Z (idx s)) P (L : ℝ) (truncTau ε)) (w s) ω) ∂P)
      atTop
      (𝓝 (∏ C : matchingPairs D,
        wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p
          (idx (matchingPairMin C)) (idx (D.val (matchingPairMin C))))) := by
  classical
  let τ := truncTau ε
  let q : Fin N → ℕ := fun s ↦ p (idx s)
  let rep (C : matchingPairs D) : Fin N := matchingPairMin C
  have hC_eq (C : matchingPairs D) : C.1 = {rep C, D.val (rep C)} :=
    matchingPair_eq_insert D C
  -- Unconstrained product of pairwise covariances converges to the target product
  have hprod_lim :
      Tendsto (fun L : ℕ ↦
        ∏ C : matchingPairs D,
          ∫ ω,
            recenteredWishartTraceVector P Z τ rIdx cIdx p L ω (idx (rep C)) *
            recenteredWishartTraceVector P Z τ rIdx cIdx p L ω (idx (D.val (rep C))) ∂P)
        atTop
        (𝓝 (∏ C : matchingPairs D,
          wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p (idx (rep C)) (idx (D.val (rep C))))) :=
    tendsto_finsetProd Finset.univ fun C _ ↦
      tendsto_integral_mul_recenteredWishartTraceStat hZ_ind hZ_mom hZ_cov hμ hν hm hn rIdx cIdx hθ
        (idx (rep C)) (idx (D.val (rep C))) (hp _) (hp _)
  -- Rewrite the unconstrained product as a sum over `WAll` of the pair-factored expectation
  let WAll (L : ℕ) := Fintype.piFinset fun s : Fin N ↦
    walksOn (rowPool (rIdx (idx s) L)) (colPool (cIdx (idx s) L)) (q s)
  let A (L : ℕ) (i : Fin k) := recenteredTruncArray (Z i) P (L : ℝ) τ
  let E_w (L : ℕ) (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) : ℝ :=
    ∫ ω, (∏ s : Fin N, centeredWalkMonomial P (A L (idx s)) (w s) ω) ∂P
  let E_pair (L : ℕ) (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) : ℝ :=
    ∏ C ∈ matchingPairs D, ∫ ω, (∏ s ∈ C, centeredWalkMonomial P (A L (idx s)) (w s) ω) ∂P
  have hQ_sum : ∑ C ∈ matchingPairs D, ∑ s ∈ C, q s = ∑ s : Fin N, q s := by
    have hb := Finset.sum_biUnion (s := matchingPairs D) (t := id) (f := q)
      (matchingPairs_pairwiseDisjoint D)
    rw [matchingPairs_biUnion_eq_univ D] at hb
    exact hb.symm
  -- Pair-product expansion of the unconstrained product for `L ≥ 1`
  have hprod_eq : ∀ᶠ L : ℕ in atTop,
      (∏ C : matchingPairs D,
        ∫ ω,
          recenteredWishartTraceVector P Z τ rIdx cIdx p L ω (idx (rep C)) *
          recenteredWishartTraceVector P Z τ rIdx cIdx p L ω (idx (D.val (rep C))) ∂P) =
      (L : ℝ)⁻¹ ^ (∑ s : Fin N, q s) * ∑ w ∈ WAll L, E_pair L w := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hA_bd : ∀ i a b ω, ‖A L i a b ω‖ ≤ 2 * (L : ℝ) ^ τ :=
      fun i a b ω ↦ (hZ_mom i).norm_recenteredTruncArray_le hL1
        (truncTau_pos (hZ_mom i).1).le a b ω
    have hA_meas : ∀ i a b, Measurable (A L i a b) :=
      fun i a b ↦ measurable_recenteredTruncArray (hZ_mom i).2.2.1 P (L : ℝ) τ a b
    have hpair_exp (C : matchingPairs D) :
        (∫ ω,
          recenteredWishartTraceVector P Z τ rIdx cIdx p L ω (idx (rep C)) *
          recenteredWishartTraceVector P Z τ rIdx cIdx p L ω (idx (D.val (rep C))) ∂P) =
        (L : ℝ)⁻¹ ^ (∑ s ∈ C.1, q s) *
          ∑ wC ∈ (Fintype.piFinset fun s : C.1 ↦
            walksOn (rowPool (rIdx (idx s.1) L)) (colPool (cIdx (idx s.1) L)) (q s.1)),
            ∫ ω, (∏ s : C.1, centeredWalkMonomial P (A L (idx s.1)) (wC s) ω) ∂P := by
      have hsumC : ∑ s ∈ C.1, q s = q (rep C) + q (D.val (rep C)) := by
        conv_lhs => rw [hC_eq C]
        rw [Finset.sum_pair (D.apply_ne (rep C)).symm]
      let a := rep C
      let b := D.val (rep C)
      have hab : a ≠ b := (D.apply_ne a).symm
      have hpt (ω : Ω) :
          (recenteredWishartTraceVector P Z τ rIdx cIdx p L ω).ofLp (idx a) *
          (recenteredWishartTraceVector P Z τ rIdx cIdx p L ω).ofLp (idx b) =
          (L : ℝ)⁻¹ ^ (∑ s ∈ C.1, q s) *
            ∑ wC ∈ (Fintype.piFinset fun s : C.1 ↦
              walksOn (rowPool (rIdx (idx s.1) L)) (colPool (cIdx (idx s.1) L)) (q s.1)),
              ∏ s : C.1, centeredWalkMonomial P (A L (idx s.1)) (wC s) ω := by
        rw [hsumC, recenteredWishartTraceVector_apply, recenteredWishartTraceVector_apply,
          centeredWishartTraceStat_submatrixArray_eq_walksOn_sum (hA_meas (idx a)) (hA_bd (idx a))
            (rIdx (idx a) L) (cIdx (idx a) L) (L : ℝ) (by have := hp (idx a); omega) ω,
          centeredWishartTraceStat_submatrixArray_eq_walksOn_sum (hA_meas (idx b)) (hA_bd (idx b))
            (rIdx (idx b) L) (cIdx (idx b) L) (L : ℝ) (by have := hp (idx b); omega) ω,
          mul_mul_mul_comm, ← pow_add]
        congr 1
        have hprod_two :
            (∏ s : C.1, ∑ w₀ ∈ walksOn (rowPool (rIdx (idx s.1) L))
              (colPool (cIdx (idx s.1) L)) (q s.1),
              centeredWalkMonomial P (A L (idx s.1)) w₀ ω) =
            (∑ w₀ ∈ walksOn (rowPool (rIdx (idx a) L)) (colPool (cIdx (idx a) L)) (q a),
              centeredWalkMonomial P (A L (idx a)) w₀ ω) *
            (∑ w₀ ∈ walksOn (rowPool (rIdx (idx b) L)) (colPool (cIdx (idx b) L)) (q b),
              centeredWalkMonomial P (A L (idx b)) w₀ ω) := by
          rw [Finset.prod_coe_sort C.1 fun s ↦
            ∑ w₀ ∈ walksOn (rowPool (rIdx (idx s) L)) (colPool (cIdx (idx s) L)) (q s),
              centeredWalkMonomial P (A L (idx s)) w₀ ω]
          conv_lhs => rw [hC_eq C]
          exact Finset.prod_pair hab
        rw [← hprod_two]
        calc
          _ = ∏ s : C.1, ∑ w₀ : walksOn (rowPool (rIdx (idx s.1) L))
                (colPool (cIdx (idx s.1) L)) (q s.1),
                centeredWalkMonomial P (A L (idx s.1)) w₀.1 ω :=
                Finset.prod_congr rfl fun s _ ↦ (Finset.sum_coe_sort _ _).symm
          _ = ∑ f : ∀ s : C.1, walksOn (rowPool (rIdx (idx s.1) L))
                (colPool (cIdx (idx s.1) L)) (q s.1),
                ∏ s : C.1, centeredWalkMonomial P (A L (idx s.1)) (f s).1 ω := Fintype.prod_sum _
          _ = _ := by
                refine Finset.sum_bij (fun f _ s ↦ (f s).1)
                  (fun f _ ↦ Fintype.mem_piFinset.mpr fun s ↦ (f s).2)
                  (fun f₁ _ f₂ _ h ↦ funext fun s ↦ Subtype.ext (congrFun h s))
                  (fun g hg ↦ ⟨fun s ↦ ⟨g s, Fintype.mem_piFinset.mp hg s⟩, Finset.mem_univ _,
                    rfl⟩)
                  (fun _ _ ↦ rfl)
      have hfun :
          (fun ω ↦
            (recenteredWishartTraceVector P Z τ rIdx cIdx p L ω).ofLp (idx a) *
            (recenteredWishartTraceVector P Z τ rIdx cIdx p L ω).ofLp (idx b)) =
          fun ω ↦ (L : ℝ)⁻¹ ^ (∑ s ∈ C.1, q s) *
            ∑ wC ∈ (Fintype.piFinset fun s : C.1 ↦
              walksOn (rowPool (rIdx (idx s.1) L)) (colPool (cIdx (idx s.1) L)) (q s.1)),
              ∏ s : C.1, centeredWalkMonomial P (A L (idx s.1)) (wC s) ω :=
        funext hpt
      rw [hfun, integral_const_mul, integral_finsetSum _ fun wC _ ↦ ?_]
      refine Integrable.of_bound
        (Finset.measurable_prod Finset.univ fun s _ ↦
          measurable_centeredWalkMonomial P (hA_meas (idx s.1)) (wC s)).aestronglyMeasurable
        (∏ s : C.1, (2 * (2 * (L : ℝ) ^ τ) ^ (2 * q s.1)))
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Finset.abs_prod]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦
            abs_centeredWalkMonomial_le (hA_meas (idx s.1)) (hA_bd (idx s.1)) (wC s) ω)
    simp_rw [hpair_exp, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum_eq : (∑ C : matchingPairs D, ∑ s ∈ C.1, q s) = ∑ s : Fin N, q s :=
      (Finset.sum_coe_sort (matchingPairs D) fun C ↦ ∑ s ∈ C, q s).trans hQ_sum
    rw [hsum_eq]
    congr 1
    -- Reindex product over `C : matchingPairs D` of sums over `wC` into sum over `WAll L`
    let splitWalk (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) (C : matchingPairs D) :
        ∀ s : C.1, BipartiteClosedWalk ℕ ℕ (q s.1) := fun s ↦ w s.1
    let joinWalk (f : ∀ C : matchingPairs D, ∀ s : C.1, BipartiteClosedWalk ℕ ℕ (q s.1))
        (s : Fin N) : BipartiteClosedWalk ℕ ℕ (q s) :=
      f ⟨{s, D.val s}, (mem_matchingPairs_iff D).mpr ⟨s, rfl⟩⟩ ⟨s, Finset.mem_insert_self _ _⟩
    calc
      (∏ C : matchingPairs D, ∑ wC ∈ (Fintype.piFinset fun s : C.1 ↦
            walksOn (rowPool (rIdx (idx s.1) L)) (colPool (cIdx (idx s.1) L)) (q s.1)),
          ∫ ω, (∏ s : C.1, centeredWalkMonomial P (A L (idx s.1)) (wC s) ω) ∂P)
          = ∏ C : matchingPairs D, ∑ wC : (Fintype.piFinset fun s : C.1 ↦
              walksOn (rowPool (rIdx (idx s.1) L)) (colPool (cIdx (idx s.1) L)) (q s.1)),
              ∫ ω, (∏ s : C.1, centeredWalkMonomial P (A L (idx s.1)) (wC.1 s) ω) ∂P :=
            Finset.prod_congr rfl fun C _ ↦ (Finset.sum_coe_sort _ _).symm
      _ = ∑ f : ∀ C : matchingPairs D, (Fintype.piFinset fun s : C.1 ↦
              walksOn (rowPool (rIdx (idx s.1) L)) (colPool (cIdx (idx s.1) L)) (q s.1)),
            ∏ C : matchingPairs D,
              ∫ ω, (∏ s : C.1, centeredWalkMonomial P (A L (idx s.1)) ((f C).1 s) ω) ∂P :=
            Fintype.prod_sum _
      _ = ∑ f ∈ Fintype.piFinset (fun C : matchingPairs D ↦
              Fintype.piFinset fun s : C.1 ↦
                walksOn (rowPool (rIdx (idx s.1) L)) (colPool (cIdx (idx s.1) L)) (q s.1)),
              ∏ C : matchingPairs D,
                ∫ ω, (∏ s : C.1, centeredWalkMonomial P (A L (idx s.1)) (f C s) ω) ∂P := by
            refine Finset.sum_bij (fun f _ C ↦ (f C).1)
              (fun f _ ↦ Fintype.mem_piFinset.mpr fun C ↦ (f C).2)
              (fun f₁ _ f₂ _ h ↦ funext fun C ↦ Subtype.ext (congrFun h C))
              (fun g hg ↦ ⟨fun C ↦ ⟨g C, Fintype.mem_piFinset.mp hg C⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
      _ = ∑ w ∈ WAll L, E_pair L w := by
            refine (Finset.sum_bij (fun w _ ↦ splitWalk w) ?_ ?_ ?_ ?_).symm
            · intro w hw
              exact Fintype.mem_piFinset.mpr fun C ↦
                Fintype.mem_piFinset.mpr fun s ↦ Fintype.mem_piFinset.mp hw s.1
            · intro w₁ _ w₂ _ h
              funext s
              exact congrFun (congrFun h ⟨{s, D.val s}, (mem_matchingPairs_iff D).mpr ⟨s, rfl⟩⟩)
                ⟨s, Finset.mem_insert_self _ _⟩
            · intro f hf
              have hjs (C : matchingPairs D) (s : C.1) : joinWalk f s.1 = f C s := by
                rcases s with ⟨s₀, hs₀⟩
                have hs_pair : ({s₀, D.val s₀} : Finset (Fin N)) = C.1 := by
                  rcases (mem_matchingPairs_iff D).mp C.2 with ⟨x, hx⟩
                  have hsx : s₀ = x ∨ s₀ = D.val x := by simpa [← hx] using hs₀
                  rcases hsx with rfl | rfl
                  · exact hx
                  · rw [D.apply_apply, Finset.pair_comm, hx]
                let C' : matchingPairs D :=
                  ⟨{s₀, D.val s₀}, (mem_matchingPairs_iff D).mpr ⟨s₀, rfl⟩⟩
                have hC_sub : C' = C := Subtype.ext hs_pair
                change f C' ⟨s₀, Finset.mem_insert_self _ _⟩ = f C ⟨s₀, hs₀⟩
                subst hC_sub
                rfl
              refine ⟨joinWalk f, Fintype.mem_piFinset.mpr fun s ↦ ?_, ?_⟩
              · have hfC := Fintype.mem_piFinset.mp hf
                  ⟨{s, D.val s}, (mem_matchingPairs_iff D).mpr ⟨s, rfl⟩⟩
                exact Fintype.mem_piFinset.mp hfC ⟨s, Finset.mem_insert_self _ _⟩
              · funext C s
                exact hjs C s
            · intro w _
              dsimp [E_pair, splitWalk]
              rw [← Finset.prod_coe_sort (matchingPairs D)]
              refine Finset.prod_congr rfl fun C _ ↦ ?_
              congr 1; ext ω
              exact (Finset.prod_coe_sort C.1
                fun s ↦ centeredWalkMonomial P (A L (idx s)) (w s) ω).symm
  -- Show the difference `(L⁻¹)^Q * (∑_{WAll} E_pair - ∑_{comp = D} E_w) → 0`
  have hdiff_zero :
      Tendsto (fun L : ℕ ↦
        (L : ℝ)⁻¹ ^ (∑ s : Fin N, q s) *
          (∑ w ∈ WAll L, E_pair L w -
            ∑ w ∈ (WAll L).filter (fun w ↦ componentSet w = matchingPairs D), E_w L w))
        atTop (𝓝 0) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · refine tendsto_const_nhds.congr fun L ↦ ?_
      have hall : (WAll L).filter (fun w ↦ componentSet w = matchingPairs D) = WAll L := by
        rw [Finset.filter_eq_self]
        intro w _
        ext C
        simp only [mem_componentSet, mem_matchingPairs_iff]
        exact ⟨fun ⟨s, _⟩ ↦ Fin.elim0 s, fun ⟨s, _⟩ ↦ Fin.elim0 s⟩
      have heq_w : ∀ w ∈ WAll L, E_pair L w = E_w L w := fun w _ ↦ by
        have hemp : matchingPairs D = ∅ := by
          ext C; simp only [mem_matchingPairs_iff, Finset.notMem_empty, iff_false, not_exists]
          intro a; exact Fin.elim0 a
        simp [E_pair, E_w, hemp]
      rw [hall, Finset.sum_congr rfl heq_w, sub_self, mul_zero]
    have hε : 0 < ε := (hZ_mom (idx ⟨0, hN_pos⟩)).1
    have hτ_pos : 0 < τ := truncTau_pos hε
    have hτ_half : τ < 1 / 2 := truncTau_lt_half hε
    have hBR : ∀ s : Fin N, ∃ B : ℝ, ∀ᶠ L : ℕ in atTop, (m (idx s) L : ℝ) ≤ B * (L : ℝ) :=
      fun s ↦ exists_nat_le_mul_of_tendsto_div (hm (idx s))
    have hBC : ∀ s : Fin N, ∃ B : ℝ, ∀ᶠ L : ℕ in atTop, (n (idx s) L : ℝ) ≤ B * (L : ℝ) :=
      fun s ↦ exists_nat_le_mul_of_tendsto_div (hn (idx s))
    choose BR hBR using hBR
    choose BC hBC using hBC
    let Bpool : ℝ := (∑ s : Fin N, (max (BR s) 0 + max (BC s) 0)) + 1
    have hBpool_nn : 0 ≤ Bpool := by
      dsimp [Bpool]
      have : 0 ≤ ∑ s : Fin N, (max (BR s) 0 + max (BC s) 0) :=
        Finset.sum_nonneg fun s _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _)
      linarith
    have hq_pos : ∀ s : Fin N, 0 < q s := fun s ↦ lt_of_lt_of_le Nat.zero_lt_one (hp (idx s))
    -- Uniform constant `K_C` for each pair `C ∈ matchingPairs D`
    have hKC_ex (C : matchingPairs D) :
        ∃ K : ℝ, 0 ≤ K ∧
          ∀ (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)),
            IsEdgeConnectedFamily w C.1 →
            ∀ {L : ℕ}, 1 ≤ L →
              let D_C : ℤ := (∑ s ∈ C.1, (q s : ℤ)) - ((unionVertexFinset w C.1).card : ℤ)
              (L : ℝ)⁻¹ ^ (∑ s ∈ C.1, q s) *
                |∫ ω, (∏ s ∈ C.1, centeredWalkMonomial P
                  (recenteredTruncArray (Z (idx s)) P (L : ℝ) τ) (w s) ω) ∂P| ≤
                K * (L : ℝ) ^ ((2 * τ - 1) * (D_C : ℝ) - ((unionVertexFinset w C.1).card : ℝ)) :=
      scaled_component_expectation_le hZ_ind hZ_mom idx hq_pos
        (card_eq_two_of_mem_matchingPairs D C.2).ge
    choose K_C hK_C_nn hK_C_bd using hKC_ex
    let Q : ℕ := ∑ s : Fin N, q s
    let Kprod : ℝ := ∏ C : matchingPairs D, K_C C
    have hKprod_nn : 0 ≤ Kprod := Finset.prod_nonneg fun C _ ↦ hK_C_nn C
    let Ccol : ℝ := (Q : ℝ) * Kprod * (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q)
    have hlim0 : Tendsto (fun L : ℕ ↦ Ccol * (L : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      have h0 := ((tendsto_rpow_neg_atTop zero_lt_one).comp
        tendsto_natCast_atTop_atTop).const_mul Ccol
      rw [mul_zero] at h0
      exact h0
    refine squeeze_zero_norm' ?_ hlim0
    have hBR_all := eventually_all.mpr hBR
    have hBC_all := eventually_all.mpr hBC
    filter_upwards [hBR_all, hBC_all, eventually_ge_atTop 1] with L hBR_L hBC_L hL
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
    have hA_ind : IsJointDysonEntryArray (A L) P :=
      IsJointDysonEntryArray.recenteredTruncArray hZ_ind (L : ℝ) τ
    have hA_bd : ∀ i a b ω, ‖A L i a b ω‖ ≤ 2 * (L : ℝ) ^ τ :=
      fun i a b ω ↦ (hZ_mom i).norm_recenteredTruncArray_le hL1 hτ_pos.le a b ω
    have hA_zero : ∀ i a b, ∫ ω, A L i a b ω ∂P = 0 :=
      fun i a b ↦ integral_recenteredTruncArray_eq_zero (P := P) (hZ_mom i).2.2.1 (L : ℝ) τ a b
    -- Cancel the `componentSet w = matchingPairs D` terms
    have hcancel :
        ∑ w ∈ WAll L, E_pair L w -
          ∑ w ∈ (WAll L).filter (fun w ↦ componentSet w = matchingPairs D), E_w L w =
        ∑ w ∈ (WAll L).filter (fun w ↦ componentSet w ≠ matchingPairs D), E_pair L w := by
      rw [← Finset.sum_filter_add_sum_filter_not (WAll L)
        (fun w ↦ componentSet w = matchingPairs D) (E_pair L)]
      have heq_on :
          ∑ w ∈ (WAll L).filter (fun w ↦ componentSet w = matchingPairs D), E_pair L w =
          ∑ w ∈ (WAll L).filter (fun w ↦ componentSet w = matchingPairs D), E_w L w := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hcomp := (Finset.mem_filter.mp hw).2
        dsimp [E_pair, E_w]
        rw [integral_prod_centeredWalkMonomial_eq_prod_componentSet hA_ind idx w, hcomp]
      rw [heq_on, add_sub_cancel_left]
    rw [hcancel, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    let S_col := (WAll L).filter (fun w ↦ componentSet w ≠ matchingPairs D)
    let Rpool : Finset ℕ := Finset.univ.biUnion fun s : Fin N ↦ rowPool (rIdx (idx s) L)
    let Cpool : Finset ℕ := Finset.univ.biUnion fun s : Fin N ↦ colPool (cIdx (idx s) L)
    have hpool_card : (Rpool.card + Cpool.card : ℝ) ≤ Bpool * (L : ℝ) := by
      have hRle : Rpool.card ≤ ∑ s : Fin N, m (idx s) L :=
        Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun s _ ↦ card_rowPool _)
      have hCle : Cpool.card ≤ ∑ s : Fin N, n (idx s) L :=
        Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun s _ ↦ card_colPool _)
      have hR_r : (Rpool.card : ℝ) ≤ ∑ s : Fin N, (m (idx s) L : ℝ) := by exact_mod_cast hRle
      have hC_r : (Cpool.card : ℝ) ≤ ∑ s : Fin N, (n (idx s) L : ℝ) := by exact_mod_cast hCle
      have hsum_le : (∑ s : Fin N, (m (idx s) L : ℝ)) + (∑ s : Fin N, (n (idx s) L : ℝ)) ≤
          (∑ s : Fin N, (max (BR s) 0 + max (BC s) 0)) * (L : ℝ) := by
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have h1 := (hBR_L s).trans (mul_le_mul_of_nonneg_right (le_max_left (BR s) 0) hLpos.le)
        have h2 := (hBC_L s).trans (mul_le_mul_of_nonneg_right (le_max_left (BC s) 0) hLpos.le)
        linarith
      dsimp [Bpool]; linarith
    -- Helper: if `C` is edge-connected and edge-disjoint from `univ \ C`, then
    -- `edgeSharingComponent w univ s = C` for any `s ∈ C`.
    have hcomp_of_pair (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s))
        (C₀ : matchingPairs D) (s : Fin N) (hs : s ∈ C₀.1)
        (hconn : IsEdgeConnectedFamily w C₀.1)
        (hdisj_out : ∀ a ∈ C₀.1, ∀ b ∈ Finset.univ \ C₀.1, ¬ edgeSharingRel w a b) :
        edgeSharingComponent w Finset.univ s = C₀.1 := by
      have hclosed : ∀ {x : Fin N},
          Relation.ReflTransGen
            (fun a b : Fin N ↦ a ∈ (Finset.univ : Finset (Fin N)) ∧ b ∈ Finset.univ ∧
              edgeSharingRel w a b) s x →
          x ∈ C₀.1 := by
        intro x hrx
        induction hrx with
        | refl => exact hs
        | @tail u v _ huv ih =>
          by_contra hv
          exact hdisj_out u ih v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩) huv.2.2
      have hsub1 : edgeSharingComponent w Finset.univ s ⊆ C₀.1 :=
        fun x hx ↦ hclosed ((mem_edgeSharingComponent w).mp hx).2
      by_contra hne_sub
      have hdiff : (C₀.1 \ edgeSharingComponent w Finset.univ s).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun hem ↦
          hne_sub (Finset.Subset.antisymm hsub1 (Finset.sdiff_eq_empty_iff_subset.mp hem))
      have hne_esc : (edgeSharingComponent w Finset.univ s).Nonempty :=
        ⟨s, (mem_edgeSharingComponent w).mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
      rcases hconn _ hsub1 hne_esc hdiff with ⟨a, ha, b, hb, hrel⟩
      have hb_not : b ∉ edgeSharingComponent w Finset.univ s := (Finset.mem_sdiff.mp hb).2
      rcases (mem_edgeSharingComponent w).mp ha with ⟨_, hra⟩
      exact hb_not ((mem_edgeSharingComponent w).mpr
        ⟨Finset.mem_univ _, hra.tail ⟨Finset.mem_univ _, Finset.mem_univ _, hrel⟩⟩)
    -- Pointwise bound on each `w ∈ S_col`: `L^{-Q} |E_pair L w| ≤ Kprod * L^{-1 - V}` with `V < Q`
    have hterm_col (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)) (hw : w ∈ S_col) :
        (L : ℝ)⁻¹ ^ Q * |E_pair L w| ≤
          ∑ V ∈ Finset.range Q,
            if (unionVertexFinset w Finset.univ).card = V then
              Kprod * (L : ℝ) ^ (-(1 : ℝ) - (V : ℝ))
            else 0 := by
      by_cases hall_conn : ∀ C : matchingPairs D, IsEdgeConnectedFamily w C.1
      · by_cases hall_m2 : ∀ C : matchingPairs D,
            ∀ e ∈ unionEdgeFinset w C.1, 2 ≤ totalEdgeMult w C.1 e
        · -- Every pair `C` has `|V_C| ≤ ∑_{s ∈ C} q s`. Since `componentSet w ≠ matchingPairs D`,
          -- some two distinct pairs `C₁ ≠ C₂` in `matchingPairs D` share an edge!
          have hV_C_le (C : matchingPairs D) :
              (unionVertexFinset w C.1).card ≤ ∑ s ∈ C.1, q s :=
            (hall_conn C).card_unionVertexFinset_le
              (card_eq_two_of_mem_matchingPairs D C.2).ge
              (fun s _ ↦ hq_pos s) (hall_m2 C)
          have htwo_share : ∃ C₁ C₂ : matchingPairs D, C₁ ≠ C₂ ∧
              ¬ Disjoint (unionEdgeFinset w C₁.1) (unionEdgeFinset w C₂.1) := by
            by_contra hno
            push Not at hno
            have hcomp_eq : componentSet w = matchingPairs D := by
              ext S
              rw [mem_componentSet]
              constructor
              · rintro ⟨s, rfl⟩
                let C₀ : matchingPairs D :=
                  ⟨{s, D.val s}, (mem_matchingPairs_iff D).mpr ⟨s, rfl⟩⟩
                have hsC₀ : s ∈ C₀.1 := Finset.mem_insert_self _ _
                have heq_S : edgeSharingComponent w Finset.univ s = C₀.1 :=
                  hcomp_of_pair w C₀ s hsC₀ (hall_conn C₀) fun a ha b hb hrel ↦ by
                    let C_b : matchingPairs D :=
                      ⟨{b, D.val b}, (mem_matchingPairs_iff D).mpr ⟨b, rfl⟩⟩
                    have hne_C : C₀ ≠ C_b := fun heq ↦
                      (Finset.mem_sdiff.mp hb).2 (by rw [heq]; exact Finset.mem_insert_self _ _)
                    rcases (edgeSharingRel_iff w a b).mp hrel with ⟨e, hea, heb⟩
                    exact Finset.disjoint_left.mp (hno C₀ C_b hne_C)
                      ((mem_unionEdgeFinset w C₀.1 e).mpr ⟨a, ha, hea⟩)
                      ((mem_unionEdgeFinset w C_b.1 e).mpr ⟨b, Finset.mem_insert_self _ _, heb⟩)
                rw [heq_S]; exact C₀.2
              · intro hS
                let C₀ : matchingPairs D := ⟨S, hS⟩
                have hne_S : S.Nonempty :=
                  Finset.card_pos.mp (by rw [card_eq_two_of_mem_matchingPairs D hS]; omega)
                rcases hne_S with ⟨s, hs⟩
                refine ⟨s, hcomp_of_pair w C₀ s hs (hall_conn C₀) fun a ha b hb hrel ↦ ?_⟩
                let C_b : matchingPairs D :=
                  ⟨{b, D.val b}, (mem_matchingPairs_iff D).mpr ⟨b, rfl⟩⟩
                have hne_C : C₀ ≠ C_b := fun heq ↦
                  (Finset.mem_sdiff.mp hb).2 (by rw [heq]; exact Finset.mem_insert_self _ _)
                rcases (edgeSharingRel_iff w a b).mp hrel with ⟨e, hea, heb⟩
                exact Finset.disjoint_left.mp (hno C₀ C_b hne_C)
                  ((mem_unionEdgeFinset w C₀.1 e).mpr ⟨a, ha, hea⟩)
                  ((mem_unionEdgeFinset w C_b.1 e).mpr ⟨b, Finset.mem_insert_self _ _, heb⟩)
            exact (Finset.mem_filter.mp hw).2 hcomp_eq
          rcases htwo_share with ⟨C₁, C₂, hne12, hnotdisj⟩
          rcases Finset.not_disjoint_iff.mp hnotdisj with ⟨e, he1, he2⟩
          -- `Sum.inl e.1` lies in both `unionVertexFinset w C₁.1` and `C₂.1`,
          -- hence `V + 1 ≤ ∑ C, |V_C|`
          have hv1 : Sum.inl e.1 ∈ unionVertexFinset w C₁.1 := by
            rcases (mem_unionEdgeFinset w C₁.1 e).mp he1 with ⟨s, hs, hes⟩
            exact (mem_unionVertexFinset w C₁.1 _).mpr
              ⟨s, hs, BipartiteClosedWalk.inl_mem_vertexFinset_of_mem_edgeFinset hes⟩
          have hv2 : Sum.inl e.1 ∈ unionVertexFinset w C₂.1 := by
            rcases (mem_unionEdgeFinset w C₂.1 e).mp he2 with ⟨s, hs, hes⟩
            exact (mem_unionVertexFinset w C₂.1 _).mpr
              ⟨s, hs, BipartiteClosedWalk.inl_mem_vertexFinset_of_mem_edgeFinset hes⟩
          let V := (unionVertexFinset w Finset.univ).card
          have hV_add1 : V + 1 ≤ ∑ C : matchingPairs D, (unionVertexFinset w C.1).card := by
            let rest : Finset (matchingPairs D) := (Finset.univ.erase C₁).erase C₂
            have hC2_mem : C₂ ∈ (Finset.univ : Finset (matchingPairs D)).erase C₁ :=
              Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ C₂⟩
            have hsub : unionVertexFinset w Finset.univ ⊆
                (unionVertexFinset w C₁.1 ∪ unionVertexFinset w C₂.1) ∪
                  rest.biUnion (fun C ↦ unionVertexFinset w C.1) := by
              intro v hv
              rcases (mem_unionVertexFinset w Finset.univ v).mp hv with ⟨s, _, hvs⟩
              let Cs : matchingPairs D :=
                ⟨{s, D.val s}, (mem_matchingPairs_iff D).mpr ⟨s, rfl⟩⟩
              have hvCs : v ∈ unionVertexFinset w Cs.1 :=
                (mem_unionVertexFinset w Cs.1 v).mpr ⟨s, Finset.mem_insert_self _ _, hvs⟩
              by_cases h1 : Cs = C₁
              · rw [h1] at hvCs
                exact Finset.mem_union_left _ (Finset.mem_union_left _ hvCs)
              · by_cases h2 : Cs = C₂
                · rw [h2] at hvCs
                  exact Finset.mem_union_left _ (Finset.mem_union_right _ hvCs)
                · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨Cs, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩,
                      hvCs⟩)
            have hinter_pos : 1 ≤ (unionVertexFinset w C₁.1 ∩ unionVertexFinset w C₂.1).card :=
              Finset.card_pos.mpr ⟨Sum.inl e.1, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩
            have hunion12 :
                (unionVertexFinset w C₁.1 ∪ unionVertexFinset w C₂.1).card + 1 ≤
                (unionVertexFinset w C₁.1).card + (unionVertexFinset w C₂.1).card := by
              have := Finset.card_union_add_card_inter
                (unionVertexFinset w C₁.1) (unionVertexFinset w C₂.1)
              omega
            have hsum_split :
                (∑ C : matchingPairs D, (unionVertexFinset w C.1).card) =
                (unionVertexFinset w C₁.1).card + (unionVertexFinset w C₂.1).card +
                  ∑ C ∈ rest, (unionVertexFinset w C.1).card := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C₁),
                ← Finset.add_sum_erase _ _ hC2_mem, add_assoc]
            have hV_bd : V ≤ (unionVertexFinset w C₁.1 ∪ unionVertexFinset w C₂.1).card +
                ∑ C ∈ rest, (unionVertexFinset w C.1).card :=
              (Finset.card_le_card hsub).trans
                ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
            omega
          have hQ_coe : (∑ C : matchingPairs D, ∑ s ∈ C.1, q s) = Q := by
            dsimp [Q]
            exact (Finset.sum_coe_sort (matchingPairs D) fun C ↦ ∑ s ∈ C, q s).trans hQ_sum
          have hsumV_le_Q : (∑ C : matchingPairs D, (unionVertexFinset w C.1).card) ≤ Q := by
            calc
              ∑ C : matchingPairs D, (unionVertexFinset w C.1).card
                  ≤ ∑ C : matchingPairs D, ∑ s ∈ C.1, q s :=
                    Finset.sum_le_sum fun C _ ↦ hV_C_le C
              _ = Q := hQ_coe
          have hV_lt_Q : V < Q := by omega
          -- Multiply `hK_C_bd C` across `C : matchingPairs D`
          have hpow_split :
              (L : ℝ)⁻¹ ^ Q = ∏ C : matchingPairs D, (L : ℝ)⁻¹ ^ (∑ s ∈ C.1, q s) := by
            rw [← hQ_coe, ← Finset.prod_pow_eq_pow_sum]
          have hprod_bd :
              (L : ℝ)⁻¹ ^ Q * |E_pair L w| ≤
              Kprod * (L : ℝ) ^ (∑ C : matchingPairs D,
                ((2 * τ - 1) * (((∑ s ∈ C.1, (q s : ℤ)) -
                    ((unionVertexFinset w C.1).card : ℤ) : ℤ) : ℝ) -
                  ((unionVertexFinset w C.1).card : ℝ))) := by
            dsimp [E_pair, Kprod]
            rw [← Finset.prod_coe_sort (matchingPairs D), Finset.abs_prod, hpow_split,
              ← Finset.prod_mul_distrib, Real.rpow_sum_of_pos hLpos, ← Finset.prod_mul_distrib]
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun C _ ↦ ?_
            exact hK_C_bd C w (hall_conn C) hL
          have hexp_le :
              (∑ C : matchingPairs D,
                ((2 * τ - 1) * (((∑ s ∈ C.1, (q s : ℤ)) -
                    ((unionVertexFinset w C.1).card : ℤ) : ℤ) : ℝ) -
                  ((unionVertexFinset w C.1).card : ℝ))) ≤ -(1 : ℝ) - (V : ℝ) := by
            have hterm_le_neg (C : matchingPairs D) :
                (2 * τ - 1) * (((∑ s ∈ C.1, (q s : ℤ)) -
                    ((unionVertexFinset w C.1).card : ℤ) : ℤ) : ℝ) -
                  ((unionVertexFinset w C.1).card : ℝ) ≤ -((unionVertexFinset w C.1).card : ℝ) := by
              have hD_nn : (0 : ℝ) ≤ (((∑ s ∈ C.1, (q s : ℤ)) -
                  ((unionVertexFinset w C.1).card : ℤ) : ℤ) : ℝ) := by
                have hle_z : ((unionVertexFinset w C.1).card : ℤ) ≤ ∑ s ∈ C.1, (q s : ℤ) := by
                  exact_mod_cast hV_C_le C
                exact_mod_cast sub_nonneg.mpr hle_z
              nlinarith
            calc
              _ ≤ ∑ C : matchingPairs D, (-((unionVertexFinset w C.1).card : ℝ)) :=
                    Finset.sum_le_sum fun C _ ↦ hterm_le_neg C
              _ = -((∑ C : matchingPairs D, (unionVertexFinset w C.1).card : ℕ) : ℝ) := by
                    rw [Finset.sum_neg_distrib, Nat.cast_sum]
              _ ≤ -(1 : ℝ) - (V : ℝ) := by
                    have hcast : (V : ℝ) + 1 ≤
                        ((∑ C : matchingPairs D, (unionVertexFinset w C.1).card : ℕ) : ℝ) := by
                      exact_mod_cast hV_add1
                    linarith
          rw [Finset.sum_eq_single V]
          · simp only [V, ↓reduceIte]
            exact hprod_bd.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hL1 hexp_le) hKprod_nn)
          · intro V' _ hne; simp [V, hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr hV_lt_Q) hnot
        · -- Some pair `C` has a multiplicity-1 edge within `C`, so `∫ ∏_{s ∈ C} = 0`
          push Not at hall_m2
          rcases hall_m2 with ⟨C, e₀, he₀, hlt2⟩
          have hpos := (mem_unionEdgeFinset_iff_pos w C.1 e₀).mp he₀
          have he1 : totalEdgeMult w C.1 e₀ = 1 := by omega
          have hzeroC : ∫ ω, (∏ s ∈ C.1, centeredWalkMonomial P (A L (idx s)) (w s) ω) ∂P = 0 :=
            integral_prod_centeredWalkMonomial_eq_zero_of_unique_edge hA_ind
              (by positivity) hA_bd hA_zero idx w he1
          have hE0 : E_pair L w = 0 := Finset.prod_eq_zero C.2 hzeroC
          rw [hE0, abs_zero, mul_zero]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      · -- Some pair `C = {a, D a}` is edge-disjoint, so its centered product integral vanishes
        push Not at hall_conn
        rcases hall_conn with ⟨C, hnot_conn⟩
        let a := rep C
        let b := D.val a
        have hab : a ≠ b := (D.apply_ne a).symm
        have hdisj : Disjoint (w a).edgeFinset (w b).edgeFinset := by
          by_contra hnd
          apply hnot_conn
          rw [hC_eq C]
          exact (isEdgeConnectedFamily_pair_iff w hab).mpr ((edgeSharingRel_def w a b).mpr hnd)
        have hzeroC : ∫ ω, (∏ s ∈ C.1, centeredWalkMonomial P (A L (idx s)) (w s) ω) ∂P = 0 := by
          have hpair_eq : (fun ω ↦ ∏ s ∈ C.1, centeredWalkMonomial P (A L (idx s)) (w s) ω) =
              fun ω ↦ centeredWalkMonomial P (A L (idx a)) (w a) ω *
                centeredWalkMonomial P (A L (idx b)) (w b) ω := by
            ext ω
            rw [hC_eq C]
            exact Finset.prod_pair hab
          rw [hpair_eq]
          let q2 : Fin 2 → ℕ := Fin.cases (q a) (fun _ ↦ q b)
          let idx2 : Fin 2 → Fin k := Fin.cases (idx a) (fun _ ↦ idx b)
          let wf : ∀ s : Fin 2, BipartiteClosedWalk ℕ ℕ (q2 s) := Fin.cases (w a) (fun _ ↦ w b)
          have hrel01 : ¬ edgeSharingRel wf 0 1 := by
            intro hrel; rw [edgeSharingRel_def] at hrel; exact hrel hdisj
          have hcomp0 : edgeSharingComponent wf Finset.univ 0 = {0} := by
            ext x; simp only [mem_edgeSharingComponent, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            refine ⟨fun hr ↦ ?_, fun hx ↦ hx ▸ Relation.ReflTransGen.refl⟩
            induction hr with
            | refl => rfl
            | @tail u v _ huv ih =>
              subst ih; fin_cases v
              · rfl
              · exact absurd huv hrel01
          have hcomp1 : edgeSharingComponent wf Finset.univ 1 = {1} := by
            ext x; simp only [mem_edgeSharingComponent, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            refine ⟨fun hr ↦ ?_, fun hx ↦ hx ▸ Relation.ReflTransGen.refl⟩
            induction hr with
            | refl => rfl
            | @tail u v _ huv ih =>
              subst ih; fin_cases v
              · exact absurd (edgeSharingRel_symm wf huv) hrel01
              · rfl
          have hcomp_eq : componentSet wf = {{0}, {1}} := by
            ext S; simp only [mem_componentSet, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨s, rfl⟩; fin_cases s
              · exact Or.inl hcomp0
              · exact Or.inr hcomp1
            · rintro (rfl | rfl)
              · exact ⟨0, hcomp0⟩
              · exact ⟨1, hcomp1⟩
          have hprod2 : (fun ω ↦ ∏ s : Fin 2, centeredWalkMonomial P (A L (idx2 s)) (wf s) ω) =
              fun ω ↦ centeredWalkMonomial P (A L (idx a)) (w a) ω *
                centeredWalkMonomial P (A L (idx b)) (w b) ω := by
            ext ω; rw [Fin.prod_univ_two]; rfl
          rw [← hprod2, integral_prod_centeredWalkMonomial_eq_prod_componentSet hA_ind idx2 wf,
            hcomp_eq, Finset.prod_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1})]
          simp only [Finset.prod_singleton]
          rw [integral_centeredWalkMonomial_eq_zero (hA_ind.2.1 _) (hA_bd _) (wf 0), zero_mul]
        have hE0 : E_pair L w = 0 := Finset.prod_eq_zero C.2 hzeroC
        rw [hE0, abs_zero, mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    -- Sum `hterm_col` over `w ∈ S_col` and bound walk counts per vertex count `V < Q`
    calc
      (L : ℝ)⁻¹ ^ Q * |∑ w ∈ S_col, E_pair L w|
          ≤ (L : ℝ)⁻¹ ^ Q * ∑ w ∈ S_col, |E_pair L w| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ w ∈ S_col, (L : ℝ)⁻¹ ^ Q * |E_pair L w| := Finset.mul_sum _ _ _
      _ ≤ ∑ w ∈ S_col, ∑ V ∈ Finset.range Q,
            if (unionVertexFinset w Finset.univ).card = V then
              Kprod * (L : ℝ) ^ (-(1 : ℝ) - (V : ℝ))
            else 0 := Finset.sum_le_sum fun w hw ↦ hterm_col w hw
      _ = ∑ V ∈ Finset.range Q,
            ((S_col.filter fun w ↦ (unionVertexFinset w Finset.univ).card = V).card : ℝ) *
              (Kprod * (L : ℝ) ^ (-(1 : ℝ) - (V : ℝ))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun V _ ↦ ?_
            simp [Finset.sum_ite]
      _ ≤ ∑ V ∈ Finset.range Q,
            (Kprod * (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q)) * (L : ℝ) ^ (-(1 : ℝ)) := by
            refine Finset.sum_le_sum fun V hV ↦ ?_
            have hV_lt : V < Q := Finset.mem_range.mp hV
            have hsub_fam :
                (S_col.filter fun w ↦ (unionVertexFinset w Finset.univ).card = V) ⊆
                (Fintype.piFinset fun s : Fin N ↦ walksOn Rpool Cpool (q s)).filter fun w ↦
                  (unionVertexFinset w Finset.univ).card ≤ V := by
              intro w hw
              rcases Finset.mem_filter.mp hw with ⟨hwS, hwV⟩
              have hw_pi := (Finset.mem_filter.mp hwS).1
              refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun s ↦ ?_, hwV.le⟩
              exact walksOn_mono_clt
                (Finset.subset_biUnion_of_mem (fun s : Fin N ↦ rowPool (rIdx (idx s) L))
                  (Finset.mem_univ s))
                (Finset.subset_biUnion_of_mem (fun s : Fin N ↦ colPool (cIdx (idx s) L))
                  (Finset.mem_univ s))
                (q s) (Fintype.mem_piFinset.mp hw_pi s)
            have hcard_le := (Finset.card_le_card hsub_fam).trans
              (card_walkFamily_le_of_card_unionVertexFinset_le q Rpool Cpool V)
            have hcard_cast :
                ((S_col.filter fun w ↦ (unionVertexFinset w Finset.univ).card = V).card : ℝ) ≤
                  (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q) * (L : ℝ) ^ (V : ℝ) := by
              have h1 : (Rpool.card + Cpool.card + 1 : ℝ) ≤ (Bpool + 1) * (L : ℝ) := by nlinarith
              have h2 : ((V : ℝ) + 1) ≤ ((Q : ℝ) + 1) := by
                have : (V : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hV_lt.le
                linarith
              have hcast0 :
                  ((S_col.filter fun w ↦ (unionVertexFinset w Finset.univ).card = V).card : ℝ) ≤
                    ((Rpool.card + Cpool.card + 1 : ℝ)) ^ V * ((V : ℝ) + 1) ^ (2 * Q) := by
                exact_mod_cast hcard_le
              calc
                _ ≤ ((Bpool + 1) * (L : ℝ)) ^ V * ((Q : ℝ) + 1) ^ (2 * Q) :=
                      hcast0.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 V)
                        (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity))
                _ = (Bpool + 1) ^ V * ((Q : ℝ) + 1) ^ (2 * Q) * (L : ℝ) ^ V := by
                      rw [mul_pow]; ring
                _ ≤ (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q) * (L : ℝ) ^ (V : ℝ) := by
                      rw [Real.rpow_natCast]
                      exact mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right
                          (pow_le_pow_right₀ (by linarith) hV_lt.le) (by positivity))
                        (pow_nonneg hLpos.le _)
            have hpow_comb : (L : ℝ) ^ (V : ℝ) * (L : ℝ) ^ (-(1 : ℝ) - (V : ℝ)) =
                (L : ℝ) ^ (-(1 : ℝ)) := by
              rw [← Real.rpow_add hLpos]; congr 1; ring
            calc
              ((S_col.filter fun w ↦ (unionVertexFinset w Finset.univ).card = V).card : ℝ) *
                  (Kprod * (L : ℝ) ^ (-(1 : ℝ) - (V : ℝ)))
                  ≤ ((Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q) * (L : ℝ) ^ (V : ℝ)) *
                    (Kprod * (L : ℝ) ^ (-(1 : ℝ) - (V : ℝ))) :=
                  mul_le_mul_of_nonneg_right hcard_cast (by positivity)
              _ = (Kprod * (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q)) *
                  ((L : ℝ) ^ (V : ℝ) * (L : ℝ) ^ (-(1 : ℝ) - (V : ℝ))) := by ring
              _ = (Kprod * (Bpool + 1) ^ Q * ((Q : ℝ) + 1) ^ (2 * Q)) * (L : ℝ) ^ (-(1 : ℝ)) := by
                  rw [hpow_comb]
      _ = Ccol * (L : ℝ) ^ (-(1 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp [Ccol]; ring
  have hsub := hprod_lim.sub hdiff_zero
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [hprod_eq] with L hL
  rw [hL]; ring


end PairClusterConvergence

end Papers.arxiv_2112_13728
