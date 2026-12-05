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

public import Papers.arxiv_2110_06116.EntropyBound

/-!
# Dyadic Excess-Complexity Shells and Shell Rademacher Bound (Lemma 4)

This module formalizes the dyadic complexity-excess partition shells $A_{uv}, A_{u0}$, shell
concentration thresholds $\delta_{uv}, \delta_{u0}$, and Lemma 4 (`\label{lem:entropy}`,
`4 \mathbb{E}[\mathcal{R}_{uv}] \le \delta_{uv}`) from Section 4 and Appendix B of Ben Dai,
Xiaotong Shen, and Wei Pan, *Two-level monotonic multistage recommender systems*
(`arXiv:2110.06116v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06116.PairSample`, `Papers.arxiv_2110_06116.pairSampleMeasure`
* `Papers.arxiv_2110_06116.excessContrast`, `Papers.arxiv_2110_06116.euclidExcessContrast`
* `Papers.arxiv_2110_06116.excessShellParamSet`,
  `Papers.arxiv_2110_06116.excessShellZeroParamSet`
* `Papers.arxiv_2110_06116.excessShell`, `Papers.arxiv_2110_06116.excessShellZero`
* `Papers.arxiv_2110_06116.shellThreshold`, `Papers.arxiv_2110_06116.shellZeroThreshold`
* `Papers.arxiv_2110_06116.lemma_entropy_shell`,
  `Papers.arxiv_2110_06116.lemma_entropy_zero_shell`

## Source correspondence

Corresponds to `arXiv_sub.tex` (`arXiv:2110.06116v1`):
* Dyadic complexity-excess partition shells $A_{uv}, A_{u0}$ and thresholds $\delta_{uv},
  \delta_{u0}$ (Appendix, lines 747–760).
* Lemma 4 (`\label{lem:entropy}`, lines 793–803, 866–872) — `lemma_entropy_shell`,
  `lemma_entropy_zero_shell`.
-/

public section

namespace Papers.arxiv_2110_06116

open scoped Papers.arxiv_2110_06116
open MeasureTheory ProbabilityTheory BigOperators Real Set

/-- Tagged user-item pair observation `(k, z)` where `k = (i, j) : Fin n × Fin m`. -/
abbrev PairSample (n m T : ℕ) : Type := (Fin n × Fin m) × PairObservation T

/-- Heterogeneous coordinate law at user-item pair `k = (i, j)` on `PairSample n m T`. -/
noncomputable def pairSampleMeasure {n m T : ℕ}
    (μ : Fin n → Fin m → Measure (PairObservation T)) (k : Fin n × Fin m) :
    Measure (PairSample n m T) :=
  (μ k.1 k.2).map (fun z ↦ (k, z))

theorem pairSampleMeasure_def {n m T : ℕ}
    (μ : Fin n → Fin m → Measure (PairObservation T)) (k : Fin n × Fin m) :
    pairSampleMeasure μ k = (μ k.1 k.2).map (fun z ↦ (k, z)) := by rfl

scoped instance instIsProbabilityMeasure_pairSampleMeasure {n m T : ℕ}
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)] (k : Fin n × Fin m) :
    IsProbabilityMeasure (pairSampleMeasure μ k) :=
  ⟨by
    have hm_pair : Measurable (fun z : PairObservation T ↦ (k, z)) :=
      measurable_const.prodMk measurable_id
    rw [pairSampleMeasure, Measure.map_apply hm_pair MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Excess truncated surrogate loss contrast
$g_\theta((i, j), z) = L_B(\bar{\bff}_{ij}, z) - L_B(\bff_{\theta, ij}, z)$. -/
noncomputable def excessContrast {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) : PairSample n m T → ℝ :=
  fun s ↦ truncObsSurrogateLoss V B w (latentScoreFamily X θBar s.1.1 s.1.2) s.2 -
    truncObsSurrogateLoss V B w (latentScoreFamily X θ s.1.1 s.1.2) s.2

lemma excessContrast_def {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (s : PairSample n m T) :
    excessContrast V B w X θBar θ s =
      truncObsSurrogateLoss V B w (latentScoreFamily X θBar s.1.1 s.1.2) s.2 -
        truncObsSurrogateLoss V B w (latentScoreFamily X θ s.1.1 s.1.2) s.2 := by rfl

/-- Euclidean-parametrized excess truncated surrogate loss contrast. -/
noncomputable def euclidExcessContrast {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (y : EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K))) : PairSample n m T → ℝ :=
  excessContrast V B w X θBar ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y)

lemma euclidExcessContrast_def {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (y : EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K))) :
    euclidExcessContrast V B w X θBar y =
      excessContrast V B w X θBar ((paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm y) := by
  rfl

@[simp]
theorem excessContrast_embedRank {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (hK : Kbar ≤ K) :
    excessContrast V B w X θBar (embedRank K θBar) = 0 := by
  ext s
  have hfam : latentScoreFamily X (embedRank K θBar) s.1.1 s.1.2 =
      latentScoreFamily X θBar s.1.1 s.1.2 := by
    ext t' t
    rw [latentScoreFamily_apply, latentScoreFamily_apply, latentPairScore_embedRank hK]
  simp only [excessContrast, hfam, sub_self, Pi.zero_apply]

@[simp]
theorem euclidExcessContrast_embedRank {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (hK : Kbar ≤ K) :
    euclidExcessContrast V B w X θBar
      (paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K (embedRank K θBar)) = 0 := by
  simp [euclidExcessContrast, excessContrast_embedRank V B w X θBar hK]

theorem measurable_excessContrast {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    Measurable (excessContrast V B w X θBar θ) :=
  measurable_of_countable _

theorem abs_excessContrast_le {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {V : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hV : ∀ u, 0 ≤ V u)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (s : PairSample n m T) :
    |excessContrast V B w X θBar θ s| ≤ B * weightSum w :=
  abs_sub_truncObsSurrogateLoss_le hB hV hw _ _ s.2

theorem marginalMeanExpectation_excessContrast {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    marginalMeanExpectation (pairSampleMeasure μ) (excessContrast V B w X θBar θ) =
      truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) -
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) := by
  rw [marginalMeanExpectation_def, truncPopulationSurrogateCost_def,
    truncPopulationSurrogateCost_def, populationSurrogateCost_def, populationSurrogateCost_def]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hsum : (∑ k : Fin n × Fin m, ∫ s, excessContrast V B w X θBar θ s ∂pairSampleMeasure μ k) =
      (∑ i : Fin n, ∑ j : Fin m,
        ∫ z, truncObsSurrogateLoss V B w (latentScoreFamily X θBar i j) z ∂(μ i j)) -
      (∑ i : Fin n, ∑ j : Fin m,
        ∫ z, truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) z ∂(μ i j)) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm_pair : Measurable (fun z : PairObservation T ↦ ((i, j), z)) :=
      measurable_const.prodMk measurable_id
    simp only [pairSampleMeasure]
    rw [integral_map hm_pair.aemeasurable
      (measurable_excessContrast V B w X θBar θ).aestronglyMeasurable]
    have hint₁ : Integrable
        (fun z ↦ truncObsSurrogateLoss V B w (latentScoreFamily X θBar i j) z) (μ i j) :=
      Integrable.of_finite
    have hint₂ : Integrable
        (fun z ↦ truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) z) (μ i j) :=
      Integrable.of_finite
    exact integral_sub hint₁ hint₂
  rw [hsum]
  simp only [truncObsSurrogateLoss_def]
  ring

theorem marginalMeanExpectation_excessContrast_sq {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    marginalMeanExpectation (pairSampleMeasure μ)
        (fun s ↦ excessContrast V B w X θBar θ s ^ 2) =
      ((n * m : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ∫ z, (truncObsSurrogateLoss V B w (latentScoreFamily X θ i j) z -
          truncObsSurrogateLoss V B w (latentScoreFamily X θBar i j) z) ^ 2 ∂(μ i j) := by
  rw [marginalMeanExpectation_def, Fintype.sum_prod_type]
  simp only [Fintype.card_prod, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hm_pair : Measurable (fun z : PairObservation T ↦ ((i, j), z)) :=
    measurable_const.prodMk measurable_id
  simp only [pairSampleMeasure]
  rw [integral_map hm_pair.aemeasurable
    ((measurable_excessContrast V B w X θBar θ).pow_const 2).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [excessContrast]
  ring

theorem empiricalL2Dist_excessContrast_le {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (B : ℝ)
    (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    {θ₁ θ₂ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K}
    {Rsq : ℝ} (hRsq₁ : paramSqNorm θ₁ ≤ Rsq) (hRsq₂ : paramSqNorm θ₂ ≤ Rsq)
    (x : (Fin n × Fin m) → PairSample n m T) :
    empiricalL2Dist x (excessContrast V B w X θBar θ₁) (excessContrast V B w X θBar θ₂) ≤
      (√(weightSqSum w) * (L_V : ℝ) *
        (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √Rsq * √((T : ℝ) * Rsq + (K : ℝ)))) *
        ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
          paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖ := by
  have hRsq_nn : 0 ≤ Rsq := (paramSqNorm_nonneg θ₁).trans hRsq₁
  let Csq : ℝ := weightSqSum w * (L_V : ℝ) ^ 2 *
    (32 * (T : ℝ) ^ 2 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)))
  let distP : ℝ := ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
    paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖
  have hCsq_nn : 0 ≤ Csq := by dsimp only [Csq]; have := weightSqSum_nonneg w; positivity
  have hpt : ∀ k : Fin n × Fin m,
      (excessContrast V B w X θBar θ₁ (x k) - excessContrast V B w X θBar θ₂ (x k)) ^ 2 ≤
        Csq * distP ^ 2 := fun k ↦ by
    have heq : excessContrast V B w X θBar θ₁ (x k) - excessContrast V B w X θBar θ₂ (x k) =
        truncObsSurrogateLoss V B w (latentScoreFamily X θ₂ (x k).1.1 (x k).1.2) (x k).2 -
          truncObsSurrogateLoss V B w (latentScoreFamily X θ₁ (x k).1.1 (x k).1.2) (x k).2 := by
      dsimp only [excessContrast]; ring
    rw [heq]
    have h1 := truncObsSurrogateLoss_sub_sq_le hLip B w
      (latentScoreFamily X θ₂ (x k).1.1 (x k).1.2)
      (latentScoreFamily X θ₁ (x k).1.1 (x k).1.2) (x k).2
    simp only [latentScoreFamily_apply] at h1
    have h2 := sum_stagePairs_latentPairScore_sub_sq_le (hX (x k).1.1 (x k).1.2) hRsq₂ hRsq₁
    have hdist_symm : ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂ -
        paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁‖ ^ 2 = distP ^ 2 := by
      dsimp only [distP]; rw [norm_sub_rev]
    rw [hdist_symm] at h2
    calc (truncObsSurrogateLoss V B w (latentScoreFamily X θ₂ (x k).1.1 (x k).1.2) (x k).2 -
          truncObsSurrogateLoss V B w (latentScoreFamily X θ₁ (x k).1.1 (x k).1.2) (x k).2) ^ 2
        ≤ weightSqSum w * (L_V : ℝ) ^ 2 *
            ∑ p ∈ stagePairs T, (latentPairScore θ₂ (X (x k).1.1 (x k).1.2) p.1 p.2 -
              latentPairScore θ₁ (X (x k).1.1 (x k).1.2) p.1 p.2) ^ 2 := h1
      _ ≤ weightSqSum w * (L_V : ℝ) ^ 2 *
            (32 * (T : ℝ) ^ 2 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq *
              ((T : ℝ) * Rsq + (K : ℝ)) * distP ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (weightSqSum_nonneg w) (sq_nonneg _))
      _ = Csq * distP ^ 2 := by dsimp only [Csq]; ring
  rw [empiricalL2Dist_def, empiricalExpectation_def]
  have hN_nn : (0 : ℝ) ≤ (Fintype.card (Fin n × Fin m) : ℕ) := Nat.cast_nonneg _
  have havg : ((Fintype.card (Fin n × Fin m) : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin n × Fin m,
        (excessContrast V B w X θBar θ₁ (x k) - excessContrast V B w X θBar θ₂ (x k)) ^ 2 ≤
      Csq * distP ^ 2 := by
    rcases eq_or_lt_of_le hN_nn with hN0 | hN_pos
    · have hcard0 : Fintype.card (Fin n × Fin m) = 0 := by exact_mod_cast hN0.symm
      rw [hcard0]
      simp [mul_nonneg hCsq_nn (sq_nonneg distP)]
    · calc ((Fintype.card (Fin n × Fin m) : ℕ) : ℝ)⁻¹ *
            ∑ k : Fin n × Fin m,
              (excessContrast V B w X θBar θ₁ (x k) - excessContrast V B w X θBar θ₂ (x k)) ^ 2
          ≤ ((Fintype.card (Fin n × Fin m) : ℕ) : ℝ)⁻¹ *
              ∑ _k : Fin n × Fin m, Csq * distP ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt k) (inv_nonneg.mpr hN_pos.le)
        _ = Csq * distP ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hsqrt_C : √Csq = √(weightSqSum w) * (L_V : ℝ) *
      (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √Rsq * √((T : ℝ) * Rsq + (K : ℝ))) := by
    dsimp only [Csq]
    have h1 : (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √Rsq *
          √((T : ℝ) * Rsq + (K : ℝ))) ^ 2 =
        32 * (T : ℝ) ^ 2 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq * ((T : ℝ) * Rsq + (K : ℝ)) := by
      calc (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √Rsq *
            √((T : ℝ) * Rsq + (K : ℝ))) ^ 2
          = 16 * (√2) ^ 2 * (T : ℝ) ^ 2 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 *
              (√Rsq) ^ 2 * (√((T : ℝ) * Rsq + (K : ℝ))) ^ 2 := by ring
        _ = 16 * 2 * (T : ℝ) ^ 2 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 *
              Rsq * ((T : ℝ) * Rsq + (K : ℝ)) := by
            rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hRsq_nn, Real.sq_sqrt (by positivity)]
        _ = 32 * (T : ℝ) ^ 2 * (p₁ + p₂ + d₁ + d₂ : ℝ) ^ 2 * Rsq *
              ((T : ℝ) * Rsq + (K : ℝ)) := by ring
    rw [← h1, mul_assoc (weightSqSum w), Real.sqrt_mul (weightSqSum_nonneg w),
      Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (NNReal.coe_nonneg L_V), Real.sqrt_sq (by positivity)]
    ring
  calc √(((Fintype.card (Fin n × Fin m) : ℕ) : ℝ)⁻¹ *
          ∑ k : Fin n × Fin m,
            (excessContrast V B w X θBar θ₁ (x k) - excessContrast V B w X θBar θ₂ (x k)) ^ 2)
      ≤ √(Csq * distP ^ 2) := Real.sqrt_le_sqrt havg
    _ = √Csq * distP := by
        rw [Real.sqrt_mul hCsq_nn, Real.sqrt_sq (norm_nonneg _)]
    _ = (√(weightSqSum w) * (L_V : ℝ) *
          (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √Rsq * √((T : ℝ) * Rsq + (K : ℝ)))) *
          distP := by rw [hsqrt_C]

/-- Dyadic excess-complexity parameter shell $A_{uv}$ ($u \ge 1, v \ge 1$) in
`LatentFactorParams` (`arXiv:2110.06116v1`, Appendix line 747). -/
def excessShellParamSet {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (epsSq JBar : ℝ) (u v : ℕ) : Set (LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :=
  {θ | θ.IsNonneg ∧
    2 ^ (u - 1) * epsSq ≤
      truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ∧
    truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
      truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ≤ 2 ^ u * epsSq ∧
    2 ^ (v - 1) * JBar ≤ paramSqNorm θ ∧
    paramSqNorm θ ≤ 2 ^ v * JBar}

lemma excessShellParamSet_def {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (epsSq JBar : ℝ) (u v : ℕ) :
    excessShellParamSet (K := K) V B w μ X θBar epsSq JBar u v =
      {θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K | θ.IsNonneg ∧
        2 ^ (u - 1) * epsSq ≤
          truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ∧
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
          truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ≤ 2 ^ u * epsSq ∧
        2 ^ (v - 1) * JBar ≤ paramSqNorm θ ∧
        paramSqNorm θ ≤ 2 ^ v * JBar} := by rfl

/-- Dyadic base-complexity parameter shell $A_{u0}$ ($u \ge 1, v = 0$) in
`LatentFactorParams` (`arXiv:2110.06116v1`, Appendix line 748). -/
def excessShellZeroParamSet {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (epsSq JBar : ℝ) (u : ℕ) : Set (LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :=
  {θ | θ.IsNonneg ∧
    2 ^ (u - 1) * epsSq ≤
      truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ∧
    truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
      truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ≤ 2 ^ u * epsSq ∧
    paramSqNorm θ ≤ JBar}

lemma excessShellZeroParamSet_def {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (epsSq JBar : ℝ) (u : ℕ) :
    excessShellZeroParamSet (K := K) V B w μ X θBar epsSq JBar u =
      {θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K | θ.IsNonneg ∧
        2 ^ (u - 1) * epsSq ≤
          truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ∧
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
          truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ≤ 2 ^ u * epsSq ∧
        paramSqNorm θ ≤ JBar} := by rfl

/-- Euclidean shell domain $A_{uv}$ ($u \ge 1, v \ge 1$). -/
noncomputable def excessShell {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (epsSq JBar : ℝ) (u v : ℕ) :
    Set (EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K))) :=
  paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K ''
    excessShellParamSet V B w μ X θBar epsSq JBar u v

lemma excessShell_def {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (epsSq JBar : ℝ) (u v : ℕ) :
    excessShell V B w μ X θBar epsSq JBar u v =
      paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K ''
        excessShellParamSet V B w μ X θBar epsSq JBar u v := by rfl

/-- Euclidean base-complexity shell domain $A_{u0}$ ($u \ge 1$). -/
noncomputable def excessShellZero {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (epsSq JBar : ℝ) (u : ℕ) :
    Set (EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K))) :=
  paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K ''
    excessShellZeroParamSet V B w μ X θBar epsSq JBar u

lemma excessShellZero_def {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (V : ℝ → ℝ) (B : ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (epsSq JBar : ℝ) (u : ℕ) :
    excessShellZero V B w μ X θBar epsSq JBar u =
      paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K ''
        excessShellZeroParamSet V B w μ X θBar epsSq JBar u := by rfl

/-- Shell concentration threshold
$\delta_{uv} = 2^{u-1} \epsilon_{nm}^2 + \lambda (2^{v-1} - 1) \bar{J}$
(`arXiv:2110.06116v1`, Appendix line 760). -/
def shellThreshold (epsSq lam JBar : ℝ) (u v : ℕ) : ℝ :=
  2 ^ (u - 1) * epsSq + lam * (2 ^ (v - 1) - 1) * JBar

lemma shellThreshold_def (epsSq lam JBar : ℝ) (u v : ℕ) :
    shellThreshold epsSq lam JBar u v =
      2 ^ (u - 1) * epsSq + lam * (2 ^ (v - 1) - 1) * JBar := by rfl

/-- Base-complexity shell concentration threshold $\delta_{u0} = 2^{u-2} \epsilon_{nm}^2$
(`arXiv:2110.06116v1`, Appendix line 760). -/
noncomputable def shellZeroThreshold (epsSq : ℝ) (u : ℕ) : ℝ :=
  (2 : ℝ) ^ ((u : ℤ) - 2) * epsSq

lemma shellZeroThreshold_def (epsSq : ℝ) (u : ℕ) :
    shellZeroThreshold epsSq u = (2 : ℝ) ^ ((u : ℤ) - 2) * epsSq := by rfl

theorem shellThreshold_pos {epsSq lam JBar : ℝ} (heps : 0 < epsSq) (hlam : 0 ≤ lam)
    (hJ : 0 ≤ JBar) (u v : ℕ) :
    0 < shellThreshold epsSq lam JBar u v := by
  dsimp only [shellThreshold]
  have h1 : 0 < (2 : ℝ) ^ (u - 1) * epsSq := mul_pos (pow_pos (by norm_num) _) heps
  have hv1 : (1 : ℝ) ≤ (2 : ℝ) ^ (v - 1) := one_le_pow₀ (by norm_num)
  have h2 : 0 ≤ lam * ((2 : ℝ) ^ (v - 1) - 1) * JBar :=
    mul_nonneg (mul_nonneg hlam (sub_nonneg.mpr hv1)) hJ
  linarith

theorem shellZeroThreshold_pos {epsSq : ℝ} (heps : 0 < epsSq) (u : ℕ) :
    0 < shellZeroThreshold epsSq u :=
  mul_pos (zpow_pos (by norm_num) _) heps

theorem shellZeroThreshold_one (epsSq : ℝ) :
    shellZeroThreshold epsSq 1 = epsSq / 2 := by
  simp only [shellZeroThreshold, Nat.cast_one]
  norm_num; ring

theorem shellZeroThreshold_eq_of_two_le {epsSq : ℝ} {u : ℕ} (hu : 2 ≤ u) :
    shellZeroThreshold epsSq u = (2 : ℝ) ^ (u - 2) * epsSq := by
  simp only [shellZeroThreshold]
  have hsub : ((u : ℤ) - 2) = ((u - 2 : ℕ) : ℤ) := by omega
  rw [hsub, zpow_natCast]

private lemma nat_add_one_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast at ih ⊢
    rw [pow_succ]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

private lemma nat_add_one_le_four_mul_two_pow_sub_two {v : ℕ} (hv2 : 2 ≤ v) :
    ((v : ℝ) + 1) ≤ 4 * (2 : ℝ) ^ (v - 2) := by
  have hv_sub : (v : ℝ) - 2 = ((v - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hv2]; norm_num
  have h2_ge : (((v - 2 : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (v - 2) :=
    nat_add_one_le_two_pow (v - 2)
  linarith

private lemma one_le_gamma0 {M_loss L₀ JBar σ₀ : ℝ}
    (hM_pos : 0 < M_loss) (hL₀_nn : 0 ≤ L₀) (_hJBar_nn : 0 ≤ JBar)
    (hσ₀_pos : 0 < σ₀) (hσ₀_le : σ₀ ≤ M_loss) :
    1 ≤ 1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀) := by
  have h1 : 1 ≤ (8 * L₀ * √JBar + 2 * M_loss) / σ₀ := by
    rw [one_le_div hσ₀_pos]
    have h8 : 0 ≤ 8 * L₀ * √JBar := by positivity
    linarith
  linarith [Real.log_nonneg h1]

private lemma entropy_scalar_algebra {d N M_loss L₀ σ₀ L_v R_v σ_v lam JBar epsSq μVar c₂ δ : ℝ}
    {v : ℕ} (hd_pos : 0 < d) (hN_pos : 0 < N) (hM_pos : 0 < M_loss) (hL₀_nn : 0 ≤ L₀)
    (hσ₀_pos : 0 < σ₀) (hJBar_pos : 0 < JBar) (hlam : 0 < lam) (hc2_pos : 0 < c₂)
    (hμ0 : 0 ≤ μVar) (_hμ2 : μVar ≤ 2) (hδ_pos : 0 < δ) (_heps : 0 < epsSq)
    (hδ_eps : epsSq ≤ 2 * δ) (hδ_v : 2 ≤ v → lam * (2 : ℝ) ^ (v - 2) * JBar ≤ δ)
    (hLv_nn : 0 ≤ L_v) (hRv_nn : 0 ≤ R_v)
    (hLv_le : L_v ≤ (2 : ℝ) ^ v * L₀) (hRv_le : R_v ≤ (2 : ℝ) ^ v * (2 * √JBar))
    (hσv_pos : 0 < σ_v) (hσ_ge : σ₀ ≤ σ_v) (hσv_le : σ_v ≤ M_loss)
    (hσ_le2 : σ_v ≤ √c₂ * (4 * δ) ^ (μVar / 2))
    (hrate_var :
      2 * (83360 * √c₂ * 4 ^ (μVar / 2) *
        √(4 * d * (1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)) / N)) ^
          (1 / (1 - min 1 μVar / 2)) ≤ epsSq)
    (hrate_lin :
      2 * (83360 * M_loss * 4 * d * (1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)) / N) ≤
        epsSq)
    (hrate_lin_sqrt :
      83360 * M_loss * √(4 * d * (1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)) / N) ≤ 1)
    (hv_var :
      83360 * √c₂ * 4 ^ (μVar / 2) *
        √(8 * d * (1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)) / (lam * JBar * N)) ≤
        (min (epsSq / 2) (lam * JBar)) ^ ((1 - min 1 μVar) / 2))
    (hv_lin1 :
      83360 * M_loss *
        √(8 * d * (1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)) / (lam * JBar * N)) ≤ 1)
    (hv_lin2 :
      83360 * M_loss *
        (8 * d * (1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)) / (lam * JBar * N)) ≤ 1) :
    4 * (20840 * max (σ_v * √(d * (1 + Real.log ((4 * L_v * R_v + 2 * M_loss) / σ_v)) / N))
      (M_loss * (d * (1 + Real.log ((4 * L_v * R_v + 2 * M_loss) / σ_v)) / N))) ≤ δ := by
  let Γ₀ : ℝ := 1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)
  let Γ_v : ℝ := 1 + Real.log ((4 * L_v * R_v + 2 * M_loss) / σ_v)
  have hΓ₀_ge : 1 ≤ Γ₀ :=
    one_le_gamma0 hM_pos hL₀_nn hJBar_pos.le hσ₀_pos (hσ_ge.trans hσv_le)
  have hΓ_bound : Γ_v ≤ 2 * Γ₀ * ((v : ℝ) + 1) := by
    have h2v_sq : (2 : ℝ) ^ v * (2 : ℝ) ^ v = (2 : ℝ) ^ (2 * v) := by rw [← pow_add, two_mul]
    have h2v2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * v) := one_le_pow₀ (by norm_num)
    have hLR : 4 * L_v * R_v + 2 * M_loss ≤ (2 : ℝ) ^ (2 * v) * (8 * L₀ * √JBar + 2 * M_loss) := by
      calc 4 * L_v * R_v + 2 * M_loss
          ≤ 4 * ((2 : ℝ) ^ v * L₀) * ((2 : ℝ) ^ v * (2 * √JBar)) + 2 * M_loss := by gcongr
        _ = ((2 : ℝ) ^ v * (2 : ℝ) ^ v) * (8 * L₀ * √JBar) + 2 * M_loss := by ring
        _ = (2 : ℝ) ^ (2 * v) * (8 * L₀ * √JBar) + 2 * M_loss := by rw [h2v_sq]
        _ ≤ (2 : ℝ) ^ (2 * v) * (8 * L₀ * √JBar + 2 * M_loss) := by
            have : 2 * M_loss ≤ (2 : ℝ) ^ (2 * v) * (2 * M_loss) :=
              le_mul_of_one_le_left (by positivity) h2v2_ge
            linarith
    have hnum_pos : 0 < (8 * L₀ * √JBar + 2 * M_loss) / σ₀ := by positivity
    have hratio : (4 * L_v * R_v + 2 * M_loss) / σ_v ≤
        (2 : ℝ) ^ (2 * v) * ((8 * L₀ * √JBar + 2 * M_loss) / σ₀) := by
      calc (4 * L_v * R_v + 2 * M_loss) / σ_v
          ≤ ((2 : ℝ) ^ (2 * v) * (8 * L₀ * √JBar + 2 * M_loss)) / σ_v :=
            div_le_div_of_nonneg_right hLR hσv_pos.le
        _ ≤ ((2 : ℝ) ^ (2 * v) * (8 * L₀ * √JBar + 2 * M_loss)) / σ₀ :=
            div_le_div_of_nonneg_left (by positivity) hσ₀_pos hσ_ge
        _ = (2 : ℝ) ^ (2 * v) * ((8 * L₀ * √JBar + 2 * M_loss) / σ₀) := by ring
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h2v_le : 2 * (v : ℝ) ≤ 2 * Γ₀ * (v : ℝ) := by
      calc 2 * (v : ℝ) = (2 * (v : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (2 * (v : ℝ)) * Γ₀ := mul_le_mul_of_nonneg_left hΓ₀_ge (by positivity)
        _ = 2 * Γ₀ * (v : ℝ) := by ring
    calc Γ_v = 1 + Real.log ((4 * L_v * R_v + 2 * M_loss) / σ_v) := rfl
      _ ≤ 1 + Real.log ((2 : ℝ) ^ (2 * v) * ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)) :=
          add_le_add le_rfl (Real.log_le_log (by positivity) hratio)
      _ = 1 + ((2 * v : ℕ) : ℝ) * Real.log 2 +
            Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀) := by
          rw [Real.log_mul (by positivity) hnum_pos.ne', Real.log_pow]; ring
      _ = Γ₀ + 2 * (v : ℝ) * Real.log 2 := by dsimp only [Γ₀]; push_cast; ring
      _ ≤ Γ₀ + 2 * (v : ℝ) := by
          have : 2 * (v : ℝ) * Real.log 2 ≤ 2 * (v : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
          linarith
      _ ≤ 2 * Γ₀ + 2 * Γ₀ * (v : ℝ) := by linarith [zero_lt_one.trans_le hΓ₀_ge]
      _ = 2 * Γ₀ * ((v : ℝ) + 1) := by ring
  have hterm1 : 83360 * (σ_v * √(d * Γ_v / N)) ≤ δ := by
    rcases lt_or_ge v 2 with hv2 | hv2
    · have hv_le1 : (v : ℝ) + 1 ≤ 2 := by
        have hv_nat : v ≤ 1 := Nat.lt_succ_iff.mp hv2
        have hv_real : (v : ℝ) ≤ 1 := by exact_mod_cast hv_nat
        linarith
      have hΓ_le4 : Γ_v ≤ 4 * Γ₀ := by
        calc Γ_v ≤ 2 * Γ₀ * ((v : ℝ) + 1) := hΓ_bound
          _ ≤ 2 * Γ₀ * 2 := mul_le_mul_of_nonneg_left hv_le1 (by positivity)
          _ = 4 * Γ₀ := by ring
      have hsqrt_le : √(d * Γ_v / N) ≤ √(4 * d * Γ₀ / N) := by
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hN_pos.le)
        calc d * Γ_v ≤ d * (4 * Γ₀) := mul_le_mul_of_nonneg_left hΓ_le4 hd_pos.le
          _ = 4 * d * Γ₀ := by ring
      rcases le_total δ 1 with hδ1 | hδ1
      · let q : ℝ := min 1 μVar / 2
        have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
        have hq_le : q ≤ μVar / 2 :=
          div_le_div_of_nonneg_right (min_le_right 1 μVar) (by norm_num)
        have hq_half : q ≤ 1 / 2 :=
          div_le_div_of_nonneg_right (min_le_left 1 μVar) (by norm_num)
        have hpos_exp : 0 < 1 - q := by linarith
        have hpow_le : (4 * δ) ^ (μVar / 2) ≤ (4 : ℝ) ^ (μVar / 2) * δ ^ q := by
          calc (4 * δ) ^ (μVar / 2) = (4 : ℝ) ^ (μVar / 2) * δ ^ (μVar / 2) :=
                mul_rpow (by norm_num) hδ_pos.le
            _ ≤ (4 : ℝ) ^ (μVar / 2) * δ ^ q :=
                mul_le_mul_of_nonneg_left
                  (rpow_le_rpow_of_exponent_ge hδ_pos hδ1 hq_le) (by positivity)
        have hbase : 83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d * Γ₀ / N) ≤
            (epsSq / 2) ^ (1 - q) := by
          have hhalf1 : (83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d * Γ₀ / N)) ^ (1 / (1 - q)) ≤
              epsSq / 2 := by
            have hq_eq : q = min 1 μVar / 2 := rfl
            rw [hq_eq]
            linarith
          have hpow1 := rpow_le_rpow (by positivity) hhalf1 hpos_exp.le
          rw [← rpow_mul (by positivity), one_div_mul_cancel hpos_exp.ne', rpow_one] at hpow1
          exact hpow1
        have hδ_pow : (epsSq / 2) ^ (1 - q) ≤ δ ^ (1 - q) :=
          rpow_le_rpow (by positivity) (by linarith) hpos_exp.le
        have hmul_pow : δ ^ q * δ ^ (1 - q) = δ := by
          rw [← rpow_add hδ_pos, add_sub_cancel, rpow_one]
        calc 83360 * (σ_v * √(d * Γ_v / N))
            ≤ 83360 * ((√c₂ * ((4 : ℝ) ^ (μVar / 2) * δ ^ q)) * √(4 * d * Γ₀ / N)) := by
              gcongr
              exact hσ_le2.trans (mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _))
          _ = δ ^ q * (83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d * Γ₀ / N)) := by ring
          _ ≤ δ ^ q * δ ^ (1 - q) :=
              mul_le_mul_of_nonneg_left (hbase.trans hδ_pow) (rpow_nonneg hδ_pos.le _)
          _ = δ := hmul_pow
      · calc 83360 * (σ_v * √(d * Γ_v / N))
            ≤ 83360 * (M_loss * √(4 * d * Γ₀ / N)) := by gcongr
          _ = 83360 * M_loss * √(4 * d * Γ₀ / N) := by ring
          _ ≤ 1 := hrate_lin_sqrt
          _ ≤ δ := hδ1
    · have hδ_ge : lam * (2 : ℝ) ^ (v - 2) * JBar ≤ δ := hδ_v hv2
      have hΓ_le_δ : Γ_v ≤ 8 * Γ₀ * δ / (lam * JBar) := by
        calc Γ_v ≤ 2 * Γ₀ * ((v : ℝ) + 1) := hΓ_bound
          _ ≤ 2 * Γ₀ * (4 * (2 : ℝ) ^ (v - 2)) :=
              mul_le_mul_of_nonneg_left (nat_add_one_le_four_mul_two_pow_sub_two hv2)
                (by positivity)
          _ = (8 * Γ₀ * (2 : ℝ) ^ (v - 2)) * (lam * JBar) / (lam * JBar) := by
              rw [mul_div_cancel_right₀ _ (mul_ne_zero hlam.ne' hJBar_pos.ne')]; ring
          _ = 8 * Γ₀ * (lam * (2 : ℝ) ^ (v - 2) * JBar) / (lam * JBar) := by ring
          _ ≤ 8 * Γ₀ * δ / (lam * JBar) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hδ_ge (by positivity)) (by positivity)
      have hsqrt_le : √(d * Γ_v / N) ≤ √(8 * d * Γ₀ / (lam * JBar * N)) * √δ := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        calc d * Γ_v / N ≤ d * (8 * Γ₀ * δ / (lam * JBar)) / N :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ_le_δ hd_pos.le) hN_pos.le
          _ = 8 * d * Γ₀ / (lam * JBar * N) * δ := by ring
      rcases le_total δ 1 with hδ1 | hδ1
      · let q : ℝ := min 1 μVar
        have hq_le_one : q ≤ 1 := min_le_left 1 μVar
        have hq_le_μ : q ≤ μVar := min_le_right 1 μVar
        have hq_nn : 0 ≤ q := le_min zero_le_one hμ0
        have hexp_nn : 0 ≤ (1 - q) / 2 := by linarith
        have hδ_pow_le : δ ^ (μVar / 2) ≤ δ ^ (q / 2) :=
          rpow_le_rpow_of_exponent_ge hδ_pos hδ1 (by linarith)
        have hpow_le : (4 * δ) ^ (μVar / 2) ≤ (4 : ℝ) ^ (μVar / 2) * δ ^ (q / 2) := by
          calc (4 * δ) ^ (μVar / 2) = (4 : ℝ) ^ (μVar / 2) * δ ^ (μVar / 2) :=
                mul_rpow (by norm_num) hδ_pos.le
            _ ≤ (4 : ℝ) ^ (μVar / 2) * δ ^ (q / 2) :=
                mul_le_mul_of_nonneg_left hδ_pow_le (by positivity)
        have hmin_le : min (epsSq / 2) (lam * JBar) ≤ δ := by
          have hv2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (v - 2) := one_le_pow₀ (by norm_num)
          have hlamJ_le : lam * JBar ≤ δ := by
            calc lam * JBar = lam * 1 * JBar := by ring
              _ ≤ lam * (2 : ℝ) ^ (v - 2) * JBar := by gcongr
              _ ≤ δ := hδ_ge
          exact (min_le_right _ _).trans hlamJ_le
        have hmin_pos : 0 < min (epsSq / 2) (lam * JBar) :=
          lt_min (by linarith) (mul_pos hlam hJBar_pos)
        have hpow_comb : δ ^ (q / 2) * (δ ^ ((1 - q) / 2) * √δ) = δ := by
          rw [Real.sqrt_eq_rpow, ← rpow_add hδ_pos, ← rpow_add hδ_pos]
          have hexp : q / 2 + ((1 - q) / 2 + 1 / 2) = 1 := by ring
          rw [hexp, rpow_one]
        calc 83360 * (σ_v * √(d * Γ_v / N))
            ≤ 83360 * ((√c₂ * ((4 : ℝ) ^ (μVar / 2) * δ ^ (q / 2))) *
                (√(8 * d * Γ₀ / (lam * JBar * N)) * √δ)) := by
              gcongr
              exact hσ_le2.trans (mul_le_mul_of_nonneg_left hpow_le (Real.sqrt_nonneg _))
          _ = δ ^ (q / 2) *
                ((83360 * √c₂ * 4 ^ (μVar / 2) * √(8 * d * Γ₀ / (lam * JBar * N))) * √δ) := by
              ring
          _ ≤ δ ^ (q / 2) * (((min (epsSq / 2) (lam * JBar)) ^ ((1 - q) / 2)) * √δ) := by
              gcongr
          _ ≤ δ ^ (q / 2) * (δ ^ ((1 - q) / 2) * √δ) := by
              gcongr
          _ = δ := hpow_comb
      · have hsqrt_δ : √δ ≤ δ := by
          have h1 : (1 : ℝ) ≤ √δ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
          calc √δ = 1 * √δ := (one_mul _).symm
            _ ≤ √δ * √δ := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
            _ = δ := Real.mul_self_sqrt hδ_pos.le
        calc 83360 * (σ_v * √(d * Γ_v / N))
            ≤ 83360 * (M_loss * (√(8 * d * Γ₀ / (lam * JBar * N)) * √δ)) := by gcongr
          _ = (83360 * M_loss * √(8 * d * Γ₀ / (lam * JBar * N))) * √δ := by ring
          _ ≤ 1 * √δ := mul_le_mul_of_nonneg_right hv_lin1 (Real.sqrt_nonneg _)
          _ = √δ := one_mul _
          _ ≤ δ := hsqrt_δ
  have hterm2 : 83360 * (M_loss * (d * Γ_v / N)) ≤ δ := by
    rcases lt_or_ge v 2 with hv2 | hv2
    · have hv_le1 : (v : ℝ) + 1 ≤ 2 := by
        have hv_nat : v ≤ 1 := Nat.lt_succ_iff.mp hv2
        have hv_real : (v : ℝ) ≤ 1 := by exact_mod_cast hv_nat
        linarith
      have hΓ_le4 : Γ_v ≤ 4 * Γ₀ := by
        calc Γ_v ≤ 2 * Γ₀ * ((v : ℝ) + 1) := hΓ_bound
          _ ≤ 2 * Γ₀ * 2 := mul_le_mul_of_nonneg_left hv_le1 (by positivity)
          _ = 4 * Γ₀ := by ring
      calc 83360 * (M_loss * (d * Γ_v / N))
          ≤ 83360 * (M_loss * (d * (4 * Γ₀) / N)) := by gcongr
        _ = (2 * (83360 * M_loss * 4 * d * Γ₀ / N)) / 2 := by ring
        _ ≤ epsSq / 2 := div_le_div_of_nonneg_right hrate_lin (by norm_num)
        _ ≤ δ := by linarith
    · have hδ_ge : lam * (2 : ℝ) ^ (v - 2) * JBar ≤ δ := hδ_v hv2
      have hΓ_le_δ : Γ_v ≤ 8 * Γ₀ * δ / (lam * JBar) := by
        calc Γ_v ≤ 2 * Γ₀ * ((v : ℝ) + 1) := hΓ_bound
          _ ≤ 2 * Γ₀ * (4 * (2 : ℝ) ^ (v - 2)) :=
              mul_le_mul_of_nonneg_left (nat_add_one_le_four_mul_two_pow_sub_two hv2)
                (by positivity)
          _ = (8 * Γ₀ * (2 : ℝ) ^ (v - 2)) * (lam * JBar) / (lam * JBar) := by
              rw [mul_div_cancel_right₀ _ (mul_ne_zero hlam.ne' hJBar_pos.ne')]; ring
          _ = 8 * Γ₀ * (lam * (2 : ℝ) ^ (v - 2) * JBar) / (lam * JBar) := by ring
          _ ≤ 8 * Γ₀ * δ / (lam * JBar) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hδ_ge (by positivity)) (by positivity)
      calc 83360 * (M_loss * (d * Γ_v / N))
          ≤ 83360 * (M_loss * (d * (8 * Γ₀ * δ / (lam * JBar)) / N)) := by gcongr
        _ = (83360 * M_loss * (8 * d * Γ₀ / (lam * JBar * N))) * δ := by ring
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hv_lin2 hδ_pos.le
        _ = δ := one_mul _
  calc 4 * (20840 * max (σ_v * √(d * Γ_v / N)) (M_loss * (d * Γ_v / N)))
      = max (83360 * (σ_v * √(d * Γ_v / N))) (83360 * (M_loss * (d * Γ_v / N))) := by
        rw [← mul_assoc, show (4 : ℝ) * 20840 = 83360 by norm_num,
          mul_max_of_nonneg _ _ (by norm_num)]
    _ ≤ δ := max_le hterm1 hterm2

/-- Unified **Lemma 4 (`\label{lem:entropy}`, `\eqref{proof:entropy_condition}`)**: for every dyadic
excess-complexity shell $A_{uv}$ ($u \ge 1, v \ge 1$) and base shell $A_{u0}$ ($u \ge 1$), the
expected Rademacher complexity satisfies $4 \mathbb{E}[\mathcal{R}_{uv}] \le \delta_{uv}$ whenever
$\epsilon_{nm}^2 \ge \epsilon_{\mathrm{rate}}^2$. -/
theorem lemma_entropy_unified {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : Kbar ≤ K)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    (θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    {μVar c₂ : ℝ} (hBvar : AssumptionBVariance (K := K) V B w μ X θBar μVar c₂)
    {lam JBar : ℝ} (hlam : 0 < lam) (hJBar_ge : max (paramSqNorm θBar) 1 ≤ JBar)
    {v : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K)))}
    (hΘ_mem0 : paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K (embedRank K θBar) ∈ Θ)
    (hΘ_sub : ∀ y ∈ Θ, ∃ θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K,
      paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ = y ∧ θ.IsNonneg ∧
      paramSqNorm θ ≤ 2 ^ v * JBar)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hΘ_var : ∀ y ∈ Θ, ∀ θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K,
      paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ = y →
      truncPopulationSurrogateCost V B w μ (latentScoreFamily X θ) -
        truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) ≤ 4 * δ)
    (hδ_v : 2 ≤ v → lam * (2 : ℝ) ^ (v - 2) * JBar ≤ δ)
    {epsSq : ℝ} (heps : 0 < epsSq) (hδ_eps : epsSq ≤ 2 * δ)
    (heps_rate :
      let d : ℝ := (max (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1 : ℕ)
      let N : ℝ := ((n * m : ℕ) : ℝ)
      let M_loss : ℝ := B * weightSum w
      let L₀ : ℝ := √(weightSqSum w) * (L_V : ℝ) *
        (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) *
          √JBar * √((T : ℝ) * JBar + (K : ℝ)))
      let σ₀ : ℝ := min M_loss (√c₂ * (2 * epsSq) ^ (μVar / 2))
      let Γ₀ : ℝ := 1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)
      2 * (83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d * Γ₀ / N)) ^ (1 / (1 - min 1 μVar / 2)) ≤ epsSq ∧
      2 * (83360 * M_loss * 4 * d * Γ₀ / N) ≤ epsSq ∧
      83360 * M_loss * √(4 * d * Γ₀ / N) ≤ 1 ∧
      83360 * √c₂ * 4 ^ (μVar / 2) * √(8 * d * Γ₀ / (lam * JBar * N)) ≤
        (min (epsSq / 2) (lam * JBar)) ^ ((1 - min 1 μVar) / 2) ∧
      83360 * M_loss * √(8 * d * Γ₀ / (lam * JBar * N)) ≤ 1 ∧
      83360 * M_loss * (8 * d * Γ₀ / (lam * JBar * N)) ≤ 1) :
    4 * ∫ x : (Fin n × Fin m) → PairSample n m T,
        absEmpiricalRademacherComplexity
          (euclidExcessContrast V B w X θBar '' Θ) x ∂Measure.pi (pairSampleMeasure μ) ≤ δ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let E := EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K))
  let y₀ : E := paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K (embedRank K θBar)
  let R_v : ℝ := 2 * √((2 : ℝ) ^ v * JBar)
  let L_v : ℝ := √(weightSqSum w) * (L_V : ℝ) *
    (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) *
      √((2 : ℝ) ^ v * JBar) * √((T : ℝ) * ((2 : ℝ) ^ v * JBar) + (K : ℝ)))
  let M_loss : ℝ := B * weightSum w
  let σ_v : ℝ := min M_loss (√c₂ * (4 * δ) ^ (μVar / 2))
  obtain ⟨hμ0, hμ2, hc2_pos, hBvar_bound⟩ := assumptionBVariance_iff.mp hBvar
  have hJBar_pos : 0 < JBar := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans hJBar_ge)
  have hM_pos : 0 < M_loss := mul_pos hB hw_pos
  have hRv_nn : 0 ≤ R_v := by dsimp only [R_v]; positivity
  have hLv_nn : 0 ≤ L_v := by dsimp only [L_v]; have := weightSqSum_nonneg w; positivity
  have hσv_pos : 0 < σ_v := lt_min hM_pos (mul_pos (Real.sqrt_pos.mpr hc2_pos)
    (rpow_pos_of_pos (by linarith) _))
  have hσv_le : σ_v ≤ M_loss := min_le_left _ _
  have hΘ_ball : Θ ⊆ Metric.closedBall y₀ R_v := by
    intro y hy
    obtain ⟨θ, rfl, _, hθ_norm⟩ := hΘ_sub y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hnorm_y : ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ‖ ≤ √((2 : ℝ) ^ v * JBar) := by
      calc ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ‖
          = √(‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ = √(paramSqNorm θ) := by rw [norm_paramEuclideanEquiv_sq]
        _ ≤ √((2 : ℝ) ^ v * JBar) := Real.sqrt_le_sqrt hθ_norm
    have hnorm_y0 : ‖y₀‖ ≤ √((2 : ℝ) ^ v * JBar) := by
      have h0_le : paramSqNorm (embedRank K θBar) ≤ (2 : ℝ) ^ v * JBar := by
        rw [paramSqNorm_embedRank hK]
        have h1 : paramSqNorm θBar ≤ JBar := (le_max_left _ 1).trans hJBar_ge
        calc paramSqNorm θBar ≤ 1 * JBar := by linarith
          _ ≤ (2 : ℝ) ^ v * JBar :=
              mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) hJBar_pos.le
      calc ‖y₀‖ = √(‖y₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = √(paramSqNorm (embedRank K θBar)) := by
            dsimp only [y₀]; rw [norm_paramEuclideanEquiv_sq]
        _ ≤ √((2 : ℝ) ^ v * JBar) := Real.sqrt_le_sqrt h0_le
    calc ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ - y₀‖
        ≤ ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ‖ + ‖y₀‖ := norm_sub_le _ _
      _ ≤ √((2 : ℝ) ^ v * JBar) + √((2 : ℝ) ^ v * JBar) := add_le_add hnorm_y hnorm_y0
      _ = R_v := by dsimp only [R_v]; ring
  have hmeas_euclid : ∀ y ∈ Θ, Measurable (euclidExcessContrast V B w X θBar y) := fun _ _ ↦
    measurable_excessContrast V B w X θBar _
  have hbdd_euclid : ∀ y ∈ Θ, ∀ s : PairSample n m T,
      |euclidExcessContrast V B w X θBar y s| ≤ M_loss := fun _ _ s ↦
    abs_excessContrast_le hB.le hV_nn hw X θBar _ s
  have hlip_euclid : ∀ (x : (Fin n × Fin m) → PairSample n m T) (y₁ y₂ : E),
      y₁ ∈ Θ → y₂ ∈ Θ →
      empiricalL2Dist x (euclidExcessContrast V B w X θBar y₁)
        (euclidExcessContrast V B w X θBar y₂) ≤ L_v * ‖y₁ - y₂‖ := by
    intro x y₁ y₂ hy₁ hy₂
    obtain ⟨θ₁, rfl, _, hθ₁⟩ := hΘ_sub y₁ hy₁
    obtain ⟨θ₂, rfl, _, hθ₂⟩ := hΘ_sub y₂ hy₂
    simpa only [euclidExcessContrast, Equiv.symm_apply_apply] using
      empiricalL2Dist_excessContrast_le hLip B w hX θBar hθ₁ hθ₂ x
  have hvar_euclid : ∀ y ∈ Θ,
      marginalMeanExpectation (pairSampleMeasure μ)
        (fun s ↦ euclidExcessContrast V B w X θBar y s ^ 2) ≤ σ_v ^ 2 := by
    intro y hy
    obtain ⟨θ, rfl, hθ_nn, _⟩ := hΘ_sub y hy
    have h1 : marginalMeanExpectation (pairSampleMeasure μ)
        (fun s ↦ excessContrast V B w X θBar θ s ^ 2) ≤ M_loss ^ 2 := by
      rw [marginalMeanExpectation_def]
      have hN_pos : (0 : ℝ) < (Fintype.card (Fin n × Fin m) : ℕ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      calc ((Fintype.card (Fin n × Fin m) : ℕ) : ℝ)⁻¹ *
              ∑ k : Fin n × Fin m,
                ∫ s, excessContrast V B w X θBar θ s ^ 2 ∂pairSampleMeasure μ k
          ≤ ((Fintype.card (Fin n × Fin m) : ℕ) : ℝ)⁻¹ *
              ∑ _k : Fin n × Fin m, M_loss ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
              (inv_nonneg.mpr hN_pos.le)
            calc ∫ s, excessContrast V B w X θBar θ s ^ 2 ∂pairSampleMeasure μ k
                ≤ ∫ _s : PairSample n m T, M_loss ^ 2 ∂pairSampleMeasure μ k :=
                  integral_mono Integrable.of_finite (integrable_const _) fun s ↦ by
                    rw [← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _)
                      (abs_excessContrast_le hB.le hV_nn hw X θBar θ s) 2
              _ = M_loss ^ 2 := by simp
        _ = M_loss ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hN_pos.ne', one_mul]
    have h2 : marginalMeanExpectation (pairSampleMeasure μ)
        (fun s ↦ excessContrast V B w X θBar θ s ^ 2) ≤ c₂ * (4 * δ) ^ μVar := by
      rw [marginalMeanExpectation_excessContrast_sq]
      exact hBvar_bound (4 * δ) (by linarith) θ hθ_nn (hΘ_var _ hy θ rfl)
    have h2' : c₂ * (4 * δ) ^ μVar = (√c₂ * (4 * δ) ^ (μVar / 2)) ^ 2 := by
      calc c₂ * (4 * δ) ^ μVar
          = (√c₂) ^ 2 * ((4 * δ) ^ (μVar / 2)) ^ 2 := by
            rw [Real.sq_sqrt hc2_pos.le, ← rpow_natCast ((4 * δ) ^ (μVar / 2)) 2,
              ← rpow_mul (by linarith)]
            congr 2; push_cast; ring
        _ = (√c₂ * (4 * δ) ^ (μVar / 2)) ^ 2 := by ring
    simp only [euclidExcessContrast, Equiv.symm_apply_apply]
    dsimp only [σ_v]
    rcases le_total M_loss (√c₂ * (4 * δ) ^ (μVar / 2)) with hle | hge
    · rw [min_eq_left hle]; exact h1
    · rw [min_eq_right hge]; rw [h2'] at h2; exact h2
  have hkol := integral_absEmpiricalRademacherComplexity_image_le_max
    (pairSampleMeasure μ) hRv_nn hLv_nn hM_pos hσv_pos hσv_le hΘ_ball hΘ_mem0
    (euclidExcessContrast_embedRank (K := K) V B w X θBar hK)
    hmeas_euclid hbdd_euclid hlip_euclid hvar_euclid
  dsimp only at hkol
  have hfinrank : Module.finrank ℝ E = paramDim p₁ p₂ d₁ d₂ nCat mCat T K := by
    simp [E]
  have hcard_prod : Fintype.card (Fin n × Fin m) = n * m := by simp
  rw [hfinrank, hcard_prod] at hkol
  dsimp only at heps_rate
  obtain ⟨hrate_var, hrate_lin, hrate_lin_sqrt, hv_var, hv_lin1, hv_lin2⟩ := heps_rate
  let d : ℝ := (max (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1 : ℕ)
  let N : ℝ := ((n * m : ℕ) : ℝ)
  let L₀ : ℝ := √(weightSqSum w) * (L_V : ℝ) *
    (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √JBar * √((T : ℝ) * JBar + (K : ℝ)))
  let σ₀ : ℝ := min M_loss (√c₂ * (2 * epsSq) ^ (μVar / 2))
  let Γ_v : ℝ := 1 + Real.log ((4 * L_v * R_v + 2 * M_loss) / σ_v)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by positivity)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
  have hσ₀_pos : 0 < σ₀ := lt_min hM_pos (mul_pos (Real.sqrt_pos.mpr hc2_pos)
    (rpow_pos_of_pos (by linarith) _))
  have hL₀_nn : 0 ≤ L₀ := by dsimp only [L₀]; have := weightSqSum_nonneg w; positivity
  have h2v_ge : (1 : ℝ) ≤ (2 : ℝ) ^ v := one_le_pow₀ (by norm_num)
  have hLv_le : L_v ≤ (2 : ℝ) ^ v * L₀ := by
    have hsqrt1 : √((2 : ℝ) ^ v * JBar) = √((2 : ℝ) ^ v) * √JBar :=
      Real.sqrt_mul (by positivity) JBar
    have hsqrt2 : √((T : ℝ) * ((2 : ℝ) ^ v * JBar) + (K : ℝ)) ≤
        √((2 : ℝ) ^ v) * √((T : ℝ) * JBar + (K : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ v * (K : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg K) h2v_ge
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      nlinarith [hT0, hJBar_pos]
    have hpow_eq : √((2 : ℝ) ^ v) * √((2 : ℝ) ^ v) = (2 : ℝ) ^ v :=
      Real.mul_self_sqrt (by positivity)
    have hL₀_sub_nn : 0 ≤ √(weightSqSum w) * (L_V : ℝ) *
        (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √JBar) := by
      have := weightSqSum_nonneg w; positivity
    calc L_v = (√(weightSqSum w) * (L_V : ℝ) *
          (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √JBar)) *
          (√((2 : ℝ) ^ v) * √((T : ℝ) * ((2 : ℝ) ^ v * JBar) + (K : ℝ))) := by
          dsimp only [L_v]; rw [hsqrt1]; ring
      _ ≤ (√(weightSqSum w) * (L_V : ℝ) *
            (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) * √JBar)) *
            (√((2 : ℝ) ^ v) * (√((2 : ℝ) ^ v) * √((T : ℝ) * JBar + (K : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt2 (Real.sqrt_nonneg _)) hL₀_sub_nn
      _ = (√((2 : ℝ) ^ v) * √((2 : ℝ) ^ v)) * L₀ := by dsimp only [L₀]; ring
      _ = (2 : ℝ) ^ v * L₀ := by rw [hpow_eq]
  have hRv_le : R_v ≤ (2 : ℝ) ^ v * (2 * √JBar) := by
    have hsqrt1 : √((2 : ℝ) ^ v * JBar) ≤ (2 : ℝ) ^ v * √JBar := by
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rcases le_total (√((2 : ℝ) ^ v)) 1 with hle1 | hge1
      · exact hle1.trans h2v_ge
      · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (2 : ℝ) ^ v by positivity)]
    calc R_v = 2 * √((2 : ℝ) ^ v * JBar) := rfl
      _ ≤ 2 * ((2 : ℝ) ^ v * √JBar) := mul_le_mul_of_nonneg_left hsqrt1 (by norm_num)
      _ = (2 : ℝ) ^ v * (2 * √JBar) := by ring
  have hσ_ge : σ₀ ≤ σ_v := by
    dsimp only [σ₀, σ_v]
    refine min_le_min le_rfl ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact rpow_le_rpow (by linarith) (by linarith) (by positivity)
  have hσ_le2 : σ_v ≤ √c₂ * (4 * δ) ^ (μVar / 2) := min_le_right _ _
  have hkol' : ∫ x : (Fin n × Fin m) → PairSample n m T,
      absEmpiricalRademacherComplexity
        (euclidExcessContrast V B w X θBar '' Θ) x ∂Measure.pi (pairSampleMeasure μ) ≤
      20840 * max (σ_v * √(d * Γ_v / N)) (M_loss * (d * Γ_v / N)) := by
    refine hkol.trans_eq ?_
    dsimp only [d, Γ_v, N]
    congr 2
    ring
  have halg := entropy_scalar_algebra hd_pos hN_pos hM_pos hL₀_nn hσ₀_pos hJBar_pos hlam hc2_pos
    hμ0 hμ2 hδ_pos heps hδ_eps hδ_v hLv_nn hRv_nn hLv_le hRv_le hσv_pos hσ_ge hσv_le hσ_le2
    hrate_var hrate_lin hrate_lin_sqrt hv_var hv_lin1 hv_lin2
  exact (mul_le_mul_of_nonneg_left hkol' (by norm_num)).trans halg

/-- **Lemma 4, positive complexity shells ($u \ge 1, v \ge 1$)**:
$4 \mathbb{E}[\mathcal{R}_{uv}] \le \delta_{uv}$. -/
theorem lemma_entropy_shell {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : Kbar ≤ K)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar} (hθBar : θBar.IsNonneg)
    {μVar c₂ : ℝ} (hBvar : AssumptionBVariance (K := K) V B w μ X θBar μVar c₂)
    {lam JBar : ℝ} (hlam : 0 < lam) (hJBar_ge : max (paramSqNorm θBar) 1 ≤ JBar)
    {epsSq : ℝ} (heps : 0 < epsSq)
    (heps_rate :
      let d : ℝ := (max (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1 : ℕ)
      let N : ℝ := ((n * m : ℕ) : ℝ)
      let M_loss : ℝ := B * weightSum w
      let L₀ : ℝ := √(weightSqSum w) * (L_V : ℝ) *
        (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) *
          √JBar * √((T : ℝ) * JBar + (K : ℝ)))
      let σ₀ : ℝ := min M_loss (√c₂ * (2 * epsSq) ^ (μVar / 2))
      let Γ₀ : ℝ := 1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)
      2 * (83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d * Γ₀ / N)) ^ (1 / (1 - min 1 μVar / 2)) ≤ epsSq ∧
      2 * (83360 * M_loss * 4 * d * Γ₀ / N) ≤ epsSq ∧
      83360 * M_loss * √(4 * d * Γ₀ / N) ≤ 1 ∧
      83360 * √c₂ * 4 ^ (μVar / 2) * √(8 * d * Γ₀ / (lam * JBar * N)) ≤
        (min (epsSq / 2) (lam * JBar)) ^ ((1 - min 1 μVar) / 2) ∧
      83360 * M_loss * √(8 * d * Γ₀ / (lam * JBar * N)) ≤ 1 ∧
      83360 * M_loss * (8 * d * Γ₀ / (lam * JBar * N)) ≤ 1)
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    4 * ∫ x : (Fin n × Fin m) → PairSample n m T,
        absEmpiricalRademacherComplexity
          (euclidExcessContrast (K := K) V B w X θBar ''
            excessShell (K := K) V B w μ X θBar epsSq JBar u v) x
          ∂Measure.pi (pairSampleMeasure μ) ≤
      shellThreshold epsSq lam JBar u v := by
  have hJBar_pos : 0 < JBar := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans hJBar_ge)
  have hδ_pos := shellThreshold_pos heps hlam.le hJBar_pos.le u v
  have h2u_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (u - 1) := one_le_pow₀ (by norm_num)
  have h2v_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (v - 1) := one_le_pow₀ (by norm_num)
  have h2v_pow : (2 : ℝ) ≤ (2 : ℝ) ^ v := by
    have hv_eq : v = (v - 1) + 1 := (Nat.sub_add_cancel hv).symm
    rw [hv_eq, pow_succ]
    linarith
  have h2v_one : (1 : ℝ) ≤ (2 : ℝ) ^ v := by linarith
  have hδ_ge_eps : 2 ^ (u - 1) * epsSq ≤ shellThreshold epsSq lam JBar u v := by
    dsimp only [shellThreshold]
    have : 0 ≤ lam * ((2 : ℝ) ^ (v - 1) - 1) * JBar :=
      mul_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr h2v_ge)) hJBar_pos.le
    linarith
  let Θ₀ : Set (EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K))) :=
    insert (paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K (embedRank K θBar))
      (excessShell (K := K) V B w μ X θBar epsSq JBar u v)
  have hbound :
      4 * ∫ x : (Fin n × Fin m) → PairSample n m T,
          absEmpiricalRademacherComplexity
            (euclidExcessContrast (K := K) V B w X θBar '' Θ₀) x
            ∂Measure.pi (pairSampleMeasure μ) ≤
        shellThreshold epsSq lam JBar u v := by
    refine lemma_entropy_unified (v := v) hn hm hK hLip hV_nn hB hw hw_pos μ hX θBar hBvar hlam
      hJBar_ge (Set.mem_insert _ _) ?_ hδ_pos ?_ ?_ heps ?_ heps_rate
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy_shell
      · refine ⟨embedRank K θBar, rfl, embedRank_isNonneg K hθBar, ?_⟩
        rw [paramSqNorm_embedRank hK]
        have h1 : paramSqNorm θBar ≤ JBar := (le_max_left _ 1).trans hJBar_ge
        calc paramSqNorm θBar ≤ 1 * JBar := by linarith
          _ ≤ (2 : ℝ) ^ v * JBar := mul_le_mul_of_nonneg_right h2v_one hJBar_pos.le
      · rw [excessShell_def] at hy_shell
        rcases hy_shell with ⟨θ, hθ_mem, rfl⟩
        rw [excessShellParamSet_def] at hθ_mem
        exact ⟨θ, rfl, hθ_mem.1, hθ_mem.2.2.2.2⟩
    · intro y hy θ hθ_eq
      rcases Set.mem_insert_iff.mp hy with rfl | hy_shell
      · have hθ : θ = embedRank K θBar :=
          (paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).injective hθ_eq
        subst hθ
        have hcost : truncPopulationSurrogateCost V B w μ (latentScoreFamily X (embedRank K θBar)) =
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) := by
          simp only [truncPopulationSurrogateCost_def, populationSurrogateCost_def]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hfam : latentScoreFamily X (embedRank K θBar) i j =
              latentScoreFamily X θBar i j := by
            ext t' t
            rw [latentScoreFamily_apply, latentScoreFamily_apply, latentPairScore_embedRank hK]
          rw [hfam]
        rw [hcost, sub_self]; linarith
      · rw [excessShell_def] at hy_shell
        rcases hy_shell with ⟨θ', hθ_mem, rfl⟩
        rw [excessShellParamSet_def] at hθ_mem
        have hθ : θ = θ' := (paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).injective hθ_eq
        subst hθ
        have hu_pow : (2 : ℝ) ^ u * epsSq = 2 * ((2 : ℝ) ^ (u - 1) * epsSq) := by
          have : u = (u - 1) + 1 := (Nat.sub_add_cancel hu).symm
          conv_lhs => rw [this, pow_succ]
          ring
        linarith [hθ_mem.2.2.1]
    · intro hv2
      dsimp only [shellThreshold]
      have hv_eq : v - 1 = (v - 2) + 1 := by omega
      have hpow_sub : (2 : ℝ) ^ (v - 2) ≤ (2 : ℝ) ^ (v - 1) - 1 := by
        rw [hv_eq, pow_succ]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (v - 2) := one_le_pow₀ (by norm_num)
        linarith
      have h1 : 0 ≤ (2 : ℝ) ^ (u - 1) * epsSq := by positivity
      have h2 : lam * (2 : ℝ) ^ (v - 2) * JBar ≤ lam * ((2 : ℝ) ^ (v - 1) - 1) * JBar := by
        gcongr
      linarith
    · calc epsSq = 1 * epsSq := (one_mul _).symm
        _ ≤ 2 ^ (u - 1) * epsSq := mul_le_mul_of_nonneg_right h2u_ge heps.le
        _ ≤ shellThreshold epsSq lam JBar u v := hδ_ge_eps
        _ ≤ 2 * shellThreshold epsSq lam JBar u v := by linarith
  have hint_mono :
      ∫ x : (Fin n × Fin m) → PairSample n m T,
        absEmpiricalRademacherComplexity
          (euclidExcessContrast (K := K) V B w X θBar ''
            excessShell (K := K) V B w μ X θBar epsSq JBar u v) x
          ∂Measure.pi (pairSampleMeasure μ) ≤
      ∫ x : (Fin n × Fin m) → PairSample n m T,
        absEmpiricalRademacherComplexity
          (euclidExcessContrast (K := K) V B w X θBar '' Θ₀) x
          ∂Measure.pi (pairSampleMeasure μ) := by
    refine integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ ?_
    refine absEmpiricalRademacherComplexity_mono
      (Set.image_mono (Set.subset_insert _ _)) ⟨B * weightSum w, ?_⟩
    rintro g ⟨y, _, rfl⟩ k
    rw [euclidExcessContrast_def]
    exact abs_excessContrast_le hB.le hV_nn hw X θBar _ (x k)
  exact (mul_le_mul_of_nonneg_left hint_mono (by norm_num)).trans hbound

/-- **Lemma 4, base complexity shells ($u \ge 1, v = 0$)**:
$4 \mathbb{E}[\mathcal{R}_{u0}] \le \delta_{u0}$. -/
theorem lemma_entropy_zero_shell {n m p₁ p₂ d₁ d₂ T K Kbar : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : Kbar ≤ K)
    {V : ℝ → ℝ} {L_V : NNReal} (hLip : LipschitzWith L_V V) (hV_nn : ∀ u, 0 ≤ V u)
    {B : ℝ} (hB : 0 < B)
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    (hw_pos : 0 < weightSum w)
    (μ : Fin n → Fin m → Measure (PairObservation T))
    [∀ i j, IsProbabilityMeasure (μ i j)]
    {X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat}
    (hX : ∀ i j, (X i j).IsUnitScaled)
    {θBar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar} (hθBar : θBar.IsNonneg)
    {μVar c₂ : ℝ} (hBvar : AssumptionBVariance (K := K) V B w μ X θBar μVar c₂)
    {lam JBar : ℝ} (hlam : 0 < lam) (hJBar_ge : max (paramSqNorm θBar) 1 ≤ JBar)
    {epsSq : ℝ} (heps : 0 < epsSq)
    (heps_rate :
      let d : ℝ := (max (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) 1 : ℕ)
      let N : ℝ := ((n * m : ℕ) : ℝ)
      let M_loss : ℝ := B * weightSum w
      let L₀ : ℝ := √(weightSqSum w) * (L_V : ℝ) *
        (4 * √2 * (T : ℝ) * (p₁ + p₂ + d₁ + d₂ : ℝ) *
          √JBar * √((T : ℝ) * JBar + (K : ℝ)))
      let σ₀ : ℝ := min M_loss (√c₂ * (2 * epsSq) ^ (μVar / 2))
      let Γ₀ : ℝ := 1 + Real.log ((8 * L₀ * √JBar + 2 * M_loss) / σ₀)
      2 * (83360 * √c₂ * 4 ^ (μVar / 2) * √(4 * d * Γ₀ / N)) ^ (1 / (1 - min 1 μVar / 2)) ≤ epsSq ∧
      2 * (83360 * M_loss * 4 * d * Γ₀ / N) ≤ epsSq ∧
      83360 * M_loss * √(4 * d * Γ₀ / N) ≤ 1 ∧
      83360 * √c₂ * 4 ^ (μVar / 2) * √(8 * d * Γ₀ / (lam * JBar * N)) ≤
        (min (epsSq / 2) (lam * JBar)) ^ ((1 - min 1 μVar) / 2) ∧
      83360 * M_loss * √(8 * d * Γ₀ / (lam * JBar * N)) ≤ 1 ∧
      83360 * M_loss * (8 * d * Γ₀ / (lam * JBar * N)) ≤ 1)
    {u : ℕ} (hu : 1 ≤ u) :
    4 * ∫ x : (Fin n × Fin m) → PairSample n m T,
        absEmpiricalRademacherComplexity
          (euclidExcessContrast (K := K) V B w X θBar ''
            excessShellZero (K := K) V B w μ X θBar epsSq JBar u) x
          ∂Measure.pi (pairSampleMeasure μ) ≤
      shellZeroThreshold epsSq u := by
  have hJBar_pos : 0 < JBar := lt_of_lt_of_le zero_lt_one ((le_max_right _ 1).trans hJBar_ge)
  have hδ_pos := shellZeroThreshold_pos heps u
  let Θ₀ : Set (EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K))) :=
    insert (paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K (embedRank K θBar))
      (excessShellZero (K := K) V B w μ X θBar epsSq JBar u)
  have hbound :
      4 * ∫ x : (Fin n × Fin m) → PairSample n m T,
          absEmpiricalRademacherComplexity
            (euclidExcessContrast (K := K) V B w X θBar '' Θ₀) x
            ∂Measure.pi (pairSampleMeasure μ) ≤
        shellZeroThreshold epsSq u := by
    refine lemma_entropy_unified (v := 0) hn hm hK hLip hV_nn hB hw hw_pos μ hX θBar hBvar hlam
      hJBar_ge (Set.mem_insert _ _) ?_ hδ_pos ?_ (fun h ↦ by omega) heps ?_ heps_rate
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy_shell
      · refine ⟨embedRank K θBar, rfl, embedRank_isNonneg K hθBar, ?_⟩
        rw [paramSqNorm_embedRank hK, pow_zero, one_mul]
        exact (le_max_left _ 1).trans hJBar_ge
      · rw [excessShellZero_def] at hy_shell
        rcases hy_shell with ⟨θ, hθ_mem, rfl⟩
        rw [excessShellZeroParamSet_def] at hθ_mem
        refine ⟨θ, rfl, hθ_mem.1, ?_⟩
        rw [pow_zero, one_mul]
        exact hθ_mem.2.2.2
    · intro y hy θ hθ_eq
      rcases Set.mem_insert_iff.mp hy with rfl | hy_shell
      · have hθ : θ = embedRank K θBar :=
          (paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).injective hθ_eq
        subst hθ
        have hcost : truncPopulationSurrogateCost V B w μ (latentScoreFamily X (embedRank K θBar)) =
            truncPopulationSurrogateCost V B w μ (latentScoreFamily X θBar) := by
          simp only [truncPopulationSurrogateCost_def, populationSurrogateCost_def]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hfam : latentScoreFamily X (embedRank K θBar) i j =
              latentScoreFamily X θBar i j := by
            ext t' t
            rw [latentScoreFamily_apply, latentScoreFamily_apply, latentPairScore_embedRank hK]
          rw [hfam]
        rw [hcost, sub_self]; linarith
      · rw [excessShellZero_def] at hy_shell
        rcases hy_shell with ⟨θ', hθ_mem, rfl⟩
        rw [excessShellZeroParamSet_def] at hθ_mem
        have hθ : θ = θ' := (paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K).injective hθ_eq
        subst hθ
        have h4 : (2 : ℝ) ^ u * epsSq = 4 * shellZeroThreshold epsSq u := by
          simp only [shellZeroThreshold]
          have hpow : (2 : ℝ) ^ (u : ℤ) = (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ ((u : ℤ) - 2) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; omega
          rw [← zpow_natCast (2 : ℝ) u, hpow]
          norm_num; ring
        have hcost_le := hθ_mem.2.2.1
        linarith
    · simp only [shellZeroThreshold]
      have hpow : (2 : ℝ) ^ (-1 : ℤ) ≤ (2 : ℝ) ^ ((u : ℤ) - 2) := by
        refine zpow_le_zpow_right₀ (by norm_num) ?_
        omega
      have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((u : ℤ) - 2) := by simpa using hpow
      nlinarith
  have hint_mono :
      ∫ x : (Fin n × Fin m) → PairSample n m T,
        absEmpiricalRademacherComplexity
          (euclidExcessContrast (K := K) V B w X θBar ''
            excessShellZero (K := K) V B w μ X θBar epsSq JBar u) x
          ∂Measure.pi (pairSampleMeasure μ) ≤
      ∫ x : (Fin n × Fin m) → PairSample n m T,
        absEmpiricalRademacherComplexity
          (euclidExcessContrast (K := K) V B w X θBar '' Θ₀) x
          ∂Measure.pi (pairSampleMeasure μ) := by
    refine integral_mono Integrable.of_finite Integrable.of_finite fun x ↦ ?_
    refine absEmpiricalRademacherComplexity_mono
      (Set.image_mono (Set.subset_insert _ _)) ⟨B * weightSum w, ?_⟩
    rintro g ⟨y, _, rfl⟩ k
    rw [euclidExcessContrast_def]
    exact abs_excessContrast_le hB.le hV_nn hw X θBar _ (x k)
  exact (mul_le_mul_of_nonneg_left hint_mono (by norm_num)).trans hbound

end Papers.arxiv_2110_06116
