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
public import Papers.arxiv_2110_06116.AlgorithmBlocks

/-!
# Algorithm 1, Lemma 3 Convergence, and Finite-Stopping Sharpness Witness

This module formalizes the cyclic block coordinate descent iterates of Algorithm 1, Lemma 3
(`\label{lem:algo}` — cluster-point and zero-decrement blockwise stationarity together with
finite-tolerance termination), and a positive-tolerance sharpness counterexample from Section 3 of
Ben Dai, Xiaotong Shen, and Wei Pan, *Two-level monotonic multistage recommender systems*
(`arXiv:2110.06116v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06116.algorithm1Step`, `Papers.arxiv_2110_06116.algorithm1Iter`,
  `Papers.arxiv_2110_06116.IsStationaryPoint`,
  `Papers.arxiv_2110_06116.isStationaryPoint_iff_isBlockwiseMinimizer`
* `Papers.arxiv_2110_06116.algorithm1Iter_isNonneg`,
  `Papers.arxiv_2110_06116.antitone_empiricalRegLoss_algorithm1Iter`,
  `Papers.arxiv_2110_06116.exists_clusterPt_algorithm1Iter`,
  `Papers.arxiv_2110_06116.isStationaryPoint_of_clusterPt_algorithm1Iter`,
  `Papers.arxiv_2110_06116.isStationaryPoint_of_zero_decrement`,
  `Papers.arxiv_2110_06116.exists_algorithm1_termination`
* `Papers.arxiv_2110_06116.exists_algorithm1_pos_tol_not_exact_stationary`

## Source correspondence

Corresponds to `arXiv_sub.tex` (`arXiv:2110.06116v1`):
* Algorithm 1 and `\label{lem:algo}` (lines 432–474, 743–744) — `algorithm1Step`, `algorithm1Iter`,
  `IsStationaryPoint`, `isStationaryPoint_iff_isBlockwiseMinimizer`,
  `algorithm1Iter_isNonneg`, `antitone_empiricalRegLoss_algorithm1Iter`,
  `exists_clusterPt_algorithm1Iter`, `isStationaryPoint_of_clusterPt_algorithm1Iter`,
  `isStationaryPoint_of_zero_decrement`, `exists_algorithm1_termination`.
* Sharpness note for finite positive stopping tolerance —
  `exists_algorithm1_pos_tol_not_exact_stationary`.

## Formalization Notes

See `Papers/arxiv_2110_06116/README.md` (`## Formalization Notes`) for the finite-tolerance vs.
cluster-point stationarity clarification on Step 5 of Algorithm 1
(`exists_algorithm1_pos_tol_not_exact_stationary`).
-/

public section

namespace Papers.arxiv_2110_06116

open BigOperators Filter Matrix Set
open scoped Topology

/-! ### 1. Coercivity, Algorithm 1 Iterates, and Lemma 3 -/

private lemma bddBelow_blockEmpiricalRegLoss {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₁ lam₂ lam₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T) :
    BddBelow (blockEmpiricalRegLoss (p₁ := p₁) (p₂ := p₂) (nCat := nCat) (mCat := mCat)
      (T := T) (K := K) w lam₁ lam₂ lam₃ X Z '' Set.pi Set.univ nonnegBlockSet) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  rw [blockEmpiricalRegLoss_def, empiricalRegLoss_def, regPenalty_def]
  have hloss : 0 ≤ ((n * m : ℕ) : ℝ)⁻¹ *
      (∑ p ∈ stagePairs T, ∑ ij ∈ positiveIndexSet Z p.1,
        w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
          latentPairScore ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x)
            (X ij.1 ij.2) p.1 p.2)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp ↦
      Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hw p hp) (Optimization.hingeLoss_nonneg _))
  have hreg : 0 ≤ lam₁ * ((∑ k, ∑ c,
      ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).userMat k c ^ 2) +
      (∑ k, ∑ c, ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).itemMat k c ^ 2)) +
      lam₂ * ((∑ l, ∑ h, ∑ k,
        ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).userCat l h k ^ 2) +
        (∑ l, ∑ h, ∑ k,
          ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).itemCat l h k ^ 2)) +
      lam₃ * (∑ r, ∑ k,
        ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).stageVec r k ^ 2) := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg hlam₁.le (add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    · exact mul_nonneg hlam₂.le (add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    · exact mul_nonneg hlam₃.le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private lemma isBounded_sublevel_blockEmpiricalRegLoss {n m p₁ p₂ d₁ d₂ : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    {lam₁ lam₂ lam₃ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (x₀ : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    Bornology.IsBounded
      {x ∈ Set.pi Set.univ (nonnegBlockSet (p₁ := p₁) (p₂ := p₂) (nCat := nCat) (mCat := mCat)
          (T := T) (K := K)) |
        blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z x ≤
          blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z x₀} := by
  let lamMin : ℝ := min lam₁ (min lam₂ lam₃)
  have hlamMin : 0 < lamMin := lt_min hlam₁ (lt_min hlam₂ hlam₃)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (max 0 (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z x₀) / lamMin),
    fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  let θ := (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x
  have hcoerc : lamMin * paramSqNorm θ ≤ blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z x := by
    rw [blockEmpiricalRegLoss_def, empiricalRegLoss_def, paramSqNorm_def, regPenalty_def,
      regPenalty_def]
    have hloss : 0 ≤ ((n * m : ℕ) : ℝ)⁻¹ *
        (∑ p ∈ stagePairs T, ∑ ij ∈ positiveIndexSet Z p.1,
          w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
            latentPairScore θ (X ij.1 ij.2) p.1 p.2)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp ↦
        Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hw p hp) (Optimization.hingeLoss_nonneg _))
    have h1 : lamMin * ((∑ k, ∑ c, θ.userMat k c ^ 2) + (∑ k, ∑ c, θ.itemMat k c ^ 2)) ≤
        lam₁ * ((∑ k, ∑ c, θ.userMat k c ^ 2) + (∑ k, ∑ c, θ.itemMat k c ^ 2)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have h2 : lamMin * ((∑ l, ∑ h, ∑ k, θ.userCat l h k ^ 2) +
        (∑ l, ∑ h, ∑ k, θ.itemCat l h k ^ 2)) ≤
        lam₂ * ((∑ l, ∑ h, ∑ k, θ.userCat l h k ^ 2) +
          (∑ l, ∑ h, ∑ k, θ.itemCat l h k ^ 2)) :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have h3 : lamMin * (∑ r, ∑ k, θ.stageVec r k ^ 2) ≤
        lam₃ * (∑ r, ∑ k, θ.stageVec r k ^ 2) :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hnorm_sq : ‖x‖ ^ 2 ≤ paramSqNorm θ := by
    have hle : ‖x‖ ≤ Real.sqrt (paramSqNorm θ) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro b
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hx_eq : latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ = x :=
        (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).apply_symm_apply x
      rw [← sum_norm_sq_latentBlocksEquiv θ, hx_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ b)
    calc
      ‖x‖ ^ 2 ≤ (Real.sqrt (paramSqNorm θ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = paramSqNorm θ := Real.sq_sqrt (paramSqNorm_nonneg θ)
  have hsq_bound : ‖x‖ ^ 2 ≤ max 0 (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z x₀) / lamMin := by
    rw [le_div_iff₀ hlamMin]
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq hlamMin.le
    linarith [hx.2, le_max_right (0 : ℝ) (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z x₀)]
  calc
    ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (max 0 (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z x₀) / lamMin) :=
      Real.sqrt_le_sqrt hsq_bound

/-- One full cyclic block coordinate descent sweep of Algorithm 1 across
$(\bm{A}, \bm{a}_1, \dots, \bm{a}_{d_1}, \bm{B}, \bm{b}_1, \dots, \bm{b}_{d_2},
\bm{q}_1, \dots, \bm{q}_T)$. -/
noncomputable def algorithm1Step {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K :=
  (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm
    (Optimization.cyclicSweep nonnegBlockSet
      (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z)
      (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ))

/-- $k$-th iterate $\theta^{(k)}$ of Algorithm 1 initialized at $\theta^{(0)}$. -/
noncomputable def algorithm1Iter {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ₀ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (k : ℕ) :
    LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K :=
  (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm
    (Optimization.cyclicBCDIter nonnegBlockSet
      (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z)
      (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₀) k)

@[simp]
theorem algorithm1Iter_zero {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ₀ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀ 0 = θ₀ := by
  simp [algorithm1Iter]

@[simp]
theorem algorithm1Iter_succ {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ₀ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (k : ℕ) :
    algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀ (k + 1) =
      algorithm1Step w lam₁ lam₂ lam₃ X Z (algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀ k) := by
  simp [algorithm1Iter, algorithm1Step]

/-- Blockwise stationarity equations of Lemma 3 for $\tilde{l}_{nm}$ over
the nonnegative parameter cone $\Theta_K^+$. -/
def IsStationaryPoint {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) : Prop :=
  θ.IsNonneg ∧
    IsMinOn (fun A ↦ empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        {θ with userMat := A})
      {A | ∀ k c, 0 ≤ A k c} θ.userMat ∧
    IsMinOn (fun B ↦ empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        {θ with itemMat := B})
      {B | ∀ k c, 0 ≤ B k c} θ.itemMat ∧
    (∀ l : Fin d₁, IsMinOn
      (fun a_l ↦ empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        {θ with userCat := Function.update θ.userCat l a_l})
      {a_l | ∀ h k, 0 ≤ a_l h k} (θ.userCat l)) ∧
    (∀ l : Fin d₂, IsMinOn
      (fun b_l ↦ empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        {θ with itemCat := Function.update θ.itemCat l b_l})
      {b_l | ∀ h k, 0 ≤ b_l h k} (θ.itemCat l)) ∧
    (∀ r : Fin T, IsMinOn
      (fun q_r ↦ empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        {θ with stageVec := Function.update θ.stageVec r q_r})
      {q_r | ∀ k, 0 ≤ q_r k} (θ.stageVec r))

/-- Equivalence between `IsStationaryPoint` on `LatentFactorParams` and
`Optimization.IsBlockwiseMinimizer` on the Euclidean block product space. -/
theorem isStationaryPoint_iff_isBlockwiseMinimizer {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    IsStationaryPoint w lam₁ lam₂ lam₃ X Z θ ↔
      Optimization.IsBlockwiseMinimizer nonnegBlockSet
        (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z)
        (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ) := by
  rw [Optimization.isBlockwiseMinimizer_iff, latentBlocksEquiv_mem_pi_iff]
  refine and_congr_right fun _ ↦ ?_
  let x := latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ
  have hx_symm : (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x = θ :=
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm_apply_apply θ
  constructor
  · rintro ⟨hA, hB, ha, hb, hq⟩ b
    have hb_eq : b = (blockIndexEquiv d₁ d₂ T).symm (blockIndexEquiv d₁ d₂ T b) :=
      ((blockIndexEquiv d₁ d₂ T).symm_apply_apply b).symm
    rw [hb_eq]
    rcases blockIndexEquiv d₁ d₂ T b with ⟨⟩ | l | ⟨⟩ | l | r
    · let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inl ())
      have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inl () :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K b' = K * p₁ := by
        rw [blockDim_def, hb', blockTagDim_userMat]
      refine isMinOn_iff.mpr fun u hu ↦ ?_
      rw [mem_nonnegBlockSet_iff] at hu
      rw [blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def, Function.update_eq_self, hx_symm,
        latentBlocksEquiv_symm_update_A x b' hb' u, hx_symm]
      let A' : Matrix (Fin K) (Fin p₁) ℝ :=
        Matrix.of fun k c ↦ u ((finProdFinEquiv (k, c)).cast hdim.symm)
      have hA' : ∀ k c, 0 ≤ A' k c := fun k c ↦ hu _
      have hle := isMinOn_iff.mp hA A' hA'
      simpa [A'] using hle
    · let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inl l))
      have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inl l) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K b' = nCat l * K := by
        rw [blockDim_def, hb', blockTagDim_userCat]
      refine isMinOn_iff.mpr fun u hu ↦ ?_
      rw [mem_nonnegBlockSet_iff] at hu
      rw [blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def, Function.update_eq_self, hx_symm,
        latentBlocksEquiv_symm_update_userCat x b' l hb' u, hx_symm]
      let a' : Fin (nCat l) → Fin K → ℝ :=
        fun h k ↦ u ((finProdFinEquiv (h, k)).cast hdim.symm)
      have ha' : ∀ h k, 0 ≤ a' h k := fun h k ↦ hu _
      have hle := isMinOn_iff.mp (ha l) a' ha'
      have hθu : {θ with userCat := Function.update θ.userCat l (θ.userCat l)} = θ := by
        ext <;> simp
      rw [hθu] at hle
      simpa [a'] using hle
    · let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inl ())))
      have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inr (Sum.inl ())) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K b' = K * p₂ := by
        rw [blockDim_def, hb', blockTagDim_itemMat]
      refine isMinOn_iff.mpr fun u hu ↦ ?_
      rw [mem_nonnegBlockSet_iff] at hu
      rw [blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def, Function.update_eq_self, hx_symm,
        latentBlocksEquiv_symm_update_B x b' hb' u, hx_symm]
      let B' : Matrix (Fin K) (Fin p₂) ℝ :=
        Matrix.of fun k c ↦ u ((finProdFinEquiv (k, c)).cast hdim.symm)
      have hB' : ∀ k c, 0 ≤ B' k c := fun k c ↦ hu _
      have hle := isMinOn_iff.mp hB B' hB'
      simpa [B'] using hle
    · let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
      have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K b' = mCat l * K := by
        rw [blockDim_def, hb', blockTagDim_itemCat]
      refine isMinOn_iff.mpr fun u hu ↦ ?_
      rw [mem_nonnegBlockSet_iff] at hu
      rw [blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def, Function.update_eq_self, hx_symm,
        latentBlocksEquiv_symm_update_itemCat x b' l hb' u, hx_symm]
      let bCat' : Fin (mCat l) → Fin K → ℝ :=
        fun h k ↦ u ((finProdFinEquiv (h, k)).cast hdim.symm)
      have hbCat' : ∀ h k, 0 ≤ bCat' h k := fun h k ↦ hu _
      have hle := isMinOn_iff.mp (hb l) bCat' hbCat'
      have hθb : {θ with itemCat := Function.update θ.itemCat l (θ.itemCat l)} = θ := by
        ext <;> simp
      rw [hθb] at hle
      simpa [bCat'] using hle
    · let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))
      have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K b' = K := by
        rw [blockDim_def, hb', blockTagDim_stage]
      refine isMinOn_iff.mpr fun u hu ↦ ?_
      rw [mem_nonnegBlockSet_iff] at hu
      rw [blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def, Function.update_eq_self, hx_symm,
        latentBlocksEquiv_symm_update_stage x b' r hb' u, hx_symm]
      let q' : Fin K → ℝ := fun k ↦ u (k.cast hdim.symm)
      have hq' : ∀ k, 0 ≤ q' k := fun k ↦ hu _
      have hle := isMinOn_iff.mp (hq r) q' hq'
      have hθq : {θ with stageVec := Function.update θ.stageVec r (θ.stageVec r)} = θ := by
        ext <;> simp
      rw [hθq] at hle
      simpa [q'] using hle
  · intro hall
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine isMinOn_iff.mpr fun A' hA' ↦ ?_
      let bA := (blockIndexEquiv d₁ d₂ T).symm (Sum.inl ())
      have hbA : blockIndexEquiv d₁ d₂ T bA = Sum.inl () :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K bA = K * p₁ := by
        rw [blockDim_def, hbA, blockTagDim_userMat]
      let u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K bA :=
        WithLp.toLp 2 (fun idx ↦
          let kc := finProdFinEquiv.symm (idx.cast hdim); A' kc.1 kc.2)
      have hu : u ∈ nonnegBlockSet bA := mem_nonnegBlockSet_iff.mpr fun idx ↦
        hA' (finProdFinEquiv.symm (idx.cast hdim)).1 (finProdFinEquiv.symm (idx.cast hdim)).2
      have hle := isMinOn_iff.mp (hall bA) u hu
      rw [Function.update_eq_self, blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def,
        latentBlocksEquiv_symm_update_A x bA hbA u, hx_symm] at hle
      have hAeq : (Matrix.of fun k c ↦
          u ((finProdFinEquiv (k, c)).cast hdim.symm)) = A' := by
        ext k c
        simp [u, finProdFinEquiv.symm_apply_apply]
      simpa [hAeq] using hle
    · refine isMinOn_iff.mpr fun B' hB' ↦ ?_
      let bB := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inl ())))
      have hbB : blockIndexEquiv d₁ d₂ T bB = Sum.inr (Sum.inr (Sum.inl ())) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K bB = K * p₂ := by
        rw [blockDim_def, hbB, blockTagDim_itemMat]
      let u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K bB :=
        WithLp.toLp 2 (fun idx ↦
          let kc := finProdFinEquiv.symm (idx.cast hdim); B' kc.1 kc.2)
      have hu : u ∈ nonnegBlockSet bB := mem_nonnegBlockSet_iff.mpr fun idx ↦
        hB' (finProdFinEquiv.symm (idx.cast hdim)).1 (finProdFinEquiv.symm (idx.cast hdim)).2
      have hle := isMinOn_iff.mp (hall bB) u hu
      rw [Function.update_eq_self, blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def,
        latentBlocksEquiv_symm_update_B x bB hbB u, hx_symm] at hle
      have hBeq : (Matrix.of fun k c ↦
          u ((finProdFinEquiv (k, c)).cast hdim.symm)) = B' := by
        ext k c
        simp [u, finProdFinEquiv.symm_apply_apply]
      simpa [hBeq] using hle
    · intro l
      refine isMinOn_iff.mpr fun a' ha' ↦ ?_
      let ba := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inl l))
      have hba : blockIndexEquiv d₁ d₂ T ba = Sum.inr (Sum.inl l) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K ba = nCat l * K := by
        rw [blockDim_def, hba, blockTagDim_userCat]
      let u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K ba :=
        WithLp.toLp 2 (fun idx ↦
          let hk := finProdFinEquiv.symm (idx.cast hdim); a' hk.1 hk.2)
      have hu : u ∈ nonnegBlockSet ba := mem_nonnegBlockSet_iff.mpr fun idx ↦
        ha' (finProdFinEquiv.symm (idx.cast hdim)).1 (finProdFinEquiv.symm (idx.cast hdim)).2
      have hle := isMinOn_iff.mp (hall ba) u hu
      rw [Function.update_eq_self, blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def,
        latentBlocksEquiv_symm_update_userCat x ba l hba u, hx_symm] at hle
      have haeq : (fun h k ↦ u ((finProdFinEquiv (h, k)).cast hdim.symm)) = a' := by
        ext h k
        simp [u, finProdFinEquiv.symm_apply_apply]
      have hθu : {θ with userCat := Function.update θ.userCat l (θ.userCat l)} = θ := by
        ext <;> simp
      rw [haeq] at hle
      simpa [hθu] using hle
    · intro l
      refine isMinOn_iff.mpr fun b' hb' ↦ ?_
      let bb := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
      have hbb : blockIndexEquiv d₁ d₂ T bb = Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K bb = mCat l * K := by
        rw [blockDim_def, hbb, blockTagDim_itemCat]
      let u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K bb :=
        WithLp.toLp 2 (fun idx ↦
          let hk := finProdFinEquiv.symm (idx.cast hdim); b' hk.1 hk.2)
      have hu : u ∈ nonnegBlockSet bb := mem_nonnegBlockSet_iff.mpr fun idx ↦
        hb' (finProdFinEquiv.symm (idx.cast hdim)).1 (finProdFinEquiv.symm (idx.cast hdim)).2
      have hle := isMinOn_iff.mp (hall bb) u hu
      rw [Function.update_eq_self, blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def,
        latentBlocksEquiv_symm_update_itemCat x bb l hbb u, hx_symm] at hle
      have hbeq : (fun h k ↦ u ((finProdFinEquiv (h, k)).cast hdim.symm)) = b' := by
        ext h k
        simp [u, finProdFinEquiv.symm_apply_apply]
      have hθb : {θ with itemCat := Function.update θ.itemCat l (θ.itemCat l)} = θ := by
        ext <;> simp
      rw [hbeq] at hle
      simpa [hθb] using hle
    · intro r
      refine isMinOn_iff.mpr fun q' hq' ↦ ?_
      let bq := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))
      have hbq : blockIndexEquiv d₁ d₂ T bq = Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K bq = K := by
        rw [blockDim_def, hbq, blockTagDim_stage]
      let u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K bq :=
        WithLp.toLp 2 (fun idx ↦ q' (idx.cast hdim))
      have hu : u ∈ nonnegBlockSet bq := mem_nonnegBlockSet_iff.mpr fun idx ↦
        hq' (idx.cast hdim)
      have hle := isMinOn_iff.mp (hall bq) u hu
      rw [Function.update_eq_self, blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def,
        latentBlocksEquiv_symm_update_stage x bq r hbq u, hx_symm] at hle
      have hqeq : (fun k ↦ u (k.cast hdim.symm)) = q' := by
        ext k
        simp [u]
      have hθq : {θ with stageVec := Function.update θ.stageVec r (θ.stageVec r)} = θ := by
        ext <;> simp
      rw [hqeq] at hle
      simpa [hθq] using hle

/-- Feasibility invariance of Algorithm 1: starting from $\theta^{(0)} \in \Theta_K^+$, every
iterate $\theta^{(k)}$ remains in $\Theta_K^+$. -/
theorem algorithm1Iter_isNonneg {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    {θ₀ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K} (hθ₀ : θ₀.IsNonneg) (k : ℕ) :
    (algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀ k).IsNonneg := by
  rw [← latentBlocksEquiv_mem_pi_iff, algorithm1Iter,
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).apply_symm_apply]
  exact Set.mem_univ_pi.mp (Optimization.cyclicBCDIter_mem
    (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z)
    (Set.mem_univ_pi.mpr ((latentBlocksEquiv_mem_pi_iff θ₀).mpr hθ₀)) k)

/-- Monotone descent of $\tilde{l}_{nm}$ along the iterates of Algorithm 1. -/
theorem antitone_empiricalRegLoss_algorithm1Iter {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₁ lam₂ lam₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    {θ₀ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K} (hθ₀ : θ₀.IsNonneg) :
    Antitone (fun k ↦ empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
      (algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀ k)) := by
  have h : Antitone (fun k ↦ blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z
      (Optimization.cyclicBCDIter nonnegBlockSet
        (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z)
        (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₀) k)) :=
    Optimization.antitone_f_cyclicBCDIter
      (hasStronglyConvexBlocks_blockEmpiricalRegLoss (K := K) hw hlam₁ hlam₂ hlam₃ X Z)
      (Set.mem_univ_pi.mpr ((latentBlocksEquiv_mem_pi_iff θ₀).mpr hθ₀))
  simpa only [algorithm1Iter, blockEmpiricalRegLoss_def] using h

/-- Existence of a feasible stationary cluster point $\tilde{\theta} \in \Theta_K^+$ for
Algorithm 1 initialized at any $\theta^{(0)} \in \Theta_K^+$. -/
theorem exists_clusterPt_algorithm1Iter {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₁ lam₂ lam₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    {θ₀ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K} (hθ₀ : θ₀.IsNonneg) :
    ∃ θStar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K,
      θStar.IsNonneg ∧
      MapClusterPt θStar atTop (algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀) ∧
      IsStationaryPoint w lam₁ lam₂ lam₃ X Z θStar ∧
      empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z θStar ≤
        empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z θ₀ := by
  let hf := hasStronglyConvexBlocks_blockEmpiricalRegLoss (K := K) hw hlam₁ hlam₂ hlam₃ X Z
  let hx₀ := Set.mem_univ_pi.mpr ((latentBlocksEquiv_mem_pi_iff θ₀).mpr hθ₀)
  let hbdd := isBounded_sublevel_blockEmpiricalRegLoss hw hlam₁ hlam₂ hlam₃ X Z
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₀)
  obtain ⟨xStar, hxStar, hcl_x, hbm_x, hle_x⟩ :=
    Optimization.exists_clusterPt_isBlockwiseMinimizer_of_isBounded_sublevel hf hx₀ hbdd
  let θStar := (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm xStar
  have hxStar_eq : latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θStar = xStar :=
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).apply_symm_apply xStar
  have hθStar_nn : θStar.IsNonneg := by
    rw [← latentBlocksEquiv_mem_pi_iff, hxStar_eq]
    exact Set.mem_univ_pi.mp hxStar
  have hcl_θ : MapClusterPt θStar atTop (algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀) := by
    have h1 : MapClusterPt ((latentBlocksHomeomorph p₁ p₂ d₁ d₂ nCat mCat T K).symm xStar)
        atTop ((latentBlocksHomeomorph p₁ p₂ d₁ d₂ nCat mCat T K).symm ∘
          Optimization.cyclicBCDIter nonnegBlockSet
            (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z)
            (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₀)) :=
      hcl_x.continuousAt_comp
        (latentBlocksHomeomorph p₁ p₂ d₁ d₂ nCat mCat T K).symm.continuous.continuousAt
    rw [coe_latentBlocksHomeomorph_symm] at h1
    exact h1
  have hstat : IsStationaryPoint w lam₁ lam₂ lam₃ X Z θStar := by
    rw [isStationaryPoint_iff_isBlockwiseMinimizer, hxStar_eq]; exact hbm_x
  refine ⟨θStar, hθStar_nn, hcl_θ, hstat, ?_⟩
  simpa [blockEmpiricalRegLoss_def, θStar,
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm_apply_apply] using hle_x

/-- **Lemma 3**: every cluster point
$\tilde{\theta} = (\tilde{\bm{A}}, \tilde{\bm{a}}, \tilde{\bm{B}}, \tilde{\bm{b}}, \tilde{\bm{q}})$
of Algorithm 1 initialized in $\Theta_K^+$ satisfies all five blockwise optimality equations of
$\tilde{l}_{nm}$. -/
theorem isStationaryPoint_of_clusterPt_algorithm1Iter {n m p₁ p₂ d₁ d₂ : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    {lam₁ lam₂ lam₃ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    {θ₀ θStar : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K} (hθ₀ : θ₀.IsNonneg)
    (hcl : MapClusterPt θStar atTop (algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀)) :
    IsStationaryPoint w lam₁ lam₂ lam₃ X Z θStar := by
  let hf := hasStronglyConvexBlocks_blockEmpiricalRegLoss (K := K) hw hlam₁ hlam₂ hlam₃ X Z
  let hx₀ := Set.mem_univ_pi.mpr ((latentBlocksEquiv_mem_pi_iff θ₀).mpr hθ₀)
  have hcl_x : MapClusterPt (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θStar) atTop
      (Optimization.cyclicBCDIter nonnegBlockSet
        (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z)
        (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₀)) := by
    have h1 : MapClusterPt (latentBlocksHomeomorph p₁ p₂ d₁ d₂ nCat mCat T K θStar)
        atTop (latentBlocksHomeomorph p₁ p₂ d₁ d₂ nCat mCat T K ∘
          algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀) :=
      hcl.continuousAt_comp
        (latentBlocksHomeomorph p₁ p₂ d₁ d₂ nCat mCat T K).continuous.continuousAt
    rw [coe_latentBlocksHomeomorph] at h1
    have heq : (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K ∘
        algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀) =
        Optimization.cyclicBCDIter nonnegBlockSet (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z)
          (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₀) :=
      funext fun k ↦ by simp only [Function.comp_apply, algorithm1Iter, Equiv.apply_symm_apply]
    rwa [heq] at h1
  rw [isStationaryPoint_iff_isBlockwiseMinimizer]
  exact (Optimization.isBlockwiseMinimizer_of_mapClusterPt hf hx₀ hcl_x).2

/-- Zero-decrement characterization: if a cycle of Algorithm 1 produces zero objective decrease
($\tilde{l}_{nm}(\theta^{(k+1)}) = \tilde{l}_{nm}(\theta^{(k)})$), then $\theta^{(k)}$ is
already an exact stationary point. -/
theorem isStationaryPoint_of_zero_decrement {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₁ lam₂ lam₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    {θ₀ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K} (hθ₀ : θ₀.IsNonneg) (k : ℕ)
    (hzero : empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        (algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀ (k + 1)) =
      empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        (algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀ k)) :
    IsStationaryPoint w lam₁ lam₂ lam₃ X Z (algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀ k) := by
  let hf := hasStronglyConvexBlocks_blockEmpiricalRegLoss (K := K) hw hlam₁ hlam₂ hlam₃ X Z
  let hx₀ := Set.mem_univ_pi.mpr ((latentBlocksEquiv_mem_pi_iff θ₀).mpr hθ₀)
  rw [isStationaryPoint_iff_isBlockwiseMinimizer, algorithm1Iter,
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).apply_symm_apply]
  rw [← Optimization.f_cyclicSweep_eq_iff_isBlockwiseMinimizer hf
    (Optimization.cyclicBCDIter_mem _ hx₀ k)]
  simpa [algorithm1Iter, blockEmpiricalRegLoss_def] using hzero

/-- Finite-tolerance stopping (Step 5 of Algorithm 1): for every tolerance $\varepsilon > 0$,
Algorithm 1 achieves $\tilde{l}_{nm}(\theta^{(k)}) - \tilde{l}_{nm}(\theta^{(k+1)}) < \varepsilon$
in finitely many iterations. -/
theorem exists_algorithm1_termination {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₁ lam₂ lam₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    {θ₀ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K} (hθ₀ : θ₀.IsNonneg)
    {tol : ℝ} (htol : 0 < tol) :
    ∃ k : ℕ,
      empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
          (algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀ k) -
        empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
          (algorithm1Iter w lam₁ lam₂ lam₃ X Z θ₀ (k + 1)) < tol := by
  let hf := hasStronglyConvexBlocks_blockEmpiricalRegLoss (K := K) hw hlam₁ hlam₂ hlam₃ X Z
  let hx₀ := Set.mem_univ_pi.mpr ((latentBlocksEquiv_mem_pi_iff θ₀).mpr hθ₀)
  let hbdd := bddBelow_blockEmpiricalRegLoss (K := K) hw hlam₁ hlam₂ hlam₃ X Z
  simpa [algorithm1Iter, blockEmpiricalRegLoss_def] using
    Optimization.exists_f_sub_cyclicBCDIter_succ_lt hf hx₀ hbdd htol

/-! ### 5. Positive-Tolerance Finite-Stopping Sharpness Witness -/

private abbrev SharpCov := PairCovariates 1 1 0 0 Fin.elim0 Fin.elim0
private abbrev SharpParam := LatentFactorParams 1 1 0 0 Fin.elim0 Fin.elim0 1 1

private def sharpW : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

private lemma sharpW_nonneg : ∀ p ∈ stagePairs 1, 0 ≤ sharpW p.1 p.2 :=
  fun _ _ ↦ zero_le_one

private def sharpX : Fin 1 → Fin 1 → SharpCov :=
  fun _ _ ↦ ⟨⟨fun _ ↦ 1, fun l ↦ Fin.elim0 l⟩, ⟨fun _ ↦ 1, fun l ↦ Fin.elim0 l⟩⟩

private def sharpZ : Fin 1 → Fin 1 → PairObservation 1 :=
  fun _ _ ↦ ⟨true, fun _ ↦ true⟩

private def sharpTheta (a b q : ℝ) : SharpParam :=
  { userMat := Matrix.of fun _ _ ↦ a
    itemMat := Matrix.of fun _ _ ↦ b
    userCat := fun l ↦ Fin.elim0 l
    itemCat := fun l ↦ Fin.elim0 l
    stageVec := fun _ _ ↦ q }

private lemma sharpTheta_isNonneg {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (sharpTheta a b q).IsNonneg := by
  rw [LatentFactorParams.isNonneg_iff]
  exact ⟨fun _ _ ↦ ha, fun _ _ ↦ hb, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun _ _ ↦ hq⟩

private lemma sharpTheta_ext {θ₁ θ₂ : SharpParam}
    (hA : θ₁.userMat 0 0 = θ₂.userMat 0 0)
    (hB : θ₁.itemMat 0 0 = θ₂.itemMat 0 0)
    (hq : θ₁.stageVec 0 0 = θ₂.stageVec 0 0) : θ₁ = θ₂ := by
  ext k c
  · fin_cases k; fin_cases c; exact hA
  · fin_cases k; fin_cases c; exact hB
  · exact Fin.elim0 k
  · exact Fin.elim0 k
  · fin_cases k; fin_cases c; exact hq

private lemma sharpLoss_eval (θ : SharpParam) :
    empiricalRegLoss Optimization.hingeLoss sharpW 1 1 1 sharpX sharpZ θ =
      max 0 (1 - θ.userMat 0 0 * θ.itemMat 0 0 * (1 - θ.stageVec 0 0)) +
        θ.userMat 0 0 ^ 2 + θ.itemMat 0 0 ^ 2 + θ.stageVec 0 0 ^ 2 := by
  have hsp : stagePairs 1 = {(0, 1)} := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [stagePairs_def]
  have hpos : positiveIndexSet sharpZ 0 = {(0, 0)} := by
    ext ⟨i, j⟩
    fin_cases i; fin_cases j
    simp [positiveIndexSet_def, sharpZ, PairObservation.outcome_zero]
  rw [empiricalRegLoss_def, hsp, Finset.sum_singleton, hpos, Finset.sum_singleton,
    regPenalty_def, Optimization.hingeLoss_def, latentPairScore_eq_sum_stageFactorVec]
  simp only [Nat.cast_one, inv_one, one_mul, sharpW]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, PairObservation.outcome_succ]
  simp only [sharpZ, ↓reduceIte, one_mul, Fin.sum_univ_one, Fin.sum_univ_zero,
    userLatentVec_apply, itemLatentVec_apply, stageFactorVec_apply, sharpX, mul_one, add_zero,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, le_refl, and_self]
  ring

private def sharpB0 : Fin (1 + 0 + 1 + 0 + 1) := 0
private def sharpB1 : Fin (1 + 0 + 1 + 0 + 1) := 1
private def sharpB2 : Fin (1 + 0 + 1 + 0 + 1) := 2

private lemma sharpB0_tag : blockIndexEquiv 0 0 1 sharpB0 = Sum.inl () := by decide
private lemma sharpB1_tag : blockIndexEquiv 0 0 1 sharpB1 = Sum.inr (Sum.inr (Sum.inl ())) := by
  decide
private lemma sharpB2_tag :
    blockIndexEquiv 0 0 1 sharpB2 = Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))) := by decide

private lemma sharpB0_dim : blockDim 1 1 0 0 Fin.elim0 Fin.elim0 1 1 sharpB0 = 1 * 1 := by
  rw [blockDim_def, sharpB0_tag, blockTagDim_userMat]

private lemma sharpB1_dim : blockDim 1 1 0 0 Fin.elim0 Fin.elim0 1 1 sharpB1 = 1 * 1 := by
  rw [blockDim_def, sharpB1_tag, blockTagDim_itemMat]

private lemma sharpB2_dim : blockDim 1 1 0 0 Fin.elim0 Fin.elim0 1 1 sharpB2 = 1 := by
  rw [blockDim_def, sharpB2_tag, blockTagDim_stage]

private lemma sharp_block0_eq
    (x : ∀ b : Fin (1 + 0 + 1 + 0 + 1), LatentBlockSpace 1 1 0 0 Fin.elim0 Fin.elim0 1 1 b)
    (hx : x ∈ Set.pi Set.univ (nonnegBlockSet (p₁ := 1) (p₂ := 1)
      (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1)))
    (hxs : (latentBlocksEquiv 1 1 0 0 Fin.elim0 Fin.elim0 1 1).symm x = sharpTheta 0 1 0) :
    (latentBlocksEquiv 1 1 0 0 Fin.elim0 Fin.elim0 1 1).symm
        (Optimization.blockUpdate (nonnegBlockSet (p₁ := 1) (p₂ := 1)
            (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1))
          (blockEmpiricalRegLoss sharpW 1 1 1 sharpX sharpZ) sharpB0 x) =
      sharpTheta (1 / 2) 1 0 := by
  have hf := hasStronglyConvexBlocks_blockEmpiricalRegLoss (K := 1) sharpW_nonneg
    zero_lt_one zero_lt_one zero_lt_one sharpX sharpZ
  let u0 : LatentBlockSpace 1 1 0 0 Fin.elim0 Fin.elim0 1 1 sharpB0 :=
    WithLp.toLp 2 (fun _ ↦ 1 / 2)
  have hupd : Optimization.blockUpdate (nonnegBlockSet (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1))
      (blockEmpiricalRegLoss sharpW 1 1 1 sharpX sharpZ) sharpB0 x sharpB0 = u0 := by
    refine Optimization.blockUpdate_apply_self_eq hf hx sharpB0
      (mem_nonnegBlockSet_iff.mpr fun _ ↦ by norm_num [u0])
      (isMinOn_iff.mpr fun v hv ↦ ?_)
    rw [mem_nonnegBlockSet_iff] at hv
    have hle : 0 ≤ v ((finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))).cast sharpB0_dim.symm) := hv _
    rw [blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def,
      latentBlocksEquiv_symm_update_A (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB0 sharpB0_tag u0,
      latentBlocksEquiv_symm_update_A (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB0 sharpB0_tag v,
      hxs, sharpLoss_eval, sharpLoss_eval]
    simp only [sharpTheta, Matrix.of_apply, u0, Fin.isValue, mul_one, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    set t := v ((finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))).cast sharpB0_dim.symm)
    rcases le_total t 1 with hv1 | hv1
    · rw [max_eq_right (sub_nonneg.mpr hv1), max_eq_right (by norm_num)]
      nlinarith [sq_nonneg (t - 1 / 2)]
    · rw [max_eq_left (sub_nonpos.mpr hv1), max_eq_right (by norm_num)]
      nlinarith
  refine sharpTheta_ext ?_ ?_ ?_
  · rw [latentBlocksEquiv_symm_apply_userMat (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) _ sharpB0 sharpB0_tag 0 0,
      hupd]
    rfl
  · rw [latentBlocksEquiv_symm_apply_itemMat (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) _ sharpB1 sharpB1_tag 0 0,
      Optimization.blockUpdate_apply_ne _ _ _ _ (by decide : sharpB1 ≠ sharpB0),
      ← latentBlocksEquiv_symm_apply_itemMat (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB1 sharpB1_tag 0 0,
      hxs]
    rfl
  · rw [latentBlocksEquiv_symm_apply_stageVec (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) _ sharpB2 0 sharpB2_tag 0,
      Optimization.blockUpdate_apply_ne _ _ _ _ (by decide : sharpB2 ≠ sharpB0),
      ← latentBlocksEquiv_symm_apply_stageVec (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB2 0 sharpB2_tag 0,
      hxs]
    rfl

private lemma sharp_block1_eq
    (x : ∀ b : Fin (1 + 0 + 1 + 0 + 1), LatentBlockSpace 1 1 0 0 Fin.elim0 Fin.elim0 1 1 b)
    (hx : x ∈ Set.pi Set.univ (nonnegBlockSet (p₁ := 1) (p₂ := 1)
      (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1)))
    (hxs : (latentBlocksEquiv 1 1 0 0 Fin.elim0 Fin.elim0 1 1).symm x =
      sharpTheta (1 / 2) 1 0) :
    (latentBlocksEquiv 1 1 0 0 Fin.elim0 Fin.elim0 1 1).symm
        (Optimization.blockUpdate (nonnegBlockSet (p₁ := 1) (p₂ := 1)
            (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1))
          (blockEmpiricalRegLoss sharpW 1 1 1 sharpX sharpZ) sharpB1 x) =
      sharpTheta (1 / 2) (1 / 4) 0 := by
  have hf := hasStronglyConvexBlocks_blockEmpiricalRegLoss (K := 1) sharpW_nonneg
    zero_lt_one zero_lt_one zero_lt_one sharpX sharpZ
  let u1 : LatentBlockSpace 1 1 0 0 Fin.elim0 Fin.elim0 1 1 sharpB1 :=
    WithLp.toLp 2 (fun _ ↦ 1 / 4)
  have hupd : Optimization.blockUpdate (nonnegBlockSet (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1))
      (blockEmpiricalRegLoss sharpW 1 1 1 sharpX sharpZ) sharpB1 x sharpB1 = u1 := by
    refine Optimization.blockUpdate_apply_self_eq hf hx sharpB1
      (mem_nonnegBlockSet_iff.mpr fun _ ↦ by norm_num [u1])
      (isMinOn_iff.mpr fun v hv ↦ ?_)
    rw [mem_nonnegBlockSet_iff] at hv
    have hle : 0 ≤ v ((finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))).cast sharpB1_dim.symm) := hv _
    rw [blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def,
      latentBlocksEquiv_symm_update_B (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB1 sharpB1_tag u1,
      latentBlocksEquiv_symm_update_B (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB1 sharpB1_tag v,
      hxs, sharpLoss_eval, sharpLoss_eval]
    simp only [sharpTheta, Matrix.of_apply, u1, Fin.isValue,
      sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    set t := v ((finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))).cast sharpB1_dim.symm)
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 * (1 / 4))]
    rcases le_total t 2 with hv2 | hv2
    · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 1 / 2 * t)]
      nlinarith [sq_nonneg (t - 1 / 4)]
    · rw [max_eq_left (by linarith : 1 - 1 / 2 * t ≤ (0 : ℝ))]
      nlinarith
  refine sharpTheta_ext ?_ ?_ ?_
  · rw [latentBlocksEquiv_symm_apply_userMat (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) _ sharpB0 sharpB0_tag 0 0,
      Optimization.blockUpdate_apply_ne _ _ _ _ (by decide : sharpB0 ≠ sharpB1),
      ← latentBlocksEquiv_symm_apply_userMat (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB0 sharpB0_tag 0 0,
      hxs]
    rfl
  · rw [latentBlocksEquiv_symm_apply_itemMat (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) _ sharpB1 sharpB1_tag 0 0,
      hupd]
    rfl
  · rw [latentBlocksEquiv_symm_apply_stageVec (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) _ sharpB2 0 sharpB2_tag 0,
      Optimization.blockUpdate_apply_ne _ _ _ _ (by decide : sharpB2 ≠ sharpB1),
      ← latentBlocksEquiv_symm_apply_stageVec (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB2 0 sharpB2_tag 0,
      hxs]
    rfl

private lemma sharp_block2_eq
    (x : ∀ b : Fin (1 + 0 + 1 + 0 + 1), LatentBlockSpace 1 1 0 0 Fin.elim0 Fin.elim0 1 1 b)
    (hx : x ∈ Set.pi Set.univ (nonnegBlockSet (p₁ := 1) (p₂ := 1)
      (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1)))
    (hxs : (latentBlocksEquiv 1 1 0 0 Fin.elim0 Fin.elim0 1 1).symm x =
      sharpTheta (1 / 2) (1 / 4) 0) :
    (latentBlocksEquiv 1 1 0 0 Fin.elim0 Fin.elim0 1 1).symm
        (Optimization.blockUpdate (nonnegBlockSet (p₁ := 1) (p₂ := 1)
            (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1))
          (blockEmpiricalRegLoss sharpW 1 1 1 sharpX sharpZ) sharpB2 x) =
      sharpTheta (1 / 2) (1 / 4) 0 := by
  have hf := hasStronglyConvexBlocks_blockEmpiricalRegLoss (K := 1) sharpW_nonneg
    zero_lt_one zero_lt_one zero_lt_one sharpX sharpZ
  let u2 : LatentBlockSpace 1 1 0 0 Fin.elim0 Fin.elim0 1 1 sharpB2 := 0
  have hupd : Optimization.blockUpdate (nonnegBlockSet (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1))
      (blockEmpiricalRegLoss sharpW 1 1 1 sharpX sharpZ) sharpB2 x sharpB2 = u2 := by
    refine Optimization.blockUpdate_apply_self_eq hf hx sharpB2
      (mem_nonnegBlockSet_iff.mpr fun _ ↦ le_rfl)
      (isMinOn_iff.mpr fun v hv ↦ ?_)
    rw [mem_nonnegBlockSet_iff] at hv
    have hle : 0 ≤ v ((0 : Fin 1).cast sharpB2_dim.symm) := hv _
    rw [blockEmpiricalRegLoss_def, blockEmpiricalRegLoss_def,
      latentBlocksEquiv_symm_update_stage (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB2 0 sharpB2_tag u2,
      latentBlocksEquiv_symm_update_stage (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB2 0 sharpB2_tag v,
      hxs, sharpLoss_eval, sharpLoss_eval]
    simp only [sharpTheta, Matrix.of_apply, Function.update_self, PiLp.zero_apply, u2, sub_zero,
      mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    set t := v ((0 : Fin 1).cast sharpB2_dim.symm)
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 * (1 / 4))]
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - 1 / 2 * (1 / 4) * (1 - t))]
    nlinarith [sq_nonneg t]
  refine sharpTheta_ext ?_ ?_ ?_
  · rw [latentBlocksEquiv_symm_apply_userMat (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) _ sharpB0 sharpB0_tag 0 0,
      Optimization.blockUpdate_apply_ne _ _ _ _ (by decide : sharpB0 ≠ sharpB2),
      ← latentBlocksEquiv_symm_apply_userMat (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB0 sharpB0_tag 0 0,
      hxs]
  · rw [latentBlocksEquiv_symm_apply_itemMat (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) _ sharpB1 sharpB1_tag 0 0,
      Optimization.blockUpdate_apply_ne _ _ _ _ (by decide : sharpB1 ≠ sharpB2),
      ← latentBlocksEquiv_symm_apply_itemMat (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) x sharpB1 sharpB1_tag 0 0,
      hxs]
  · rw [latentBlocksEquiv_symm_apply_stageVec (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1) _ sharpB2 0 sharpB2_tag 0,
      hupd]
    rfl

private lemma sharp_iter1_eq :
    algorithm1Iter sharpW 1 1 1 sharpX sharpZ (sharpTheta 0 1 0) 1 =
      sharpTheta (1 / 2) (1 / 4) 0 := by
  let x0 : ∀ b : Fin (1 + 0 + 1 + 0 + 1), LatentBlockSpace 1 1 0 0 Fin.elim0 Fin.elim0 1 1 b :=
    latentBlocksEquiv 1 1 0 0 Fin.elim0 Fin.elim0 1 1 (sharpTheta 0 1 0)
  let x1 : ∀ b : Fin (1 + 0 + 1 + 0 + 1), LatentBlockSpace 1 1 0 0 Fin.elim0 Fin.elim0 1 1 b :=
    Optimization.blockUpdate (nonnegBlockSet (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1))
      (blockEmpiricalRegLoss sharpW 1 1 1 sharpX sharpZ) sharpB0 x0
  let x2 : ∀ b : Fin (1 + 0 + 1 + 0 + 1), LatentBlockSpace 1 1 0 0 Fin.elim0 Fin.elim0 1 1 b :=
    Optimization.blockUpdate (nonnegBlockSet (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
        (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1))
      (blockEmpiricalRegLoss sharpW 1 1 1 sharpX sharpZ) sharpB1 x1
  have hx0_mem : x0 ∈ Set.pi Set.univ (nonnegBlockSet (p₁ := 1) (p₂ := 1)
      (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1)) := Set.mem_univ_pi.mpr
    ((latentBlocksEquiv_mem_pi_iff _).mpr (sharpTheta_isNonneg le_rfl zero_le_one le_rfl))
  have hx1_mem : x1 ∈ Set.pi Set.univ (nonnegBlockSet (p₁ := 1) (p₂ := 1)
      (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1)) :=
    Optimization.blockUpdate_mem _ sharpB0 hx0_mem
  have hx2_mem : x2 ∈ Set.pi Set.univ (nonnegBlockSet (p₁ := 1) (p₂ := 1)
      (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1)) :=
    Optimization.blockUpdate_mem _ sharpB1 hx1_mem
  have h1s := sharp_block0_eq x0 hx0_mem
    ((latentBlocksEquiv 1 1 0 0 Fin.elim0 Fin.elim0 1 1).symm_apply_apply _)
  have h2s := sharp_block1_eq x1 hx1_mem h1s
  have h3s := sharp_block2_eq x2 hx2_mem h2s
  let C : ∀ b : Fin (1 + 0 + 1 + 0 + 1),
      Set (LatentBlockSpace 1 1 0 0 Fin.elim0 Fin.elim0 1 1 b) :=
    nonnegBlockSet (p₁ := 1) (p₂ := 1) (d₁ := 0) (d₂ := 0)
      (nCat := Fin.elim0) (mCat := Fin.elim0) (T := 1) (K := 1)
  let L : (∀ b : Fin (1 + 0 + 1 + 0 + 1),
      LatentBlockSpace 1 1 0 0 Fin.elim0 Fin.elim0 1 1 b) → ℝ :=
    blockEmpiricalRegLoss sharpW 1 1 1 sharpX sharpZ
  have hs1 : Optimization.cyclicPartialSweep C L x0 (0 + 1) = x1 := by
    rw [Optimization.cyclicPartialSweep_succ C L x0 (by omega),
      Optimization.cyclicPartialSweep_zero]
    rfl
  have hs2 : Optimization.cyclicPartialSweep C L x0 (1 + 1) = x2 := by
    rw [Optimization.cyclicPartialSweep_succ C L x0 (by omega), hs1]
    rfl
  have hiter_eq : Optimization.cyclicBCDIter C L x0 1 =
      Optimization.blockUpdate C L sharpB2 x2 := by
    calc Optimization.cyclicBCDIter C L x0 1
        = Optimization.cyclicSweep C L (Optimization.cyclicBCDIter C L x0 0) :=
          Optimization.cyclicBCDIter_succ C L x0 0
      _ = Optimization.cyclicPartialSweep C L x0 (2 + 1) := rfl
      _ = Optimization.blockUpdate C L ⟨2, by omega⟩ (Optimization.cyclicPartialSweep C L x0 2) :=
          Optimization.cyclicPartialSweep_succ C L x0 (by omega)
      _ = Optimization.blockUpdate C L sharpB2 x2 := by rw [hs2]; rfl
  rw [algorithm1Iter, show latentBlocksEquiv 1 1 0 0 Fin.elim0 Fin.elim0 1 1 (sharpTheta 0 1 0) =
    x0 from rfl, hiter_eq]
  exact h3s

/-- **Finite-stopping sharpness witness**: on a single-user, single-item, single-stage rank-$1$
instance ($n = m = T = K = p_1 = p_2 = 1$, $d_1 = d_2 = 0$, $\lambda_1 = \lambda_2 = \lambda_3 = 1$,
$w_{01} = 1$, $u = 1$, $v = 1$, $y^1 = 1$), initializing Algorithm 1 at
$(A^{(0)}, B^{(0)}, q^{(0)}) = (0, 1, 0) \in \Theta_1^+$ yields
$(A^{(1)}, B^{(1)}, q^{(1)}) = (1/2, 1/4, 0)$ after one full cycle, satisfying the Step 5
stopping criterion $\tilde{l}_{1,1}(\theta^{(1)}) - \tilde{l}_{1,1}(\theta^{(2)}) < 1/4$ at
$k = 1$, yet $\theta^{(1)}$ is not a stationary point because $B$ changed after $A$ was updated. -/
theorem exists_algorithm1_pos_tol_not_exact_stationary :
    ∃ (w : Fin 2 → Fin 2 → ℝ)
      (X : Fin 1 → Fin 1 → PairCovariates 1 1 0 0 Fin.elim0 Fin.elim0)
      (Z : Fin 1 → Fin 1 → PairObservation 1)
      (θ₀ : LatentFactorParams 1 1 0 0 Fin.elim0 Fin.elim0 1 1),
      (∀ p ∈ stagePairs 1, 0 ≤ w p.1 p.2) ∧
      θ₀.IsNonneg ∧
      empiricalRegLoss Optimization.hingeLoss w 1 1 1 X Z
          (algorithm1Iter w 1 1 1 X Z θ₀ 1) -
        empiricalRegLoss Optimization.hingeLoss w 1 1 1 X Z
          (algorithm1Iter w 1 1 1 X Z θ₀ 2) < 1 / 4 ∧
      ¬ IsStationaryPoint w 1 1 1 X Z (algorithm1Iter w 1 1 1 X Z θ₀ 1) := by
  have hθ₀ : (sharpTheta 0 1 0).IsNonneg := sharpTheta_isNonneg le_rfl zero_le_one le_rfl
  have hval1 : empiricalRegLoss Optimization.hingeLoss sharpW 1 1 1 sharpX sharpZ
      (algorithm1Iter sharpW 1 1 1 sharpX sharpZ (sharpTheta 0 1 0) 1) = 19 / 16 := by
    rw [sharp_iter1_eq, sharpLoss_eval]
    simp only [sharpTheta, Matrix.of_apply, sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [max_eq_right (by norm_num)]
    norm_num
  have hval2_ge : 1 ≤ empiricalRegLoss Optimization.hingeLoss sharpW 1 1 1 sharpX sharpZ
      (algorithm1Iter sharpW 1 1 1 sharpX sharpZ (sharpTheta 0 1 0) 2) := by
    have hnn := algorithm1Iter_isNonneg sharpW 1 1 1 sharpX sharpZ hθ₀ 2
    obtain ⟨hA2, hB2, _, _, hq2⟩ := (LatentFactorParams.isNonneg_iff.mp hnn)
    rw [sharpLoss_eval]
    set A2 := (algorithm1Iter sharpW 1 1 1 sharpX sharpZ (sharpTheta 0 1 0) 2).userMat 0 0
    set B2 := (algorithm1Iter sharpW 1 1 1 sharpX sharpZ (sharpTheta 0 1 0) 2).itemMat 0 0
    set q2 := (algorithm1Iter sharpW 1 1 1 sharpX sharpZ (sharpTheta 0 1 0) 2).stageVec 0 0
    have hA2_nn : 0 ≤ A2 := hA2 0 0
    have hB2_nn : 0 ≤ B2 := hB2 0 0
    have hq2_nn : 0 ≤ q2 := hq2 0 0
    rcases le_total 1 q2 with hq1 | hq1
    · have hmax : 0 ≤ max 0 (1 - A2 * B2 * (1 - q2)) := le_max_left _ _
      nlinarith [sq_nonneg A2, sq_nonneg B2]
    · have hprod : A2 * B2 * (1 - q2) ≤ A2 * B2 :=
        mul_le_of_le_one_right (mul_nonneg hA2_nn hB2_nn) (by linarith)
      have hmax : 1 - A2 * B2 * (1 - q2) ≤ max 0 (1 - A2 * B2 * (1 - q2)) := le_max_right _ _
      nlinarith [sq_nonneg (A2 - B2), sq_nonneg q2]
  refine ⟨sharpW, sharpX, sharpZ, sharpTheta 0 1 0, sharpW_nonneg, hθ₀, by linarith,
    fun hstat ↦ ?_⟩
  let A_cand : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / 8
  have hle := isMinOn_iff.mp hstat.2.1 A_cand (fun _ _ ↦ by norm_num [A_cand])
  rw [hval1, sharp_iter1_eq, sharpLoss_eval] at hle
  simp only [sharpTheta, A_cand, Matrix.of_apply, sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hle
  rw [max_eq_right (by norm_num)] at hle
  norm_num at hle

end Papers.arxiv_2110_06116
