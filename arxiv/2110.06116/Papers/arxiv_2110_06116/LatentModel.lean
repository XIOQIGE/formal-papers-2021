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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2110_06116.Defs

/-!
# Nonnegative Additive Latent Factor Model and Parameter Space

This module formalizes the nonnegative additive latent factor parameterization, regularized
multistage large-margin empirical objective, isometric Euclidean parameter vectorization of
dimension $(\Lambda + T) K$, and latent-rank zero-padding from Sections 2.2 and 4 of Ben Dai,
Xiaotong Shen, and Wei Pan, *Two-level monotonic multistage recommender systems*
(`arXiv:2110.06116v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06116.LatentFactorParams`,
  `Papers.arxiv_2110_06116.LatentFactorParams.IsNonneg`
* `Papers.arxiv_2110_06116.userLatentVec`, `Papers.arxiv_2110_06116.itemLatentVec`,
  `Papers.arxiv_2110_06116.stageFactorVec`, `Papers.arxiv_2110_06116.latentPairScore`,
  `Papers.arxiv_2110_06116.latentScoreFamily`
* `Papers.arxiv_2110_06116.regPenalty`, `Papers.arxiv_2110_06116.paramSqNorm`,
  `Papers.arxiv_2110_06116.empiricalRegLoss`
* `Papers.arxiv_2110_06116.featureDim`, `Papers.arxiv_2110_06116.paramDim`,
  `Papers.arxiv_2110_06116.paramEuclideanEquiv`, `Papers.arxiv_2110_06116.embedRank`

## Source correspondence

Corresponds to `arXiv_sub.tex` (`arXiv:2110.06116v1`):
* `\label{eqn:decision_function}` (lines 290–296) — `LatentFactorParams`, `userLatentVec`,
  `itemLatentVec`, `stageFactorVec`, `latentPairScore`.
* `\label{model}` (lines 315–328, 519) — `regPenalty`, `paramSqNorm`, `empiricalRegLoss`,
  `featureDim`, `paramDim`, `paramEuclideanEquiv`, `embedRank`.

## Formalization Notes

None in this module (see `Papers/arxiv_2110_06116/README.md`).
-/

public section

namespace Papers.arxiv_2110_06116

open BigOperators Matrix

/-! ### 1. Nonnegative Additive Latent Factor Parameterization -/

/-- Parameters $(\bm{A}, \bm{B}, \bm{a}, \bm{b}, \bm{q})$ of the rank-$K$ additive latent factor
model across $T$ stages. -/
@[ext]
structure LatentFactorParams (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) where
  /-- User numerical feature matrix $\bm{A} \in \mathbb{R}^{K \times p_1}$. -/
  userMat : Matrix (Fin K) (Fin p₁) ℝ
  /-- Item numerical feature matrix $\bm{B} \in \mathbb{R}^{K \times p_2}$. -/
  itemMat : Matrix (Fin K) (Fin p₂) ℝ
  /-- User categorical latent factors $\bm{a}_{lh} \in \mathbb{R}^K$. -/
  userCat : ∀ l : Fin d₁, Fin (nCat l) → Fin K → ℝ
  /-- Item categorical latent factors $\bm{b}_{lh} \in \mathbb{R}^K$. -/
  itemCat : ∀ l : Fin d₂, Fin (mCat l) → Fin K → ℝ
  /-- Stagewise latent factors $\bm{q}_r \in \mathbb{R}^K$ for $r = 1, \dots, T$. -/
  stageVec : Fin T → Fin K → ℝ

/-- Coordinatewise nonnegativity constraint defining the candidate parameter cone $\Theta_K^+$. -/
def LatentFactorParams.IsNonneg {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) : Prop :=
  (∀ k c, 0 ≤ θ.userMat k c) ∧
    (∀ k c, 0 ≤ θ.itemMat k c) ∧
    (∀ l h k, 0 ≤ θ.userCat l h k) ∧
    (∀ l h k, 0 ≤ θ.itemCat l h k) ∧
    (∀ r k, 0 ≤ θ.stageVec r k)

@[simp]
theorem LatentFactorParams.isNonneg_iff {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K} :
    θ.IsNonneg ↔ (∀ k c, 0 ≤ θ.userMat k c) ∧ (∀ k c, 0 ≤ θ.itemMat k c) ∧
      (∀ l h k, 0 ≤ θ.userCat l h k) ∧ (∀ l h k, 0 ≤ θ.itemCat l h k) ∧
      (∀ r k, 0 ≤ θ.stageVec r k) := by rfl

/-- Zero latent-factor parameter configuration. -/
instance instZeroLatentFactorParams {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} : Zero (LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :=
  ⟨⟨0, 0, 0, 0, 0⟩⟩

@[simp]
theorem LatentFactorParams.zero_userMat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} : (0 : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K).userMat = 0 := by rfl

@[simp]
theorem LatentFactorParams.zero_itemMat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} : (0 : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K).itemMat = 0 := by rfl

@[simp]
theorem LatentFactorParams.zero_userCat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} : (0 : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K).userCat = 0 := by rfl

@[simp]
theorem LatentFactorParams.zero_itemCat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} : (0 : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K).itemCat = 0 := by rfl

@[simp]
theorem LatentFactorParams.zero_stageVec {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} : (0 : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K).stageVec = 0 := by rfl

theorem LatentFactorParams.isNonneg_zero {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} :
    (0 : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K).IsNonneg := by
  exact ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl⟩

/-- User latent factor representation
$a(\bm{u}_i, \bm{s}_i) = \bm{A} \bm{u}_i + \sum_{l=1}^{d_1} \bm{a}_{l s_{il}} \in \mathbb{R}^K$. -/
def userLatentVec {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (u : UserCovariates p₁ d₁ nCat) : Fin K → ℝ :=
  θ.userMat *ᵥ u.num + ∑ l : Fin d₁, θ.userCat l (u.cat l)

lemma userLatentVec_def {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (u : UserCovariates p₁ d₁ nCat) :
    userLatentVec θ u = θ.userMat *ᵥ u.num + ∑ l : Fin d₁, θ.userCat l (u.cat l) := by rfl

@[simp]
theorem userLatentVec_apply {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (u : UserCovariates p₁ d₁ nCat) (k : Fin K) :
    userLatentVec θ u k =
      ∑ c : Fin p₁, θ.userMat k c * u.num c + ∑ l : Fin d₁, θ.userCat l (u.cat l) k := by
  simp [userLatentVec, mulVec, dotProduct]

/-- Item latent factor representation
$b(\bm{v}_j, \bm{o}_j) = \bm{B} \bm{v}_j + \sum_{l=1}^{d_2} \bm{b}_{l o_{jl}} \in \mathbb{R}^K$. -/
def itemLatentVec {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (v : ItemCovariates p₂ d₂ mCat) : Fin K → ℝ :=
  θ.itemMat *ᵥ v.num + ∑ l : Fin d₂, θ.itemCat l (v.cat l)

lemma itemLatentVec_def {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (v : ItemCovariates p₂ d₂ mCat) :
    itemLatentVec θ v = θ.itemMat *ᵥ v.num + ∑ l : Fin d₂, θ.itemCat l (v.cat l) := by rfl

@[simp]
theorem itemLatentVec_apply {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (v : ItemCovariates p₂ d₂ mCat) (k : Fin K) :
    itemLatentVec θ v k =
      ∑ c : Fin p₂, θ.itemMat k c * v.num c + ∑ l : Fin d₂, θ.itemCat l (v.cat l) k := by
  simp [itemLatentVec, mulVec, dotProduct]

/-- Cumulative stage weight vector $\bm{q}_{t't} = \bm{1}_K - \sum_{r=t'+1}^t \bm{q}_r$. -/
def stageFactorVec {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (t' t : Fin (T + 1)) : Fin K → ℝ :=
  fun k ↦ 1 - ∑ r : Fin T, if t' ≤ r.castSucc ∧ r.succ ≤ t then θ.stageVec r k else 0

@[simp]
theorem stageFactorVec_apply {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (t' t : Fin (T + 1)) (k : Fin K) :
    stageFactorVec θ t' t k =
      1 - ∑ r : Fin T, if t' ≤ r.castSucc ∧ r.succ ≤ t then θ.stageVec r k else 0 := by rfl

/-- Stagewise nonnegative increment components
$h^0_{ij} = a^\top b$ and $h^r_{ij} = (a \circ b)^\top \bm{q}_r$ of the latent factor model. -/
def latentStageIncrements {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) : Fin (T + 1) → ℝ :=
  Fin.cases
    (∑ k : Fin K, userLatentVec θ x.user k * itemLatentVec θ x.item k)
    (fun r ↦ ∑ k : Fin K, (userLatentVec θ x.user k * itemLatentVec θ x.item k) * θ.stageVec r k)

/-- Nonnegative additive latent-factor decision function
$f^{t't}_{ij}(\bm{x}_{ij}) = a(\bm{u}_i, \bm{s}_i)^\top b(\bm{v}_j, \bm{o}_j) -
\sum_{r=t'+1}^t (a(\bm{u}_i, \bm{s}_i) \circ b(\bm{v}_j, \bm{o}_j))^\top \bm{q}_r$. -/
def latentPairScore {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1)) : ℝ :=
  additiveScore (latentStageIncrements θ x) t' t

lemma latentPairScore_def {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1)) :
    latentPairScore θ x t' t = additiveScore (latentStageIncrements θ x) t' t := by rfl

/-- Equivalent Hadamard-inner-product representation
$f^{t't}_{ij}(\bm{x}_{ij}) = (a(\bm{u}_i, \bm{s}_i) \circ b(\bm{v}_j, \bm{o}_j))^\top
\bm{q}_{t't}$. -/
theorem latentPairScore_eq_sum_stageFactorVec {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1)) :
    latentPairScore θ x t' t =
      ∑ k : Fin K,
        (userLatentVec θ x.user k * itemLatentVec θ x.item k) * stageFactorVec θ t' t k := by
  simp only [latentPairScore, additiveScore_def, latentStageIncrements, Fin.cases_zero,
    Fin.cases_succ, stageFactorVec_apply, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  have hite : ∀ r : Fin T,
      (if t' ≤ r.castSucc ∧ r.succ ≤ t then
        ∑ k : Fin K, userLatentVec θ x.user k * itemLatentVec θ x.item k * θ.stageVec r k
      else 0) =
      ∑ k : Fin K,
        if t' ≤ r.castSucc ∧ r.succ ≤ t then
          userLatentVec θ x.user k * itemLatentVec θ x.item k * θ.stageVec r k
        else 0 := fun r ↦ by
    by_cases hr : t' ≤ r.castSucc ∧ r.succ ≤ t <;> simp [hr]
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : t' ≤ r.castSucc ∧ r.succ ≤ t <;> simp [hr]

/-- Under unit-scaled covariates and nonnegative latent parameters, all stagewise increments
$h^r_{ij}(\bm{x}_{ij})$ ($0 \le r \le T$) are nonnegative. -/
theorem latentStageIncrements_nonneg {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} {θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K} (hθ : θ.IsNonneg)
    {x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat} (hx : x.IsUnitScaled) (r : Fin (T + 1)) :
    0 ≤ latentStageIncrements θ x r := by
  obtain ⟨hA, hB, ha, hb, hq⟩ := hθ
  obtain ⟨hx_u, hx_v⟩ := PairCovariates.isUnitScaled_iff.mp hx
  have hu_nn : ∀ k, 0 ≤ userLatentVec θ x.user k := fun k ↦ by
    rw [userLatentVec_apply]
    exact add_nonneg
      (Finset.sum_nonneg fun c _ ↦
        mul_nonneg (hA k c) (UserCovariates.isUnitScaled_iff.mp hx_u c).1)
      (Finset.sum_nonneg fun l _ ↦ ha l (x.user.cat l) k)
  have hv_nn : ∀ k, 0 ≤ itemLatentVec θ x.item k := fun k ↦ by
    rw [itemLatentVec_apply]
    exact add_nonneg
      (Finset.sum_nonneg fun c _ ↦
        mul_nonneg (hB k c) (ItemCovariates.isUnitScaled_iff.mp hx_v c).1)
      (Finset.sum_nonneg fun l _ ↦ hb l (x.item.cat l) k)
  refine Fin.cases ?_ (fun r' ↦ ?_) r
  · simp only [latentStageIncrements, Fin.cases_zero]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hu_nn k) (hv_nn k)
  · simp only [latentStageIncrements, Fin.cases_succ]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hu_nn k) (hv_nn k)) (hq r' k)

/-- Matrix-field score family $\bff_\theta = (f^{t't}_{ij}(\bm{x}_{ij}))$ induced across $n$ users
and $m$ items by $\theta$ and covariate array $X$. -/
def latentScoreFamily {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    Fin n → Fin m → Fin (T + 1) → Fin (T + 1) → ℝ :=
  fun i j t' t ↦ latentPairScore θ (X i j) t' t

@[simp]
theorem latentScoreFamily_apply {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (i : Fin n) (j : Fin m)
    (t' t : Fin (T + 1)) :
    latentScoreFamily X θ i j t' t = latentPairScore θ (X i j) t' t := by rfl

/-! ### 2. Regularizers and Empirical Objective -/

/-- Regularization penalty $J_\lambda(\theta) = \lambda_1 (\|\bm{A}\|_F^2 + \|\bm{B}\|_F^2) +
\lambda_2 (\|\bm{a}\|_2^2 + \|\bm{b}\|_2^2) + \lambda_3 \|\bm{q}\|_2^2$. -/
def regPenalty {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (lam₁ lam₂ lam₃ : ℝ) (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) : ℝ :=
  lam₁ * ((∑ k, ∑ c, θ.userMat k c ^ 2) + (∑ k, ∑ c, θ.itemMat k c ^ 2)) +
    lam₂ * ((∑ l, ∑ h, ∑ k, θ.userCat l h k ^ 2) + (∑ l, ∑ h, ∑ k, θ.itemCat l h k ^ 2)) +
    lam₃ * (∑ r, ∑ k, θ.stageVec r k ^ 2)

lemma regPenalty_def {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (lam₁ lam₂ lam₃ : ℝ) (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    regPenalty lam₁ lam₂ lam₃ θ =
      lam₁ * ((∑ k, ∑ c, θ.userMat k c ^ 2) + (∑ k, ∑ c, θ.itemMat k c ^ 2)) +
        lam₂ * ((∑ l, ∑ h, ∑ k, θ.userCat l h k ^ 2) + (∑ l, ∑ h, ∑ k, θ.itemCat l h k ^ 2)) +
        lam₃ * (∑ r, ∑ k, θ.stageVec r k ^ 2) := by rfl

/-- Unweighted squared Euclidean norm $J(\theta) = \|\bm{A}\|_F^2 + \|\bm{B}\|_F^2 +
\|\bm{a}\|_2^2 + \|\bm{b}\|_2^2 + \|\bm{q}\|_2^2$ of all model parameters. -/
def paramSqNorm {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) : ℝ :=
  regPenalty 1 1 1 θ

lemma paramSqNorm_def {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    paramSqNorm θ = regPenalty 1 1 1 θ := by rfl

@[simp]
theorem regPenalty_same {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (lam : ℝ) (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    regPenalty lam lam lam θ = lam * paramSqNorm θ := by
  simp only [paramSqNorm, regPenalty]
  ring

theorem paramSqNorm_nonneg {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) : 0 ≤ paramSqNorm θ := by
  simp only [paramSqNorm, regPenalty, one_mul]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _)
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem paramSqNorm_zero {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ} :
    paramSqNorm (0 : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) = 0 := by
  simp [paramSqNorm, regPenalty]

/-- Empirical regularized multistage large-margin objective
$\tilde{l}_{nm}(\theta) = (nm)^{-1} \sum_{0 \le t' < t \le T} \sum_{(i, j) \in \Omega_{t'}}
w_{t't} V(y^t_{ij} f^{t't}_{ij}(\bm{x}_{ij})) + J_\lambda(\theta)$. -/
noncomputable def empiricalRegLoss {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (V : ℝ → ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) : ℝ :=
  ((n * m : ℕ) : ℝ)⁻¹ *
    (∑ p ∈ stagePairs T, ∑ ij ∈ positiveIndexSet Z p.1,
      w p.1 p.2 * V ((Z ij.1 ij.2).outcome p.2 * latentPairScore θ (X ij.1 ij.2) p.1 p.2)) +
    regPenalty lam₁ lam₂ lam₃ θ

lemma empiricalRegLoss_def {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (V : ℝ → ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    empiricalRegLoss V w lam₁ lam₂ lam₃ X Z θ =
      ((n * m : ℕ) : ℝ)⁻¹ *
        (∑ p ∈ stagePairs T, ∑ ij ∈ positiveIndexSet Z p.1,
          w p.1 p.2 * V ((Z ij.1 ij.2).outcome p.2 * latentPairScore θ (X ij.1 ij.2) p.1 p.2)) +
        regPenalty lam₁ lam₂ lam₃ θ := by rfl

/-- The positive-index-set empirical sum in `empiricalRegLoss` equals the full sample average of
`obsSurrogateLoss`. -/
theorem empiricalRegLoss_eq_sum_obsSurrogateLoss {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (V : ℝ → ℝ) (w : Fin (T + 1) → Fin (T + 1) → ℝ)
    (lam₁ lam₂ lam₃ : ℝ) (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    empiricalRegLoss V w lam₁ lam₂ lam₃ X Z θ =
      ((n * m : ℕ) : ℝ)⁻¹ *
        (∑ i : Fin n, ∑ j : Fin m, obsSurrogateLoss V w (latentPairScore θ (X i j)) (Z i j)) +
        regPenalty lam₁ lam₂ lam₃ θ := by
  simp only [empiricalRegLoss, obsSurrogateLoss_def, positiveIndexSet_def]
  congr 2
  rw [← Finset.sum_product', Finset.univ_product_univ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  by_cases hobs : (Z ij.1 ij.2).obs = true <;> by_cases hout : (Z ij.1 ij.2).outcome p.1 = 1 <;>
    simp [PairObservation.delta_def, hobs, hout]

/-! ### 3. Parameter Dimension $(\Lambda + T) K$, Euclidean Equivalence, and Rank Padding -/

/-- Total feature count $\Lambda = p_1 + p_2 + \sum_{l=1}^{d_1} n_l + \sum_{l=1}^{d_2} m_l$. -/
@[expose] def featureDim (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ) : ℕ :=
  p₁ + p₂ + (∑ l : Fin d₁, nCat l) + (∑ l : Fin d₂, mCat l)

lemma featureDim_def (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ) :
    featureDim p₁ p₂ d₁ d₂ nCat mCat =
      p₁ + p₂ + (∑ l : Fin d₁, nCat l) + (∑ l : Fin d₂, mCat l) := rfl

/-- Total number of latent-factor model parameters $(\Lambda + T) K$. -/
@[expose] def paramDim (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ) (T K : ℕ) : ℕ :=
  (featureDim p₁ p₂ d₁ d₂ nCat mCat + T) * K

lemma paramDim_def (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ) (T K : ℕ) :
    paramDim p₁ p₂ d₁ d₂ nCat mCat T K = (featureDim p₁ p₂ d₁ d₂ nCat mCat + T) * K := rfl

/-- Disjoint index type of all scalar coordinates in `LatentFactorParams`. -/
abbrev ParamCoord (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ) (T K : ℕ) : Type :=
  ((Fin p₁ ⊕ Fin p₂ ⊕ (Σ l : Fin d₁, Fin (nCat l)) ⊕ (Σ l : Fin d₂, Fin (mCat l))) ⊕ Fin T) ×
    Fin K

/-- Cardinality of `ParamCoord` equals `paramDim = (\Lambda + T) K`. -/
theorem card_paramCoord (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ) (T K : ℕ) :
    Fintype.card (ParamCoord p₁ p₂ d₁ d₂ nCat mCat T K) =
      paramDim p₁ p₂ d₁ d₂ nCat mCat T K := by
  simp only [ParamCoord, paramDim, featureDim, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_fin]
  ring

/-- Coordinate lookup equivalence between `LatentFactorParams` and functions on `ParamCoord`. -/
def paramCoordEquiv (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ) (T K : ℕ) :
    LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K ≃
      (ParamCoord p₁ p₂ d₁ d₂ nCat mCat T K → ℝ) where
  toFun θ idx :=
    match idx.1 with
    | Sum.inl (Sum.inl c) => θ.userMat idx.2 c
    | Sum.inl (Sum.inr (Sum.inl c)) => θ.itemMat idx.2 c
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨l, h⟩))) => θ.userCat l h idx.2
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨l, h⟩))) => θ.itemCat l h idx.2
    | Sum.inr r => θ.stageVec r idx.2
  invFun v :=
    { userMat := Matrix.of fun k c ↦ v (Sum.inl (Sum.inl c), k)
      itemMat := Matrix.of fun k c ↦ v (Sum.inl (Sum.inr (Sum.inl c)), k)
      userCat := fun l h k ↦ v (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨l, h⟩))), k)
      itemCat := fun l h k ↦ v (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨l, h⟩))), k)
      stageVec := fun r k ↦ v (Sum.inr r, k) }
  left_inv θ := by ext <;> rfl
  right_inv v := by
    funext ⟨s, k⟩
    rcases s with (c | c | ⟨l, h⟩ | ⟨l, h⟩) | r <;> rfl

@[simp]
theorem paramCoordEquiv_apply_userMat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (c : Fin p₁) (k : Fin K) :
    paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ (Sum.inl (Sum.inl c), k) = θ.userMat k c := by
  rfl

@[simp]
theorem paramCoordEquiv_apply_itemMat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (c : Fin p₂) (k : Fin K) :
    paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ (Sum.inl (Sum.inr (Sum.inl c)), k) =
      θ.itemMat k c := by
  rfl

@[simp]
theorem paramCoordEquiv_apply_userCat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₁) (h : Fin (nCat l)) (k : Fin K) :
    paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ
        (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨l, h⟩))), k) =
      θ.userCat l h k := by
  rfl

@[simp]
theorem paramCoordEquiv_apply_itemCat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₂) (h : Fin (mCat l)) (k : Fin K) :
    paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ
        (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨l, h⟩))), k) =
      θ.itemCat l h k := by
  rfl

@[simp]
theorem paramCoordEquiv_apply_stageVec {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (r : Fin T) (k : Fin K) :
    paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ (Sum.inr r, k) = θ.stageVec r k := by
  rfl

/-- Squared Euclidean coordinate sum on `ParamCoord` equals `paramSqNorm`. -/
theorem sum_paramCoordEquiv_sq {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    (∑ idx : ParamCoord p₁ p₂ d₁ d₂ nCat mCat T K,
      paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ idx ^ 2) = paramSqNorm θ := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, paramCoordEquiv, Equiv.coe_fn_mk,
    paramSqNorm, regPenalty, one_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c k ↦ θ.userMat k c ^ 2),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c k ↦ θ.itemMat k c ^ 2)]
  ring

/-- Canonical equivalence between `LatentFactorParams` and
`EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K))` preserving squared $\ell_2$ norm. -/
noncomputable def paramEuclideanEquiv (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) :
    LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K ≃
      EuclideanSpace ℝ (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K)) :=
  (paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K).trans <|
    (Equiv.arrowCongr (Fintype.equivFinOfCardEq (card_paramCoord p₁ p₂ d₁ d₂ nCat mCat T K))
      (Equiv.refl ℝ)).trans (WithLp.equiv 2 (Fin (paramDim p₁ p₂ d₁ d₂ nCat mCat T K) → ℝ)).symm

/-- Euclidean norm squared of `paramEuclideanEquiv θ` equals `paramSqNorm θ`. -/
theorem norm_paramEuclideanEquiv_sq {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ‖ ^ 2 = paramSqNorm θ := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [paramEuclideanEquiv, Equiv.trans_apply, WithLp.equiv_symm_apply, Real.norm_eq_abs,
    sq_abs]
  let e := Fintype.equivFinOfCardEq (card_paramCoord p₁ p₂ d₁ d₂ nCat mCat T K)
  refine (Equiv.sum_comp e.symm (fun idx ↦
    paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ idx ^ 2)).trans (sum_paramCoordEquiv_sq θ)

/-- Squared Euclidean distance in `paramEuclideanEquiv` equals the sum of squared block
differences across $(\bm{A}, \bm{B}, \bm{a}, \bm{b}, \bm{q})$. -/
theorem norm_paramEuclideanEquiv_sub_sq {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ₁ θ₂ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    ‖paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
        paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂‖ ^ 2 =
      ((∑ k : Fin K, ∑ c : Fin p₁, (θ₁.userMat k c - θ₂.userMat k c) ^ 2) +
        (∑ k : Fin K, ∑ c : Fin p₂, (θ₁.itemMat k c - θ₂.itemMat k c) ^ 2)) +
        ((∑ l : Fin d₁, ∑ h : Fin (nCat l), ∑ k : Fin K,
          (θ₁.userCat l h k - θ₂.userCat l h k) ^ 2) +
        (∑ l : Fin d₂, ∑ h : Fin (mCat l), ∑ k : Fin K,
          (θ₁.itemCat l h k - θ₂.itemCat l h k) ^ 2)) +
        (∑ r : Fin T, ∑ k : Fin K, (θ₁.stageVec r k - θ₂.stageVec r k) ^ 2) := by
  let dθ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K :=
    { userMat := θ₁.userMat - θ₂.userMat
      itemMat := θ₁.itemMat - θ₂.itemMat
      userCat := fun l h k ↦ θ₁.userCat l h k - θ₂.userCat l h k
      itemCat := fun l h k ↦ θ₁.itemCat l h k - θ₂.itemCat l h k
      stageVec := fun r k ↦ θ₁.stageVec r k - θ₂.stageVec r k }
  have hdiff : paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₁ -
      paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ₂ =
      paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K dθ := by
    ext i
    simp only [PiLp.sub_apply, paramEuclideanEquiv, Equiv.trans_apply, WithLp.equiv_symm_apply,
      Equiv.arrowCongr_apply, Function.comp_apply, Equiv.coe_refl, id_eq]
    rcases (Fintype.equivFinOfCardEq (card_paramCoord p₁ p₂ d₁ d₂ nCat mCat T K)).symm i with
      ⟨(c | c | ⟨l, h⟩ | ⟨l, h⟩) | r, k⟩ <;> simp [dθ]
  rw [hdiff, norm_paramEuclideanEquiv_sq dθ, paramSqNorm_def, regPenalty_def, one_mul, one_mul,
    one_mul]
  rfl

@[simp]
theorem paramEuclideanEquiv_zero {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} :
    paramEuclideanEquiv p₁ p₂ d₁ d₂ nCat mCat T K 0 = 0 := by
  ext i
  simp only [paramEuclideanEquiv, Equiv.trans_apply, PiLp.zero_apply]
  change paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K 0 _ = 0
  rcases (Fintype.equivFinOfCardEq (card_paramCoord p₁ p₂ d₁ d₂ nCat mCat T K)).symm i with
    ⟨(c | c | ⟨l, h⟩ | ⟨l, h⟩) | r, k⟩ <;> rfl

/-- Zero-padding embedding from rank $\bar{K}$ into rank $K$, witnessing
$\mathcal{F}_{\bar{K}} \subseteq \mathcal{F}_K$ when $\bar{K} \le K$. -/
def embedRank {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T Kbar : ℕ}
    (K : ℕ) (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar) :
    LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K where
  userMat := Matrix.of fun k c ↦ if hk : k.1 < Kbar then θ.userMat ⟨k.1, hk⟩ c else 0
  itemMat := Matrix.of fun k c ↦ if hk : k.1 < Kbar then θ.itemMat ⟨k.1, hk⟩ c else 0
  userCat := fun l h k ↦ if hk : k.1 < Kbar then θ.userCat l h ⟨k.1, hk⟩ else 0
  itemCat := fun l h k ↦ if hk : k.1 < Kbar then θ.itemCat l h ⟨k.1, hk⟩ else 0
  stageVec := fun r k ↦ if hk : k.1 < Kbar then θ.stageVec r ⟨k.1, hk⟩ else 0

theorem embedRank_isNonneg {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T Kbar : ℕ} (K : ℕ) {θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar}
    (hθ : θ.IsNonneg) : (embedRank K θ).IsNonneg := by
  obtain ⟨hA, hB, ha, hb, hq⟩ := hθ
  refine ⟨fun k c ↦ ?_, fun k c ↦ ?_, fun l h k ↦ ?_, fun l h k ↦ ?_, fun r k ↦ ?_⟩
  · simp only [embedRank, of_apply]; split_ifs with hk; exacts [hA _ _, le_rfl]
  · simp only [embedRank, of_apply]; split_ifs with hk; exacts [hB _ _, le_rfl]
  · simp only [embedRank]; split_ifs with hk; exacts [ha _ _ _, le_rfl]
  · simp only [embedRank]; split_ifs with hk; exacts [hb _ _ _, le_rfl]
  · simp only [embedRank]; split_ifs with hk; exacts [hq _ _, le_rfl]

private lemma sum_fin_pad {Kbar K : ℕ} (hK : Kbar ≤ K) (g : Fin Kbar → ℝ) :
    (∑ k : Fin K, if hk : k.1 < Kbar then g ⟨k.1, hk⟩ else 0) = ∑ k : Fin Kbar, g k := by
  let emb : Fin Kbar ↪ Fin K := ⟨fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le k.2 hK⟩,
    fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have hsub : (∑ k ∈ Finset.univ.map emb, if hk : k.1 < Kbar then g ⟨k.1, hk⟩ else 0) =
      ∑ k : Fin K, if hk : k.1 < Kbar then g ⟨k.1, hk⟩ else 0 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_
    by_cases hk : k.1 < Kbar
    · exfalso
      exact hk_not (Finset.mem_map.mpr ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    · simp [hk]
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rfl
  · exact absurd k.2 hk

/-- Zero-padding from rank $\bar{K}$ to rank $K \ge \bar{K}$ preserves all pairwise decision scores
$f^{t't}_{ij}(\bm{x}_{ij})$. -/
theorem latentPairScore_embedRank {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T Kbar K : ℕ} (hK : Kbar ≤ K) (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1)) :
    latentPairScore (embedRank K θ) x t' t = latentPairScore θ x t' t := by
  have hu : ∀ k : Fin K, userLatentVec (embedRank K θ) x.user k =
      if hk : k.1 < Kbar then userLatentVec θ x.user ⟨k.1, hk⟩ else 0 := fun k ↦ by
    rw [userLatentVec_apply]
    by_cases hk : k.1 < Kbar <;> simp [embedRank, hk, userLatentVec_apply]
  have hv : ∀ k : Fin K, itemLatentVec (embedRank K θ) x.item k =
      if hk : k.1 < Kbar then itemLatentVec θ x.item ⟨k.1, hk⟩ else 0 := fun k ↦ by
    rw [itemLatentVec_apply]
    by_cases hk : k.1 < Kbar <;> simp [embedRank, hk, itemLatentVec_apply]
  simp only [latentPairScore, additiveScore_def]
  congr 1
  · simp only [latentStageIncrements, Fin.cases_zero, hu, hv]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      (sum_fin_pad hK fun k ↦ userLatentVec θ x.user k * itemLatentVec θ x.item k)
    by_cases hk : k.1 < Kbar <;> simp [hk]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : t' ≤ r.castSucc ∧ r.succ ≤ t
    · simp only [hr, and_self, ↓reduceIte, latentStageIncrements, Fin.cases_succ]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
        (sum_fin_pad hK fun k ↦
          (userLatentVec θ x.user k * itemLatentVec θ x.item k) * θ.stageVec r k)
      rw [hu k, hv k]
      by_cases hk : k.1 < Kbar <;> simp [embedRank, hk]
    · simp [hr]

/-- Zero-padding from rank $\bar{K}$ to rank $K \ge \bar{K}$ preserves `regPenalty`. -/
theorem regPenalty_embedRank {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T Kbar K : ℕ} (hK : Kbar ≤ K) (lam₁ lam₂ lam₃ : ℝ)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar) :
    regPenalty lam₁ lam₂ lam₃ (embedRank K θ) = regPenalty lam₁ lam₂ lam₃ θ := by
  have hsq : ∀ (f : Fin Kbar → ℝ),
      (∑ k : Fin K, (if hk : k.1 < Kbar then f ⟨k.1, hk⟩ else 0) ^ 2) =
        ∑ k : Fin Kbar, f k ^ 2 := fun f ↦
    (Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.1 < Kbar <;> simp [hk]).trans
      (sum_fin_pad hK fun k ↦ f k ^ 2)
  have hA : (∑ k : Fin K, ∑ c : Fin p₁, (embedRank K θ).userMat k c ^ 2) =
      ∑ k : Fin Kbar, ∑ c : Fin p₁, θ.userMat k c ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k c ↦ θ.userMat k c ^ 2)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simpa [embedRank] using hsq fun k ↦ θ.userMat k c
  have hB : (∑ k : Fin K, ∑ c : Fin p₂, (embedRank K θ).itemMat k c ^ 2) =
      ∑ k : Fin Kbar, ∑ c : Fin p₂, θ.itemMat k c ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k c ↦ θ.itemMat k c ^ 2)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simpa [embedRank] using hsq fun k ↦ θ.itemMat k c
  have ha : (∑ l : Fin d₁, ∑ h : Fin (nCat l), ∑ k : Fin K, (embedRank K θ).userCat l h k ^ 2) =
      ∑ l : Fin d₁, ∑ h : Fin (nCat l), ∑ k : Fin Kbar, θ.userCat l h k ^ 2 :=
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun h _ ↦ by
      simpa [embedRank] using hsq (θ.userCat l h)
  have hb : (∑ l : Fin d₂, ∑ h : Fin (mCat l), ∑ k : Fin K, (embedRank K θ).itemCat l h k ^ 2) =
      ∑ l : Fin d₂, ∑ h : Fin (mCat l), ∑ k : Fin Kbar, θ.itemCat l h k ^ 2 :=
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun h _ ↦ by
      simpa [embedRank] using hsq (θ.itemCat l h)
  have hq : (∑ r : Fin T, ∑ k : Fin K, (embedRank K θ).stageVec r k ^ 2) =
      ∑ r : Fin T, ∑ k : Fin Kbar, θ.stageVec r k ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by simpa [embedRank] using hsq (θ.stageVec r)
  simp only [regPenalty, hA, hB, ha, hb, hq]

@[simp]
theorem paramSqNorm_embedRank {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T Kbar K : ℕ} (hK : Kbar ≤ K) (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T Kbar) :
    paramSqNorm (embedRank K θ) = paramSqNorm θ :=
  regPenalty_embedRank hK 1 1 1 θ

end Papers.arxiv_2110_06116
