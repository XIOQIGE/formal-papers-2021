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
public import Papers.arxiv_2110_06116.AlgorithmSubproblems

/-!
# Item and Stagewise Block Convex Subproblems

This module formalizes the item numerical matrix block $\bm{B}$, item categorical blocks
$\bm{b}_l$ (including parallel single-category decoupling), and stagewise latent blocks $\bm{q}_r$
(Equations (16)–(18)) from Section 3 of Ben Dai, Xiaotong Shen, and Wei Pan, *Two-level monotonic
multistage recommender systems* (`arXiv:2110.06116v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06116.itemKronFeature`,
  `Papers.arxiv_2110_06116.latentPairScore_with_itemMat`,
  `Papers.arxiv_2110_06116.itemMatSubproblemObj`,
  `Papers.arxiv_2110_06116.empiricalRegLoss_with_itemMat_eq`,
  `Papers.arxiv_2110_06116.itemMatSubproblemObj_strongConvex_ineq`,
  `Papers.arxiv_2110_06116.strictConvexOn_itemMatSubproblemObj`
* `Papers.arxiv_2110_06116.itemCatSingleObj`,
  `Papers.arxiv_2110_06116.empiricalRegLoss_with_itemCat_eq_sum`,
  `Papers.arxiv_2110_06116.itemCat_decoupling`,
  `Papers.arxiv_2110_06116.itemCatSingleObj_strongConvex_ineq`,
  `Papers.arxiv_2110_06116.strongConvexOn_itemCatSingleObj`
* `Papers.arxiv_2110_06116.latentPairScore_with_stageVec`,
  `Papers.arxiv_2110_06116.stageVecSubproblemObj`,
  `Papers.arxiv_2110_06116.empiricalRegLoss_with_stageVec_eq`,
  `Papers.arxiv_2110_06116.stageVecSubproblemObj_strongConvex_ineq`,
  `Papers.arxiv_2110_06116.strongConvexOn_stageVecSubproblemObj`

## Source correspondence

Corresponds to `arXiv_sub.tex` (`arXiv:2110.06116v1`):
* `\label{opt:item_B}` (lines 405–410) — `itemKronFeature`, `latentPairScore_with_itemMat`,
  `itemMatSubproblemObj`, `empiricalRegLoss_with_itemMat_eq`,
  `itemMatSubproblemObj_strongConvex_ineq`, `strictConvexOn_itemMatSubproblemObj`.
* `\label{opt:item_b}` (lines 413–418) — `itemCatSingleObj`,
  `empiricalRegLoss_with_itemCat_eq_sum`, `itemCat_decoupling`, `strongConvexOn_itemCatSingleObj`.
* `\label{opt:stage}` (lines 421–426) — `latentPairScore_with_stageVec`,
  `stageVecSubproblemObj`, `empiricalRegLoss_with_stageVec_eq`,
  `strongConvexOn_stageVecSubproblemObj`.

## Formalization Notes

See `Papers/arxiv_2110_06116/README.md` (`## Formalization Notes`) for typographical index
corrections in `\eqref{opt:item_B}` (`(16)`).
-/

public section

namespace Papers.arxiv_2110_06116

open BigOperators Matrix

/-! ### 1. Item Matrix, Item Categorical, and Stagewise Block Subproblems -/

/-- Kronecker-vectorized item feature $\bm{v}_j \otimes (a(\bm{u}_i, \bm{s}_i) \circ \bm{q}_{t't})$
appearing in the item numerical block subproblem. -/
def itemKronFeature {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1)) :
    Fin p₂ × Fin K → ℝ :=
  fun ck ↦ x.item.num ck.1 * (userLatentVec θ x.user ck.2 * stageFactorVec θ t' t ck.2)

lemma itemKronFeature_def {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1)) :
    itemKronFeature θ x t' t =
      fun ck ↦ x.item.num ck.1 * (userLatentVec θ x.user ck.2 * stageFactorVec θ t' t ck.2) := by
  unfold itemKronFeature; rfl

@[simp]
theorem itemKronFeature_apply {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1))
    (ck : Fin p₂ × Fin K) :
    itemKronFeature θ x t' t ck =
      x.item.num ck.1 * (userLatentVec θ x.user ck.2 * stageFactorVec θ t' t ck.2) := by
  unfold itemKronFeature; rfl

/-- Exact bilinear-to-inner-product identity for `latentPairScore` in the item numerical matrix
$\bm{B}$. -/
theorem latentPairScore_with_itemMat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (B : Matrix (Fin K) (Fin p₂) ℝ) (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (t' t : Fin (T + 1)) :
    latentPairScore {θ with itemMat := B} x t' t =
      (∑ c : Fin p₂, ∑ k : Fin K, B k c * itemKronFeature θ x t' t (c, k)) +
        (∑ l : Fin d₂, θ.itemCat l (x.item.cat l)) ⬝ᵥ
          (fun k ↦ userLatentVec θ x.user k * stageFactorVec θ t' t k) := by
  rw [latentPairScore_eq_sum_stageFactorVec]
  have huser : userLatentVec {θ with itemMat := B} x.user = userLatentVec θ x.user := by
    ext k; simp [userLatentVec_apply]
  have hstage : stageFactorVec {θ with itemMat := B} t' t = stageFactorVec θ t' t := by
    ext k; simp [stageFactorVec_apply]
  rw [huser, hstage]
  simp only [itemLatentVec_apply, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, dotProduct, Finset.sum_apply, itemKronFeature_apply]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- Convex block objective for the item numerical matrix $\bm{B}$ with remaining blocks fixed. -/
noncomputable def itemMatSubproblemObj {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (B : Matrix (Fin K) (Fin p₂) ℝ) : ℝ :=
  ((n * m : ℕ) : ℝ)⁻¹ *
    (∑ p ∈ stagePairs T, ∑ ij ∈ positiveIndexSet Z p.1,
      w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
        ((∑ c : Fin p₂, ∑ k : Fin K, B k c * itemKronFeature θ (X ij.1 ij.2) p.1 p.2 (c, k)) +
          (∑ l : Fin d₂, θ.itemCat l ((X ij.1 ij.2).item.cat l)) ⬝ᵥ
            (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
              stageFactorVec θ p.1 p.2 k)))) +
    lam₁ * (∑ k : Fin K, ∑ c : Fin p₂, B k c ^ 2)

/-- Exact decomposition of `empiricalRegLoss` along the $\bm{B}$-block into `itemMatSubproblemObj`
plus a $\bm{B}$-independent constant. -/
theorem empiricalRegLoss_with_itemMat_eq {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (B : Matrix (Fin K) (Fin p₂) ℝ) :
    empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z {θ with itemMat := B} =
      itemMatSubproblemObj w lam₁ X Z θ B +
        (lam₁ * (∑ k, ∑ c, θ.userMat k c ^ 2) +
          lam₂ * ((∑ l, ∑ h, ∑ k, θ.userCat l h k ^ 2) +
            (∑ l, ∑ h, ∑ k, θ.itemCat l h k ^ 2)) +
          lam₃ * (∑ r, ∑ k, θ.stageVec r k ^ 2)) := by
  rw [empiricalRegLoss_def, regPenalty_def]
  simp_rw [latentPairScore_with_itemMat]
  dsimp only [itemMatSubproblemObj]
  ring


/-- Frobenius-quadratic strong convexity inequality for `itemMatSubproblemObj` with modulus
$2 \lambda_1$ on $\{\bm{B} \ge 0\}$. -/
theorem itemMatSubproblemObj_strongConvex_ineq {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₁ : ℝ}
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    {A B : Matrix (Fin K) (Fin p₂) ℝ} (hA : ∀ k c, 0 ≤ A k c) (hB : ∀ k c, 0 ≤ B k c)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    itemMatSubproblemObj w lam₁ X Z θ (a • A + b • B) ≤
      a * itemMatSubproblemObj w lam₁ X Z θ A + b * itemMatSubproblemObj w lam₁ X Z θ B -
        a * b * (lam₁ * ∑ k : Fin K, ∑ c : Fin p₂, (A k c - B k c) ^ 2) :=
  hingeSum_matrix_strongConvex_ineq (stagePairs T) (fun p ↦ positiveIndexSet Z p.1)
    hw (fun p ij c k ↦ itemKronFeature θ (X ij.1 ij.2) p.1 p.2 (c, k))
    (fun p ij ↦ (∑ l : Fin d₂, θ.itemCat l ((X ij.1 ij.2).item.cat l)) ⬝ᵥ
      (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k * stageFactorVec θ p.1 p.2 k))
    (fun p ij ↦ (Z ij.1 ij.2).outcome p.2)
    (inv_nonneg.mpr (Nat.cast_nonneg _)) hA hB ha hb hab

/-- Strict convexity of `itemMatSubproblemObj` on $\{\bm{B} \ge 0\}$ when $\lambda_1 > 0$. -/
theorem strictConvexOn_itemMatSubproblemObj {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    StrictConvexOn ℝ {B : Matrix (Fin K) (Fin p₂) ℝ | ∀ k c, 0 ≤ B k c}
      (itemMatSubproblemObj w lam₁ X Z θ) := by
  have hC : Convex ℝ {B : Matrix (Fin K) (Fin p₂) ℝ | ∀ k c, 0 ≤ B k c} := by
    intro A hA B hB a b ha hb _ k c
    exact add_nonneg (mul_nonneg ha (hA k c)) (mul_nonneg hb (hB k c))
  exact strictConvexOn_of_frobenius_strongConvex hC hlam₁
    fun _ hA _ hB _ _ ha hb hab ↦ itemMatSubproblemObj_strongConvex_ineq hw X Z θ hA hB ha hb hab

/-- Single-category item latent subproblem objective for $\bm{b}_{lh} \in \mathbb{R}^K$. -/
noncomputable def itemCatSingleObj {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₂ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₂) (h : Fin (mCat l)) (b_lh : Fin K → ℝ) : ℝ :=
  ((n * m : ℕ) : ℝ)⁻¹ *
    (∑ p ∈ stagePairs T,
      ∑ ij ∈ (positiveIndexSet Z p.1).filter (fun ij ↦ (X ij.1 ij.2).item.cat l = h),
        w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
          (b_lh ⬝ᵥ (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
              stageFactorVec θ p.1 p.2 k) +
            (θ.itemMat *ᵥ (X ij.1 ij.2).item.num +
              ∑ l' ∈ Finset.univ.erase l, θ.itemCat l' ((X ij.1 ij.2).item.cat l')) ⬝ᵥ
              (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                stageFactorVec θ p.1 p.2 k)))) +
    lam₂ * (∑ k : Fin K, b_lh k ^ 2)

private lemma latentPairScore_with_itemCat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₂) (b_l : Fin (mCat l) → Fin K → ℝ)
    (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat) (t' t : Fin (T + 1)) :
    latentPairScore {θ with itemCat := Function.update θ.itemCat l b_l} x t' t =
      b_l (x.item.cat l) ⬝ᵥ (fun k ↦ userLatentVec θ x.user k * stageFactorVec θ t' t k) +
        (θ.itemMat *ᵥ x.item.num +
          ∑ l' ∈ Finset.univ.erase l, θ.itemCat l' (x.item.cat l')) ⬝ᵥ
          (fun k ↦ userLatentVec θ x.user k * stageFactorVec θ t' t k) := by
  rw [latentPairScore_eq_sum_stageFactorVec]
  have huser : userLatentVec {θ with itemCat := Function.update θ.itemCat l b_l} x.user =
      userLatentVec θ x.user := by ext k; simp [userLatentVec_apply]
  have hstage : stageFactorVec {θ with itemCat := Function.update θ.itemCat l b_l} t' t =
      stageFactorVec θ t' t := by ext k; simp [stageFactorVec_apply]
  rw [huser, hstage]
  simp only [itemLatentVec_apply, dotProduct, Pi.add_apply, Finset.sum_apply, mulVec]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcat :
      (∑ l' : Fin d₂, Function.update θ.itemCat l b_l l' (x.item.cat l') k) =
        b_l (x.item.cat l) k +
          ∑ l' ∈ Finset.univ.erase l, θ.itemCat l' (x.item.cat l') k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun l' hl' ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]
  rw [hcat]
  ring

/-- Additive decomposition of `empiricalRegLoss` along item categorical block $\bm{b}_l$ into the
sum of independent single-category subproblems `itemCatSingleObj` over $h \in \mathrm{Fin}(m_l)$. -/
theorem empiricalRegLoss_with_itemCat_eq_sum {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₂) (b_l : Fin (mCat l) → Fin K → ℝ) :
    empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        {θ with itemCat := Function.update θ.itemCat l b_l} =
      (∑ h : Fin (mCat l), itemCatSingleObj w lam₂ X Z θ l h (b_l h)) +
        (lam₁ * ((∑ k, ∑ c, θ.userMat k c ^ 2) + (∑ k, ∑ c, θ.itemMat k c ^ 2)) +
          lam₂ * ((∑ l', ∑ h, ∑ k, θ.userCat l' h k ^ 2) +
            (∑ l' ∈ Finset.univ.erase l, ∑ h, ∑ k, θ.itemCat l' h k ^ 2)) +
          lam₃ * (∑ r, ∑ k, θ.stageVec r k ^ 2)) := by
  rw [empiricalRegLoss_def, regPenalty_def]
  simp_rw [latentPairScore_with_itemCat]
  have hpart :
      (∑ p ∈ stagePairs T, ∑ ij ∈ positiveIndexSet Z p.1,
        w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
          (b_l ((X ij.1 ij.2).item.cat l) ⬝ᵥ
              (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k * stageFactorVec θ p.1 p.2 k) +
            (θ.itemMat *ᵥ (X ij.1 ij.2).item.num +
              ∑ l' ∈ Finset.univ.erase l, θ.itemCat l' ((X ij.1 ij.2).item.cat l')) ⬝ᵥ
              (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k * stageFactorVec θ p.1 p.2 k)))) =
      ∑ h : Fin (mCat l), ∑ p ∈ stagePairs T,
        ∑ ij ∈ (positiveIndexSet Z p.1).filter (fun ij ↦ (X ij.1 ij.2).item.cat l = h),
          w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
            (b_l h ⬝ᵥ
                (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k * stageFactorVec θ p.1 p.2 k) +
              (θ.itemMat *ᵥ (X ij.1 ij.2).item.num +
                ∑ l' ∈ Finset.univ.erase l, θ.itemCat l' ((X ij.1 ij.2).item.cat l')) ⬝ᵥ
                (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                  stageFactorVec θ p.1 p.2 k))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ij : Fin n × Fin m ↦ (X ij.1 ij.2).item.cat l)
      (t := (Finset.univ : Finset (Fin (mCat l)))) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [(Finset.mem_filter.mp hij).2]
  have hreg_cat :
      (∑ l' : Fin d₂, ∑ h : Fin (mCat l'), ∑ k : Fin K,
        Function.update θ.itemCat l b_l l' h k ^ 2) =
      (∑ h : Fin (mCat l), ∑ k : Fin K, b_l h k ^ 2) +
        ∑ l' ∈ Finset.univ.erase l, ∑ h : Fin (mCat l'), ∑ k : Fin K, θ.itemCat l' h k ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun l' hl' ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]
  rw [hpart, hreg_cat]
  dsimp only [itemCatSingleObj]
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  ring

/-- Parallel decoupling of item categorical block minimization: minimizing jointly over
$\bm{b}_l \ge 0$ is equivalent to minimizing each $\bm{b}_{lh} \ge 0$ independently. -/
theorem itemCat_decoupling {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₂) (b_l : Fin (mCat l) → Fin K → ℝ)
    (hb_l : ∀ h k, 0 ≤ b_l h k) :
    IsMinOn
      (fun b_l' ↦ empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        {θ with itemCat := Function.update θ.itemCat l b_l'})
      {b_l' | ∀ h k, 0 ≤ b_l' h k} b_l ↔
      ∀ h : Fin (mCat l), IsMinOn (itemCatSingleObj w lam₂ X Z θ l h)
        {v : Fin K → ℝ | ∀ k, 0 ≤ v k} (b_l h) := by
  constructor
  · intro hmin h₀
    refine isMinOn_iff.mpr fun v hv ↦ ?_
    let b_l' : Fin (mCat l) → Fin K → ℝ := Function.update b_l h₀ v
    have hb_l' : b_l' ∈ {b_l' | ∀ h k, 0 ≤ b_l' h k} := by
      intro h k
      by_cases hh : h = h₀
      · subst hh; simpa [b_l'] using hv k
      · simp [b_l', hh, hb_l h k]
    have hle := isMinOn_iff.mp hmin b_l' hb_l'
    rw [empiricalRegLoss_with_itemCat_eq_sum, empiricalRegLoss_with_itemCat_eq_sum] at hle
    have hsum_le :
        (∑ h : Fin (mCat l), itemCatSingleObj w lam₂ X Z θ l h (b_l h)) ≤
          ∑ h : Fin (mCat l), itemCatSingleObj w lam₂ X Z θ l h (b_l' h) := by linarith
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h₀)] at hsum_le
    have herase :
        (∑ h ∈ Finset.univ.erase h₀, itemCatSingleObj w lam₂ X Z θ l h (b_l' h)) =
          ∑ h ∈ Finset.univ.erase h₀, itemCatSingleObj w lam₂ X Z θ l h (b_l h) := by
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      simp [b_l', Finset.ne_of_mem_erase hh]
    rw [herase] at hsum_le
    have hself : b_l' h₀ = v := Function.update_self h₀ v b_l
    rw [hself] at hsum_le
    linarith
  · intro hmin
    refine isMinOn_iff.mpr fun b_l' hb_l' ↦ ?_
    rw [empiricalRegLoss_with_itemCat_eq_sum, empiricalRegLoss_with_itemCat_eq_sum]
    have hsum :
        (∑ h : Fin (mCat l), itemCatSingleObj w lam₂ X Z θ l h (b_l h)) ≤
          ∑ h : Fin (mCat l), itemCatSingleObj w lam₂ X Z θ l h (b_l' h) :=
      Finset.sum_le_sum fun h _ ↦ isMinOn_iff.mp (hmin h) (b_l' h) (hb_l' h)
    linarith


/-- Euclidean $\ell_2$-quadratic strong convexity inequality for `itemCatSingleObj` with modulus
$2 \lambda_2$ on $\{\bm{b}_{lh} \ge 0\}$. -/
theorem itemCatSingleObj_strongConvex_ineq {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₂ : ℝ}
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₂) (h : Fin (mCat l))
    {u v : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    itemCatSingleObj w lam₂ X Z θ l h (a • u + b • v) ≤
      a * itemCatSingleObj w lam₂ X Z θ l h u +
        b * itemCatSingleObj w lam₂ X Z θ l h v -
        a * b * (lam₂ * ∑ k : Fin K, (u k - v k) ^ 2) :=
  hingeSum_pi_strongConvex_ineq (stagePairs T)
    (fun p ↦ (positiveIndexSet Z p.1).filter (fun ij ↦ (X ij.1 ij.2).item.cat l = h))
    hw (fun p ij k ↦ userLatentVec θ (X ij.1 ij.2).user k * stageFactorVec θ p.1 p.2 k)
    (fun p ij ↦ (θ.itemMat *ᵥ (X ij.1 ij.2).item.num +
      ∑ l' ∈ Finset.univ.erase l, θ.itemCat l' ((X ij.1 ij.2).item.cat l')) ⬝ᵥ
      (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k * stageFactorVec θ p.1 p.2 k))
    (fun p ij ↦ (Z ij.1 ij.2).outcome p.2)
    (inv_nonneg.mpr (Nat.cast_nonneg _)) hu hv ha hb hab

/-- Strong convexity of `itemCatSingleObj` with modulus $2 \lambda_2$ on $\{\bm{b}_{lh} \ge 0\}$. -/
theorem strongConvexOn_itemCatSingleObj {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₂ : ℝ} (hlam₂ : 0 < lam₂)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (l : Fin d₂) (h : Fin (mCat l)) :
    StrongConvexOn {v : Fin K → ℝ | ∀ k, 0 ≤ v k} (2 * lam₂)
      (itemCatSingleObj w lam₂ X Z θ l h) :=
  strongConvexOn_hingeSum_pi_add_sq (stagePairs T)
    (fun p ↦ (positiveIndexSet Z p.1).filter (fun ij ↦ (X ij.1 ij.2).item.cat l = h))
    hw (fun p ij k ↦ userLatentVec θ (X ij.1 ij.2).user k * stageFactorVec θ p.1 p.2 k)
    (fun p ij ↦ (θ.itemMat *ᵥ (X ij.1 ij.2).item.num +
      ∑ l' ∈ Finset.univ.erase l, θ.itemCat l' ((X ij.1 ij.2).item.cat l')) ⬝ᵥ
      (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k * stageFactorVec θ p.1 p.2 k))
    (fun p ij ↦ (Z ij.1 ij.2).outcome p.2)
    (inv_nonneg.mpr (Nat.cast_nonneg _)) hlam₂.le

/-- Exact affine representation of `latentPairScore` in the stagewise vector $\bm{q}_r$, active
precisely on stage pairs $(t', t)$ satisfying $t' \le r < r + 1 \le t$. -/
theorem latentPairScore_with_stageVec {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (r : Fin T) (q_r : Fin K → ℝ) (x : PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (t' t : Fin (T + 1)) :
    latentPairScore {θ with stageVec := Function.update θ.stageVec r q_r} x t' t =
      (if t' ≤ r.castSucc ∧ r.succ ≤ t then
        -(q_r ⬝ᵥ fun k ↦ userLatentVec θ x.user k * itemLatentVec θ x.item k)
      else 0) +
        (fun k ↦ 1 - ∑ r' ∈ Finset.univ.erase r,
          if t' ≤ r'.castSucc ∧ r'.succ ≤ t then θ.stageVec r' k else 0) ⬝ᵥ
          (fun k ↦ userLatentVec θ x.user k * itemLatentVec θ x.item k) := by
  rw [latentPairScore_eq_sum_stageFactorVec]
  have huser : userLatentVec {θ with stageVec := Function.update θ.stageVec r q_r} x.user =
      userLatentVec θ x.user := by ext k; simp [userLatentVec_apply]
  have hitem : itemLatentVec {θ with stageVec := Function.update θ.stageVec r q_r} x.item =
      itemLatentVec θ x.item := by ext k; simp [itemLatentVec_apply]
  rw [huser, hitem]
  simp only [stageFactorVec_apply, dotProduct]
  by_cases hr : t' ≤ r.castSucc ∧ r.succ ≤ t
  · simp only [hr, and_self, ↓reduceIte]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum :
        (∑ r' : Fin T, if t' ≤ r'.castSucc ∧ r'.succ ≤ t then
            Function.update θ.stageVec r q_r r' k else 0) =
          q_r k + ∑ r' ∈ Finset.univ.erase r,
            if t' ≤ r'.castSucc ∧ r'.succ ≤ t then θ.stageVec r' k else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
      simp only [hr, and_self, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun r' hr' ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
    rw [hsum]
    ring
  · simp only [hr, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum :
        (∑ r' : Fin T, if t' ≤ r'.castSucc ∧ r'.succ ≤ t then
            Function.update θ.stageVec r q_r r' k else 0) =
          ∑ r' ∈ Finset.univ.erase r,
            if t' ≤ r'.castSucc ∧ r'.succ ≤ t then θ.stageVec r' k else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [hr, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun r' hr' ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
    rw [hsum]
    ring

/-- Convex block objective for the stagewise vector $\bm{q}_r \in \mathbb{R}^K$ summed over
active stage pairs $0 \le t' < r + 1 \le t \le T$. -/
noncomputable def stageVecSubproblemObj {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (r : Fin T) (q_r : Fin K → ℝ) : ℝ :=
  ((n * m : ℕ) : ℝ)⁻¹ *
    (∑ p ∈ (stagePairs T).filter (fun p ↦ p.1 ≤ r.castSucc ∧ r.succ ≤ p.2),
      ∑ ij ∈ positiveIndexSet Z p.1,
        w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
          (-(q_r ⬝ᵥ fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
              itemLatentVec θ (X ij.1 ij.2).item k) +
            (fun k ↦ 1 - ∑ r' ∈ Finset.univ.erase r,
              if p.1 ≤ r'.castSucc ∧ r'.succ ≤ p.2 then θ.stageVec r' k else 0) ⬝ᵥ
              (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                itemLatentVec θ (X ij.1 ij.2).item k)))) +
    lam₃ * (∑ k : Fin K, q_r k ^ 2)

/-- Exact decomposition of `empiricalRegLoss` along stage block $\bm{q}_r$ into
`stageVecSubproblemObj` plus a $\bm{q}_r$-independent constant. -/
theorem empiricalRegLoss_with_stageVec_eq {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (r : Fin T) (q_r : Fin K → ℝ) :
    empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        {θ with stageVec := Function.update θ.stageVec r q_r} =
      stageVecSubproblemObj w lam₃ X Z θ r q_r +
        (((n * m : ℕ) : ℝ)⁻¹ *
          (∑ p ∈ (stagePairs T).filter (fun p ↦ ¬ (p.1 ≤ r.castSucc ∧ r.succ ≤ p.2)),
            ∑ ij ∈ positiveIndexSet Z p.1,
              w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
                ((fun k ↦ 1 - ∑ r' ∈ Finset.univ.erase r,
                  if p.1 ≤ r'.castSucc ∧ r'.succ ≤ p.2 then θ.stageVec r' k else 0) ⬝ᵥ
                  (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                    itemLatentVec θ (X ij.1 ij.2).item k)))) +
          lam₁ * ((∑ k, ∑ c, θ.userMat k c ^ 2) + (∑ k, ∑ c, θ.itemMat k c ^ 2)) +
          lam₂ * ((∑ l, ∑ h, ∑ k, θ.userCat l h k ^ 2) +
            (∑ l, ∑ h, ∑ k, θ.itemCat l h k ^ 2)) +
          lam₃ * (∑ r' ∈ Finset.univ.erase r, ∑ k, θ.stageVec r' k ^ 2)) := by
  rw [empiricalRegLoss_def, regPenalty_def]
  simp_rw [latentPairScore_with_stageVec]
  have hsplit := Finset.sum_filter_add_sum_filter_not (stagePairs T)
    (fun p ↦ p.1 ≤ r.castSucc ∧ r.succ ≤ p.2)
    (fun p ↦ ∑ ij ∈ positiveIndexSet Z p.1,
      w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
        ((if p.1 ≤ r.castSucc ∧ r.succ ≤ p.2 then
          -(q_r ⬝ᵥ fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
              itemLatentVec θ (X ij.1 ij.2).item k)
        else 0) +
          (fun k ↦ 1 - ∑ r' ∈ Finset.univ.erase r,
            if p.1 ≤ r'.castSucc ∧ r'.succ ≤ p.2 then θ.stageVec r' k else 0) ⬝ᵥ
            (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
              itemLatentVec θ (X ij.1 ij.2).item k))))
  have hact :
      (∑ p ∈ (stagePairs T).filter (fun p ↦ p.1 ≤ r.castSucc ∧ r.succ ≤ p.2),
        ∑ ij ∈ positiveIndexSet Z p.1,
          w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
            ((if p.1 ≤ r.castSucc ∧ r.succ ≤ p.2 then
              -(q_r ⬝ᵥ fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                  itemLatentVec θ (X ij.1 ij.2).item k)
            else 0) +
              (fun k ↦ 1 - ∑ r' ∈ Finset.univ.erase r,
                if p.1 ≤ r'.castSucc ∧ r'.succ ≤ p.2 then θ.stageVec r' k else 0) ⬝ᵥ
                (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                  itemLatentVec θ (X ij.1 ij.2).item k)))) =
      ∑ p ∈ (stagePairs T).filter (fun p ↦ p.1 ≤ r.castSucc ∧ r.succ ≤ p.2),
        ∑ ij ∈ positiveIndexSet Z p.1,
          w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
            (-(q_r ⬝ᵥ fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                itemLatentVec θ (X ij.1 ij.2).item k) +
              (fun k ↦ 1 - ∑ r' ∈ Finset.univ.erase r,
                if p.1 ≤ r'.castSucc ∧ r'.succ ≤ p.2 then θ.stageVec r' k else 0) ⬝ᵥ
                (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                  itemLatentVec θ (X ij.1 ij.2).item k))) := by
    refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun ij _ ↦ ?_
    have hp' := (Finset.mem_filter.mp hp).2
    simp [hp']
  have hinact :
      (∑ p ∈ (stagePairs T).filter (fun p ↦ ¬ (p.1 ≤ r.castSucc ∧ r.succ ≤ p.2)),
        ∑ ij ∈ positiveIndexSet Z p.1,
          w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
            ((if p.1 ≤ r.castSucc ∧ r.succ ≤ p.2 then
              -(q_r ⬝ᵥ fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                  itemLatentVec θ (X ij.1 ij.2).item k)
            else 0) +
              (fun k ↦ 1 - ∑ r' ∈ Finset.univ.erase r,
                if p.1 ≤ r'.castSucc ∧ r'.succ ≤ p.2 then θ.stageVec r' k else 0) ⬝ᵥ
                (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                  itemLatentVec θ (X ij.1 ij.2).item k)))) =
      ∑ p ∈ (stagePairs T).filter (fun p ↦ ¬ (p.1 ≤ r.castSucc ∧ r.succ ≤ p.2)),
        ∑ ij ∈ positiveIndexSet Z p.1,
          w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
            ((fun k ↦ 1 - ∑ r' ∈ Finset.univ.erase r,
              if p.1 ≤ r'.castSucc ∧ r'.succ ≤ p.2 then θ.stageVec r' k else 0) ⬝ᵥ
              (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                itemLatentVec θ (X ij.1 ij.2).item k))) := by
    refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun ij _ ↦ ?_
    have hp' := (Finset.mem_filter.mp hp).2
    simp [hp']
  have hreg_stage :
      (∑ r' : Fin T, ∑ k : Fin K, Function.update θ.stageVec r q_r r' k ^ 2) =
        (∑ k : Fin K, q_r k ^ 2) +
          ∑ r' ∈ Finset.univ.erase r, ∑ k : Fin K, θ.stageVec r' k ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun r' hr' ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
  rw [← hsplit, hact, hinact, hreg_stage]
  dsimp only [stageVecSubproblemObj]
  ring


/-- Euclidean $\ell_2$-quadratic strong convexity inequality for `stageVecSubproblemObj` with
modulus $2 \lambda_3$ on $\{\bm{q}_r \ge 0\}$. -/
theorem stageVecSubproblemObj_strongConvex_ineq {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₃ : ℝ}
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) (r : Fin T)
    {u v : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    stageVecSubproblemObj w lam₃ X Z θ r (a • u + b • v) ≤
      a * stageVecSubproblemObj w lam₃ X Z θ r u +
        b * stageVecSubproblemObj w lam₃ X Z θ r v -
        a * b * (lam₃ * ∑ k : Fin K, (u k - v k) ^ 2) := by
  have hsc := hingeSum_pi_strongConvex_ineq (lam := lam₃)
    ((stagePairs T).filter (fun p ↦ p.1 ≤ r.castSucc ∧ r.succ ≤ p.2))
    (fun p ↦ positiveIndexSet Z p.1)
    (fun p hp ↦ hw p (Finset.mem_filter.mp hp).1)
    (fun _ ij k ↦ -(userLatentVec θ (X ij.1 ij.2).user k * itemLatentVec θ (X ij.1 ij.2).item k))
    (fun p ij ↦ (fun k ↦ 1 - ∑ r' ∈ Finset.univ.erase r,
      if p.1 ≤ r'.castSucc ∧ r'.succ ≤ p.2 then θ.stageVec r' k else 0) ⬝ᵥ
      (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k * itemLatentVec θ (X ij.1 ij.2).item k))
    (fun p ij ↦ (Z ij.1 ij.2).outcome p.2)
    (inv_nonneg.mpr (Nat.cast_nonneg (n * m))) hu hv ha hb hab
  simpa [stageVecSubproblemObj, dotProduct] using hsc

/-- Strong convexity of `stageVecSubproblemObj` with modulus $2 \lambda_3$ on
$\{\bm{q}_r \ge 0\}$. -/
theorem strongConvexOn_stageVecSubproblemObj {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} {w : Fin (T + 1) → Fin (T + 1) → ℝ}
    (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2) {lam₃ : ℝ} (hlam₃ : 0 < lam₃)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K)
    (r : Fin T) :
    StrongConvexOn {q_r : Fin K → ℝ | ∀ k, 0 ≤ q_r k} (2 * lam₃)
      (stageVecSubproblemObj w lam₃ X Z θ r) := by
  have hsc := strongConvexOn_hingeSum_pi_add_sq
    ((stagePairs T).filter (fun p ↦ p.1 ≤ r.castSucc ∧ r.succ ≤ p.2))
    (fun p ↦ positiveIndexSet Z p.1)
    (fun p hp ↦ hw p (Finset.mem_filter.mp hp).1)
    (fun _ ij k ↦ -(userLatentVec θ (X ij.1 ij.2).user k * itemLatentVec θ (X ij.1 ij.2).item k))
    (fun p ij ↦ (fun k ↦ 1 - ∑ r' ∈ Finset.univ.erase r,
      if p.1 ≤ r'.castSucc ∧ r'.succ ≤ p.2 then θ.stageVec r' k else 0) ⬝ᵥ
      (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k * itemLatentVec θ (X ij.1 ij.2).item k))
    (fun p ij ↦ (Z ij.1 ij.2).outcome p.2)
    (inv_nonneg.mpr (Nat.cast_nonneg (n * m))) hlam₃.le
  have heq :
      (fun v : Fin K → ℝ ↦
        ((n * m : ℕ) : ℝ)⁻¹ *
          (∑ p ∈ (stagePairs T).filter (fun p ↦ p.1 ≤ r.castSucc ∧ r.succ ≤ p.2),
            ∑ ij ∈ positiveIndexSet Z p.1,
              w p.1 p.2 * Optimization.hingeLoss ((Z ij.1 ij.2).outcome p.2 *
                (v ⬝ᵥ (fun k ↦ -(userLatentVec θ (X ij.1 ij.2).user k *
                  itemLatentVec θ (X ij.1 ij.2).item k)) +
                  (fun k ↦ 1 - ∑ r' ∈ Finset.univ.erase r,
                    if p.1 ≤ r'.castSucc ∧ r'.succ ≤ p.2 then θ.stageVec r' k else 0) ⬝ᵥ
                    (fun k ↦ userLatentVec θ (X ij.1 ij.2).user k *
                      itemLatentVec θ (X ij.1 ij.2).item k)))) +
          lam₃ * (∑ k : Fin K, v k ^ 2)) =
        stageVecSubproblemObj w lam₃ X Z θ r := by
    funext q_r
    simp [stageVecSubproblemObj, dotProduct]
  rwa [← heq]

end Papers.arxiv_2110_06116
