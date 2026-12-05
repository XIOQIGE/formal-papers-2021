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
public import Papers.arxiv_2110_06116.AlgorithmItemStage

/-!
# Block Product Space Representation and Uniform Blockwise Strong Convexity

This module packages `LatentFactorParams` as a dependent product of finite-dimensional Euclidean
blocks and verifies `Optimization.HasStronglyConvexBlocks` for the hinge-loss regularized empirical
objective $\tilde{l}_{nm}$ of Ben Dai, Xiaotong Shen, and Wei Pan, *Two-level monotonic multistage
recommender systems* (`arXiv:2110.06116v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06116.blockIndexEquiv`, `Papers.arxiv_2110_06116.blockTagDim`,
  `Papers.arxiv_2110_06116.blockDim`, `Papers.arxiv_2110_06116.LatentBlockSpace`,
  `Papers.arxiv_2110_06116.latentBlocksEquiv`,
  `Papers.arxiv_2110_06116.latentBlocksHomeomorph`
* `Papers.arxiv_2110_06116.nonnegBlockSet`, `Papers.arxiv_2110_06116.blockEmpiricalRegLoss`,
  `Papers.arxiv_2110_06116.blockStrongConvexModulus`,
  `Papers.arxiv_2110_06116.hasStronglyConvexBlocks_blockEmpiricalRegLoss`

## Source correspondence

Corresponds to the block-coordinate setup for Algorithm 1 and Lemma 3 in
`arXiv_sub.tex` (`arXiv:2110.06116v1`, lines 432–474, 743–744).

## Formalization Notes

None in this module (see `Papers/arxiv_2110_06116/README.md`).
-/

public section

namespace Papers.arxiv_2110_06116

open BigOperators Filter Matrix Set
open scoped Topology

/-! ### 1. Euclidean Block Product Representation and Strong Convexity -/

/-- Canonical decomposition of block index $b \in \mathrm{Fin}(1 + d_1 + 1 + d_2 + T)$ into the five
parameter groups $(\bm{A}, \bm{a}_1, \dots, \bm{a}_{d_1}, \bm{B}, \bm{b}_1, \dots, \bm{b}_{d_2},
\bm{q}_1, \dots, \bm{q}_T)$. -/
@[expose] def blockIndexEquiv (d₁ d₂ T : ℕ) :
    Fin (1 + d₁ + 1 + d₂ + T) ≃ Unit ⊕ Fin d₁ ⊕ Unit ⊕ Fin d₂ ⊕ Fin T :=
  let e1 : Fin (1 + d₁ + 1 + d₂ + T) ≃ (((Fin 1 ⊕ Fin d₁) ⊕ Fin 1) ⊕ Fin d₂) ⊕ Fin T :=
    (((finSumFinEquiv (m := 1 + d₁ + 1 + d₂) (n := T)).symm.trans
      (Equiv.sumCongr (finSumFinEquiv (m := 1 + d₁ + 1) (n := d₂)).symm (Equiv.refl _))).trans
      (Equiv.sumCongr (Equiv.sumCongr (finSumFinEquiv (m := 1 + d₁) (n := 1)).symm (Equiv.refl _))
        (Equiv.refl _))).trans
      (Equiv.sumCongr (Equiv.sumCongr (Equiv.sumCongr (finSumFinEquiv (m := 1) (n := d₁)).symm
        (Equiv.refl _)) (Equiv.refl _)) (Equiv.refl _))
  let e2 : (((Fin 1 ⊕ Fin d₁) ⊕ Fin 1) ⊕ Fin d₂) ⊕ Fin T ≃
      Fin 1 ⊕ Fin d₁ ⊕ Fin 1 ⊕ Fin d₂ ⊕ Fin T :=
    ((Equiv.sumAssoc ((Fin 1 ⊕ Fin d₁) ⊕ Fin 1) (Fin d₂) (Fin T)).trans
      (Equiv.sumAssoc (Fin 1 ⊕ Fin d₁) (Fin 1) (Fin d₂ ⊕ Fin T))).trans
      (Equiv.sumAssoc (Fin 1) (Fin d₁) (Fin 1 ⊕ Fin d₂ ⊕ Fin T))
  (e1.trans e2).trans
    (Equiv.sumCongr finOneEquiv (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr finOneEquiv (Equiv.refl _))))

/-- Euclidean dimension of each tagged parameter block. -/
abbrev blockTagDim (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) : Unit ⊕ Fin d₁ ⊕ Unit ⊕ Fin d₂ ⊕ Fin T → ℕ
  | Sum.inl () => K * p₁
  | Sum.inr (Sum.inl l) => nCat l * K
  | Sum.inr (Sum.inr (Sum.inl ())) => K * p₂
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) => mCat l * K
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => K

/-- Euclidean dimension of block $b \in \mathrm{Fin}(1 + d_1 + 1 + d_2 + T)$. -/
abbrev blockDim (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) (b : Fin (1 + d₁ + 1 + d₂ + T)) : ℕ :=
  blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K (blockIndexEquiv d₁ d₂ T b)

/-- Euclidean space carrier for block $b \in \mathrm{Fin}(1 + d_1 + 1 + d_2 + T)$. -/
abbrev LatentBlockSpace (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) (b : Fin (1 + d₁ + 1 + d₂ + T)) : Type :=
  EuclideanSpace ℝ (Fin (blockDim p₁ p₂ d₁ d₂ nCat mCat T K b))

lemma blockDim_def (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) (b : Fin (1 + d₁ + 1 + d₂ + T)) :
    blockDim p₁ p₂ d₁ d₂ nCat mCat T K b =
      blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K (blockIndexEquiv d₁ d₂ T b) := rfl

lemma blockTagDim_userMat (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) :
    blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K (Sum.inl ()) = K * p₁ := rfl

lemma blockTagDim_userCat (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) (l : Fin d₁) :
    blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K (Sum.inr (Sum.inl l)) = nCat l * K := rfl

lemma blockTagDim_itemMat (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) :
    blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K (Sum.inr (Sum.inr (Sum.inl ()))) = K * p₂ := rfl

lemma blockTagDim_itemCat (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) (l : Fin d₂) :
    blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) =
      mCat l * K := rfl

lemma blockTagDim_stage (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) (r : Fin T) :
    blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) = K := rfl

private lemma piCongrLeft_euclid_apply {α β : Type*} {dim : β → ℕ} (e : α ≃ β)
    (x : ∀ a, EuclideanSpace ℝ (Fin (dim (e a)))) {a : α} {b : β} (h : e a = b)
    (i : Fin (dim b)) :
    (Equiv.piCongrLeft (fun tag ↦ EuclideanSpace ℝ (Fin (dim tag))) e x b).ofLp i =
      (x a).ofLp (i.cast (by rw [h])) := by
  subst h
  exact congrArg (fun v : EuclideanSpace ℝ (Fin (dim (e a))) ↦ v.ofLp i)
    (Equiv.piCongrLeft_apply_apply (fun tag ↦ EuclideanSpace ℝ (Fin (dim tag))) e x a)

private def taggedBlocksEquiv (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) :
    LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K ≃
      ∀ tag : Unit ⊕ Fin d₁ ⊕ Unit ⊕ Fin d₂ ⊕ Fin T,
        EuclideanSpace ℝ (Fin (blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K tag)) where
  toFun θ tag :=
    match tag with
    | Sum.inl () =>
      WithLp.toLp 2 (fun idx : Fin (K * p₁) ↦
        let kc := finProdFinEquiv.symm idx; θ.userMat kc.1 kc.2)
    | Sum.inr (Sum.inl l) =>
      WithLp.toLp 2 (fun idx : Fin (nCat l * K) ↦
        let hk := finProdFinEquiv.symm idx; θ.userCat l hk.1 hk.2)
    | Sum.inr (Sum.inr (Sum.inl ())) =>
      WithLp.toLp 2 (fun idx : Fin (K * p₂) ↦
        let kc := finProdFinEquiv.symm idx; θ.itemMat kc.1 kc.2)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) =>
      WithLp.toLp 2 (fun idx : Fin (mCat l * K) ↦
        let hk := finProdFinEquiv.symm idx; θ.itemCat l hk.1 hk.2)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) =>
      WithLp.toLp 2 (θ.stageVec r)
  invFun x :=
    { userMat := Matrix.of fun k c ↦ x (Sum.inl ()) (finProdFinEquiv (k, c))
      itemMat := Matrix.of fun k c ↦
        x (Sum.inr (Sum.inr (Sum.inl ()))) (finProdFinEquiv (k, c))
      userCat := fun l h k ↦ x (Sum.inr (Sum.inl l)) (finProdFinEquiv (h, k))
      itemCat := fun l h k ↦ x (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) (finProdFinEquiv (h, k))
      stageVec := fun r k ↦ x (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) k }
  left_inv θ := by
    ext <;> simp [finProdFinEquiv.symm_apply_apply]
  right_inv x := by
    funext tag
    rcases tag with u | l | u | l | r
    · cases u
      ext idx
      exact congrArg ((x (Sum.inl ())).ofLp) (finProdFinEquiv.apply_symm_apply idx)
    · ext idx
      exact congrArg ((x (Sum.inr (Sum.inl l))).ofLp) (finProdFinEquiv.apply_symm_apply idx)
    · cases u; ext idx; exact congrArg ((x (Sum.inr (Sum.inr (Sum.inl ())))).ofLp)
        (finProdFinEquiv.apply_symm_apply idx)
    · ext idx; exact congrArg ((x (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))).ofLp)
        (finProdFinEquiv.apply_symm_apply idx)
    · ext k; rfl

/-- Canonical product-block equivalence between `LatentFactorParams` and the dependent Euclidean
product `∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace ... b`. -/
def latentBlocksEquiv (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ) (T K : ℕ) :
    LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K ≃
      ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b :=
  (taggedBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).trans
    (Equiv.piCongrLeft
      (fun tag ↦ EuclideanSpace ℝ (Fin (blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K tag)))
      (blockIndexEquiv d₁ d₂ T)).symm

/-- Induced metric space structure on `LatentFactorParams` via `latentBlocksEquiv`. -/
noncomputable instance instMetricSpaceLatentFactorParams {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} :
    MetricSpace (LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :=
  MetricSpace.induced (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K)
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).injective inferInstance

/-- Homeomorphism between `LatentFactorParams` and the dependent Euclidean block product. -/
noncomputable def latentBlocksHomeomorph (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) :
    LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K ≃ₜ
      ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b where
  toEquiv := latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K
  continuous_toFun :=
    (Isometry.of_dist_eq
      (f := latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K) fun _ _ ↦ rfl).continuous
  continuous_invFun := by
    have hind : Topology.IsInducing (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K) :=
      ⟨rfl⟩
    rw [hind.continuous_iff]
    change Continuous (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K ∘
      (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm)
    rw [show (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K ∘
        (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm) = id from
      funext (Equiv.apply_symm_apply _)]
    exact continuous_id

/-- Coordinatewise nonnegativity constraint set on each Euclidean block. -/
def nonnegBlockSet {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (b : Fin (1 + d₁ + 1 + d₂ + T)) :
    Set (LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :=
  {v | ∀ i, 0 ≤ v i}

@[simp]
theorem mem_nonnegBlockSet_iff {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} {b : Fin (1 + d₁ + 1 + d₂ + T)}
    {v : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b} :
    v ∈ nonnegBlockSet b ↔ ∀ i, 0 ≤ v i := by rfl

lemma nonnegBlockSet_nonempty {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (b : Fin (1 + d₁ + 1 + d₂ + T)) :
    (nonnegBlockSet (p₁ := p₁) (p₂ := p₂) (nCat := nCat) (mCat := mCat)
      (T := T) (K := K) b).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

lemma isClosed_nonnegBlockSet {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (b : Fin (1 + d₁ + 1 + d₂ + T)) :
    IsClosed (nonnegBlockSet (p₁ := p₁) (p₂ := p₂) (nCat := nCat) (mCat := mCat)
      (T := T) (K := K) b) := by
  have heq :
      nonnegBlockSet (p₁ := p₁) (p₂ := p₂) (nCat := nCat) (mCat := mCat) (T := T) (K := K) b =
        ⋂ i, {v : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b | 0 ≤ v i} := by
    ext v; simp [nonnegBlockSet]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)

private lemma convex_nonnegBlockSet {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ}
    {T K : ℕ} (b : Fin (1 + d₁ + 1 + d₂ + T)) :
    Convex ℝ (nonnegBlockSet (p₁ := p₁) (p₂ := p₂) (nCat := nCat) (mCat := mCat)
      (T := T) (K := K) b) := by
  intro u hu v hv a c ha hc _ i
  exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hc (hv i))

lemma latentBlocksEquiv_mem_pi_iff {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    (∀ b, latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b ∈ nonnegBlockSet b) ↔
      θ.IsNonneg := by
  rw [LatentFactorParams.isNonneg_iff]
  have hcast : ∀ (b : Fin (1 + d₁ + 1 + d₂ + T))
      (t : Unit ⊕ Fin d₁ ⊕ Unit ⊕ Fin d₂ ⊕ Fin T) (hb : blockIndexEquiv d₁ d₂ T b = t)
      (i : Fin (blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K t)),
      latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b
          (i.cast (by simp [blockDim, hb])) =
        (taggedBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ t).ofLp i := by
    intro b t hb i
    change ((taggedBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ (blockIndexEquiv d₁ d₂ T b)).ofLp
      (i.cast (by simp [hb]))) = _
    subst hb; rfl
  constructor
  · intro hmem
    refine ⟨fun k c ↦ ?_, fun k c ↦ ?_, fun l h k ↦ ?_, fun l h k ↦ ?_, fun r k ↦ ?_⟩
    · let b := (blockIndexEquiv d₁ d₂ T).symm (Sum.inl ())
      have hb : blockIndexEquiv d₁ d₂ T b = Sum.inl () :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have h0 := hmem b ((finProdFinEquiv (k, c)).cast (by simp [blockDim, blockTagDim, hb]))
      change 0 ≤ latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b
        ((finProdFinEquiv (k, c)).cast (by simp [blockDim, blockTagDim, hb])) at h0
      rw [hcast b (Sum.inl ()) hb (finProdFinEquiv (k, c))] at h0
      dsimp only [taggedBlocksEquiv, Equiv.coe_fn_mk] at h0
      simpa only [WithLp.toLp_ofLp, finProdFinEquiv.symm_apply_apply] using h0
    · let b := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inl ())))
      have hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inl ())) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have h0 := hmem b ((finProdFinEquiv (k, c)).cast (by simp [blockDim, blockTagDim, hb]))
      change 0 ≤ latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b
        ((finProdFinEquiv (k, c)).cast (by simp [blockDim, blockTagDim, hb])) at h0
      rw [hcast b (Sum.inr (Sum.inr (Sum.inl ()))) hb (finProdFinEquiv (k, c))] at h0
      dsimp only [taggedBlocksEquiv, Equiv.coe_fn_mk] at h0
      simpa only [WithLp.toLp_ofLp, finProdFinEquiv.symm_apply_apply] using h0
    · let b := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inl l))
      have hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inl l) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have h0 := hmem b ((finProdFinEquiv (h, k)).cast (by simp [blockDim, blockTagDim, hb]))
      change 0 ≤ latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b
        ((finProdFinEquiv (h, k)).cast (by simp [blockDim, blockTagDim, hb])) at h0
      rw [hcast b (Sum.inr (Sum.inl l)) hb (finProdFinEquiv (h, k))] at h0
      dsimp only [taggedBlocksEquiv, Equiv.coe_fn_mk] at h0
      simpa only [WithLp.toLp_ofLp, finProdFinEquiv.symm_apply_apply] using h0
    · let b := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
      have hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have h0 := hmem b ((finProdFinEquiv (h, k)).cast (by simp [blockDim, blockTagDim, hb]))
      change 0 ≤ latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b
        ((finProdFinEquiv (h, k)).cast (by simp [blockDim, blockTagDim, hb])) at h0
      rw [hcast b (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) hb (finProdFinEquiv (h, k))] at h0
      dsimp only [taggedBlocksEquiv, Equiv.coe_fn_mk] at h0
      simpa only [WithLp.toLp_ofLp, finProdFinEquiv.symm_apply_apply] using h0
    · let b := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))
      have hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have h0 := hmem b (k.cast (by simp [blockDim, blockTagDim, hb]))
      change 0 ≤ latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b
        (k.cast (by simp [blockDim, blockTagDim, hb])) at h0
      rw [hcast b (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) hb k] at h0
      dsimp only [taggedBlocksEquiv, Equiv.coe_fn_mk] at h0
      simpa only [WithLp.toLp_ofLp] using h0
  · rintro ⟨hA, hB, ha, hb, hq⟩ b i
    have htag : ∃ tag, blockIndexEquiv d₁ d₂ T b = tag := ⟨_, rfl⟩
    rcases htag with ⟨u | l | u | l | r, htag⟩
    · cases u
      have hi := hcast b (Sum.inl ()) htag (i.cast (by simp [blockDim, htag]))
      have hi' : latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b i =
          (taggedBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ (Sum.inl ())).ofLp
            (i.cast (by simp [blockDim, htag])) := by simpa using hi
      change 0 ≤ latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b i
      rw [hi']
      exact hA _ _
    · have hi := hcast b (Sum.inr (Sum.inl l)) htag (i.cast (by simp [blockDim, htag]))
      have hi' : latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b i =
          (taggedBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ (Sum.inr (Sum.inl l))).ofLp
            (i.cast (by simp [blockDim, htag])) := by simpa using hi
      change 0 ≤ latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b i
      rw [hi']
      exact ha l _ _
    · cases u
      have hi := hcast b (Sum.inr (Sum.inr (Sum.inl ()))) htag (i.cast (by simp [blockDim, htag]))
      have hi' : latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b i =
          (taggedBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ
            (Sum.inr (Sum.inr (Sum.inl ())))).ofLp (i.cast (by simp [blockDim, htag])) := by
        simpa using hi
      change 0 ≤ latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b i
      rw [hi']
      exact hB _ _
    · have hi := hcast b (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) htag
        (i.cast (by simp [blockDim, htag]))
      have hi' : latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b i =
          (taggedBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ
            (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))).ofLp
            (i.cast (by simp [blockDim, htag])) := by simpa using hi
      change 0 ≤ latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b i
      rw [hi']
      exact hb l _ _
    · have hi := hcast b (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) htag
        (i.cast (by simp [blockDim, htag]))
      have hi' : latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b i =
          (taggedBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))).ofLp
            (i.cast (by simp [blockDim, htag])) := by simpa using hi
      change 0 ≤ latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b i
      rw [hi']
      exact hq r _

/-- Regularized empirical hinge objective transported onto the Euclidean block product space. -/
noncomputable def blockEmpiricalRegLoss {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) : ℝ :=
  empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
    ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x)

/-- Blockwise strong convexity modulus $(2 \lambda_1, 2 \lambda_2, 2 \lambda_3)$ across the
parameter blocks. -/
def blockStrongConvexModulus (d₁ d₂ T : ℕ) (lam₁ lam₂ lam₃ : ℝ)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) : ℝ :=
  match blockIndexEquiv d₁ d₂ T b with
  | Sum.inl () => 2 * lam₁
  | Sum.inr (Sum.inl _) => 2 * lam₂
  | Sum.inr (Sum.inr (Sum.inl ())) => 2 * lam₁
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 2 * lam₂
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 2 * lam₃

lemma latentBlocksEquiv_symm_apply_userMat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (hb : blockIndexEquiv d₁ d₂ T b = Sum.inl ())
    (k : Fin K) (c : Fin p₁) :
    ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).userMat k c =
      x b ((finProdFinEquiv (k, c)).cast (by simp [blockDim, blockTagDim, hb])) := by
  simp only [latentBlocksEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, taggedBlocksEquiv,
    Equiv.coe_fn_symm_mk, Matrix.of_apply]
  exact piCongrLeft_euclid_apply (dim := blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K)
    (blockIndexEquiv d₁ d₂ T) x hb (finProdFinEquiv (k, c))

lemma latentBlocksEquiv_symm_apply_itemMat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T))
    (hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inl ())))
    (k : Fin K) (c : Fin p₂) :
    ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).itemMat k c =
      x b ((finProdFinEquiv (k, c)).cast (by simp [blockDim, blockTagDim, hb])) := by
  simp only [latentBlocksEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, taggedBlocksEquiv,
    Equiv.coe_fn_symm_mk, Matrix.of_apply]
  exact piCongrLeft_euclid_apply (dim := blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K)
    (blockIndexEquiv d₁ d₂ T) x hb (finProdFinEquiv (k, c))

lemma latentBlocksEquiv_symm_apply_userCat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (l : Fin d₁)
    (hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inl l))
    (h : Fin (nCat l)) (k : Fin K) :
    ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).userCat l h k =
      x b ((finProdFinEquiv (h, k)).cast (by simp [blockDim, blockTagDim, hb])) := by
  simp only [latentBlocksEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, taggedBlocksEquiv,
    Equiv.coe_fn_symm_mk]
  exact piCongrLeft_euclid_apply (dim := blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K)
    (blockIndexEquiv d₁ d₂ T) x hb (finProdFinEquiv (h, k))

lemma latentBlocksEquiv_symm_apply_itemCat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (l : Fin d₂)
    (hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
    (h : Fin (mCat l)) (k : Fin K) :
    ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).itemCat l h k =
      x b ((finProdFinEquiv (h, k)).cast (by simp [blockDim, blockTagDim, hb])) := by
  simp only [latentBlocksEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, taggedBlocksEquiv,
    Equiv.coe_fn_symm_mk]
  exact piCongrLeft_euclid_apply (dim := blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K)
    (blockIndexEquiv d₁ d₂ T) x hb (finProdFinEquiv (h, k))

lemma latentBlocksEquiv_symm_apply_stageVec {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (r : Fin T)
    (hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))
    (k : Fin K) :
    ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).stageVec r k =
      x b (k.cast (by simp [blockDim, blockTagDim, hb])) := by
  simp only [latentBlocksEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, taggedBlocksEquiv,
    Equiv.coe_fn_symm_mk]
  exact piCongrLeft_euclid_apply (dim := blockTagDim p₁ p₂ d₁ d₂ nCat mCat T K)
    (blockIndexEquiv d₁ d₂ T) x hb k

private lemma block_ne_of_tag_ne {d₁ d₂ T : ℕ} {b b' : Fin (1 + d₁ + 1 + d₂ + T)}
    {t : Unit ⊕ Fin d₁ ⊕ Unit ⊕ Fin d₂ ⊕ Fin T}
    (hb : blockIndexEquiv d₁ d₂ T b' = t) (hne : blockIndexEquiv d₁ d₂ T b ≠ t) : b' ≠ b :=
  fun h ↦ hne (h ▸ hb)

private lemma symm_update_userMat_of_tag_ne {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (hb : blockIndexEquiv d₁ d₂ T b ≠ Sum.inl ())
    (u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm (Function.update x b u)).userMat =
      ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).userMat := by
  ext k c
  let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inl ())
  have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inl () :=
    (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
  rw [latentBlocksEquiv_symm_apply_userMat _ b' hb' k c,
    Function.update_of_ne (block_ne_of_tag_ne hb' hb),
    ← latentBlocksEquiv_symm_apply_userMat x b' hb' k c]

private lemma symm_update_itemMat_of_tag_ne {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T))
    (hb : blockIndexEquiv d₁ d₂ T b ≠ Sum.inr (Sum.inr (Sum.inl ())))
    (u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm (Function.update x b u)).itemMat =
      ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).itemMat := by
  ext k c
  let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inl ())))
  have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inr (Sum.inl ())) :=
    (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
  rw [latentBlocksEquiv_symm_apply_itemMat _ b' hb' k c,
    Function.update_of_ne (block_ne_of_tag_ne hb' hb),
    ← latentBlocksEquiv_symm_apply_itemMat x b' hb' k c]

private lemma symm_update_userCat_of_tag_ne {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (l : Fin d₁)
    (hb : blockIndexEquiv d₁ d₂ T b ≠ Sum.inr (Sum.inl l))
    (u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm (Function.update x b u)).userCat l =
      ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).userCat l := by
  ext h k
  let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inl l))
  have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inl l) :=
    (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
  rw [latentBlocksEquiv_symm_apply_userCat _ b' l hb' h k,
    Function.update_of_ne (block_ne_of_tag_ne hb' hb),
    ← latentBlocksEquiv_symm_apply_userCat x b' l hb' h k]

private lemma symm_update_itemCat_of_tag_ne {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (l : Fin d₂)
    (hb : blockIndexEquiv d₁ d₂ T b ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
    (u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm (Function.update x b u)).itemCat l =
      ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).itemCat l := by
  ext h k
  let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
  have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) :=
    (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
  rw [latentBlocksEquiv_symm_apply_itemCat _ b' l hb' h k,
    Function.update_of_ne (block_ne_of_tag_ne hb' hb),
    ← latentBlocksEquiv_symm_apply_itemCat x b' l hb' h k]

private lemma symm_update_stageVec_of_tag_ne {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (r : Fin T)
    (hb : blockIndexEquiv d₁ d₂ T b ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))
    (u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm (Function.update x b u)).stageVec r =
      ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).stageVec r := by
  ext k
  let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))
  have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) :=
    (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
  rw [latentBlocksEquiv_symm_apply_stageVec _ b' r hb' k,
    Function.update_of_ne (block_ne_of_tag_ne hb' hb),
    ← latentBlocksEquiv_symm_apply_stageVec x b' r hb' k]

lemma latentBlocksEquiv_symm_update_A {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (hb : blockIndexEquiv d₁ d₂ T b = Sum.inl ())
    (u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm (Function.update x b u) =
      {(latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x with
        userMat := Matrix.of fun k c ↦
          u ((finProdFinEquiv (k, c)).cast (by simp [blockDim, blockTagDim, hb]))} := by
  ext
  · rename_i k c
    rw [latentBlocksEquiv_symm_apply_userMat _ b hb k c, Function.update_self]; rfl
  · rename_i k c
    exact congrFun (congrFun (symm_update_itemMat_of_tag_ne x b (by simp [hb]) u) k) c
  · rename_i l h k
    exact congrFun (congrFun (symm_update_userCat_of_tag_ne x b l (by simp [hb]) u) h) k
  · rename_i l h k
    exact congrFun (congrFun (symm_update_itemCat_of_tag_ne x b l (by simp [hb]) u) h) k
  · rename_i r k
    exact congrFun (symm_update_stageVec_of_tag_ne x b r (by simp [hb]) u) k

lemma latentBlocksEquiv_symm_update_userCat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (l : Fin d₁)
    (hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inl l))
    (u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm (Function.update x b u) =
      {(latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x with
        userCat := Function.update
          ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).userCat l
          (fun h k ↦
            u ((finProdFinEquiv (h, k)).cast (by simp [blockDim, blockTagDim, hb])))} := by
  ext
  · rename_i k c
    exact congrFun (congrFun (symm_update_userMat_of_tag_ne x b (by simp [hb]) u) k) c
  · rename_i k c
    exact congrFun (congrFun (symm_update_itemMat_of_tag_ne x b (by simp [hb]) u) k) c
  · rename_i l' h k
    dsimp only
    by_cases hl : l' = l
    · subst hl
      rw [latentBlocksEquiv_symm_apply_userCat _ b l' hb h k, Function.update_self,
        Function.update_self]
    · rw [Function.update_of_ne hl]
      exact congrFun (congrFun (symm_update_userCat_of_tag_ne x b l'
        (by simp [hb, Ne.symm hl]) u) h) k
  · rename_i l' h k
    exact congrFun (congrFun (symm_update_itemCat_of_tag_ne x b l' (by simp [hb]) u) h) k
  · rename_i r k
    exact congrFun (symm_update_stageVec_of_tag_ne x b r (by simp [hb]) u) k

lemma latentBlocksEquiv_symm_update_B {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T))
    (hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inl ())))
    (u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm (Function.update x b u) =
      {(latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x with
        itemMat := Matrix.of fun k c ↦
          u ((finProdFinEquiv (k, c)).cast (by simp [blockDim, blockTagDim, hb]))} := by
  ext
  · rename_i k c
    exact congrFun (congrFun (symm_update_userMat_of_tag_ne x b (by simp [hb]) u) k) c
  · rename_i k c
    rw [latentBlocksEquiv_symm_apply_itemMat _ b hb k c, Function.update_self]; rfl
  · rename_i l h k
    exact congrFun (congrFun (symm_update_userCat_of_tag_ne x b l (by simp [hb]) u) h) k
  · rename_i l h k
    exact congrFun (congrFun (symm_update_itemCat_of_tag_ne x b l (by simp [hb]) u) h) k
  · rename_i r k
    exact congrFun (symm_update_stageVec_of_tag_ne x b r (by simp [hb]) u) k

lemma latentBlocksEquiv_symm_update_itemCat {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (l : Fin d₂)
    (hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
    (u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm (Function.update x b u) =
      {(latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x with
        itemCat := Function.update
          ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).itemCat l
          (fun h k ↦
            u ((finProdFinEquiv (h, k)).cast (by simp [blockDim, blockTagDim, hb])))} := by
  ext
  · rename_i k c
    exact congrFun (congrFun (symm_update_userMat_of_tag_ne x b (by simp [hb]) u) k) c
  · rename_i k c
    exact congrFun (congrFun (symm_update_itemMat_of_tag_ne x b (by simp [hb]) u) k) c
  · rename_i l' h k
    exact congrFun (congrFun (symm_update_userCat_of_tag_ne x b l' (by simp [hb]) u) h) k
  · rename_i l' h k
    dsimp only
    by_cases hl : l' = l
    · subst hl
      rw [latentBlocksEquiv_symm_apply_itemCat _ b l' hb h k, Function.update_self,
        Function.update_self]
    · rw [Function.update_of_ne hl]
      exact congrFun (congrFun (symm_update_itemCat_of_tag_ne x b l'
        (by simp [hb, Ne.symm hl]) u) h) k
  · rename_i r k
    exact congrFun (symm_update_stageVec_of_tag_ne x b r (by simp [hb]) u) k

lemma latentBlocksEquiv_symm_update_stage {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ}
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b)
    (b : Fin (1 + d₁ + 1 + d₂ + T)) (r : Fin T)
    (hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))
    (u : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm (Function.update x b u) =
      {(latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x with
        stageVec := Function.update
          ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x).stageVec r
          (fun k ↦ u (k.cast (by simp [blockDim, blockTagDim, hb])))} := by
  ext
  · rename_i k c
    exact congrFun (congrFun (symm_update_userMat_of_tag_ne x b (by simp [hb]) u) k) c
  · rename_i k c
    exact congrFun (congrFun (symm_update_itemMat_of_tag_ne x b (by simp [hb]) u) k) c
  · rename_i l' h k
    exact congrFun (congrFun (symm_update_userCat_of_tag_ne x b l' (by simp [hb]) u) h) k
  · rename_i l' h k
    exact congrFun (congrFun (symm_update_itemCat_of_tag_ne x b l' (by simp [hb]) u) h) k
  · rename_i r' k
    dsimp only
    by_cases hr : r' = r
    · subst hr
      rw [latentBlocksEquiv_symm_apply_stageVec _ b r' hb k, Function.update_self,
        Function.update_self]
    · rw [Function.update_of_ne hr]
      exact congrFun (symm_update_stageVec_of_tag_ne x b r' (by simp [hb, Ne.symm hr]) u) k

private lemma continuous_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_blockEmpiricalRegLoss {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T) :
    Continuous (blockEmpiricalRegLoss (p₁ := p₁) (p₂ := p₂) (nCat := nCat) (mCat := mCat)
      (T := T) (K := K) w lam₁ lam₂ lam₃ X Z) := by
  have hcoord : ∀ idx : ParamCoord p₁ p₂ d₁ d₂ nCat mCat T K,
      Continuous (fun x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T),
        LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b ↦
        paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K
          ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x) idx) := by
    rintro ⟨(c | c | ⟨l, h⟩ | ⟨l, h⟩) | r, k⟩
    · let b := (blockIndexEquiv d₁ d₂ T).symm (Sum.inl ())
      have hb : blockIndexEquiv d₁ d₂ T b = Sum.inl () :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have heq : (fun x : ∀ b, LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b ↦
          paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K
            ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x) (Sum.inl (Sum.inl c), k)) =
          fun x ↦ x b ((finProdFinEquiv (k, c)).cast (by simp [blockDim, blockTagDim, hb])) := by
        ext x
        rw [paramCoordEquiv_apply_userMat, latentBlocksEquiv_symm_apply_userMat x b hb k c]
      rw [heq]
      exact (PiLp.continuous_apply 2 _ _).comp (continuous_apply b)
    · let b := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inl ())))
      have hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inl ())) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have heq : (fun x : ∀ b, LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b ↦
          paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K
            ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x)
            (Sum.inl (Sum.inr (Sum.inl c)), k)) =
          fun x ↦ x b ((finProdFinEquiv (k, c)).cast (by simp [blockDim, blockTagDim, hb])) := by
        ext x
        rw [paramCoordEquiv_apply_itemMat, latentBlocksEquiv_symm_apply_itemMat x b hb k c]
      rw [heq]
      exact (PiLp.continuous_apply 2 _ _).comp (continuous_apply b)
    · let b := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inl l))
      have hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inl l) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have heq : (fun x : ∀ b, LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b ↦
          paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K
            ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x)
            (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨l, h⟩))), k)) =
          fun x ↦ x b ((finProdFinEquiv (h, k)).cast (by simp [blockDim, blockTagDim, hb])) := by
        ext x
        rw [paramCoordEquiv_apply_userCat, latentBlocksEquiv_symm_apply_userCat x b l hb h k]
      rw [heq]
      exact (PiLp.continuous_apply 2 _ _).comp (continuous_apply b)
    · let b := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
      have hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have heq : (fun x : ∀ b, LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b ↦
          paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K
            ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x)
            (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨l, h⟩))), k)) =
          fun x ↦ x b ((finProdFinEquiv (h, k)).cast (by simp [blockDim, blockTagDim, hb])) := by
        ext x
        rw [paramCoordEquiv_apply_itemCat, latentBlocksEquiv_symm_apply_itemCat x b l hb h k]
      rw [heq]
      exact (PiLp.continuous_apply 2 _ _).comp (continuous_apply b)
    · let b := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))
      have hb : blockIndexEquiv d₁ d₂ T b = Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have heq : (fun x : ∀ b, LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b ↦
          paramCoordEquiv p₁ p₂ d₁ d₂ nCat mCat T K
            ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x) (Sum.inr r, k)) =
          fun x ↦ x b (k.cast (by simp [blockDim, blockTagDim, hb])) := by
        ext x
        rw [paramCoordEquiv_apply_stageVec, latentBlocksEquiv_symm_apply_stageVec x b r hb k]
      rw [heq]
      exact (PiLp.continuous_apply 2 _ _).comp (continuous_apply b)
  have hu : ∀ i j k,
      Continuous (fun x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T),
        LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b ↦
        userLatentVec ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x) (X i j).user k) := by
    intro i j k
    simp_rw [userLatentVec_apply, ← paramCoordEquiv_apply_userMat, ← paramCoordEquiv_apply_userCat]
    exact Continuous.add
      (continuous_finset_sum _ fun c _ ↦
        (hcoord (Sum.inl (Sum.inl c), k)).mul continuous_const)
      (continuous_finset_sum _ fun l _ ↦
        hcoord (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨l, (X i j).user.cat l⟩))), k))
  have hv : ∀ i j k,
      Continuous (fun x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T),
        LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b ↦
        itemLatentVec ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x) (X i j).item k) := by
    intro i j k
    simp_rw [itemLatentVec_apply, ← paramCoordEquiv_apply_itemMat, ← paramCoordEquiv_apply_itemCat]
    exact Continuous.add
      (continuous_finset_sum _ fun c _ ↦
        (hcoord (Sum.inl (Sum.inr (Sum.inl c)), k)).mul continuous_const)
      (continuous_finset_sum _ fun l _ ↦
        hcoord (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨l, (X i j).item.cat l⟩))), k))
  have hq : ∀ t' t k,
      Continuous (fun x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T),
        LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b ↦
        stageFactorVec ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x) t' t k) := by
    intro t' t k
    simp_rw [stageFactorVec_apply]
    refine continuous_const.sub (continuous_finset_sum _ fun r _ ↦ ?_)
    by_cases hr : t' ≤ r.castSucc ∧ r.succ ≤ t
    · simp only [hr, and_self, ↓reduceIte, ← paramCoordEquiv_apply_stageVec]
      exact hcoord (Sum.inr r, k)
    · simp only [hr, ↓reduceIte]; exact continuous_const
  have hscore : ∀ i j t' t,
      Continuous (fun x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T),
        LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b ↦
        latentPairScore ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x)
          (X i j) t' t) := by
    intro i j t' t
    simp_rw [latentPairScore_eq_sum_stageFactorVec]
    exact continuous_finset_sum _ fun k _ ↦ ((hu i j k).mul (hv i j k)).mul (hq t' t k)
  have hreg :
      Continuous (fun x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T),
        LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b ↦
        regPenalty lam₁ lam₂ lam₃ ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x)) := by
    simp_rw [regPenalty_def, ← paramCoordEquiv_apply_userMat, ← paramCoordEquiv_apply_itemMat,
      ← paramCoordEquiv_apply_userCat, ← paramCoordEquiv_apply_itemCat,
      ← paramCoordEquiv_apply_stageVec]
    refine ((continuous_const.mul
      ((continuous_finset_sum _ fun k _ ↦ continuous_finset_sum _ fun c _ ↦
        (hcoord (Sum.inl (Sum.inl c), k)).pow 2).add
      (continuous_finset_sum _ fun k _ ↦ continuous_finset_sum _ fun c _ ↦
        (hcoord (Sum.inl (Sum.inr (Sum.inl c)), k)).pow 2))).add
      (continuous_const.mul
      ((continuous_finset_sum _ fun l _ ↦ continuous_finset_sum _ fun h _ ↦
        continuous_finset_sum _ fun k _ ↦
          (hcoord (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨l, h⟩))), k)).pow 2).add
      (continuous_finset_sum _ fun l _ ↦ continuous_finset_sum _ fun h _ ↦
        continuous_finset_sum _ fun k _ ↦
          (hcoord (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨l, h⟩))), k)).pow 2)))).add
      (continuous_const.mul
      (continuous_finset_sum _ fun r _ ↦ continuous_finset_sum _ fun k _ ↦
        (hcoord (Sum.inr r, k)).pow 2))
  unfold blockEmpiricalRegLoss
  simp_rw [empiricalRegLoss_def]
  refine (continuous_const.mul (continuous_finset_sum _ fun p _ ↦
    continuous_finset_sum _ fun ij _ ↦ continuous_const.mul
      (Optimization.continuous_hingeLoss.comp
        (continuous_const.mul (hscore ij.1 ij.2 p.1 p.2))))).add hreg

private lemma norm_sq_cast_finProdFinEquiv {n₁ n₂ D : ℕ} (hdim : D = n₁ * n₂)
    (u v : EuclideanSpace ℝ (Fin D)) :
    (∑ i : Fin n₁, ∑ j : Fin n₂,
      (u ((finProdFinEquiv (i, j)).cast hdim.symm) -
        v ((finProdFinEquiv (i, j)).cast hdim.symm)) ^ 2) = ‖u - v‖ ^ 2 := by
  let eCast : Fin (n₁ * n₂) ≃ Fin D :=
    ⟨fun i ↦ i.cast hdim.symm, fun j ↦ j.cast hdim, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
  rw [EuclideanSpace.norm_sq_eq, ← (Equiv.sum_comp eCast _),
    ← (Equiv.sum_comp finProdFinEquiv _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [eCast, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_piCongrLeft_symm {α β : Type*} {dim : β → ℕ} (e : α ≃ β)
    (f : ∀ b, EuclideanSpace ℝ (Fin (dim b))) {a : α} {b : β} (h : e a = b) :
    ‖(Equiv.piCongrLeft (fun tag ↦ EuclideanSpace ℝ (Fin (dim tag))) e).symm f a‖ ^ 2 =
      ‖f b‖ ^ 2 := by
  subst h; rfl

private lemma strongConvex_add_const {U0 Ua Uc R m a c : ℝ} (hac : a + c = 1)
    (h : U0 ≤ a * Ua + c * Uc - m) :
    U0 + R ≤ a * (Ua + R) + c * (Uc + R) - m := by
  have hR : a * R + c * R = R := by rw [← add_mul, hac, one_mul]
  linarith

lemma hasStronglyConvexBlocks_blockEmpiricalRegLoss {n m p₁ p₂ d₁ d₂ : ℕ}
    {nCat : Fin d₁ → ℕ} {mCat : Fin d₂ → ℕ} {T K : ℕ}
    {w : Fin (T + 1) → Fin (T + 1) → ℝ} (hw : ∀ p ∈ stagePairs T, 0 ≤ w p.1 p.2)
    {lam₁ lam₂ lam₃ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T) :
    Optimization.HasStronglyConvexBlocks
      (nonnegBlockSet (p₁ := p₁) (p₂ := p₂) (nCat := nCat) (mCat := mCat) (T := T) (K := K))
      (blockStrongConvexModulus d₁ d₂ T lam₁ lam₂ lam₃)
      (blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z) := by
  rw [Optimization.hasStronglyConvexBlocks_iff]
  refine ⟨nonnegBlockSet_nonempty, isClosed_nonnegBlockSet, fun b ↦ ?_,
    (continuous_blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z).continuousOn, fun x _ b ↦ ?_⟩
  · dsimp only [blockStrongConvexModulus]
    rcases blockIndexEquiv d₁ d₂ T b with ⟨⟩ | _ | ⟨⟩ | _ | _ <;> positivity
  · have hb_eq : b = (blockIndexEquiv d₁ d₂ T).symm (blockIndexEquiv d₁ d₂ T b) :=
      ((blockIndexEquiv d₁ d₂ T).symm_apply_apply b).symm
    let θ := (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x
    rw [hb_eq]
    dsimp only [blockStrongConvexModulus]
    rw [Equiv.apply_symm_apply]
    rcases blockIndexEquiv d₁ d₂ T b with ⟨⟩ | l | ⟨⟩ | l | r
    · let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inl ())
      have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inl () :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K b' = K * p₁ := by
        simp [blockDim, blockTagDim, hb']
      refine ⟨convex_nonnegBlockSet _, fun u hu v hv a c ha hc hac ↦ ?_⟩
      dsimp only [blockEmpiricalRegLoss]
      rw [latentBlocksEquiv_symm_update_A x b' hb',
        latentBlocksEquiv_symm_update_A x b' hb',
        latentBlocksEquiv_symm_update_A x b' hb']
      simp only [empiricalRegLoss_with_userMat_eq, smul_eq_mul]
      let toMat : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b' → Matrix (Fin K) (Fin p₁) ℝ :=
        fun y ↦ Matrix.of fun k col ↦ y ((finProdFinEquiv (k, col)).cast hdim.symm)
      have hsc := userMatSubproblemObj_strongConvex_ineq hw (lam₁ := lam₁) X Z θ
        (A := toMat u) (fun k col ↦ hu _) (B := toMat v) (fun k col ↦ hv _) ha hc hac
      have hlin : toMat (a • u + c • v) = a • toMat u + c • toMat v := by
        ext k col; simp [toMat]
      have hnorm_eq : (∑ k : Fin K, ∑ col : Fin p₁, (toMat u k col - toMat v k col) ^ 2) =
          ‖u - v‖ ^ 2 :=
        norm_sq_cast_finProdFinEquiv hdim u v
      have hlin_mat : (Matrix.of fun k col ↦ (a • u + c • v)
          ((finProdFinEquiv (k, col)).cast hdim.symm)) =
          toMat (a • u + c • v) := rfl
      have hu_mat : (Matrix.of fun k col ↦
          u ((finProdFinEquiv (k, col)).cast hdim.symm)) =
          toMat u := rfl
      have hv_mat : (Matrix.of fun k col ↦
          v ((finProdFinEquiv (k, col)).cast hdim.symm)) =
          toMat v := rfl
      rw [hlin_mat, hu_mat, hv_mat, hlin]
      dsimp only [θ] at hsc
      rw [hnorm_eq] at hsc
      have hm : (2 * lam₁ / 2 : ℝ) = lam₁ := by ring
      rw [hm]
      exact strongConvex_add_const hac hsc
    · let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inl l))
      have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inl l) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K b' = nCat l * K := by
        simp [blockDim, blockTagDim, hb']
      refine ⟨convex_nonnegBlockSet _, fun u hu v hv a c ha hc hac ↦ ?_⟩
      dsimp only [blockEmpiricalRegLoss]
      rw [latentBlocksEquiv_symm_update_userCat x b' l hb',
        latentBlocksEquiv_symm_update_userCat x b' l hb',
        latentBlocksEquiv_symm_update_userCat x b' l hb']
      simp only [empiricalRegLoss_with_userCat_eq_sum, smul_eq_mul]
      let toCat : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b' → Fin (nCat l) → Fin K → ℝ :=
        fun y h k ↦ y ((finProdFinEquiv (h, k)).cast hdim.symm)
      have hsc_h : ∀ h : Fin (nCat l),
          userCatSingleObj w lam₂ X Z θ l h (toCat (a • u + c • v) h) ≤
            a * userCatSingleObj w lam₂ X Z θ l h (toCat u h) +
              c * userCatSingleObj w lam₂ X Z θ l h (toCat v h) -
              a * c * (lam₂ * ∑ k : Fin K, (toCat u h k - toCat v h k) ^ 2) := by
        intro h
        have hsc := userCatSingleObj_strongConvex_ineq hw (lam₂ := lam₂) X Z θ l h
          (u := toCat u h) (v := toCat v h)
          (fun k ↦ hu ((finProdFinEquiv (h, k)).cast hdim.symm))
          (fun k ↦ hv ((finProdFinEquiv (h, k)).cast hdim.symm)) ha hc hac
        have hlin : toCat (a • u + c • v) h = a • toCat u h + c • toCat v h := by
          ext k; simp [toCat]
        rw [hlin]
        exact hsc
      have hsum_sc := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hsc_h h
      have hnorm_eq :
          (∑ h : Fin (nCat l), ∑ k : Fin K, (toCat u h k - toCat v h k) ^ 2) = ‖u - v‖ ^ 2 :=
        norm_sq_cast_finProdFinEquiv hdim u v
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hnorm_eq] at hsum_sc
      have hsub1 : ∀ h, (fun k ↦ (a • u + c • v)
          ((finProdFinEquiv (h, k)).cast hdim.symm)) =
          toCat (a • u + c • v) h := fun _ ↦ rfl
      have hsub2 : ∀ h, (fun k ↦ u
          ((finProdFinEquiv (h, k)).cast hdim.symm)) =
          toCat u h := fun _ ↦ rfl
      have hsub3 : ∀ h, (fun k ↦ v
          ((finProdFinEquiv (h, k)).cast hdim.symm)) =
          toCat v h := fun _ ↦ rfl
      simp_rw [hsub1, hsub2, hsub3]
      dsimp only [θ] at hsum_sc
      have hm : (2 * lam₂ / 2 : ℝ) = lam₂ := by ring
      rw [hm]
      exact strongConvex_add_const hac hsum_sc
    · let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inl ())))
      have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inr (Sum.inl ())) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K b' = K * p₂ := by
        simp [blockDim, blockTagDim, hb']
      refine ⟨convex_nonnegBlockSet _, fun u hu v hv a c ha hc hac ↦ ?_⟩
      dsimp only [blockEmpiricalRegLoss]
      rw [latentBlocksEquiv_symm_update_B x b' hb',
        latentBlocksEquiv_symm_update_B x b' hb',
        latentBlocksEquiv_symm_update_B x b' hb']
      simp only [empiricalRegLoss_with_itemMat_eq, smul_eq_mul]
      let toMat : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b' → Matrix (Fin K) (Fin p₂) ℝ :=
        fun y ↦ Matrix.of fun k col ↦ y ((finProdFinEquiv (k, col)).cast hdim.symm)
      have hsc := itemMatSubproblemObj_strongConvex_ineq hw (lam₁ := lam₁) X Z θ
        (A := toMat u) (fun k col ↦ hu _) (B := toMat v) (fun k col ↦ hv _) ha hc hac
      have hlin : toMat (a • u + c • v) = a • toMat u + c • toMat v := by
        ext k col; simp [toMat]
      have hnorm_eq : (∑ k : Fin K, ∑ col : Fin p₂, (toMat u k col - toMat v k col) ^ 2) =
          ‖u - v‖ ^ 2 :=
        norm_sq_cast_finProdFinEquiv hdim u v
      have hlin_mat : (Matrix.of fun k col ↦ (a • u + c • v)
          ((finProdFinEquiv (k, col)).cast hdim.symm)) =
          toMat (a • u + c • v) := rfl
      have hu_mat : (Matrix.of fun k col ↦
          u ((finProdFinEquiv (k, col)).cast hdim.symm)) =
          toMat u := rfl
      have hv_mat : (Matrix.of fun k col ↦
          v ((finProdFinEquiv (k, col)).cast hdim.symm)) =
          toMat v := rfl
      rw [hlin_mat, hu_mat, hv_mat, hlin]
      dsimp only [θ] at hsc
      rw [hnorm_eq] at hsc
      have hm : (2 * lam₁ / 2 : ℝ) = lam₁ := by ring
      rw [hm]
      exact strongConvex_add_const hac hsc
    · let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
      have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K b' = mCat l * K := by
        simp [blockDim, blockTagDim, hb']
      refine ⟨convex_nonnegBlockSet _, fun u hu v hv a c ha hc hac ↦ ?_⟩
      dsimp only [blockEmpiricalRegLoss]
      rw [latentBlocksEquiv_symm_update_itemCat x b' l hb',
        latentBlocksEquiv_symm_update_itemCat x b' l hb',
        latentBlocksEquiv_symm_update_itemCat x b' l hb']
      simp only [empiricalRegLoss_with_itemCat_eq_sum, smul_eq_mul]
      let toCat : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b' → Fin (mCat l) → Fin K → ℝ :=
        fun y h k ↦ y ((finProdFinEquiv (h, k)).cast hdim.symm)
      have hsc_h : ∀ h : Fin (mCat l),
          itemCatSingleObj w lam₂ X Z θ l h (toCat (a • u + c • v) h) ≤
            a * itemCatSingleObj w lam₂ X Z θ l h (toCat u h) +
              c * itemCatSingleObj w lam₂ X Z θ l h (toCat v h) -
              a * c * (lam₂ * ∑ k : Fin K, (toCat u h k - toCat v h k) ^ 2) := by
        intro h
        have hsc := itemCatSingleObj_strongConvex_ineq hw (lam₂ := lam₂) X Z θ l h
          (u := toCat u h) (v := toCat v h)
          (fun k ↦ hu ((finProdFinEquiv (h, k)).cast hdim.symm))
          (fun k ↦ hv ((finProdFinEquiv (h, k)).cast hdim.symm)) ha hc hac
        have hlin : toCat (a • u + c • v) h = a • toCat u h + c • toCat v h := by
          ext k; simp [toCat]
        rw [hlin]
        exact hsc
      have hsum_sc := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hsc_h h
      have hnorm_eq :
          (∑ h : Fin (mCat l), ∑ k : Fin K, (toCat u h k - toCat v h k) ^ 2) = ‖u - v‖ ^ 2 :=
        norm_sq_cast_finProdFinEquiv hdim u v
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hnorm_eq] at hsum_sc
      have hsub1 : ∀ h, (fun k ↦ (a • u + c • v)
          ((finProdFinEquiv (h, k)).cast hdim.symm)) =
          toCat (a • u + c • v) h := fun _ ↦ rfl
      have hsub2 : ∀ h, (fun k ↦ u
          ((finProdFinEquiv (h, k)).cast hdim.symm)) =
          toCat u h := fun _ ↦ rfl
      have hsub3 : ∀ h, (fun k ↦ v
          ((finProdFinEquiv (h, k)).cast hdim.symm)) =
          toCat v h := fun _ ↦ rfl
      simp_rw [hsub1, hsub2, hsub3]
      dsimp only [θ] at hsum_sc
      have hm : (2 * lam₂ / 2 : ℝ) = lam₂ := by ring
      rw [hm]
      exact strongConvex_add_const hac hsum_sc
    · let b' := (blockIndexEquiv d₁ d₂ T).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))
      have hb' : blockIndexEquiv d₁ d₂ T b' = Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) :=
        (blockIndexEquiv d₁ d₂ T).apply_symm_apply _
      have hdim : blockDim p₁ p₂ d₁ d₂ nCat mCat T K b' = K := by
        simp [blockDim, blockTagDim, hb']
      refine ⟨convex_nonnegBlockSet _, fun u hu v hv a c ha hc hac ↦ ?_⟩
      dsimp only [blockEmpiricalRegLoss]
      rw [latentBlocksEquiv_symm_update_stage x b' r hb',
        latentBlocksEquiv_symm_update_stage x b' r hb',
        latentBlocksEquiv_symm_update_stage x b' r hb']
      simp only [empiricalRegLoss_with_stageVec_eq, smul_eq_mul]
      let toVec : LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b' → Fin K → ℝ :=
        fun y k ↦ y (k.cast hdim.symm)
      have hsc := stageVecSubproblemObj_strongConvex_ineq hw (lam₃ := lam₃) X Z θ r
        (u := toVec u) (v := toVec v)
        (fun k ↦ hu (k.cast hdim.symm)) (fun k ↦ hv (k.cast hdim.symm)) ha hc hac
      have hlin : toVec (a • u + c • v) = a • toVec u + c • toVec v := by
        ext k; simp [toVec]
      have hnorm_eq : (∑ k : Fin K, (toVec u k - toVec v k) ^ 2) = ‖u - v‖ ^ 2 := by
        let eCast : Fin K ≃ Fin (blockDim p₁ p₂ d₁ d₂ nCat mCat T K b') :=
          ⟨fun i ↦ i.cast hdim.symm, fun j ↦ j.cast hdim,
            fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
        rw [EuclideanSpace.norm_sq_eq, ← (Equiv.sum_comp eCast _)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [toVec, eCast, Real.norm_eq_abs, sq_abs]
      have hsub1 : (fun k ↦ (a • u + c • v) (k.cast hdim.symm)) =
          toVec (a • u + c • v) := rfl
      have hsub2 : (fun k ↦ u (k.cast hdim.symm)) = toVec u := rfl
      have hsub3 : (fun k ↦ v (k.cast hdim.symm)) = toVec v := rfl
      rw [hsub1, hsub2, hsub3, hlin]
      dsimp only [θ] at hsc
      rw [hnorm_eq] at hsc
      have hm : (2 * lam₃ / 2 : ℝ) = lam₃ := by ring
      rw [hm]
      exact strongConvex_add_const hac hsc

lemma sum_norm_sq_latentBlocksEquiv {p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (θ : LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) :
    (∑ b : Fin (1 + d₁ + 1 + d₂ + T),
      ‖latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ b‖ ^ 2) = paramSqNorm θ := by
  rw [← (blockIndexEquiv d₁ d₂ T).symm.sum_comp]
  have hterm : ∀ tag : Unit ⊕ Fin d₁ ⊕ Unit ⊕ Fin d₂ ⊕ Fin T,
      ‖latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ
        ((blockIndexEquiv d₁ d₂ T).symm tag)‖ ^ 2 =
        ‖taggedBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ tag‖ ^ 2 := fun tag ↦
    norm_sq_piCongrLeft_symm (blockIndexEquiv d₁ d₂ T)
      (taggedBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K θ)
      ((blockIndexEquiv d₁ d₂ T).apply_symm_apply tag)
  simp_rw [hterm]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, taggedBlocksEquiv, Equiv.coe_fn_mk,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, paramSqNorm_def,
    regPenalty_def, one_mul]
  have hA : (∑ idx : Fin (K * p₁),
      θ.userMat (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 ^ 2) =
      ∑ k : Fin K, ∑ c : Fin p₁, θ.userMat k c ^ 2 := by
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp finProdFinEquiv.symm (fun kc : Fin K × Fin p₁ ↦ θ.userMat kc.1 kc.2 ^ 2)
  have hB : (∑ idx : Fin (K * p₂),
      θ.itemMat (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 ^ 2) =
      ∑ k : Fin K, ∑ c : Fin p₂, θ.itemMat k c ^ 2 := by
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp finProdFinEquiv.symm (fun kc : Fin K × Fin p₂ ↦ θ.itemMat kc.1 kc.2 ^ 2)
  have ha : ∀ l : Fin d₁, (∑ idx : Fin (nCat l * K),
      θ.userCat l (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 ^ 2) =
      ∑ h : Fin (nCat l), ∑ k : Fin K, θ.userCat l h k ^ 2 := by
    intro l
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp finProdFinEquiv.symm
      (fun hk : Fin (nCat l) × Fin K ↦ θ.userCat l hk.1 hk.2 ^ 2)
  have hb : ∀ l : Fin d₂, (∑ idx : Fin (mCat l * K),
      θ.itemCat l (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 ^ 2) =
      ∑ h : Fin (mCat l), ∑ k : Fin K, θ.itemCat l h k ^ 2 := by
    intro l
    rw [← Fintype.sum_prod_type']
    exact Equiv.sum_comp finProdFinEquiv.symm
      (fun hk : Fin (mCat l) × Fin K ↦ θ.itemCat l hk.1 hk.2 ^ 2)
  simp_rw [hA, hB, ha, hb]
  ring

lemma blockEmpiricalRegLoss_def {n m p₁ p₂ d₁ d₂ : ℕ} {nCat : Fin d₁ → ℕ}
    {mCat : Fin d₂ → ℕ} {T K : ℕ} (w : Fin (T + 1) → Fin (T + 1) → ℝ) (lam₁ lam₂ lam₃ : ℝ)
    (X : Fin n → Fin m → PairCovariates p₁ p₂ d₁ d₂ nCat mCat)
    (Z : Fin n → Fin m → PairObservation T)
    (x : ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) :
    blockEmpiricalRegLoss w lam₁ lam₂ lam₃ X Z x =
      empiricalRegLoss Optimization.hingeLoss w lam₁ lam₂ lam₃ X Z
        ((latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm x) := by
  rfl

lemma coe_latentBlocksHomeomorph (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) :
    (latentBlocksHomeomorph p₁ p₂ d₁ d₂ nCat mCat T K :
      LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K →
      ∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) =
      latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K := by
  rfl

lemma coe_latentBlocksHomeomorph_symm (p₁ p₂ d₁ d₂ : ℕ) (nCat : Fin d₁ → ℕ) (mCat : Fin d₂ → ℕ)
    (T K : ℕ) :
    ((latentBlocksHomeomorph p₁ p₂ d₁ d₂ nCat mCat T K).symm :
      (∀ b : Fin (1 + d₁ + 1 + d₂ + T), LatentBlockSpace p₁ p₂ d₁ d₂ nCat mCat T K b) →
      LatentFactorParams p₁ p₂ d₁ d₂ nCat mCat T K) =
      (latentBlocksEquiv p₁ p₂ d₁ d₂ nCat mCat T K).symm := by
  rfl

end Papers.arxiv_2110_06116
