module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.MagCoupling

/-!
# Product-Matrix Marginals and Phase-2 Magnetization Hitting-Time Bound

This module provides two foundational ingredients for Section 4 (`\thlabel{magcoupling}`) of
Heejune Kim, *Cutoff phenomenon of the Glauber dynamics for the Ising model on complete multipartite
graphs in the high temperature regime* (`arXiv:2102.05279`):

1. **Product-matrix marginals & Phase-1/2 matrix**: general marginal preservation under matrix
   multiplication and powers (`sum_prodMatrix_mul_snd`, `sum_pow_prodMatrix_snd`, and `fst`
   counterparts), the two-phase coupled matrix `magCoupleTwoPhaseMatrix`, and the modified monotone
   Markov kernel `modMonotoneKernel`.
2. **Phase-2 supermartingale hitting-time bound & Markov split**: path-space supermartingale
   property for `weightedMagDiffY` under `magCouplingKernel`, the hitting-time tail bound
   `measureReal_hittingLargeBlocks_gt_le` for `{largeBlocks = ∅}`, post-absorption contraction
   (`sum_pow_magCouplingMatrix_mag_ne_le_of_largeBlocks_empty`), and the combined Phase-2 tail
   estimate `sum_pow_magCouplingMatrix_mag_ne_le`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Product-matrix marginals, `modMonotoneKernel`, and `magCoupleTwoPhaseMatrix` -/

section ProductMatrixMarginals

/-- If two product-space matrices `M₁, M₂` each have first-coordinate marginal `G₁, G₂`, then
`M₁ * M₂` has first-coordinate marginal `G₁ * G₂`. -/
theorem sum_prodMatrix_mul_snd {S : Type*} [Fintype S]
    {M₁ M₂ : Matrix (S × S) (S × S) ℝ} {G₁ G₂ : Matrix S S ℝ}
    (h₁ : ∀ σ σ' τ, ∑ τ' : S, M₁ (σ, σ') (τ, τ') = G₁ σ τ)
    (h₂ : ∀ σ σ' τ, ∑ τ' : S, M₂ (σ, σ') (τ, τ') = G₂ σ τ)
    (σ σ' τ : S) :
    ∑ τ' : S, (M₁ * M₂) (σ, σ') (τ, τ') = (G₁ * G₂) σ τ := by
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc ∑ x : S, ∑ τ' : S, ∑ x_1 : S, M₁ (σ, σ') (x, x_1) * M₂ (x, x_1) (τ, τ')
      = ∑ x : S, ∑ x_1 : S, ∑ τ' : S, M₁ (σ, σ') (x, x_1) * M₂ (x, x_1) (τ, τ') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : S, ∑ x_1 : S, M₁ (σ, σ') (x, x_1) * G₂ x τ := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ ?_
        rw [← Finset.mul_sum, h₂]
    _ = ∑ x : S, G₁ σ x * G₂ x τ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_mul, h₁]
    _ = (G₁ * G₂) σ τ := by rw [Matrix.mul_apply]

/-- If two product-space matrices `M₁, M₂` each have second-coordinate marginal `G₁, G₂`, then
`M₁ * M₂` has second-coordinate marginal `G₁ * G₂`. -/
theorem sum_prodMatrix_mul_fst {S : Type*} [Fintype S]
    {M₁ M₂ : Matrix (S × S) (S × S) ℝ} {G₁ G₂ : Matrix S S ℝ}
    (h₁ : ∀ σ σ' τ', ∑ τ : S, M₁ (σ, σ') (τ, τ') = G₁ σ' τ')
    (h₂ : ∀ σ σ' τ', ∑ τ : S, M₂ (σ, σ') (τ, τ') = G₂ σ' τ')
    (σ σ' τ' : S) :
    ∑ τ : S, (M₁ * M₂) (σ, σ') (τ, τ') = (G₁ * G₂) σ' τ' := by
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc ∑ x : S, ∑ τ : S, ∑ x_1 : S, M₁ (σ, σ') (x, x_1) * M₂ (x, x_1) (τ, τ')
      = ∑ x : S, ∑ x_1 : S, ∑ τ : S, M₁ (σ, σ') (x, x_1) * M₂ (x, x_1) (τ, τ') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : S, ∑ x_1 : S, M₁ (σ, σ') (x, x_1) * G₂ x_1 τ' := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ ?_
        rw [← Finset.mul_sum, h₂]
    _ = ∑ x_1 : S, (∑ x : S, M₁ (σ, σ') (x, x_1)) * G₂ x_1 τ' := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x_1 _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ x_1 : S, G₁ σ' x_1 * G₂ x_1 τ' :=
        Finset.sum_congr rfl fun x_1 _ ↦ by rw [h₁]
    _ = (G₁ * G₂) σ' τ' := by rw [Matrix.mul_apply]

/-- First-coordinate marginal of the `t`-th matrix power `(M ^ t)` on a product space. -/
theorem sum_pow_prodMatrix_snd {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix (S × S) (S × S) ℝ} {G : Matrix S S ℝ}
    (h : ∀ σ σ' τ, ∑ τ' : S, M (σ, σ') (τ, τ') = G σ τ) (t : ℕ) (σ σ' τ : S) :
    ∑ τ' : S, (M ^ t) (σ, σ') (τ, τ') = (G ^ t) σ τ := by
  induction t generalizing σ σ' τ with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hστ : σ = τ
    · subst hστ
      rw [Matrix.one_apply_eq]
      calc ∑ τ' : S, (1 : Matrix (S × S) (S × S) ℝ) (σ, σ') (σ, τ')
          = (1 : Matrix (S × S) (S × S) ℝ) (σ, σ') (σ, σ') :=
            Finset.sum_eq_single σ'
              (fun τ' _ hne ↦ Matrix.one_apply_ne (fun heq ↦ hne (congrArg Prod.snd heq).symm))
              fun hmem ↦ (hmem (Finset.mem_univ _)).elim
        _ = 1 := Matrix.one_apply_eq _
    · rw [Matrix.one_apply_ne hστ]
      exact Finset.sum_eq_zero fun τ' _ ↦
        Matrix.one_apply_ne (fun heq ↦ hστ (congrArg Prod.fst heq))
  | succ t ih =>
    rw [pow_succ, pow_succ]
    exact sum_prodMatrix_mul_snd ih h σ σ' τ

/-- Second-coordinate marginal of the `t`-th matrix power `(M ^ t)` on a product space. -/
theorem sum_pow_prodMatrix_fst {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix (S × S) (S × S) ℝ} {G : Matrix S S ℝ}
    (h : ∀ σ σ' τ', ∑ τ : S, M (σ, σ') (τ, τ') = G σ' τ') (t : ℕ) (σ σ' τ' : S) :
    ∑ τ : S, (M ^ t) (σ, σ') (τ, τ') = (G ^ t) σ' τ' := by
  induction t generalizing σ σ' τ' with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hστ' : σ' = τ'
    · subst hστ'
      rw [Matrix.one_apply_eq]
      calc ∑ τ : S, (1 : Matrix (S × S) (S × S) ℝ) (σ, σ') (τ, σ')
          = (1 : Matrix (S × S) (S × S) ℝ) (σ, σ') (σ, σ') :=
            Finset.sum_eq_single σ
              (fun τ _ hne ↦ Matrix.one_apply_ne (fun heq ↦ hne (congrArg Prod.fst heq).symm))
              fun hmem ↦ (hmem (Finset.mem_univ _)).elim
        _ = 1 := Matrix.one_apply_eq _
    · rw [Matrix.one_apply_ne hστ']
      exact Finset.sum_eq_zero fun τ _ ↦
        Matrix.one_apply_ne (fun heq ↦ hστ' (congrArg Prod.snd heq))
  | succ t ih =>
    rw [pow_succ, pow_succ]
    exact sum_prodMatrix_mul_fst ih h σ σ' τ'

/-- Two-phase coupled transition matrix running `modMonotoneMatrix` for `t₁` steps followed by
`magCouplingMatrix` for `t₂` steps. -/
noncomputable def magCoupleTwoPhaseMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (t₁ t₂ : ℕ) :
    Matrix (Config sizes × Config sizes) (Config sizes × Config sizes) ℝ :=
  modMonotoneMatrix sizes β ^ t₁ * magCouplingMatrix sizes β ^ t₂

theorem magCoupleTwoPhaseMatrix_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (t₁ t₂ : ℕ) :
    magCoupleTwoPhaseMatrix sizes β t₁ t₂ =
      modMonotoneMatrix sizes β ^ t₁ * magCouplingMatrix sizes β ^ t₂ := by rfl

@[simp, grind =]
theorem magCoupleTwoPhaseMatrix_apply {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (t₁ t₂ : ℕ)
    (p q : Config sizes × Config sizes) :
    magCoupleTwoPhaseMatrix sizes β t₁ t₂ p q =
      (modMonotoneMatrix sizes β ^ t₁ * magCouplingMatrix sizes β ^ t₂) p q := by rfl

theorem isStochasticMatrix_magCoupleTwoPhaseMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ t₂ : ℕ) :
    IsStochasticMatrix (magCoupleTwoPhaseMatrix sizes β t₁ t₂) := by
  rw [magCoupleTwoPhaseMatrix_def]
  exact ((isStochasticMatrix_modMonotoneMatrix hn β).pow t₁).mul
    ((isStochasticMatrix_magCouplingMatrix hn β).pow t₂)

theorem sum_magCoupleTwoPhaseMatrix_snd_eq_pow_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ t₂ : ℕ) (σ σ' τ : Config sizes) :
    ∑ τ' : Config sizes, magCoupleTwoPhaseMatrix sizes β t₁ t₂ (σ, σ') (τ, τ') =
      (glauberMatrix sizes β ^ (t₁ + t₂)) σ τ := by
  rw [magCoupleTwoPhaseMatrix_def, pow_add]
  exact sum_prodMatrix_mul_snd
    (sum_pow_prodMatrix_snd (sum_modMonotoneMatrix_snd_eq_glauberMatrix hn β) t₁)
    (sum_pow_prodMatrix_snd (sum_magCouplingMatrix_snd_eq_glauberMatrix hn β) t₂) σ σ' τ

theorem sum_magCoupleTwoPhaseMatrix_fst_eq_pow_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ t₂ : ℕ) (σ σ' τ' : Config sizes) :
    ∑ τ : Config sizes, magCoupleTwoPhaseMatrix sizes β t₁ t₂ (σ, σ') (τ, τ') =
      (glauberMatrix sizes β ^ (t₁ + t₂)) σ' τ' := by
  rw [magCoupleTwoPhaseMatrix_def, pow_add]
  exact sum_prodMatrix_mul_fst
    (sum_pow_prodMatrix_fst (sum_modMonotoneMatrix_fst_eq_glauberMatrix hn β) t₁)
    (sum_pow_prodMatrix_fst (sum_magCouplingMatrix_fst_eq_glauberMatrix hn β) t₂) σ σ' τ'

/-- `ℝ≥0`-valued row-stochastic matrix associated with `modMonotoneMatrix sizes β`. -/
noncomputable def modMonotoneRowStochastic {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    Matrix.rowStochastic ℝ≥0 (Config sizes × Config sizes) :=
  ⟨Matrix.of fun p q ↦ Real.toNNReal (modMonotoneMatrix sizes β p q),
    mem_rowStochastic_toNNReal (isStochasticMatrix_modMonotoneMatrix hn β)⟩

@[simp, grind =]
theorem modMonotoneRowStochastic_val_coe {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (p q : Config sizes × Config sizes) :
    ((modMonotoneRowStochastic hn β).val p q : ℝ) = modMonotoneMatrix sizes β p q :=
  Real.coe_toNNReal _ ((isStochasticMatrix_modMonotoneMatrix hn β).nonneg p q)

/-- Markov transition kernel on `Config sizes × Config sizes` for the modified monotone coupling.
-/
noncomputable def modMonotoneKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    Kernel (Config sizes × Config sizes) (Config sizes × Config sizes) :=
  Matrix.rowStochastic.toKernel (modMonotoneRowStochastic hn β)

theorem modMonotoneKernel_def {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    modMonotoneKernel hn β = Matrix.rowStochastic.toKernel (modMonotoneRowStochastic hn β) := by
  rfl

instance instIsMarkovKernelModMonotoneKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : IsMarkovKernel (modMonotoneKernel hn β) := by
  rw [modMonotoneKernel_def]; infer_instance

@[simp, grind =]
theorem modMonotoneKernel_apply_singleton {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (p q : Config sizes × Config sizes) :
    modMonotoneKernel hn β p {q} = ENNReal.ofReal (modMonotoneMatrix sizes β p q) := by
  rw [modMonotoneKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal ((isStochasticMatrix_modMonotoneMatrix hn β).nonneg p q)]
  congr 1; apply NNReal.coe_injective; simp

end ProductMatrixMarginals

/-! ### 2. Phase-2 supermartingale hitting-time bound and disjoint Markov split -/

section Phase2HittingBound

/-- Boolean indicator recording whether `largeBlocks sizes p.1 p.2 = ∅`. -/
def largeBlocksEmptyBool {m : ℕ} (sizes : Fin m → ℕ) (p : Config sizes × Config sizes) : Bool :=
  decide (largeBlocks sizes p.1 p.2 = ∅)

theorem largeBlocksEmptyBool_def {m : ℕ} (sizes : Fin m → ℕ) (p : Config sizes × Config sizes) :
    largeBlocksEmptyBool sizes p = decide (largeBlocks sizes p.1 p.2 = ∅) := by rfl

@[simp, grind =]
theorem largeBlocksEmptyBool_eq_true_iff {m : ℕ} (sizes : Fin m → ℕ)
    (p : Config sizes × Config sizes) :
    largeBlocksEmptyBool sizes p = true ↔ largeBlocks sizes p.1 p.2 = ∅ := by
  rw [largeBlocksEmptyBool_def, decide_eq_true_eq]

theorem largeBlocksEmptyBool_eq_false_iff {m : ℕ} (sizes : Fin m → ℕ)
    (p : Config sizes × Config sizes) :
    largeBlocksEmptyBool sizes p = false ↔ (largeBlocks sizes p.1 p.2).Nonempty := by
  rw [largeBlocksEmptyBool_def, decide_eq_false_iff_not, Finset.nonempty_iff_ne_empty]

/-- Along `markovChainLaw ν (magCouplingKernel hn β)`, every transition `(ω t, ω (t + 1))`
has nonzero probability under `magCouplingMatrix` almost surely. -/
theorem ae_magCouplingMatrix_ne_zero {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ν : Measure (Config sizes × Config sizes)) [SFinite ν]
    (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν (magCouplingKernel hn β)),
      magCouplingMatrix sizes β (ω t) (ω (t + 1)) ≠ 0 := by
  classical
  let μ := markovChainLaw ν (magCouplingKernel hn β)
  let bad : Finset ((Config sizes × Config sizes) × (Config sizes × Config sizes)) :=
    Finset.univ.filter fun pq ↦ magCouplingMatrix sizes β pq.1 pq.2 = 0
  have hsub : {ω : ℕ → Config sizes × Config sizes |
        magCouplingMatrix sizes β (ω t) (ω (t + 1)) = 0} ⊆
      ⋃ pq ∈ bad, ({ω : ℕ → Config sizes × Config sizes | ω t = pq.1} ∩
        (fun ω ↦ ω (t + 1)) ⁻¹' {pq.2}) := fun ω hω ↦
    Set.mem_iUnion₂.mpr ⟨(ω t, ω (t + 1)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩, rfl, rfl⟩
  have hzero : ∀ pq ∈ bad,
      μ ({ω : ℕ → Config sizes × Config sizes | ω t = pq.1} ∩
        (fun ω ↦ ω (t + 1)) ⁻¹' {pq.2}) = 0 := by
    rintro ⟨p, q⟩ hpq
    have hmat0 : magCouplingMatrix sizes β p q = 0 := (Finset.mem_filter.mp hpq).2
    have hB : MeasurableSet[Filtration.piLE t]
        {ω : ℕ → Config sizes × Config sizes | ω t = p} :=
      (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Config sizes × Config sizes) t)
        (measurableSet_singleton p)
    have hBm0 : MeasurableSet {ω : ℕ → Config sizes × Config sizes | ω t = p} :=
      Filtration.le _ t _ hB
    rw [Measure.markovChainLaw_inter_preimage_eval_succ ν (magCouplingKernel hn β) t hB
      .of_discrete]
    refine setLIntegral_eq_zero hBm0 fun ω (hω : ω t = p) ↦ ?_
    change (magCouplingKernel hn β (ω t)) {q} = 0
    rw [hω, magCouplingKernel_apply_singleton, hmat0, ENNReal.ofReal_zero]
  have hnull : μ {ω | ¬ magCouplingMatrix sizes β (ω t) (ω (t + 1)) ≠ 0} = 0 := by
    simpa only [not_not] using nonpos_iff_eq_zero.mp ((measure_mono hsub).trans
      ((measure_biUnion_finset_le _ _).trans_eq (Finset.sum_eq_zero hzero)))
  exact ae_iff.mpr hnull

/-- Path-space **supermartingale property** for `t ↦ weightedMagDiffY sizes (ω t).1 (ω t).2`
under `markovChainLaw (Measure.dirac (η, η')) (magCouplingKernel hn β)`. -/
theorem supermartingale_weightedMagDiffY_magCouplingKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (η η' : Config sizes) :
    Supermartingale (fun t (ω : ℕ → Config sizes × Config sizes) ↦
        weightedMagDiffY sizes (ω t).1 (ω t).2)
      Filtration.piLE
      (markovChainLaw (Measure.dirac (η, η'))
        (magCouplingKernel (totalVertices_pos hm hpos) β)) := by
  have hn := totalVertices_pos hm hpos
  let μ := markovChainLaw (Measure.dirac (η, η')) (magCouplingKernel hn β)
  let f : ℕ → (ℕ → Config sizes × Config sizes) → ℝ :=
    fun t ω ↦ weightedMagDiffY sizes (ω t).1 (ω t).2
  have hadp : StronglyAdapted Filtration.piLE f := fun t ↦
    ((measurable_of_finite fun p : Config sizes × Config sizes ↦
      weightedMagDiffY sizes p.1 p.2).comp
        (Filtration.adapted_piLE
          (X := fun _ : ℕ ↦ Config sizes × Config sizes) t)).stronglyMeasurable
  have hbound : ∀ t ω, ‖f t ω‖ ≤ (totalVertices sizes : ℝ) := fun t ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (weightedMagDiffY_nonneg hpos _ _)]
    exact weightedMagDiffY_le_totalVertices hm hpos _ _
  have hadp_pi (t : ℕ) : Measurable (f t) :=
    (measurable_of_finite fun p : Config sizes × Config sizes ↦
      weightedMagDiffY sizes p.1 p.2).comp (measurable_pi_apply t)
  have hint : ∀ t, Integrable (f t) μ := fun t ↦
    Integrable.of_bound (hadp_pi t).stronglyMeasurable.aestronglyMeasurable
      (totalVertices sizes : ℝ) (ae_of_all _ (hbound t))
  refine supermartingale_nat hadp hint fun t ↦ ?_
  have hcond : μ[f (t + 1) | Filtration.piLE t] =ᵐ[μ] fun ω ↦
      ∫ p, weightedMagDiffY sizes p.1 p.2 ∂(magCouplingKernel hn β (ω t)) := by
    have hshift_int : Integrable (f 1)
        (markovChainLaw (((magCouplingKernel hn β ^ t :
            Kernel (Config sizes × Config sizes) (Config sizes × Config sizes)) ∘ₘ
          Measure.dirac (η, η'))) (magCouplingKernel hn β)) :=
      Integrable.of_bound (hadp_pi 1).stronglyMeasurable.aestronglyMeasurable
        (totalVertices sizes : ℝ) (ae_of_all _ (hbound 1))
    have h := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac (η, η'))
      (magCouplingKernel hn β) t (f := f 1) hshift_int
    have hfun : (fun x : ℕ → Config sizes × Config sizes ↦
        f 1 ((shift (Config sizes × Config sizes))^[t] x)) = f (t + 1) := by
      ext x; simp [f, add_comm]
    rw [hfun] at h
    refine h.trans (ae_of_all _ fun ω ↦ ?_)
    have hmap : (markovChainLaw (Measure.dirac (ω t)) (magCouplingKernel hn β)).map
        (fun y ↦ y 1) = magCouplingKernel hn β (ω t) := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.comp_eq_comp_const_apply]
      exact (Measure.dirac_bind (Kernel.measurable _) (ω t) : _)
    have hstep := integral_map (measurable_pi_apply 1).aemeasurable
      (Measurable.stronglyMeasurable (measurable_of_finite fun p : Config sizes × Config sizes ↦
        weightedMagDiffY sizes p.1 p.2)).aestronglyMeasurable
      (μ := markovChainLaw (Measure.dirac (ω t)) (magCouplingKernel hn β))
    rw [hmap] at hstep; exact hstep.symm
  filter_upwards [hcond] with ω hω
  rw [hω]
  have hint_p : Integrable (fun p : Config sizes × Config sizes ↦
      weightedMagDiffY sizes p.1 p.2) (magCouplingKernel hn β (ω t)) :=
    Integrable.of_bound (Measurable.stronglyMeasurable
      (measurable_of_finite _)).aestronglyMeasurable (totalVertices sizes : ℝ)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (weightedMagDiffY_nonneg hpos _ _)]
        exact weightedMagDiffY_le_totalVertices hm hpos _ _)
  rw [integral_fintype hint_p]
  have hreal : (∑ p : Config sizes × Config sizes,
        (magCouplingKernel hn β (ω t)).real {p} • weightedMagDiffY sizes p.1 p.2) =
      vecExpect (magCouplingMatrix sizes β (ω t)) (fun p ↦ weightedMagDiffY sizes p.1 p.2) := by
    rw [vecExpect_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_eq_mul, Measure.real_def, magCouplingKernel_apply_singleton,
      ENNReal.toReal_ofReal ((isStochasticMatrix_magCouplingMatrix hn β).nonneg _ _)]
  rw [hreal]
  have hcontr := vecExpect_magCouplingMatrix_weightedMagDiffY_le hm hpos hβ (ω t).1 (ω t).2
  exact hcontr.trans (mul_le_of_le_one_left (weightedMagDiffY_nonneg hpos _ _)
    (perronEigenvalue_lt_one hn hυ).le)

/-- **Phase-2 supermartingale hitting-time tail bound**: under `magCouplingKernel hn β` started
at `(η, η')`, the first hitting time `τ` of `{largeBlocks = ∅}` satisfies
`ℙ(u₁ < τ) ≤ 4 * W(η, η') / (magStepVar * √u₁)` whenever `16 / (3 * magStepVar ^ 2) < u₁`. -/
theorem measureReal_hittingLargeBlocks_gt_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (η η' : Config sizes) {u₁ : ℕ}
    (hu₁ : 16 / (3 * magStepVar hm (partProp sizes) β ^ 2) < (u₁ : ℝ)) :
    (markovChainLaw (Measure.dirac (η, η'))
        (magCouplingKernel (totalVertices_pos hm hpos) β)).real
      {ω | (u₁ : WithTop ℕ) <
        hittingAfter (fun t ω ↦ largeBlocksEmptyBool sizes (ω t)) {true} 0 ω} ≤
      4 * weightedMagDiffY sizes η η' /
        (magStepVar hm (partProp sizes) β * Real.sqrt (u₁ : ℝ)) := by
  have hn := totalVertices_pos hm hpos
  let μ := markovChainLaw (Measure.dirac (η, η')) (magCouplingKernel hn β)
  let W : ℕ → (ℕ → Config sizes × Config sizes) → ℝ :=
    fun t ω ↦ weightedMagDiffY sizes (ω t).1 (ω t).2
  let τ : (ℕ → Config sizes × Config sizes) → WithTop ℕ :=
    hittingAfter (fun t ω ↦ largeBlocksEmptyBool sizes (ω t)) {true} 0
  have hW : Supermartingale W Filtration.piLE μ :=
    supermartingale_weightedMagDiffY_magCouplingKernel hm hpos hβ hυ η η'
  have hW0 : ∀ t, 0 ≤ᵐ[μ] W t := fun t ↦ ae_of_all _ fun ω ↦ weightedMagDiffY_nonneg hpos _ _
  have hW_meas (t : ℕ) : Measurable (W t) :=
    (measurable_of_finite fun p : Config sizes × Config sizes ↦
      weightedMagDiffY sizes p.1 p.2).comp (measurable_pi_apply t)
  have hWL2 : ∀ t, MemLp (W t) 2 μ := fun t ↦
    MemLp.of_bound (hW_meas t).stronglyMeasurable.aestronglyMeasurable
      (totalVertices sizes : ℝ)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (weightedMagDiffY_nonneg hpos _ _)]
        exact weightedMagDiffY_le_totalVertices hm hpos _ _)
  have hτ : IsStoppingTime Filtration.piLE τ := by
    have had : Adapted Filtration.piLE (fun t (ω : ℕ → Config sizes × Config sizes) ↦
        largeBlocksEmptyBool sizes (ω t)) := fun t ↦
      (measurable_of_finite (f := largeBlocksEmptyBool sizes)).comp
        (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Config sizes × Config sizes) t)
    exact had.isStoppingTime_hittingAfter (measurableSet_singleton true)
  have hk : 0 ≤ weightedMagDiffY sizes η η' := weightedMagDiffY_nonneg hpos η η'
  have hσ : 0 < magStepVar hm (partProp sizes) β :=
    magStepVar_pos hm (fun i ↦ partProp_pos (hpos i)) β
  have hinit : W 0 =ᵐ[μ] fun _ ↦ weightedMagDiffY sizes η η' := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (magCouplingKernel hn β) (η, η')]
      with ω hω
    simp [W, hω]
  have hinc : ∀ t, ∀ᵐ ω ∂μ, W (t + 1) ω - W t ω ≤ 2 := fun t ↦ by
    filter_upwards [ae_magCouplingMatrix_ne_zero hn β (Measure.dirac (η, η')) t] with ω hne
    exact (le_abs_self _).trans (abs_weightedMagDiffY_sub_le_two hm hpos hne)
  have hvar : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : WithTop ℕ) < τ ω →
      magStepVar hm (partProp sizes) β ^ 2 ≤
        μ[fun ω' ↦ (W (t + 1) ω' - W t ω') ^ 2 | Filtration.piLE t] ω := fun t ↦ by
    let f : (ℕ → Config sizes × Config sizes) → ℝ := fun y ↦
      (weightedMagDiffY sizes (y 1).1 (y 1).2 - weightedMagDiffY sizes (y 0).1 (y 0).2) ^ 2
    have hf_meas : Measurable f :=
      (((measurable_of_finite (f := fun p : Config sizes × Config sizes ↦
          weightedMagDiffY sizes p.1 p.2)).comp (measurable_pi_apply 1)).sub
        ((measurable_of_finite (f := fun p : Config sizes × Config sizes ↦
          weightedMagDiffY sizes p.1 p.2)).comp (measurable_pi_apply 0))).pow_const 2
    have hf_bdd : ∀ y, ‖f y‖ ≤ (2 * (totalVertices sizes : ℝ)) ^ 2 := fun y ↦ by
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      have h1 := weightedMagDiffY_nonneg hpos (y 1).1 (y 1).2
      have h2 := weightedMagDiffY_le_totalVertices hm hpos (y 1).1 (y 1).2
      have h3 := weightedMagDiffY_nonneg hpos (y 0).1 (y 0).2
      have h4 := weightedMagDiffY_le_totalVertices hm hpos (y 0).1 (y 0).2
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
    have hshift_int : Integrable f
        (markovChainLaw (((magCouplingKernel hn β ^ t :
            Kernel (Config sizes × Config sizes) (Config sizes × Config sizes)) ∘ₘ
          Measure.dirac (η, η'))) (magCouplingKernel hn β)) :=
      Integrable.of_bound hf_meas.stronglyMeasurable.aestronglyMeasurable _
        (ae_of_all _ hf_bdd)
    have hce := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac (η, η'))
      (magCouplingKernel hn β) t hshift_int
    have hfun : (fun x : ℕ → Config sizes × Config sizes ↦
        f ((shift (Config sizes × Config sizes))^[t] x)) =
        fun ω' ↦ (W (t + 1) ω' - W t ω') ^ 2 := by
      ext x; simp [f, W, add_comm]
    rw [hfun] at hce
    filter_upwards [hce] with ω hω hlt
    rw [hω]
    let νω := markovChainLaw (Measure.dirac (ω t)) (magCouplingKernel hn β)
    have h0_ae : f =ᵐ[νω] fun y ↦
        (weightedMagDiffY sizes (y 1).1 (y 1).2 -
          weightedMagDiffY sizes (ω t).1 (ω t).2) ^ 2 := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (magCouplingKernel hn β) (ω t)]
        with y hy
      simp [f, hy]
    have hmap : νω.map (fun y ↦ y 1) = magCouplingKernel hn β (ω t) := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.comp_eq_comp_const_apply]
      exact (Measure.dirac_bind (Kernel.measurable _) (ω t) : _)
    have hint_q : Integrable (fun q : Config sizes × Config sizes ↦
        (weightedMagDiffY sizes q.1 q.2 - weightedMagDiffY sizes (ω t).1 (ω t).2) ^ 2)
        (magCouplingKernel hn β (ω t)) :=
      Integrable.of_bound (Measurable.stronglyMeasurable
        (measurable_of_finite _)).aestronglyMeasurable ((2 * (totalVertices sizes : ℝ)) ^ 2)
        (ae_of_all _ fun q ↦ by
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
          have h1 := weightedMagDiffY_nonneg hpos q.1 q.2
          have h2 := weightedMagDiffY_le_totalVertices hm hpos q.1 q.2
          have h3 := weightedMagDiffY_nonneg hpos (ω t).1 (ω t).2
          have h4 := weightedMagDiffY_le_totalVertices hm hpos (ω t).1 (ω t).2
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2)
    have hint_eq : ∫ y, f y ∂νω = vecExpect (magCouplingMatrix sizes β (ω t)) (fun q ↦
        (weightedMagDiffY sizes q.1 q.2 - weightedMagDiffY sizes (ω t).1 (ω t).2) ^ 2) := by
      rw [integral_congr_ae h0_ae]
      have hstep := integral_map (measurable_pi_apply 1).aemeasurable
        (Measurable.stronglyMeasurable (measurable_of_finite fun q : Config sizes × Config sizes ↦
          (weightedMagDiffY sizes q.1 q.2 -
            weightedMagDiffY sizes (ω t).1 (ω t).2) ^ 2)).aestronglyMeasurable
        (μ := νω)
      rw [hmap, integral_fintype hint_q] at hstep
      rw [← hstep, vecExpect_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [smul_eq_mul, Measure.real_def, magCouplingKernel_apply_singleton,
        ENNReal.toReal_ofReal ((isStochasticMatrix_magCouplingMatrix hn β).nonneg _ _)]
    rw [hint_eq]
    have hnot : largeBlocksEmptyBool sizes (ω t) ∉ ({true} : Set Bool) :=
      notMem_of_lt_hittingAfter hlt (Nat.zero_le t)
    have hL : (largeBlocks sizes (ω t).1 (ω t).2).Nonempty := by
      rw [← largeBlocksEmptyBool_eq_false_iff]
      cases hbool : largeBlocksEmptyBool sizes (ω t)
      · rfl
      · exfalso; exact hnot (by simp [hbool])
    exact magStepVar_sq_le_vecExpect_magCouplingMatrix_sq_sub hm hpos hβ hL
  have hu : 4 * (2 : ℝ) ^ 2 / (3 * magStepVar hm (partProp sizes) β ^ 2) < (u₁ : ℝ) := by
    linarith
  simpa only [Nat.floor_natCast] using
    hW.measureReal_stoppingTime_gt_le_of_condExp_sq_diff hW0 hWL2 hτ hk hσ hinit hinc hvar hu

theorem weightedMagDiffY_le_of_largeBlocks_empty {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {σ σ' : Config sizes}
    (hL : largeBlocks sizes σ σ' = ∅) :
    weightedMagDiffY sizes σ σ' ≤ 1 := by
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  rw [weightedMagDiffY_def]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (sum_perronLeftVec_eq_one hm hp)
  have hi : i ∉ largeBlocks sizes σ σ' := by simp [hL]
  exact mul_le_of_le_one_right (perronLeftVec_pos hp i).le
    (magDiffY_le_one_of_notMem_largeBlocks hi)

theorem minPerronVec_le_weightedMagDiffY_of_mag_ne {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {σ σ' : Config sizes}
    (hne : configToMagState sizes σ ≠ configToMagState sizes σ') :
    minPerronVec hm (partProp sizes) ≤ weightedMagDiffY sizes σ σ' := by
  have hp : ∀ j, 0 < partProp sizes j := fun j ↦ partProp_pos (hpos j)
  have hne_i : ∃ i : Fin m, posSpinCount sizes σ i ≠ posSpinCount sizes σ' i := by
    by_contra h; push Not at h; exact hne (funext fun i ↦ Fin.ext (h i))
  obtain ⟨i, hi⟩ := hne_i
  have h1_le : (1 : ℝ) ≤ magDiffY sizes σ σ' i := by
    rw [← natAbs_posSpinCount_sub_cast]
    have hpos_abs : 0 < Int.natAbs ((posSpinCount sizes σ i : ℤ) -
        (posSpinCount sizes σ' i : ℤ)) :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hi))
    exact_mod_cast hpos_abs
  calc minPerronVec hm (partProp sizes)
      ≤ perronLeftVec (partProp sizes) i := minPerronVec_le hm (partProp sizes) i
    _ = perronLeftVec (partProp sizes) i * 1 := (mul_one _).symm
    _ ≤ perronLeftVec (partProp sizes) i * magDiffY sizes σ σ' i :=
        mul_le_mul_of_nonneg_left h1_le (perronLeftVec_pos hp i).le
    _ ≤ weightedMagDiffY sizes σ σ' := by
        rw [weightedMagDiffY_def]
        exact Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (perronLeftVec_pos hp j).le (magDiffY_nonneg sizes σ σ' j))
          (Finset.mem_univ i)

theorem sum_pow_magCouplingMatrix_mag_ne_le_of_largeBlocks_empty {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    {p : Config sizes × Config sizes} (hL : largeBlocks sizes p.1 p.2 = ∅) (k : ℕ) :
    ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
        configToMagState sizes q.1 ≠ configToMagState sizes q.2),
      (magCouplingMatrix sizes β ^ k) p q ≤
        perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ k /
          minPerronVec hm (partProp sizes) := by
  have hn := totalVertices_pos hm hpos
  have hp : ∀ j, 0 < partProp sizes j := fun j ↦ partProp_pos (hpos j)
  have hamin_pos : 0 < minPerronVec hm (partProp sizes) := minPerronVec_pos hm hp
  have hPk := (isStochasticMatrix_magCouplingMatrix hn β).pow k
  let F : Finset (Config sizes × Config sizes) := Finset.univ.filter fun q ↦
    configToMagState sizes q.1 ≠ configToMagState sizes q.2
  have hmarkov : minPerronVec hm (partProp sizes) * ∑ q ∈ F, (magCouplingMatrix sizes β ^ k) p q ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ k := by
    calc minPerronVec hm (partProp sizes) * ∑ q ∈ F, (magCouplingMatrix sizes β ^ k) p q
        = ∑ q ∈ F, (magCouplingMatrix sizes β ^ k) p q * minPerronVec hm (partProp sizes) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ q ∈ F, (magCouplingMatrix sizes β ^ k) p q * weightedMagDiffY sizes q.1 q.2 :=
          Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
            (minPerronVec_le_weightedMagDiffY_of_mag_ne hm hpos (Finset.mem_filter.mp hq).2)
            (hPk.nonneg p q)
      _ ≤ vecExpect ((magCouplingMatrix sizes β ^ k) p)
            (fun q ↦ weightedMagDiffY sizes q.1 q.2) := by
          rw [vecExpect_apply]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ ↦
            mul_nonneg (hPk.nonneg p q) (weightedMagDiffY_nonneg hpos _ _)
      _ ≤ perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ k *
            weightedMagDiffY sizes p.1 p.2 :=
          vecExpect_pow_magCouplingMatrix_weightedMagDiffY_le hm hpos hβ k p.1 p.2
      _ ≤ perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ k * 1 :=
          mul_le_mul_of_nonneg_left (weightedMagDiffY_le_of_largeBlocks_empty hm hpos hL)
            (pow_nonneg (perronEigenvalue_nonneg _ hn hβ) k)
      _ = perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ k := mul_one _
  exact (le_div_iff₀ hamin_pos).mpr (by linarith)

private lemma pow_magCouplingKernel_apply_singleton {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (k : ℕ) (p q : Config sizes × Config sizes) :
    (magCouplingKernel hn β ^ k) p {q} =
      ENNReal.ofReal ((magCouplingMatrix sizes β ^ k) p q) := by
  have hval : (magCouplingRowStochastic hn β).val.map (NNReal.toRealHom : ℝ≥0 →+* ℝ) =
      magCouplingMatrix sizes β := by
    ext a b; exact magCouplingRowStochastic_val_coe hn β a b
  rw [magCouplingKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (((isStochasticMatrix_magCouplingMatrix hn β).pow k).nonneg p q)]
  congr 1; apply NNReal.coe_injective
  rw [NNReal.coe_mk, SubmonoidClass.coe_pow]
  change (((magCouplingRowStochastic hn β).val ^ k).map NNReal.toRealHom) p q = _
  rw [Matrix.map_pow, hval]

/-- **Phase-2 magnetization discrepancy tail bound**: combining the supermartingale hitting-time
bound on `{τ > u₁}` with the post-`τ` contraction and Markov bound on `{τ ≤ u₁}`. -/
theorem sum_pow_magCouplingMatrix_mag_ne_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (η η' : Config sizes) {u₁ : ℕ}
    (hu₁ : 16 / (3 * magStepVar hm (partProp sizes) β ^ 2) < (u₁ : ℝ)) (t₃ : ℕ) :
    ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
        configToMagState sizes q.1 ≠ configToMagState sizes q.2),
      (magCouplingMatrix sizes β ^ (u₁ + t₃)) (η, η') q ≤
        4 * weightedMagDiffY sizes η η' /
            (magStepVar hm (partProp sizes) β * Real.sqrt (u₁ : ℝ)) +
          perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
            minPerronVec hm (partProp sizes) := by
  classical
  have hn := totalVertices_pos hm hpos
  have hp : ∀ j, 0 < partProp sizes j := fun j ↦ partProp_pos (hpos j)
  have hamin_pos : 0 < minPerronVec hm (partProp sizes) := minPerronVec_pos hm hp
  have hg_nn : 0 ≤ perronEigenvalue (partProp sizes) (totalVertices sizes) β :=
    perronEigenvalue_nonneg _ hn hβ
  have hg_le1 : perronEigenvalue (partProp sizes) (totalVertices sizes) β ≤ 1 :=
    (perronEigenvalue_lt_one hn hυ).le
  let κ := magCouplingKernel hn β
  let μ := markovChainLaw (Measure.dirac (η, η')) κ
  let τ : (ℕ → Config sizes × Config sizes) → WithTop ℕ :=
    hittingAfter (fun t ω ↦ largeBlocksEmptyBool sizes (ω t)) {true} 0
  have hτ : IsStoppingTime Filtration.piLE τ := by
    have had : Adapted Filtration.piLE (fun t (ω : ℕ → Config sizes × Config sizes) ↦
        largeBlocksEmptyBool sizes (ω t)) := fun t ↦
      (measurable_of_finite (f := largeBlocksEmptyBool sizes)).comp
        (Filtration.adapted_piLE (X := fun _ : ℕ ↦ Config sizes × Config sizes) t)
    exact had.isStoppingTime_hittingAfter (measurableSet_singleton true)
  let F : Finset (Config sizes × Config sizes) := Finset.univ.filter fun q ↦
    configToMagState sizes q.1 ≠ configToMagState sizes q.2
  let E_end : Set (ℕ → Config sizes × Config sizes) :=
    {ω | configToMagState sizes (ω (u₁ + t₃)).1 ≠ configToMagState sizes (ω (u₁ + t₃)).2}
  have hE_prob : μ.real E_end =
      ∑ q ∈ F, (magCouplingMatrix sizes β ^ (u₁ + t₃)) (η, η') q := by
    have hpre : E_end = (fun ω ↦ ω (u₁ + t₃)) ⁻¹' (⋃ q ∈ F, ({q} : Set _)) := by
      ext ω; simp [E_end, F]
    have hmap : μ.map (fun ω ↦ ω (u₁ + t₃)) = (κ ^ (u₁ + t₃)) (η, η') := by
      rw [Measure.markovChainLaw_map_eval, Measure.comp_eq_comp_const_apply]
      exact (Measure.dirac_bind (Kernel.measurable _) (η, η') : _)
    rw [Measure.real_def, hpre, ← Measure.map_apply (measurable_pi_apply _) (.of_discrete),
      hmap, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pow_magCouplingKernel_apply_singleton, ENNReal.toReal_ofReal
      (((isStochasticMatrix_magCouplingMatrix hn β).pow (u₁ + t₃)).nonneg _ _)]
  let H : ℕ → Set (ℕ → Config sizes × Config sizes) := fun s ↦ {ω | τ ω = (s : WithTop ℕ)}
  have hE_split : E_end ⊆
      {ω | (u₁ : WithTop ℕ) < τ ω} ∪ ⋃ s ∈ Finset.range (u₁ + 1), (H s ∩ E_end) := by
    intro ω hω
    by_cases hgt : (u₁ : WithTop ℕ) < τ ω
    · exact Or.inl hgt
    · right
      have hle : τ ω ≤ (u₁ : WithTop ℕ) := not_lt.mp hgt
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
      have hs_le : s ≤ u₁ := WithTop.coe_le_coe.mp (hs.symm ▸ hle)
      exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_range.mpr (by omega), hs.symm, hω⟩
  have hH_split (s : ℕ) (hs : s ∈ Finset.range (u₁ + 1)) :
      μ.real (H s ∩ E_end) ≤ μ.real (H s) *
        (perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
          minPerronVec hm (partProp sizes)) := by
    have hs_le : s ≤ u₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hHs_pi : MeasurableSet[Filtration.piLE s] (H s) := hτ.measurableSet_eq s
    rw [Filtration.piLE_eq_comap_prefix] at hHs_pi
    obtain ⟨A_s, hA_s, hHs_eq⟩ := hHs_pi
    let k : ℕ := u₁ + t₃ - s
    have hk_add : k + s = u₁ + t₃ := by omega
    have ht3_le_k : t₃ ≤ k := by omega
    let E_k : Set (ℕ → Config sizes × Config sizes) :=
      (fun y ↦ y k) ⁻¹' {q | configToMagState sizes q.1 ≠ configToMagState sizes q.2}
    have hE_shift : H s ∩ E_end = H s ∩ (shift (Config sizes × Config sizes))^[s] ⁻¹' E_k := by
      ext ω; simp [E_end, E_k, hk_add]
    have hE_k_meas : MeasurableSet E_k :=
      MeasurableSet.preimage .of_discrete (measurable_pi_apply k)
    have hmap_shift : μ (H s ∩ E_end) =
        ((μ.restrict (H s)).map (shift (Config sizes × Config sizes))^[s]) E_k := by
      rw [hE_shift, Set.inter_comm, ← Measure.restrict_apply (hE_k_meas.preimage
        (measurable_shift_iterate s)), Measure.map_apply (measurable_shift_iterate s) hE_k_meas]
    let ξ : Measure (Config sizes × Config sizes) := (μ.restrict (H s)).map fun ω ↦ ω s
    have hξ_fin : IsFiniteMeasure ξ := inferInstance
    have hshift_law : (μ.restrict (H s)).map (shift (Config sizes × Config sizes))^[s] =
        markovChainLaw ξ κ := by
      dsimp only [μ, ξ]; rw [← hHs_eq]
      exact Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac (η, η')) κ s hA_s
    have hE_k_eq : (markovChainLaw ξ κ) E_k = ((κ ^ k) ∘ₘ ξ) (F : Set _) := by
      have hpre_F : E_k = (fun y ↦ y k) ⁻¹' (F : Set _) := by ext y; simp [E_k, F]
      rw [hpre_F, ← Measure.map_apply (measurable_pi_apply k) .of_discrete,
        Measure.markovChainLaw_map_eval]
    have hcomp_sum : ((κ ^ k) ∘ₘ ξ) (F : Set _) =
        ∑ p : Config sizes × Config sizes,
          ξ {p} * ∑ q ∈ F, ENNReal.ofReal ((magCouplingMatrix sizes β ^ k) p q) := by
      rw [Measure.bind_apply .of_discrete (Kernel.aemeasurable _), lintegral_fintype]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_comm]; congr 1
      have hset_F : (F : Set (Config sizes × Config sizes)) = ⋃ q ∈ F, ({q} : Set _) := by
        ext q; simp
      rw [hset_F, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun _ _ ↦ measurableSet_singleton _)]
      exact Finset.sum_congr rfl fun q _ ↦ pow_magCouplingKernel_apply_singleton hn β k p q
    have hξ_real : (∑ p : Config sizes × Config sizes, ξ.real {p}) = μ.real (H s) := by
      have h1 : (∑ p : Config sizes × Config sizes, ξ {p}) = ξ Set.univ := by
        rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
          (fun _ _ ↦ measurableSet_singleton _)]
        congr 1; ext x; simp
      simp_rw [Measure.real_def]
      rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), h1]
      congr 1; dsimp only [ξ]
      rw [Measure.map_apply (measurable_pi_apply s) .univ, Set.preimage_univ,
        Measure.restrict_apply .univ, Set.univ_inter]
    have hξ_empty : ∀ p : Config sizes × Config sizes,
        largeBlocks sizes p.1 p.2 ≠ ∅ → ξ {p} = 0 := by
      intro p hp_ne; dsimp only [ξ]
      rw [Measure.map_apply (measurable_pi_apply s) (measurableSet_singleton p),
        Measure.restrict_apply ((measurableSet_singleton p).preimage (measurable_pi_apply s))]
      have hempty : (fun ω ↦ ω s) ⁻¹' {p} ∩ H s = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hωp hτs
        have hτ_eq : hittingAfter (fun t ω ↦ largeBlocksEmptyBool sizes (ω t)) {true} 0 ω =
            (s : WithTop ℕ) := hτs
        have hmem := hittingAfter_mem_set_of_ne_top
          (u := fun t ω ↦ largeBlocksEmptyBool sizes (ω t)) (s := {true}) (n := 0) (ω := ω)
          (by rw [hτ_eq]; exact WithTop.coe_ne_top)
        have huntop : (hittingAfter (fun t ω ↦ largeBlocksEmptyBool sizes (ω t))
            {true} 0 ω).untopA = s := by rw [hτ_eq]; rfl
        rw [huntop, Set.mem_singleton_iff, largeBlocksEmptyBool_eq_true_iff, hωp] at hmem
        exact hp_ne hmem
      rw [hempty, measure_empty]
    have hpow_le : perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ k ≤
        perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ :=
      pow_le_pow_of_le_one hg_nn hg_le1 ht3_le_k
    have hreal_bound : μ.real (H s ∩ E_end) =
        ∑ p : Config sizes × Config sizes,
          ξ.real {p} * ∑ q ∈ F, (magCouplingMatrix sizes β ^ k) p q := by
      rw [Measure.real_def, hmap_shift, hshift_law, hE_k_eq, hcomp_sum, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
          ← Measure.real_def]
        congr 1
        exact Finset.sum_congr rfl fun q _ ↦
          ENNReal.toReal_ofReal (((isStochasticMatrix_magCouplingMatrix hn β).pow k).nonneg p q)
      · exact fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top)
    rw [hreal_bound]
    calc ∑ p : Config sizes × Config sizes,
          ξ.real {p} * ∑ q ∈ F, (magCouplingMatrix sizes β ^ k) p q
        ≤ ∑ p : Config sizes × Config sizes, ξ.real {p} *
            (perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
              minPerronVec hm (partProp sizes)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          by_cases hL : largeBlocks sizes p.1 p.2 = ∅
          · exact mul_le_mul_of_nonneg_left
              ((sum_pow_magCouplingMatrix_mag_ne_le_of_largeBlocks_empty hm hpos hβ hL k).trans
                (div_le_div_of_nonneg_right hpow_le hamin_pos.le))
              measureReal_nonneg
          · have h0 : ξ.real {p} = 0 := by rw [Measure.real_def, hξ_empty p hL, ENNReal.toReal_zero]
            simp [h0]
      _ = μ.real (H s) *
            (perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
              minPerronVec hm (partProp sizes)) := by rw [← Finset.sum_mul, hξ_real]
  have hsum_H : ∑ s ∈ Finset.range (u₁ + 1), μ.real (H s) ≤ 1 := by
    have hdisj : (Finset.range (u₁ + 1) : Set ℕ).PairwiseDisjoint H := by
      intro s₁ _ s₂ _ hne; rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2; exact hne (WithTop.coe_injective (h1.symm.trans h2))
    have hmeas : ∀ s ∈ Finset.range (u₁ + 1), MeasurableSet (H s) := fun s _ ↦
      Filtration.le _ s _ (hτ.measurableSet_eq s)
    calc ∑ s ∈ Finset.range (u₁ + 1), μ.real (H s)
        = μ.real (⋃ s ∈ Finset.range (u₁ + 1), H s) := by
          rw [Measure.real_def, measure_biUnion_finset hdisj hmeas,
            ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl
      _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  have htail_biUnion : μ.real (⋃ s ∈ Finset.range (u₁ + 1), (H s ∩ E_end)) ≤
      ∑ s ∈ Finset.range (u₁ + 1), μ.real (H s ∩ E_end) := by
    rw [Measure.real_def]
    calc (μ (⋃ s ∈ Finset.range (u₁ + 1), (H s ∩ E_end))).toReal
        ≤ (∑ s ∈ Finset.range (u₁ + 1), μ (H s ∩ E_end)).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)
            (measure_biUnion_finset_le _ _)
      _ = ∑ s ∈ Finset.range (u₁ + 1), μ.real (H s ∩ E_end) :=
          ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)
  rw [← hE_prob]
  calc μ.real E_end
      ≤ μ.real ({ω | (u₁ : WithTop ℕ) < τ ω} ∪ ⋃ s ∈ Finset.range (u₁ + 1), (H s ∩ E_end)) :=
        measureReal_mono hE_split
    _ ≤ μ.real {ω | (u₁ : WithTop ℕ) < τ ω} +
          μ.real (⋃ s ∈ Finset.range (u₁ + 1), (H s ∩ E_end)) := measureReal_union_le _ _
    _ ≤ 4 * weightedMagDiffY sizes η η' /
            (magStepVar hm (partProp sizes) β * Real.sqrt (u₁ : ℝ)) +
          ∑ s ∈ Finset.range (u₁ + 1), μ.real (H s) *
            (perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
              minPerronVec hm (partProp sizes)) :=
        add_le_add (measureReal_hittingLargeBlocks_gt_le hm hpos hβ hυ η η' hu₁)
          (htail_biUnion.trans (Finset.sum_le_sum hH_split))
    _ ≤ 4 * weightedMagDiffY sizes η η' /
            (magStepVar hm (partProp sizes) β * Real.sqrt (u₁ : ℝ)) +
          perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
            minPerronVec hm (partProp sizes) := by
        gcongr
        calc ∑ s ∈ Finset.range (u₁ + 1), μ.real (H s) *
              (perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
                minPerronVec hm (partProp sizes))
            = (∑ s ∈ Finset.range (u₁ + 1), μ.real (H s)) *
                (perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
                  minPerronVec hm (partProp sizes)) := (Finset.sum_mul ..).symm
          _ ≤ 1 * (perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
                minPerronVec hm (partProp sizes)) :=
              mul_le_mul_of_nonneg_right hsum_H (by positivity)
          _ = _ := one_mul _

end Phase2HittingBound

end Papers.arxiv_2102_05279
