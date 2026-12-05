module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Probability.Martingale.SupermartingaleHitting
public import Papers.arxiv_2102_05279.ModifiedCoupling
public import Papers.arxiv_2102_05279.PostMagCoupling

/-!
# Magnetization Coupling Matrix, Kernel, Contraction, and Variance Bound

Formalizes the magnetization coupling from Section 4 of Heejune Kim, *Cutoff phenomenon of the
Glauber dynamics for the Ising model on complete multipartite graphs in the high temperature
regime* (`arXiv:2102.05279`): the large-discrepancy block set `largeBlocks`, the hybrid
magnetization coupling matrix `magCouplingMatrix` and Markov kernel `magCouplingKernel`,
path-space Glauber marginals, absorption of equal magnetizations, one-step and $t$-step
Perron-weighted contraction, and the uniform one-step squared-increment lower bound
`magStepVar_sq_le_vecExpect_magCouplingMatrix_sq_sub`.

## Main declarations

- **Large-discrepancy blocks and matrix**: `largeBlocks`, `largeVertCount`, `magCouplingMatrix`,
  `sum_magCouplingMatrix_snd_eq_glauberMatrix`, `sum_magCouplingMatrix_fst_eq_glauberMatrix`,
  `isStochasticMatrix_magCouplingMatrix`, `magCouplingMatrix_eq_zero_of_mag_ne`.
- **Path-space kernel and marginals**: `magCouplingRowStochastic`, `magCouplingKernel`,
  `markovChainLaw_magCouplingKernel_marginals`, `ae_configToMagState_eq_magCouplingKernel`.
- **Contraction and step variance bound**: `abs_weightedMagDiffY_sub_le_two`,
  `vecExpect_magCouplingMatrix_magDiffY_le`, `vecExpect_magCouplingMatrix_weightedMagDiffY_le`,
  `vecExpect_pow_magCouplingMatrix_weightedMagDiffY_le`, `minProp`, `minPerronVec`,
  `magStepVar`, `magStepVar_sq_le_vecExpect_magCouplingMatrix_sq_sub`.

## Source correspondence

`main.tex` (`arXiv:2102.05279`), Section `\label{section4}`:
magnetization coupling construction, marginal and absorption properties, Perron-weighted
contraction, and one-step squared-increment lower bound toward `\thlabel{magcoupling}`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Magnetization coupling matrix, kernel, contraction, and variance lower bound -/

section MagnetizationCouplingMatrix

/-- Blocks $i \in \{1, \dots, m\}$ with spin-count discrepancy
$|u_i^\sigma - u_i^{\sigma'}| > 1$. -/
def largeBlocks {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦
    1 < Int.natAbs ((posSpinCount sizes σ i : ℤ) - (posSpinCount sizes σ' i : ℤ))

theorem largeBlocks_def {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) :
    largeBlocks sizes σ σ' = Finset.univ.filter fun i ↦
      1 < Int.natAbs ((posSpinCount sizes σ i : ℤ) - (posSpinCount sizes σ' i : ℤ)) := by rfl

@[simp, grind =]
theorem mem_largeBlocks {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) (i : Fin m) :
    i ∈ largeBlocks sizes σ σ' ↔ 1 < magDiffY sizes σ σ' i := by
  rw [largeBlocks_def, Finset.mem_filter, and_iff_right (Finset.mem_univ i),
    ← natAbs_posSpinCount_sub_cast]
  exact_mod_cast Iff.rfl

theorem two_le_magDiffY_of_mem_largeBlocks {m : ℕ} {sizes : Fin m → ℕ} {σ σ' : Config sizes}
    {i : Fin m} (hi : i ∈ largeBlocks sizes σ σ') : 2 ≤ magDiffY sizes σ σ' i := by
  rw [largeBlocks_def, Finset.mem_filter] at hi
  have hge : (2 : ℝ) ≤
      (Int.natAbs ((posSpinCount sizes σ i : ℤ) - (posSpinCount sizes σ' i : ℤ)) : ℝ) :=
    Nat.ofNat_le_cast.mpr (Nat.succ_le_of_lt hi.2)
  rwa [natAbs_posSpinCount_sub_cast] at hge

theorem magDiffY_le_one_of_notMem_largeBlocks {m : ℕ} {sizes : Fin m → ℕ} {σ σ' : Config sizes}
    {i : Fin m} (hi : i ∉ largeBlocks sizes σ σ') : magDiffY sizes σ σ' i ≤ 1 := by
  simp only [largeBlocks_def, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  rw [← natAbs_posSpinCount_sub_cast]; exact_mod_cast hi

/-- Vertex count $|L_t| = \sum_{i \in \mathrm{largeBlocks}} |J_i|$. -/
def largeVertCount {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) : ℕ :=
  ∑ i ∈ largeBlocks sizes σ σ', sizes i

theorem largeVertCount_def {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes) :
    largeVertCount sizes σ σ' = ∑ i ∈ largeBlocks sizes σ σ', sizes i := by rfl

private lemma sizes_pos_of_mem_largeBlocks {m : ℕ} {sizes : Fin m → ℕ} {σ σ' : Config sizes}
    {i : Fin m} (hi : i ∈ largeBlocks sizes σ σ') : 0 < sizes i := by
  have h2 : (2 : ℝ) ≤ (sizes i : ℝ) :=
    (two_le_magDiffY_of_mem_largeBlocks hi).trans (magDiffY_le_sizes sizes σ σ' i)
  have : 2 ≤ sizes i := by exact_mod_cast h2
  omega

/-- Transition matrix of the *magnetization coupling* from Lemma `\thlabel{magcoupling}`. -/
noncomputable def magCouplingMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    Matrix (Config sizes × Config sizes) (Config sizes × Config sizes) ℝ :=
  Matrix.of fun p q ↦
    (∑ i ∈ (largeBlocks sizes p.1 p.2)ᶜ, ∑ v : Fin (sizes i),
      modMonotoneSiteStep sizes β p.1 p.2 i v (modifiedMatching sizes p.1 p.2 i v) q.1 q.2) +
    (largeVertCount sizes p.1 p.2 : ℝ)⁻¹ *
      ∑ i ∈ largeBlocks sizes p.1 p.2, ∑ v : Fin (sizes i),
        ∑ j ∈ largeBlocks sizes p.1 p.2, ∑ w : Fin (sizes j),
          indepSiteStep sizes β p.1 p.2 i j v w q.1 q.2

theorem magCouplingMatrix_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    magCouplingMatrix sizes β = Matrix.of fun p q ↦
      (∑ i ∈ (largeBlocks sizes p.1 p.2)ᶜ, ∑ v : Fin (sizes i),
        modMonotoneSiteStep sizes β p.1 p.2 i v (modifiedMatching sizes p.1 p.2 i v) q.1 q.2) +
      (largeVertCount sizes p.1 p.2 : ℝ)⁻¹ *
        ∑ i ∈ largeBlocks sizes p.1 p.2, ∑ v : Fin (sizes i),
          ∑ j ∈ largeBlocks sizes p.1 p.2, ∑ w : Fin (sizes j),
            indepSiteStep sizes β p.1 p.2 i j v w q.1 q.2 := by rfl

@[simp, grind =]
theorem magCouplingMatrix_apply {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (p q : Config sizes × Config sizes) :
    magCouplingMatrix sizes β p q =
      (∑ i ∈ (largeBlocks sizes p.1 p.2)ᶜ, ∑ v : Fin (sizes i),
        modMonotoneSiteStep sizes β p.1 p.2 i v (modifiedMatching sizes p.1 p.2 i v) q.1 q.2) +
      (largeVertCount sizes p.1 p.2 : ℝ)⁻¹ *
        ∑ i ∈ largeBlocks sizes p.1 p.2, ∑ v : Fin (sizes i),
          ∑ j ∈ largeBlocks sizes p.1 p.2, ∑ w : Fin (sizes j),
            indepSiteStep sizes β p.1 p.2 i j v w q.1 q.2 := by rfl

private lemma magCouplingMatrix_eq_hybridMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    magCouplingMatrix sizes β = hybridMatrix sizes β (largeBlocks sizes) := by
  ext p q; simp [magCouplingMatrix_apply, hybridMatrix_apply, largeVertCount_def]

theorem magCouplingMatrix_eq_modMonotoneMatrix_of_largeBlocks_empty {m : ℕ} {sizes : Fin m → ℕ}
    (β : ℝ) {σ σ' : Config sizes} (hL : largeBlocks sizes σ σ' = ∅)
    (q : Config sizes × Config sizes) :
    magCouplingMatrix sizes β (σ, σ') q = modMonotoneMatrix sizes β (σ, σ') q := by
  simp [magCouplingMatrix_apply, modMonotoneMatrix_apply, hL]

theorem sum_magCouplingMatrix_snd_eq_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ σ' τ : Config sizes) :
    ∑ τ' : Config sizes, magCouplingMatrix sizes β (σ, σ') (τ, τ') =
      glauberMatrix sizes β σ τ := by
  rw [magCouplingMatrix_eq_hybridMatrix]
  exact sum_hybridMatrix_snd hn β (fun _ _ _ hi ↦ sizes_pos_of_mem_largeBlocks hi) σ σ' τ

theorem sum_magCouplingMatrix_fst_eq_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ σ' τ' : Config sizes) :
    ∑ τ : Config sizes, magCouplingMatrix sizes β (σ, σ') (τ, τ') =
      glauberMatrix sizes β σ' τ' := by
  rw [magCouplingMatrix_eq_hybridMatrix]
  exact sum_hybridMatrix_fst hn β (fun _ _ _ hi ↦ sizes_pos_of_mem_largeBlocks hi) σ σ' τ'

theorem isStochasticMatrix_magCouplingMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : IsStochasticMatrix (magCouplingMatrix sizes β) := by
  rw [magCouplingMatrix_eq_hybridMatrix]
  exact isStochasticMatrix_hybridMatrix hn β (fun _ _ _ hi ↦ sizes_pos_of_mem_largeBlocks hi)

/-- Equal-magnetization configurations form an absorbing set under `magCouplingMatrix sizes β`. -/
theorem magCouplingMatrix_eq_zero_of_mag_ne {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    {σ σ' τ τ' : Config sizes} (hmag : configToMagState sizes σ = configToMagState sizes σ')
    (hne : configToMagState sizes τ ≠ configToMagState sizes τ') :
    magCouplingMatrix sizes β (σ, σ') (τ, τ') = 0 := by
  have hL : largeBlocks sizes σ σ' = ∅ := by
    ext i; simp only [mem_largeBlocks, Finset.notMem_empty, iff_false, not_lt]
    have hcnt : posSpinCount sizes σ i = posSpinCount sizes σ' i :=
      congrArg Fin.val (congrFun hmag i)
    rw [magDiffY_def, hcnt, sub_self, abs_zero]; norm_num
  rw [magCouplingMatrix_eq_modMonotoneMatrix_of_largeBlocks_empty β hL, modMonotoneMatrix_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  have hmf : meanField sizes σ i = meanField sizes σ' i := by
    rw [← meanFieldOfState_configToMagState sizes σ i,
      ← meanFieldOfState_configToMagState sizes σ' i, hmag]
  have hvw := apply_eq_of_isModifiedMatching_of_posSpinCount_eq
    (isModifiedMatching_modifiedMatching sizes σ σ')
    (congrArg Fin.val (congrFun hmag i)) v
  rw [modMonotoneSiteStep_def]; dsimp only
  have hbt (b : Bool) : ¬ (τ = Function.update σ ⟨i, v⟩ b ∧
      τ' = Function.update σ' ⟨i, modifiedMatching sizes σ σ' i v⟩ b) := by
    rintro ⟨rfl, rfl⟩; exact hne (configToMagState_update_eq_of_eq sizes hmag hvw b)
  simp [hmf, hbt true, hbt false]

/-- `ℝ≥0`-valued row-stochastic matrix associated with `magCouplingMatrix sizes β`. -/
noncomputable def magCouplingRowStochastic {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    Matrix.rowStochastic ℝ≥0 (Config sizes × Config sizes) :=
  ⟨Matrix.of fun p q ↦ Real.toNNReal (magCouplingMatrix sizes β p q),
    mem_rowStochastic_toNNReal (isStochasticMatrix_magCouplingMatrix hn β)⟩

@[simp, grind =]
theorem magCouplingRowStochastic_val_coe {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (p q : Config sizes × Config sizes) :
    ((magCouplingRowStochastic hn β).val p q : ℝ) = magCouplingMatrix sizes β p q :=
  Real.coe_toNNReal _ ((isStochasticMatrix_magCouplingMatrix hn β).nonneg p q)

/-- Markov transition kernel on `Config sizes × Config sizes` for the magnetization coupling. -/
noncomputable def magCouplingKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    Kernel (Config sizes × Config sizes) (Config sizes × Config sizes) :=
  Matrix.rowStochastic.toKernel (magCouplingRowStochastic hn β)

theorem magCouplingKernel_def {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    magCouplingKernel hn β = Matrix.rowStochastic.toKernel (magCouplingRowStochastic hn β) := by rfl

instance instIsMarkovKernelMagCouplingKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : IsMarkovKernel (magCouplingKernel hn β) := by
  rw [magCouplingKernel_def]; infer_instance

@[simp, grind =]
theorem magCouplingKernel_apply_singleton {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (p q : Config sizes × Config sizes) :
    magCouplingKernel hn β p {q} = ENNReal.ofReal (magCouplingMatrix sizes β p q) := by
  rw [magCouplingKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal ((isStochasticMatrix_magCouplingMatrix hn β).nonneg p q)]
  congr 1; apply NNReal.coe_injective; simp

/-- Exact path-space Glauber marginals for `magCouplingKernel`. -/
theorem markovChainLaw_magCouplingKernel_marginals {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ)
    (ν : Measure (Config sizes × Config sizes)) [IsFiniteMeasure ν] :
    (markovChainLaw ν (magCouplingKernel hn β)).map (fun ω n ↦ (ω n).1) =
        markovChainLaw (ν.map Prod.fst) (glauberKernel hn β) ∧
      (markovChainLaw ν (magCouplingKernel hn β)).map (fun ω n ↦ (ω n).2) =
        markovChainLaw (ν.map Prod.snd) (glauberKernel hn β) := by
  have hM := isStochasticMatrix_magCouplingMatrix hn β
  refine ⟨Measure.markovChainLaw_map_comp ν _ _ (measurable_of_finite _) fun p ↦
      Measure.ext_of_singleton fun τ ↦ ?_,
    Measure.markovChainLaw_map_comp ν _ _ (measurable_of_finite _) fun p ↦
      Measure.ext_of_singleton fun τ' ↦ ?_⟩
  · rw [glauberKernel_apply_singleton,
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ),
      show Prod.fst ⁻¹' {τ} = ⋃ τ' : Config sizes, ({(τ, τ')} : Set _) by
        ext q; simp [Prod.ext_iff, eq_comm],
      measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
        fun _ ↦ measurableSet_singleton _, tsum_fintype]
    simp_rw [magCouplingKernel_apply_singleton]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun τ' _ ↦ hM.nonneg p (τ, τ')),
      sum_magCouplingMatrix_snd_eq_glauberMatrix hn β p.1 p.2 τ]
  · rw [glauberKernel_apply_singleton,
      Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ'),
      show Prod.snd ⁻¹' {τ'} = ⋃ τ : Config sizes, ({(τ, τ')} : Set _) by
        ext q; simp [Prod.ext_iff, eq_comm],
      measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
        fun _ ↦ measurableSet_singleton _, tsum_fintype]
    simp_rw [magCouplingKernel_apply_singleton]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦ hM.nonneg p (τ, τ')),
      sum_magCouplingMatrix_fst_eq_glauberMatrix hn β p.1 p.2 τ']

/-- Path-space absorption of equal magnetizations under `magCouplingKernel`. -/
theorem ae_configToMagState_eq_magCouplingKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) {σ₀ σ₀' : Config sizes}
    (hmag : configToMagState sizes σ₀ = configToMagState sizes σ₀') (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac (σ₀, σ₀')) (magCouplingKernel hn β)),
      configToMagState sizes (ω t).1 = configToMagState sizes (ω t).2 :=
  markovChainLaw_ae_eq_of_absorbing (magCouplingKernel hn β)
    {p | configToMagState sizes p.1 = configToMagState sizes p.2}
    (fun _ hp _ hq ↦ by
      rw [magCouplingKernel_apply_singleton, magCouplingMatrix_eq_zero_of_mag_ne sizes β hp hq,
        ENNReal.ofReal_zero])
    _ (by rw [Measure.dirac_apply]; simp [hmag]) t

theorem abs_weightedMagDiffY_sub_le_two {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ}
    {σ σ' : Config sizes} {q : Config sizes × Config sizes}
    (hne : magCouplingMatrix sizes β (σ, σ') q ≠ 0) :
    |weightedMagDiffY sizes q.1 q.2 - weightedMagDiffY sizes σ σ'| ≤ 2 := by
  rw [magCouplingMatrix_eq_hybridMatrix] at hne
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  rw [weightedMagDiffY_def, weightedMagDiffY_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, sum_perronLeftVec_eq_one hm hp, one_mul]))
  rw [← mul_sub, abs_mul, abs_of_pos (perronLeftVec_pos hp j), magDiffY_def, magDiffY_def]
  exact mul_le_mul_of_nonneg_left
    ((abs_abs_sub_abs_le _ _).trans (abs_posSpinCount_diff_sub_le_two_of_hybrid hne j))
    (perronLeftVec_pos hp j).le

theorem vecExpect_magCouplingMatrix_magDiffY_le {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {β : ℝ} (hβ : 0 ≤ β) (σ σ' : Config sizes) (j : Fin m) :
    vecExpect (magCouplingMatrix sizes β (σ, σ')) (fun q ↦ magDiffY sizes q.1 q.2 j) ≤
      (contractionMatrix (partProp sizes) (totalVertices sizes) β *ᵥ magDiffY sizes σ σ') j := by
  rw [magCouplingMatrix_eq_hybridMatrix]
  exact vecExpect_hybridMatrix_magDiffY_le hn hβ
    (fun _ _ _ hi ↦ two_le_magDiffY_of_mem_largeBlocks hi) σ σ' j

theorem vecExpect_magCouplingMatrix_weightedMagDiffY_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β) (σ σ' : Config sizes) :
    vecExpect (magCouplingMatrix sizes β (σ, σ')) (fun q ↦ weightedMagDiffY sizes q.1 q.2) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β *
        weightedMagDiffY sizes σ σ' :=
  vecExpect_weightedMagDiffY_le_of_step hm hpos
    (vecExpect_magCouplingMatrix_magDiffY_le (totalVertices_pos hm hpos) hβ) σ σ'

/-- **$t$-step `weightedMagDiffY` contraction for `magCouplingMatrix`**. -/
theorem vecExpect_pow_magCouplingMatrix_weightedMagDiffY_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β) (t : ℕ)
    (σ σ' : Config sizes) :
    vecExpect ((magCouplingMatrix sizes β ^ t) (σ, σ'))
        (fun q ↦ weightedMagDiffY sizes q.1 q.2) ≤
      perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t *
        weightedMagDiffY sizes σ σ' :=
  vecExpect_pow_weightedMagDiffY_le_of_step hm hpos hβ
    (isStochasticMatrix_magCouplingMatrix (totalVertices_pos hm hpos) β)
    (vecExpect_magCouplingMatrix_weightedMagDiffY_le hm hpos hβ) t σ σ'

/-- Minimum entry $\min_{1 \le i \le m} p_i$ of `p : Fin m → ℝ`. -/
noncomputable def minProp {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) : ℝ :=
  (Finset.univ.image p).min' ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).image p)

theorem minProp_def {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) :
    minProp hm p =
      (Finset.univ.image p).min' ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).image p) := by rfl

theorem minProp_le {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (i : Fin m) :
    minProp hm p ≤ p i := Finset.min'_le _ _ (Finset.mem_image_of_mem p (Finset.mem_univ i))

theorem le_minProp_iff {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} {c : ℝ} :
    c ≤ minProp hm p ↔ ∀ i, c ≤ p i := by
  rw [minProp_def, Finset.le_min'_iff]
  exact ⟨fun h i ↦ h _ (Finset.mem_image_of_mem p (Finset.mem_univ i)),
    fun h _ hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact h i⟩

theorem minProp_pos {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    0 < minProp hm p := by
  rw [minProp_def, Finset.lt_min'_iff]
  intro _ hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hp i

/-- Minimum entry $\min_{1 \le i \le m} a_i$ of `perronLeftVec p`. -/
noncomputable def minPerronVec {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) : ℝ :=
  minProp hm (perronLeftVec p)

theorem minPerronVec_def {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) :
    minPerronVec hm p = minProp hm (perronLeftVec p) := by rfl

theorem minPerronVec_le {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (i : Fin m) :
    minPerronVec hm p ≤ perronLeftVec p i := minProp_le hm _ i

theorem minPerronVec_pos {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    0 < minPerronVec hm p := minProp_pos hm (perronLeftVec_pos hp)

/-- Step root-energy scale $\sqrt{p_{\min}}\, r_-(\beta, 1 - p_{\min})\, a_{\min}$ for the
one-step squared increment of `weightedMagDiffY` on `{largeBlocks ≠ ∅}`. -/
noncomputable def magStepVar {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (β : ℝ) : ℝ :=
  Real.sqrt (minProp hm p) * rMinus β (1 - minProp hm p) * minPerronVec hm p

theorem magStepVar_def {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (β : ℝ) :
    magStepVar hm p β =
      Real.sqrt (minProp hm p) * rMinus β (1 - minProp hm p) * minPerronVec hm p := by rfl

theorem magStepVar_pos {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (β : ℝ) :
    0 < magStepVar hm p β := by
  rw [magStepVar_def]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (minProp_pos hm hp)) (rMinus_pos β _))
    (minPerronVec_pos hm hp)

private lemma rMinus_le_heatBath_of_nonneg {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (η : Config sizes) (k : Fin m) (b : Bool) :
    rMinus β (1 - minProp hm (partProp sizes)) ≤
      if b then rPlus β (meanField sizes η k) else rMinus β (meanField sizes η k) := by
  have habs : |meanField sizes η k| ≤ 1 - minProp hm (partProp sizes) := by
    have h2 : partProp sizes k + ∑ l ∈ Finset.univ.erase k, partProp sizes l = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ k),
        sum_partProp_eq_one (totalVertices_pos hm hpos)]
    linarith [abs_meanField_le sizes η k, minProp_le hm (partProp sizes) k]
  have hbounds := abs_le.mp habs; rw [← rPlus_neg]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ← rPlus_neg] <;>
    exact rPlus_mono hβ (by linarith)

/-- **Uniform one-step squared-increment lower bound** (Equations (638)–(643) in
`arXiv:2102.05279`). -/
theorem magStepVar_sq_le_vecExpect_magCouplingMatrix_sq_sub {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    {σ σ' : Config sizes} (hL : (largeBlocks sizes σ σ').Nonempty) :
    magStepVar hm (partProp sizes) β ^ 2 ≤
      vecExpect (magCouplingMatrix sizes β (σ, σ'))
        (fun q ↦ (weightedMagDiffY sizes q.1 q.2 - weightedMagDiffY sizes σ σ') ^ 2) := by
  let r₀ := rMinus β (1 - minProp hm (partProp sizes))
  let a₀ := minPerronVec hm (partProp sizes)
  have hn := totalVertices_pos hm hpos
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  obtain ⟨i₀, hi₀⟩ := hL
  have hL0 : (largeVertCount sizes σ σ' : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (by
      rw [largeVertCount_def]
      exact lt_of_lt_of_le (hpos i₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀))).ne'
  let S_L : Finset (MultipartiteVertex sizes) := (largeBlocks sizes σ σ').sigma fun _ ↦ Finset.univ
  let emb : MultipartiteVertex sizes ↪ Config sizes × Config sizes :=
    ⟨fun u ↦ (isingFlipSite σ u, σ'), fun u₁ u₂ h ↦ by
      by_contra hne; have hv := congrFun (Prod.mk.inj h).1 u₁
      rw [isingFlipSite_same, isingFlipSite_ne _ hne] at hv; cases σ u₁ <;> simp at hv⟩
  have hper_u : ∀ u ∈ S_L, (totalVertices sizes : ℝ)⁻¹ * r₀ ^ 2 * a₀ ^ 2 ≤
      magCouplingMatrix sizes β (σ, σ') (emb u) *
        (weightedMagDiffY sizes (emb u).1 (emb u).2 - weightedMagDiffY sizes σ σ') ^ 2 := by
    rintro ⟨i, v⟩ hu; dsimp only [emb]
    have hi : i ∈ largeBlocks sizes σ σ' := (Finset.mem_sigma.mp hu).1
    have hind_lb (j : Fin m) (w : Fin (sizes j)) : (totalVertices sizes : ℝ)⁻¹ * r₀ ^ 2 ≤
        indepSiteStep sizes β σ σ' i j v w (isingFlipSite σ ⟨i, v⟩) σ' := by
      rw [indepSiteStep_eq_four, isingFlipSite_def]
      have hstep := fourOutcomeStep_self_ge sizes
        (mul_nonneg (rPlus_pos β (meanField sizes σ i)).le (rPlus_pos β (meanField sizes σ' j)).le)
        (mul_nonneg (rPlus_pos β (meanField sizes σ i)).le
          (rMinus_pos β (meanField sizes σ' j)).le)
        (mul_nonneg (rMinus_pos β (meanField sizes σ i)).le
          (rPlus_pos β (meanField sizes σ' j)).le)
        (mul_nonneg (rMinus_pos β (meanField sizes σ i)).le
          (rMinus_pos β (meanField sizes σ' j)).le)
        σ σ' ⟨i, v⟩ ⟨j, w⟩ (!σ ⟨i, v⟩) (σ' ⟨j, w⟩)
      rw [Function.update_eq_self] at hstep
      refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)).trans hstep
      have hr1 := rMinus_le_heatBath_of_nonneg hm hpos hβ σ i (!σ ⟨i, v⟩)
      have hr2 := rMinus_le_heatBath_of_nonneg hm hpos hβ σ' j (σ' ⟨j, w⟩)
      rw [sq]
      cases hσ1 : σ ⟨i, v⟩ <;> cases hσ2 : σ' ⟨j, w⟩ <;>
        simp only [hσ1, hσ2, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
          at hr1 hr2 ⊢
      · exact mul_le_mul hr1 hr2 (rMinus_pos β _).le (rPlus_pos β _).le
      · exact mul_le_mul hr1 hr2 (rMinus_pos β _).le (rPlus_pos β _).le
      · exact mul_le_mul hr1 hr2 (rMinus_pos β _).le (rMinus_pos β _).le
      · exact mul_le_mul hr1 hr2 (rMinus_pos β _).le (rMinus_pos β _).le
    have hw_lb : (totalVertices sizes : ℝ)⁻¹ * r₀ ^ 2 ≤
        magCouplingMatrix sizes β (σ, σ') (isingFlipSite σ ⟨i, v⟩, σ') := by
      rw [magCouplingMatrix_apply]; dsimp only
      have hK_nn : 0 ≤ ∑ k ∈ (largeBlocks sizes σ σ')ᶜ, ∑ x : Fin (sizes k),
          modMonotoneSiteStep sizes β σ σ' k x (modifiedMatching sizes σ σ' k x)
            (isingFlipSite σ ⟨i, v⟩) σ' :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          modMonotoneSiteStep_nonneg sizes β _ _ _ _ _ _ _
      have hsum_jw : (largeVertCount sizes σ σ' : ℝ) * ((totalVertices sizes : ℝ)⁻¹ * r₀ ^ 2) ≤
          ∑ j ∈ largeBlocks sizes σ σ', ∑ w : Fin (sizes j),
            indepSiteStep sizes β σ σ' i j v w (isingFlipSite σ ⟨i, v⟩) σ' :=
        (by simp [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, largeVertCount_def] :
          _ = ∑ j ∈ largeBlocks sizes σ σ', ∑ _w : Fin (sizes j), _).le.trans
          (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun w _ ↦ hind_lb j w)
      have hsingle_v : ∑ j ∈ largeBlocks sizes σ σ', ∑ w : Fin (sizes j),
            indepSiteStep sizes β σ σ' i j v w (isingFlipSite σ ⟨i, v⟩) σ' ≤
          ∑ u : Fin (sizes i), ∑ j ∈ largeBlocks sizes σ σ', ∑ w : Fin (sizes j),
            indepSiteStep sizes β σ σ' i j u w (isingFlipSite σ ⟨i, v⟩) σ' :=
        Finset.single_le_sum
          (f := fun u ↦ ∑ j ∈ largeBlocks sizes σ σ', ∑ w : Fin (sizes j),
            indepSiteStep sizes β σ σ' i j u w (isingFlipSite σ ⟨i, v⟩) σ')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            indepSiteStep_nonneg sizes β _ _ _ _ _ _ _ _)
          (Finset.mem_univ v)
      have hsingle_i : ∑ u : Fin (sizes i), ∑ j ∈ largeBlocks sizes σ σ', ∑ w : Fin (sizes j),
            indepSiteStep sizes β σ σ' i j u w (isingFlipSite σ ⟨i, v⟩) σ' ≤
          ∑ k ∈ largeBlocks sizes σ σ', ∑ u : Fin (sizes k), ∑ j ∈ largeBlocks sizes σ σ',
            ∑ w : Fin (sizes j),
              indepSiteStep sizes β σ σ' k j u w (isingFlipSite σ ⟨i, v⟩) σ' :=
        Finset.single_le_sum
          (f := fun k ↦ ∑ u : Fin (sizes k), ∑ j ∈ largeBlocks sizes σ σ', ∑ w : Fin (sizes j),
            indepSiteStep sizes β σ σ' k j u w (isingFlipSite σ ⟨i, v⟩) σ')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ indepSiteStep_nonneg sizes β _ _ _ _ _ _ _ _)
          hi
      have hmul_L := mul_le_mul_of_nonneg_left (hsum_jw.trans (hsingle_v.trans hsingle_i))
        (inv_nonneg.mpr (Nat.cast_nonneg (largeVertCount sizes σ σ')))
      rw [inv_mul_cancel_left₀ hL0] at hmul_L; linarith
    have hdiff_sq : a₀ ^ 2 ≤
        (weightedMagDiffY sizes (isingFlipSite σ ⟨i, v⟩) σ' - weightedMagDiffY sizes σ σ') ^ 2 := by
      have hmag_diff : weightedMagDiffY sizes (isingFlipSite σ ⟨i, v⟩) σ' -
            weightedMagDiffY sizes σ σ' = perronLeftVec (partProp sizes) i *
            (magDiffY sizes (isingFlipSite σ ⟨i, v⟩) σ' i - magDiffY sizes σ σ' i) := by
        rw [weightedMagDiffY_def, weightedMagDiffY_def, ← Finset.sum_sub_distrib]
        refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_)
          (fun h ↦ (h (Finset.mem_univ i)).elim)).trans (mul_sub _ _ _).symm
        rw [isingFlipSite_def, magDiffY_def, magDiffY_def, posSpinCount_update_real]; simp [hki]
      let x : ℝ := (posSpinCount sizes σ i : ℝ) - (posSpinCount sizes σ' i : ℝ)
      let δ : ℝ := (if !σ ⟨i, v⟩ then (1 : ℝ) else 0) - (if σ ⟨i, v⟩ then 1 else 0)
      have hx2 : 2 ≤ |x| := by
        have h2 := two_le_magDiffY_of_mem_largeBlocks hi
        rwa [magDiffY_def] at h2
      have hδ_sq : δ ^ 2 = 1 := by dsimp only [δ]; cases σ ⟨i, v⟩ <;> norm_num
      have hδ_bdd : -1 ≤ δ ∧ δ ≤ 1 := by dsimp only [δ]; cases σ ⟨i, v⟩ <;> norm_num
      have hm_sub : (magDiffY sizes (isingFlipSite σ ⟨i, v⟩) σ' i - magDiffY sizes σ σ' i) ^ 2 =
          1 := by
        have h1 : magDiffY sizes (isingFlipSite σ ⟨i, v⟩) σ' i = |x + δ| := by
          rw [isingFlipSite_def, magDiffY_def, posSpinCount_update_real]; simp only [↓reduceIte]
          congr 1; dsimp only [x, δ]; ring
        have h0 : magDiffY sizes σ σ' i = |x| := by rw [magDiffY_def]
        rw [h1, h0]
        rcases le_or_gt 0 x with hx_nn | hx_neg
        · have hx_ge2 : 2 ≤ x := by rwa [abs_of_nonneg hx_nn] at hx2
          rw [abs_of_nonneg (by linarith), abs_of_nonneg hx_nn, add_sub_cancel_left, hδ_sq]
        · have hx_le2 : x ≤ -2 := by rw [abs_of_neg hx_neg] at hx2; linarith
          rw [abs_of_nonpos (by linarith), abs_of_neg hx_neg]; linear_combination hδ_sq
      rw [hmag_diff, mul_pow, hm_sub, mul_one]
      exact pow_le_pow_left₀ (minPerronVec_pos hm hp).le (minPerronVec_le hm _ i) 2
    exact mul_le_mul hw_lb hdiff_sq (sq_nonneg _)
      ((isStochasticMatrix_magCouplingMatrix hn β).nonneg _ _)
  have hsum_emb :
      (largeVertCount sizes σ σ' : ℝ) * ((totalVertices sizes : ℝ)⁻¹ * r₀ ^ 2 * a₀ ^ 2) ≤
      vecExpect (magCouplingMatrix sizes β (σ, σ'))
        (fun q ↦ (weightedMagDiffY sizes q.1 q.2 - weightedMagDiffY sizes σ σ') ^ 2) := by
    let g : Config sizes × Config sizes → ℝ := fun q ↦
      magCouplingMatrix sizes β (σ, σ') q *
        (weightedMagDiffY sizes q.1 q.2 - weightedMagDiffY sizes σ σ') ^ 2
    have hS_card : (S_L.card : ℝ) = (largeVertCount sizes σ σ' : ℝ) := by
      simp [S_L, Finset.card_sigma, largeVertCount_def]
    have hconst : (S_L.card : ℝ) * ((totalVertices sizes : ℝ)⁻¹ * r₀ ^ 2 * a₀ ^ 2) =
        ∑ _u ∈ S_L, (totalVertices sizes : ℝ)⁻¹ * r₀ ^ 2 * a₀ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hmap : ∑ u ∈ S_L, g (emb u) = ∑ q ∈ S_L.map emb, g q :=
      (Finset.sum_map S_L emb g).symm
    have hsub : ∑ q ∈ S_L.map emb, g q ≤ ∑ q : Config sizes × Config sizes, g q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ ↦
        mul_nonneg ((isStochasticMatrix_magCouplingMatrix hn β).nonneg _ q) (sq_nonneg _)
    rw [vecExpect_apply, ← hS_card, hconst]
    exact (Finset.sum_le_sum hper_u).trans (hmap.le.trans hsub)
  have hp_lb : minProp hm (partProp sizes) ≤
      (largeVertCount sizes σ σ' : ℝ) * (totalVertices sizes : ℝ)⁻¹ := by
    refine (minProp_le hm (partProp sizes) i₀).trans ?_
    rw [partProp_def, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hn_pos.le)
    rw [largeVertCount_def]
    exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀
  have hvar_sq : magStepVar hm (partProp sizes) β ^ 2 =
      minProp hm (partProp sizes) * (r₀ ^ 2 * a₀ ^ 2) := by
    rw [magStepVar_def, mul_pow, mul_pow, Real.sq_sqrt (minProp_pos hm hp).le]; ring
  rw [hvar_sq]
  exact (mul_le_mul_of_nonneg_right hp_lb (by positivity)).trans
    (le_of_eq_of_le (by ring) hsum_emb)

end MagnetizationCouplingMatrix

end Papers.arxiv_2102_05279
