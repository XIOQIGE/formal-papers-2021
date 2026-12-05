module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijian He, Shifeng Huo, and Tianhui Yang,
   "An adaptive mixture-population Monte Carlo method for likelihood-free inference",
   arXiv:2112.00420 (v1), https://arxiv.org/abs/2112.00420v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00420.ComponentUpdating
public import Papers.arxiv_2112_00420.ExtendedImportanceSampling
public import Papers.arxiv_2112_00420.GAndKDistribution
public import Papers.arxiv_2112_00420.LogisticMixedEffects

/-!
# Adaptive MPMC-IL Component Loop and Section 4 Model Instantiations

This module completes the end-to-end integration of Sections 3.1–4.2 of Zhijian He, Shifeng Huo,
and Tianhui Yang, *"An adaptive mixture-population Monte Carlo method for likelihood-free
inference"* (`MPMC-IL-arXiv.tex`, `arXiv:2112.00420v1`):

1. **Extended objective & Algorithm 2 component initialization via maximum likelihood ratio**:
   - `Papers.arxiv_2112_00420.extendedCrossEntropyObjective`: Algorithm 1 Step 9 objective estimate
     $\hat{L}(\hat{\alpha}^t, \hat{\eta}^t)$ via `Papers.arxiv_2112_00420.extendedRatioEstimator`.
   - `addGaussianProposalComponent`, `maxLikelihoodRatioIndex`,
     `addComponentMeanLR`, and `addComponentViaMaxLR`:
     argmax selection $i^* = \arg\max_i \mathrm{LR}(\theta_i, x_i)$ and initialization of the
     $(D + 1)$-component Gaussian mixture proposal (Eq. (27), Algorithm 2 lines 8–10),
     bridged to the simplex, density, cross-entropy, and KL bounds of `ComponentUpdating`.
2. **Algorithm 2 component pruning & full outer step**:
   - `removeGaussianProposalComponent`, `minWeightIndex`,
     `pruneGaussianProposal`, and `adaptiveMpmcilOuterStep`:
     running Algorithm 1 (`mpmcilStep`), removing a minimum-weight component below $\alpha_{\min}$
     (never collapsing $D = 1$ when $\alpha_{\min} \le 1$), and adding a new LR-initialized
     component while preserving simplex weights, strict weight positivity, and positive-definite
     covariances.
3. **Joint intended-domain instantiations (Section 4)**:
   - Section 4.1 (`gAndKPriorDensity`, `abcKernelEstimator` with `abcScaledKernel` and standard
     normal kernel, `stdGaussianMixtureProposal 4`, full-data and `octileSummary` settings).
   - Section 4.2 (`logisticGLMMPriorDensity`, `sixCityCenteredAge`, `glmmProductMCEstimator`,
     `stdGaussianMixtureProposal 4`, unconditional positivity and integrability of the Six City
     marginal evidence and joint MPMC-IL validity).

## Main declarations

- `Papers.arxiv_2112_00420.extendedCrossEntropyObjective`
- `Papers.arxiv_2112_00420.addGaussianProposalComponent`,
  `Papers.arxiv_2112_00420.isProbDist_addGaussianProposalComponent_weights`,
  `Papers.arxiv_2112_00420.addGaussianProposalComponent_weights_pos`,
  `Papers.arxiv_2112_00420.addGaussianProposalComponent_cov_posDef`,
  `Papers.arxiv_2112_00420.addGaussianProposalComponent_density`,
  `Papers.arxiv_2112_00420.mixtureCrossEntropy_addGaussianProposalComponent_ge_sub_drop`,
  `Papers.arxiv_2112_00420.densityKLDiv_addGaussianProposalComponent_le_add_drop`
- `Papers.arxiv_2112_00420.maxLikelihoodRatioIndex`,
  `Papers.arxiv_2112_00420.le_extendedLikelihoodRatio_maxLikelihoodRatioIndex`,
  `Papers.arxiv_2112_00420.addComponentMeanLR`, `Papers.arxiv_2112_00420.addComponentViaMaxLR`
- `removeGaussianProposalComponent`, `minWeightIndex`,
  `Papers.arxiv_2112_00420.minWeightIndex_le`, `Papers.arxiv_2112_00420.pruneGaussianProposal`,
  `Papers.arxiv_2112_00420.adaptiveMpmcilOuterStep`,
  `Papers.arxiv_2112_00420.adaptiveMpmcilOuterStep_wellFormed`
- `Papers.arxiv_2112_00420.gAndK_mpmcil_joint_witness`,
  `Papers.arxiv_2112_00420.sixCityGLMM_marginalEvidence_pos`,
  `Papers.arxiv_2112_00420.sixCityGLMM_mpmcil_joint_witness`

## Source correspondence

- `MPMC-IL-arXiv.tex`, Section 3.1 (Algorithm 1, line 440), Section 3.2 (Eq. (27) and
  Algorithm 2, lines 482–555), Section 4.1 (lines 578–692), and Section 4.2 (lines 766–814),
  `arXiv:2112.00420v1`.
-/

@[expose] public section

namespace Papers.arxiv_2112_00420

open MeasureTheory Filter Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Real Topology BigOperators

/-! ### 1. Algorithm 1 Objective Estimate and Algorithm 2 Component Adding (`\label{eq:lr}`) -/

section AddViaMaxLR

variable {p D N : ℕ} {X Y : Type*}

/-- Extended-space self-normalized IS estimate of the cross-entropy objective
$\hat{L}(\hat{\alpha}^t, \hat{\eta}^t) = \sum_{i=1}^N w_{i,t} \log q_{(\hat{\alpha}^t,
\hat{\eta}^t)}(\theta_{i,t})$. -/
noncomputable def extendedCrossEntropyObjective (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (samples : Fin N → EuclideanSpace ℝ (Fin p) × X) : ℝ :=
  extendedRatioEstimator prior M.density Ψ yobs (fun θ ↦ Real.log (M.density θ)) samples

lemma extendedCrossEntropyObjective_def (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (samples : Fin N → EuclideanSpace ℝ (Fin p) × X) :
    extendedCrossEntropyObjective prior Ψ yobs M samples =
      extendedRatioEstimator prior M.density Ψ yobs (fun θ ↦ Real.log (M.density θ)) samples :=
  rfl

/-- Appending a new Gaussian component `(μAdd, covAdd)` with mixing weight `αAdd` to a
`GaussianMixtureProposal p D`, scaling existing weights by `1 - αAdd`. -/
noncomputable def addGaussianProposalComponent (M : GaussianMixtureProposal p D) (αAdd : ℝ)
    (μAdd : EuclideanSpace ℝ (Fin p)) (covAdd : Matrix (Fin p) (Fin p) ℝ) :
    GaussianMixtureProposal p (D + 1) where
  weights := addComponentWeights M.weights αAdd
  components := addMixtureComponent M.components ⟨μAdd, covAdd⟩

lemma addGaussianProposalComponent_def (M : GaussianMixtureProposal p D) (αAdd : ℝ)
    (μAdd : EuclideanSpace ℝ (Fin p)) (covAdd : Matrix (Fin p) (Fin p) ℝ) :
    addGaussianProposalComponent M αAdd μAdd covAdd =
      ⟨addComponentWeights M.weights αAdd, addMixtureComponent M.components ⟨μAdd, covAdd⟩⟩ :=
  rfl

@[simp, grind =]
lemma addGaussianProposalComponent_weights (M : GaussianMixtureProposal p D) (αAdd : ℝ)
    (μAdd : EuclideanSpace ℝ (Fin p)) (covAdd : Matrix (Fin p) (Fin p) ℝ) :
    (addGaussianProposalComponent M αAdd μAdd covAdd).weights =
      addComponentWeights M.weights αAdd :=
  rfl

@[simp, grind =]
lemma addGaussianProposalComponent_components (M : GaussianMixtureProposal p D) (αAdd : ℝ)
    (μAdd : EuclideanSpace ℝ (Fin p)) (covAdd : Matrix (Fin p) (Fin p) ℝ) :
    (addGaussianProposalComponent M αAdd μAdd covAdd).components =
      addMixtureComponent M.components ⟨μAdd, covAdd⟩ :=
  rfl

/-- Adding a component with `αAdd ∈ [0, 1]` preserves `ProbabilityTheory.IsProbDist` on
`GaussianMixtureProposal` weights. -/
theorem isProbDist_addGaussianProposalComponent_weights {M : GaussianMixtureProposal p D}
    {αAdd : ℝ} {μAdd : EuclideanSpace ℝ (Fin p)} {covAdd : Matrix (Fin p) (Fin p) ℝ}
    (hα : IsProbDist M.weights) (hαAdd₀ : 0 ≤ αAdd) (hαAdd₁ : αAdd ≤ 1) :
    IsProbDist (addGaussianProposalComponent M αAdd μAdd covAdd).weights :=
  isProbDist_addComponentWeights hα hαAdd₀ hαAdd₁

/-- Adding a component with `αAdd ∈ (0, 1)` preserves strict positivity of weights on
`GaussianMixtureProposal`. -/
theorem addGaussianProposalComponent_weights_pos {M : GaussianMixtureProposal p D}
    {αAdd : ℝ} {μAdd : EuclideanSpace ℝ (Fin p)} {covAdd : Matrix (Fin p) (Fin p) ℝ}
    (hα : ∀ d, 0 < M.weights d) (hαAdd₀ : 0 < αAdd) (hαAdd₁ : αAdd < 1) (k : Fin (D + 1)) :
    0 < (addGaussianProposalComponent M αAdd μAdd covAdd).weights k :=
  addComponentWeights_pos hα hαAdd₀ hαAdd₁ k

/-- Adding a component with positive-definite `covAdd` preserves positive definiteness of all
component covariances in `GaussianMixtureProposal`. -/
theorem addGaussianProposalComponent_cov_posDef {M : GaussianMixtureProposal p D}
    {αAdd : ℝ} {μAdd : EuclideanSpace ℝ (Fin p)}
    (hη : ∀ d, (M.components d).cov.PosDef) {covAdd : Matrix (Fin p) (Fin p) ℝ}
    (hcovAdd : covAdd.PosDef) (k : Fin (D + 1)) :
    ((addGaussianProposalComponent M αAdd μAdd covAdd).components k).cov.PosDef := by
  refine Fin.lastCases ?_ (fun d ↦ ?_) k
  · simp only [addGaussianProposalComponent_components, addMixtureComponent_last]
    exact hcovAdd
  · simp only [addGaussianProposalComponent_components, addMixtureComponent_castSucc]
    exact hη d

/-- Exact convex mixture density decomposition of `ProbabilityTheory.addGaussianProposalComponent`.
-/
theorem addGaussianProposalComponent_density (M : GaussianMixtureProposal p D) (αAdd : ℝ)
    (μAdd : EuclideanSpace ℝ (Fin p)) (covAdd : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    (addGaussianProposalComponent M αAdd μAdd covAdd).density θ =
      (1 - αAdd) * M.density θ +
        αAdd * TauCeti.Probability.multivariateGaussianPDFReal μAdd covAdd θ := by
  rw [GaussianMixtureProposal.density_apply, addGaussianProposalComponent_weights,
    addGaussianProposalComponent_components, gaussianMixtureDensity_addComponent_eq,
    ← GaussianMixtureProposal.density_apply, GaussianComponent.density_apply]

/-- Objective-stability lower bound for `addGaussianProposalComponent`: adding `N(μAdd, covAdd)`
with weight `αAdd ∈ [0, 1)` lowers `mixtureCrossEntropy` by at most `-Real.log (1 - αAdd)`. -/
theorem mixtureCrossEntropy_addGaussianProposalComponent_ge_sub_drop
    {target : EuclideanSpace ℝ (Fin p) → ℝ} {M : GaussianMixtureProposal p D} {αAdd : ℝ}
    (μAdd : EuclideanSpace ℝ (Fin p)) {covAdd : Matrix (Fin p) (Fin p) ℝ}
    (htarget_nonneg : ∀ θ, 0 ≤ target θ) (htarget_one : ∫ θ, target θ = 1)
    (hα : IsProbDist M.weights) (hη : ∀ d, (M.components d).cov.PosDef)
    (hαAdd₀ : 0 ≤ αAdd) (hαAdd₁ : αAdd < 1)
    (hint_old : Integrable (fun θ ↦ target θ * Real.log (M.density θ)) volume)
    (hint_new : Integrable (fun θ ↦
      target θ * Real.log ((addGaussianProposalComponent M αAdd μAdd covAdd).density θ)) volume) :
    mixtureCrossEntropy volume target M.weights (fun d ↦ (M.components d).density) +
        Real.log (1 - αAdd) ≤
      mixtureCrossEntropy volume target
        (addGaussianProposalComponent M αAdd μAdd covAdd).weights
        (fun d ↦ ((addGaussianProposalComponent M αAdd μAdd covAdd).components d).density) := by
  have hcomp :
      (fun d ↦ ((addGaussianProposalComponent M αAdd μAdd covAdd).components d).density) =
        addMixtureComponent (fun d ↦ (M.components d).density)
          (GaussianComponent.mk μAdd covAdd).density := by
    ext d θ
    refine Fin.lastCases ?_ (fun j ↦ ?_) d
    · simp [addGaussianProposalComponent_components]
    · simp [addGaussianProposalComponent_components]
  have hnew_eq : (addGaussianProposalComponent M αAdd μAdd covAdd).density =
      mixtureDensity (addComponentWeights M.weights αAdd)
        (addMixtureComponent (fun d ↦ (M.components d).density)
          (GaussianComponent.mk μAdd covAdd).density) := by
    ext θ
    rw [GaussianMixtureProposal.density_apply, gaussianMixtureDensity_apply,
      addGaussianProposalComponent_weights, hcomp]
  have hold_eq : M.density = mixtureDensity M.weights (fun d ↦ (M.components d).density) := by
    rw [GaussianMixtureProposal.density_def, gaussianMixtureDensity_def]
  rw [addGaussianProposalComponent_weights, hcomp]
  refine mixtureCrossEntropy_addComponent_ge_sub_drop htarget_nonneg htarget_one hα
    (fun d θ ↦ (M.components d).density_pos (hη d) θ)
    (fun θ ↦ (GaussianComponent.mk μAdd covAdd).density_nonneg θ) hαAdd₀ hαAdd₁ ?_ ?_
  · simpa only [← hold_eq] using hint_old
  · simpa only [← hnew_eq] using hint_new

/-- KL divergence upper bound for `addGaussianProposalComponent`: `densityKLDiv volume target`
increases by at most `-Real.log (1 - αAdd)`. -/
theorem densityKLDiv_addGaussianProposalComponent_le_add_drop
    {target : EuclideanSpace ℝ (Fin p) → ℝ} {M : GaussianMixtureProposal p D} {αAdd : ℝ}
    (μAdd : EuclideanSpace ℝ (Fin p)) {covAdd : Matrix (Fin p) (Fin p) ℝ}
    (htarget_nonneg : ∀ θ, 0 ≤ target θ) (htarget_one : ∫ θ, target θ = 1)
    (hα : IsProbDist M.weights) (hη : ∀ d, (M.components d).cov.PosDef)
    (hαAdd₀ : 0 ≤ αAdd) (hαAdd₁ : αAdd < 1)
    (hint_target : Integrable (fun θ ↦ target θ * Real.log (target θ)) volume)
    (hint_old : Integrable (fun θ ↦ target θ * Real.log (M.density θ)) volume)
    (hint_new : Integrable (fun θ ↦
      target θ * Real.log ((addGaussianProposalComponent M αAdd μAdd covAdd).density θ)) volume) :
    InformationTheory.densityKLDiv volume target
        (addGaussianProposalComponent M αAdd μAdd covAdd).density ≤
      InformationTheory.densityKLDiv volume target M.density - Real.log (1 - αAdd) := by
  have hcomp :
      (fun d ↦ ((addGaussianProposalComponent M αAdd μAdd covAdd).components d).density) =
        addMixtureComponent (fun d ↦ (M.components d).density)
          (GaussianComponent.mk μAdd covAdd).density := by
    ext d θ
    refine Fin.lastCases ?_ (fun j ↦ ?_) d
    · simp [addGaussianProposalComponent_components]
    · simp [addGaussianProposalComponent_components]
  have hnew_eq : (addGaussianProposalComponent M αAdd μAdd covAdd).density =
      mixtureDensity (addComponentWeights M.weights αAdd)
        (addMixtureComponent (fun d ↦ (M.components d).density)
          (GaussianComponent.mk μAdd covAdd).density) := by
    ext θ
    rw [GaussianMixtureProposal.density_apply, gaussianMixtureDensity_apply,
      addGaussianProposalComponent_weights, hcomp]
  have hold_eq : M.density = mixtureDensity M.weights (fun d ↦ (M.components d).density) := by
    rw [GaussianMixtureProposal.density_def, gaussianMixtureDensity_def]
  rw [hnew_eq, hold_eq]
  refine densityKLDiv_addComponent_le_add_drop htarget_nonneg htarget_one hα
    (fun d θ ↦ (M.components d).density_pos (hη d) θ)
    (fun θ ↦ (GaussianComponent.mk μAdd covAdd).density_nonneg θ) hαAdd₀ hαAdd₁ hint_target ?_ ?_
  · simpa only [← hold_eq] using hint_old
  · simpa only [← hnew_eq] using hint_new

/-- Index $i^* = \arg\max_{i} \mathrm{LR}(\theta_i, x_i)$ achieving the maximum extended
likelihood ratio over a nonempty candidate batch `addSamples : Fin (N + 1) → ℝ^p × X`. -/
noncomputable def maxLikelihoodRatioIndex (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (addSamples : Fin (N + 1) → EuclideanSpace ℝ (Fin p) × X) : Fin (N + 1) :=
  Classical.choose
    (Finset.exists_max_image Finset.univ
      (fun i : Fin (N + 1) ↦ extendedLikelihoodRatio prior M.density Ψ yobs (addSamples i))
      Finset.univ_nonempty)

lemma maxLikelihoodRatioIndex_def (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (addSamples : Fin (N + 1) → EuclideanSpace ℝ (Fin p) × X) :
    maxLikelihoodRatioIndex prior Ψ yobs M addSamples =
      Classical.choose
        (Finset.exists_max_image Finset.univ
          (fun i : Fin (N + 1) ↦ extendedLikelihoodRatio prior M.density Ψ yobs (addSamples i))
          Finset.univ_nonempty) :=
  rfl

/-- Maximality specification of `ProbabilityTheory.maxLikelihoodRatioIndex`: every candidate
sample has likelihood ratio at most that at `maxLikelihoodRatioIndex`. -/
theorem le_extendedLikelihoodRatio_maxLikelihoodRatioIndex
    (prior : EuclideanSpace ℝ (Fin p) → ℝ) (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ)
    (yobs : Y) (M : GaussianMixtureProposal p D)
    (addSamples : Fin (N + 1) → EuclideanSpace ℝ (Fin p) × X) (i : Fin (N + 1)) :
    extendedLikelihoodRatio prior M.density Ψ yobs (addSamples i) ≤
      extendedLikelihoodRatio prior M.density Ψ yobs
        (addSamples (maxLikelihoodRatioIndex prior Ψ yobs M addSamples)) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ
      (fun j : Fin (N + 1) ↦ extendedLikelihoodRatio prior M.density Ψ yobs (addSamples j))
      Finset.univ_nonempty)).2 i (Finset.mem_univ i)

/-- Mean parameter $\mu_{\mathrm{add}} = \theta_{i^*}$ selected by maximizing the extended
likelihood ratio $\mathrm{LR}(\theta_i, x_i)$ over `addSamples`. -/
noncomputable def addComponentMeanLR (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (addSamples : Fin (N + 1) → EuclideanSpace ℝ (Fin p) × X) : EuclideanSpace ℝ (Fin p) :=
  (addSamples (maxLikelihoodRatioIndex prior Ψ yobs M addSamples)).1

lemma addComponentMeanLR_def (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (addSamples : Fin (N + 1) → EuclideanSpace ℝ (Fin p) × X) :
    addComponentMeanLR prior Ψ yobs M addSamples =
      (addSamples (maxLikelihoodRatioIndex prior Ψ yobs M addSamples)).1 :=
  rfl

/-- Component-addition update setting $\mu_{\mathrm{add}} = \theta_{i^*}$ where
$i^* = \arg\max_i \mathrm{LR}(\theta_i, x_i)$ and returning the $(D + 1)$-component Gaussian
mixture `((1 - αAdd) * α, αAdd)` with new component `⟨μAdd, covAdd⟩`. -/
noncomputable def addComponentViaMaxLR (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (addSamples : Fin (N + 1) → EuclideanSpace ℝ (Fin p) × X) (αAdd : ℝ)
    (covAdd : Matrix (Fin p) (Fin p) ℝ) : GaussianMixtureProposal p (D + 1) :=
  addGaussianProposalComponent M αAdd (addComponentMeanLR prior Ψ yobs M addSamples) covAdd

lemma addComponentViaMaxLR_def (prior : EuclideanSpace ℝ (Fin p) → ℝ)
    (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ) (yobs : Y) (M : GaussianMixtureProposal p D)
    (addSamples : Fin (N + 1) → EuclideanSpace ℝ (Fin p) × X) (αAdd : ℝ)
    (covAdd : Matrix (Fin p) (Fin p) ℝ) :
    addComponentViaMaxLR prior Ψ yobs M addSamples αAdd covAdd =
      addGaussianProposalComponent M αAdd (addComponentMeanLR prior Ψ yobs M addSamples) covAdd :=
  rfl

end AddViaMaxLR

/-! ### 2. Algorithm 2 Pruning and Outer Step (`\label{algo:component--updating}`) -/

section AdaptiveOuterStep

variable {p D : ℕ}

/-- Removing component `r : Fin (D + 1)` from a `GaussianMixtureProposal p (D + 1)` and
renormalizing remaining weights by `1 - α r`. -/
noncomputable def removeGaussianProposalComponent (M : GaussianMixtureProposal p (D + 1))
    (r : Fin (D + 1)) : GaussianMixtureProposal p D where
  weights := removeComponentWeights M.weights r
  components := removeMixtureComponent M.components r

lemma removeGaussianProposalComponent_def (M : GaussianMixtureProposal p (D + 1))
    (r : Fin (D + 1)) :
    removeGaussianProposalComponent M r =
      ⟨removeComponentWeights M.weights r, removeMixtureComponent M.components r⟩ :=
  rfl

@[simp, grind =]
lemma removeGaussianProposalComponent_weights (M : GaussianMixtureProposal p (D + 1))
    (r : Fin (D + 1)) :
    (removeGaussianProposalComponent M r).weights = removeComponentWeights M.weights r := rfl

@[simp, grind =]
lemma removeGaussianProposalComponent_components (M : GaussianMixtureProposal p (D + 1))
    (r : Fin (D + 1)) :
    (removeGaussianProposalComponent M r).components = removeMixtureComponent M.components r := rfl

/-- Pruning component `r` with `M.weights r < 1` preserves `IsProbDist` on weights. -/
theorem isProbDist_removeGaussianProposalComponent_weights {M : GaussianMixtureProposal p (D + 1)}
    (hα : IsProbDist M.weights) {r : Fin (D + 1)} (hr : M.weights r < 1) :
    IsProbDist (removeGaussianProposalComponent M r).weights :=
  isProbDist_removeComponentWeights hα hr

/-- Pruning component `r` with `M.weights r < 1` preserves strict positivity of weights. -/
theorem removeGaussianProposalComponent_weights_pos {M : GaussianMixtureProposal p (D + 1)}
    (hα_pos : ∀ d, 0 < M.weights d) {r : Fin (D + 1)} (hr : M.weights r < 1) (j : Fin D) :
    0 < (removeGaussianProposalComponent M r).weights j :=
  removeComponentWeights_pos hα_pos hr j

/-- Pruning component `r` preserves positive definiteness of remaining component covariances. -/
theorem removeGaussianProposalComponent_cov_posDef {M : GaussianMixtureProposal p (D + 1)}
    (hη : ∀ d, (M.components d).cov.PosDef) (r : Fin (D + 1)) (j : Fin D) :
    ((removeGaussianProposalComponent M r).components j).cov.PosDef :=
  hη (r.succAbove j)

/-- $L^1$ perturbation bound for pruning a Gaussian proposal component. -/
theorem l1_dist_removeGaussianProposalComponent_le_two_mul {M : GaussianMixtureProposal p (D + 1)}
    (hα : IsProbDist M.weights) {r : Fin (D + 1)} (hr : M.weights r < 1)
    (hη : ∀ d, (M.components d).cov.PosDef) :
    ∫ θ, |(removeGaussianProposalComponent M r).density θ - M.density θ| ∂volume ≤
      2 * M.weights r := by
  simp_rw [GaussianMixtureProposal.density_apply, removeGaussianProposalComponent_weights,
    removeGaussianProposalComponent_components]
  exact l1_dist_removeComponent_gaussian_le_two_mul hα hr hη

/-- Index $r = \arg\min_i \alpha_i$ attaining the minimum mixing weight in a
`GaussianMixtureProposal p (D + 1)`. -/
noncomputable def minWeightIndex (M : GaussianMixtureProposal p (D + 1)) : Fin (D + 1) :=
  Classical.choose (Finset.exists_min_image Finset.univ M.weights Finset.univ_nonempty)

lemma minWeightIndex_def (M : GaussianMixtureProposal p (D + 1)) :
    minWeightIndex M =
      Classical.choose (Finset.exists_min_image Finset.univ M.weights Finset.univ_nonempty) :=
  rfl

/-- Minimality specification of `ProbabilityTheory.minWeightIndex`. -/
theorem minWeightIndex_le (M : GaussianMixtureProposal p (D + 1)) (i : Fin (D + 1)) :
    M.weights (minWeightIndex M) ≤ M.weights i :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ M.weights Finset.univ_nonempty)).2 i (Finset.mem_univ i)

/-- Adaptive pruning step for a `GaussianMixtureProposal`: for `D ≥ 2` (`D = D' + 2`), if the
minimum mixing weight satisfies `M.weights r < αMin`, removes component `r` and renormalizes;
otherwise (and always when `D = 1`) leaves `M` unchanged. -/
noncomputable def pruneGaussianProposal {p : ℕ} :
    ∀ {D : ℕ}, GaussianMixtureProposal p (D + 1) → ℝ → Σ D' : ℕ, GaussianMixtureProposal p (D' + 1)
  | 0, M, _ => ⟨0, M⟩
  | D' + 1, M, αMin =>
    let _ : Decidable (M.weights (minWeightIndex M) < αMin) := Classical.propDecidable _
    if M.weights (minWeightIndex M) < αMin then
      ⟨D', removeGaussianProposalComponent M (minWeightIndex M)⟩
    else
      ⟨D' + 1, M⟩

lemma pruneGaussianProposal_def {p D : ℕ} (M : GaussianMixtureProposal p (D + 1)) (αMin : ℝ) :
    pruneGaussianProposal M αMin =
      match D, M with
      | 0, M => ⟨0, M⟩
      | D' + 1, M =>
        let _ : Decidable (M.weights (minWeightIndex M) < αMin) := Classical.propDecidable _
        if M.weights (minWeightIndex M) < αMin then
          ⟨D', removeGaussianProposalComponent M (minWeightIndex M)⟩
        else
          ⟨D' + 1, M⟩ := by
  cases D <;> rfl

/-- Well-formedness predicate for a `GaussianMixtureProposal p D`: simplex weights, strictly
positive weights, and positive-definite component covariances. -/
def IsWellFormedGaussianProposal (M : GaussianMixtureProposal p D) : Prop :=
  IsProbDist M.weights ∧ (∀ d, 0 < M.weights d) ∧ (∀ d, (M.components d).cov.PosDef)

lemma isWellFormedGaussianProposal_def (M : GaussianMixtureProposal p D) :
    IsWellFormedGaussianProposal M =
      (IsProbDist M.weights ∧ (∀ d, 0 < M.weights d) ∧ (∀ d, (M.components d).cov.PosDef)) :=
  rfl

@[simp, grind =]
lemma isWellFormedGaussianProposal_iff (M : GaussianMixtureProposal p D) :
    IsWellFormedGaussianProposal M ↔
      IsProbDist M.weights ∧ (∀ d, 0 < M.weights d) ∧ (∀ d, (M.components d).cov.PosDef) :=
  Iff.rfl

/-- The standard `p`-dimensional Gaussian initial proposal `stdGaussianMixtureProposal p` is
well-formed. -/
lemma isWellFormedGaussianProposal_std (p : ℕ) :
    IsWellFormedGaussianProposal (stdGaussianMixtureProposal p) :=
  ⟨isProbDist_stdGaussianMixtureProposal_weights p,
   fun _ ↦ by simp,
   stdGaussianMixtureProposal_cov_posDef p⟩

/-- `ProbabilityTheory.pruneGaussianProposal` preserves `IsWellFormedGaussianProposal`
unconditionally for any threshold `αMin : ℝ`. -/
theorem pruneGaussianProposal_wellFormed :
    ∀ {D : ℕ} {M : GaussianMixtureProposal p (D + 1)},
      IsWellFormedGaussianProposal M → ∀ (αMin : ℝ),
        IsWellFormedGaussianProposal (pruneGaussianProposal M αMin).2
  | 0, _, hM, _ => hM
  | _ + 1, M, hM, αMin => by
    dsimp only [pruneGaussianProposal]
    have haux : ∀ (inst : Decidable (M.weights (minWeightIndex M) < αMin)),
        IsWellFormedGaussianProposal
          (@ite (Σ D' : ℕ, GaussianMixtureProposal p (D' + 1))
            (M.weights (minWeightIndex M) < αMin) inst
            ⟨_, removeGaussianProposalComponent M (minWeightIndex M)⟩ ⟨_ + 1, M⟩).2 := by
      rintro (hlt | hlt)
      · exact hM
      · have hr_le : M.weights (minWeightIndex M) ≤ 1 / 2 :=
          min_weight_le_half hM.1 (minWeightIndex_le M)
        have hr_lt : M.weights (minWeightIndex M) < 1 := lt_of_le_of_lt hr_le (by norm_num)
        exact ⟨isProbDist_removeGaussianProposalComponent_weights hM.1 hr_lt,
          removeGaussianProposalComponent_weights_pos hM.2.1 hr_lt,
          removeGaussianProposalComponent_cov_posDef hM.2.2 _⟩
    exact haux _

/-- When `D = 1` and `αMin ≤ 1`, pruning never removes the unique component
(`not_exists_lt_of_isProbDist_fin_one`). -/
theorem pruneGaussianProposal_fin_one_eq {M : GaussianMixtureProposal p 1} (αMin : ℝ) :
    pruneGaussianProposal M αMin = ⟨0, M⟩ := rfl

/-- Runs `mpmcilStep` sequentially across `n` sample batches `samples 0, ..., samples (n - 1)`. -/
noncomputable def mpmcilRun {X Y : Type*} {p D : ℕ}
    (prior : EuclideanSpace ℝ (Fin p) → ℝ) (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ)
    (yobs : Y) {batchSizes : ℕ → ℕ} :
    ∀ n : ℕ, GaussianMixtureProposal p D →
      (∀ k : Fin n, Fin (batchSizes k) → EuclideanSpace ℝ (Fin p) × X) →
      GaussianMixtureProposal p D
  | 0, M, _ => M
  | n + 1, M, samples =>
    mpmcilRun prior Ψ yobs (batchSizes := fun k ↦ batchSizes (k + 1)) n
      (mpmcilStep prior Ψ yobs M (samples 0)) (fun k ↦ samples k.succ)

lemma mpmcilRun_def {X Y : Type*} {p D : ℕ}
    (prior : EuclideanSpace ℝ (Fin p) → ℝ) (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ)
    (yobs : Y) {batchSizes : ℕ → ℕ} (n : ℕ) (M : GaussianMixtureProposal p D)
    (samples : ∀ k : Fin n, Fin (batchSizes k) → EuclideanSpace ℝ (Fin p) × X) :
    mpmcilRun prior Ψ yobs (batchSizes := batchSizes) n M samples =
      match n, samples with
      | 0, _ => M
      | n' + 1, s =>
        mpmcilRun prior Ψ yobs (batchSizes := fun k ↦ batchSizes (k + 1)) n'
          (mpmcilStep prior Ψ yobs M (s 0)) (fun k ↦ s k.succ) := by
  cases n <;> rfl

/-- One outer iteration of adaptive mixture-population Monte Carlo: runs `mpmcilStep` for
`innerSteps` batches `innerSamples`, prunes an underweight component below `αMin`, selects
`μ_add = θ_{i^*}` maximizing `LR(θ_i, x_i)` over `addSamples`, and appends `N(μ_add, covAdd)`
with weight `αAdd`. -/
noncomputable def adaptiveMpmcilOuterStep {X Y : Type*} {p D Nadd innerSteps : ℕ}
    (prior : EuclideanSpace ℝ (Fin p) → ℝ) (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ)
    (yobs : Y) (M : GaussianMixtureProposal p (D + 1))
    (batchSizes : ℕ → ℕ)
    (innerSamples : ∀ k : Fin innerSteps, Fin (batchSizes k) → EuclideanSpace ℝ (Fin p) × X)
    (αMin αAdd : ℝ) (covAdd : Matrix (Fin p) (Fin p) ℝ)
    (addSamples : Fin (Nadd + 1) → EuclideanSpace ℝ (Fin p) × X) :
    Σ D' : ℕ, GaussianMixtureProposal p (D' + 1) :=
  let M_inner := mpmcilRun prior Ψ yobs (batchSizes := batchSizes) innerSteps M innerSamples
  let pruned := pruneGaussianProposal M_inner αMin
  ⟨pruned.1 + 1, addComponentViaMaxLR prior Ψ yobs pruned.2 addSamples αAdd covAdd⟩

lemma adaptiveMpmcilOuterStep_def {X Y : Type*} {p D Nadd innerSteps : ℕ}
    (prior : EuclideanSpace ℝ (Fin p) → ℝ) (Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ)
    (yobs : Y) (M : GaussianMixtureProposal p (D + 1))
    (batchSizes : ℕ → ℕ)
    (innerSamples : ∀ k : Fin innerSteps, Fin (batchSizes k) → EuclideanSpace ℝ (Fin p) × X)
    (αMin αAdd : ℝ) (covAdd : Matrix (Fin p) (Fin p) ℝ)
    (addSamples : Fin (Nadd + 1) → EuclideanSpace ℝ (Fin p) × X) :
    adaptiveMpmcilOuterStep prior Ψ yobs M batchSizes innerSamples αMin αAdd covAdd addSamples =
      let M_inner := mpmcilRun prior Ψ yobs (batchSizes := batchSizes) innerSteps M innerSamples
      let pruned := pruneGaussianProposal M_inner αMin
      ⟨pruned.1 + 1, addComponentViaMaxLR prior Ψ yobs pruned.2 addSamples αAdd covAdd⟩ :=
  rfl

private lemma mpmcilRun_wellFormed {X Y : Type*} {p D : ℕ}
    {prior : EuclideanSpace ℝ (Fin p) → ℝ} {Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ}
    {yobs : Y} {batchSizes : ℕ → ℕ} :
    ∀ (n : ℕ) (M : GaussianMixtureProposal p D)
      (samples : ∀ k : Fin n, Fin (batchSizes k) → EuclideanSpace ℝ (Fin p) × X),
      IsWellFormedGaussianProposal M →
      (∀ (k : Fin n) (acc : GaussianMixtureProposal p D),
        IsWellFormedGaussianProposal acc →
          (∀ i, 0 ≤ extendedLikelihoodRatio prior acc.density Ψ yobs (samples k i)) ∧
          (0 < ∑ i, extendedLikelihoodRatio prior acc.density Ψ yobs (samples k i)) ∧
          (∀ d, ((mpmcilStep prior Ψ yobs acc (samples k)).components d).cov.PosDef)) →
      IsWellFormedGaussianProposal (mpmcilRun prior Ψ yobs (batchSizes := batchSizes) n M samples)
  | 0, _, _, hM, _ => hM
  | n + 1, M, samples, hM, hstep => by
    have h0 := hstep 0 M hM
    have hM₁ : IsWellFormedGaussianProposal (mpmcilStep prior Ψ yobs M (samples 0)) :=
      ⟨isProbDist_mpmcilStep_weights hM.1 hM.2.2 h0.1 h0.2.1,
       mpmcilStep_weights_pos hM.1 hM.2.1 hM.2.2 h0.1 h0.2.1,
       h0.2.2⟩
    exact mpmcilRun_wellFormed (batchSizes := fun k ↦ batchSizes (k + 1)) n
      (mpmcilStep prior Ψ yobs M (samples 0))
      (fun k ↦ samples k.succ) hM₁ (fun k acc hacc ↦ hstep k.succ acc hacc)

/-- Invariance of `IsWellFormedGaussianProposal` across a full outer adaptive update
(`adaptiveMpmcilOuterStep`) whenever every inner batch has nonnegative likelihood ratios with
positive sum, updated covariances remain positive definite, `αAdd ∈ (0, 1)`, and
`covAdd.PosDef`. -/
theorem adaptiveMpmcilOuterStep_wellFormed {X Y : Type*} {p D Nadd innerSteps : ℕ}
    {prior : EuclideanSpace ℝ (Fin p) → ℝ} {Ψ : X → Y → EuclideanSpace ℝ (Fin p) → ℝ}
    {yobs : Y} {M : GaussianMixtureProposal p (D + 1)}
    (batchSizes : ℕ → ℕ)
    (innerSamples : ∀ k : Fin innerSteps, Fin (batchSizes k) → EuclideanSpace ℝ (Fin p) × X)
    (αMin αAdd : ℝ) (covAdd : Matrix (Fin p) (Fin p) ℝ)
    (addSamples : Fin (Nadd + 1) → EuclideanSpace ℝ (Fin p) × X)
    (hM : IsWellFormedGaussianProposal M)
    (hinner : ∀ (k : Fin innerSteps) (acc : GaussianMixtureProposal p (D + 1)),
      IsWellFormedGaussianProposal acc →
        (∀ i, 0 ≤ extendedLikelihoodRatio prior acc.density Ψ yobs (innerSamples k i)) ∧
        (0 < ∑ i, extendedLikelihoodRatio prior acc.density Ψ yobs (innerSamples k i)) ∧
        (∀ d, ((mpmcilStep prior Ψ yobs acc (innerSamples k)).components d).cov.PosDef))
    (hαAdd₀ : 0 < αAdd) (hαAdd₁ : αAdd < 1) (hcovAdd : covAdd.PosDef) :
    IsWellFormedGaussianProposal
      (adaptiveMpmcilOuterStep prior Ψ yobs M batchSizes innerSamples αMin αAdd covAdd
        addSamples).2 := by
  have hinner_wf := mpmcilRun_wellFormed innerSteps M innerSamples hM hinner
  have hpruned := pruneGaussianProposal_wellFormed hinner_wf αMin
  refine ⟨isProbDist_addGaussianProposalComponent_weights hpruned.1 hαAdd₀.le hαAdd₁.le,
    addGaussianProposalComponent_weights_pos hpruned.2.1 hαAdd₀ hαAdd₁,
    addGaussianProposalComponent_cov_posDef hpruned.2.2 hcovAdd⟩

end AdaptiveOuterStep

/-! ### 3. Joint Intended-Domain Instantiations (Section 4) -/

section Section4Instantiations

/-- ABC likelihood estimator $\Psi(X; y_{\mathrm{obs}}, \theta) = K_h(S(y_{\mathrm{obs}}), S(X))$
for the $g$-and-$k$ distribution model. -/
noncomputable def gAndKABCLikelihoodEstimator {m d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (S : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d)) :
    (Fin m → ℝ) → (Fin m → ℝ) → EuclideanSpace ℝ (Fin 4) → ℝ :=
  abcKernelEstimator (abcScaledKernel K h) S

lemma gAndKABCLikelihoodEstimator_def {m d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (S : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d)) :
    gAndKABCLikelihoodEstimator K h S = abcKernelEstimator (abcScaledKernel K h) S :=
  rfl

/-- **Joint intended-domain witness for the $g$-and-$k$ ABC-MPMC-IL model**:
combining the four-component Gaussian mixture prior `gAndKPriorDensity`, standard normal initial
proposal `stdGaussianMixtureProposal 4`, and rescaled $d$-dimensional Gaussian ABC kernel
`abcScaledKernel (multivariateGaussianPDFReal 0 1) h` ($h > 0$) on any summary statistic `S` and
nonempty sample batch `samples : Fin (N + 1) → ℝ^4 × ℝ^m` yields strictly positive likelihood
ratios, normalized simplex importance weights (`isProbDist_extendedNormalizedWeight`), strictly
positive updated `mpmcilStep` weights, and positive-semidefinite updated covariances. -/
theorem gAndK_mpmcil_joint_witness {m d N : ℕ} {h : ℝ} (hh : 0 < h)
    (S : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d)) (yobs : Fin m → ℝ)
    (samples : Fin (N + 1) → EuclideanSpace ℝ (Fin 4) × (Fin m → ℝ)) :
    let K : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) u
    let Ψ := gAndKABCLikelihoodEstimator K h S
    let M₀ := stdGaussianMixtureProposal 4
    (∀ θ, 0 < gAndKPriorDensity θ) ∧
    (∫ θ, gAndKPriorDensity θ = 1) ∧
    (∀ θ, 0 < M₀.density θ) ∧
    (∫ θ, M₀.density θ = 1) ∧
    (∀ i, 0 < extendedLikelihoodRatio gAndKPriorDensity M₀.density Ψ yobs (samples i)) ∧
    IsProbDist (extendedNormalizedWeight gAndKPriorDensity M₀.density Ψ yobs samples) ∧
    IsProbDist (mpmcilStep gAndKPriorDensity Ψ yobs M₀ samples).weights ∧
    (∀ d', 0 < (mpmcilStep gAndKPriorDensity Ψ yobs M₀ samples).weights d') ∧
    (∀ d', ((mpmcilStep gAndKPriorDensity Ψ yobs M₀ samples).components d').cov.PosSemidef) := by
  dsimp only
  let K : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) u
  let Ψ := gAndKABCLikelihoodEstimator K h S
  let M₀ := stdGaussianMixtureProposal 4
  have hM₀_wf := isWellFormedGaussianProposal_std 4
  have hw_pos_pt : ∀ i,
      0 < extendedLikelihoodRatio gAndKPriorDensity M₀.density Ψ yobs (samples i) := fun i ↦ by
    rw [extendedLikelihoodRatio_apply]
    have hK_pos : 0 < Ψ (samples i).2 yobs (samples i).1 := by
      dsimp only [Ψ, gAndKABCLikelihoodEstimator, abcKernelEstimator_apply,
        abcScaledKernel_apply, K]
      refine mul_pos (inv_pos.mpr (pow_pos hh d)) ?_
      exact TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) 0 _
    exact div_pos (mul_pos (gAndKPriorDensity_pos _) hK_pos) (M₀.density_pos hM₀_wf.1 hM₀_wf.2.2 _)
  have hw_nn : ∀ i,
      0 ≤ extendedLikelihoodRatio gAndKPriorDensity M₀.density Ψ yobs (samples i) :=
    fun i ↦ (hw_pos_pt i).le
  have hw_sum_pos :
      0 < ∑ i : Fin (N + 1),
        extendedLikelihoodRatio gAndKPriorDensity M₀.density Ψ yobs (samples i) :=
    Finset.sum_pos (fun i _ ↦ hw_pos_pt i) Finset.univ_nonempty
  refine ⟨gAndKPriorDensity_pos, integral_gAndKPriorDensity_eq_one,
    M₀.density_pos hM₀_wf.1 hM₀_wf.2.2, M₀.integral_density_eq_one hM₀_wf.1 hM₀_wf.2.2,
    hw_pos_pt, isProbDist_extendedNormalizedWeight hw_nn hw_sum_pos,
    isProbDist_mpmcilStep_weights hM₀_wf.1 hM₀_wf.2.2 hw_nn hw_sum_pos,
    mpmcilStep_weights_pos hM₀_wf.1 hM₀_wf.2.1 hM₀_wf.2.2 hw_nn hw_sum_pos,
    posSemidef_mpmcilStep_cov hM₀_wf.1 hw_nn⟩

/-- Unconditional strict positivity and finiteness of the marginal evidence
$p(y_{\mathrm{obs}}) = \int p(\theta) p(y_{\mathrm{obs}} \mid \theta)\,\mathrm{d}\theta$
for the Six City logistic random-intercept GLMM. -/
theorem sixCityGLMM_marginalEvidence_pos (S : Fin 537 → ℝ) (yobs : Fin 537 → Fin 4 → Bool) :
    0 < marginalEvidence volume logisticGLMMPriorDensity
      (glmmJointLikelihood (fun _ ↦ logisticGLMMRandomEffectLaw)
        (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i)
        yobs) := by
  let lik : EuclideanSpace ℝ (Fin 4) → ℝ :=
    glmmJointLikelihood (fun _ ↦ logisticGLMMRandomEffectLaw)
      (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) yobs
  have hlik_pos : ∀ θ, 0 < lik θ := fun θ ↦
    logisticGLMMJointLikelihood_pos (fun _ ↦ sixCityCenteredAge) S yobs θ
  have hlik_le_one : ∀ θ, lik θ ≤ 1 := fun θ ↦ by
    rw [show lik θ = ∏ i : Fin 537,
        ∫ α_i, logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i (yobs i)
          ∂(logisticGLMMRandomEffectLaw θ) from rfl]
    refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · exact integral_nonneg fun α_i ↦ logisticGLMMCondLikelihood_nonneg _ _ _ _ _
    · have hle : ∫ α_i, logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i (yobs i)
          ∂(logisticGLMMRandomEffectLaw θ) ≤
          ∫ _α_i, (1 : ℝ) ∂(logisticGLMMRandomEffectLaw θ) := by
        refine integral_mono ?_ (integrable_const 1) fun α_i ↦
          logisticGLMMCondLikelihood_le_one _ _ _ _ _
        refine (integrable_const (1 : ℝ)).mono'
          (measurable_logisticGLMMCondLikelihood _ _ _ _).aestronglyMeasurable
          (ae_of_all _ fun α_i ↦ ?_)
        rw [Real.norm_of_nonneg (logisticGLMMCondLikelihood_nonneg _ _ _ _ _)]
        exact logisticGLMMCondLikelihood_le_one _ _ _ _ _
      simpa using hle
  have hlik_meas : Measurable lik := by
    rw [show lik = fun θ ↦ ∏ i : Fin 537,
        ∫ α_i, logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i (yobs i)
          ∂(logisticGLMMRandomEffectLaw θ) from rfl]
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    have h_law_int : ∀ θ,
        ∫ α_i, logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i (yobs i)
          ∂(logisticGLMMRandomEffectLaw θ) =
        ∫ α_i, logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i (yobs i) *
          logisticGLMMRandomEffectPdf θ α_i ∂volume := fun θ ↦ by
      rw [← glmmIndividualLikelihood_apply]
      exact glmmIndividualLikelihood_withDensity (logisticGLMMRandomEffectLaw_eq_withDensity θ)
        (measurable_logisticGLMMRandomEffectPdf θ).aemeasurable
        (ae_of_all _ (logisticGLMMRandomEffectPdf_nonneg θ))
    simp_rw [h_law_int]
    have h_prod_meas :
        Measurable (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦
          logisticGLMMCondLikelihood sixCityCenteredAge (S i) p.1 p.2 (yobs i) *
            logisticGLMMRandomEffectPdf p.1 p.2) :=
      (measurable_logisticGLMMCondLikelihood_uncurry sixCityCenteredAge (S i) (yobs i)).mul
        measurable_logisticGLMMRandomEffectPdf_uncurry
    exact h_prod_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hint : Integrable (fun θ ↦ logisticGLMMPriorDensity θ * lik θ) volume := by
    refine integrable_logisticGLMMPriorDensity.mono'
      (measurable_logisticGLMMPriorDensity.mul hlik_meas).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (logisticGLMMPriorDensity_nonneg θ) (hlik_pos θ).le)]
    exact mul_le_of_le_one_right (logisticGLMMPriorDensity_nonneg θ) (hlik_le_one θ)
  rw [marginalEvidence_def]
  refine lt_of_le_of_ne
    (integral_nonneg fun θ ↦ mul_nonneg (logisticGLMMPriorDensity_nonneg θ) (hlik_pos θ).le)
    (fun h0 ↦ ?_)
  have hae : (fun θ ↦ logisticGLMMPriorDensity θ * lik θ) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun θ ↦ mul_nonneg (logisticGLMMPriorDensity_nonneg θ) (hlik_pos θ).le)
      hint).mp h0.symm
  have hzero_set : (volume : Measure (EuclideanSpace ℝ (Fin 4)))
      {θ | ¬ logisticGLMMPriorDensity θ * lik θ = 0} = 0 := ae_iff.mp hae
  have huniv : {θ : EuclideanSpace ℝ (Fin 4) | ¬ logisticGLMMPriorDensity θ * lik θ = 0} =
      Set.univ :=
    Set.eq_univ_iff_forall.mpr fun θ ↦ (mul_pos (logisticGLMMPriorDensity_pos θ) (hlik_pos θ)).ne'
  rw [huniv] at hzero_set
  exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty hzero_set

/-- **Joint intended-domain witness for the Six City logistic GLMM MPMC-IL model**:
combining the independent prior `logisticGLMMPriorDensity`, standard normal initial proposal
`stdGaussianMixtureProposal 4`, and the Six City `N_i = 500` Monte Carlo product likelihood
estimator yields strictly positive marginal evidence, unbiasedness, strictly positive likelihood
ratios, normalized importance weights, and well-formed `mpmcilStep` updates for any nonempty
sample batch. -/
theorem sixCityGLMM_mpmcil_joint_witness {N : ℕ} (S : Fin 537 → ℝ) (yobs : Fin 537 → Fin 4 → Bool)
    (samples : Fin (N + 1) → EuclideanSpace ℝ (Fin 4) × (Fin 537 → Fin 500 → ℝ)) :
    let Ψ : (Fin 537 → Fin 500 → ℝ) → (Fin 537 → Fin 4 → Bool) →
        EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun x y θ ↦ glmmProductMCEstimator (fun _ ↦ 500)
        (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) x y θ
    let M₀ := stdGaussianMixtureProposal 4
    0 < marginalEvidence volume logisticGLMMPriorDensity
        (glmmJointLikelihood (fun _ ↦ logisticGLMMRandomEffectLaw)
          (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) yobs) ∧
    (∀ θ, ∫ x, Ψ x yobs θ ∂(glmmSampleMeasure (fun _ ↦ 500)
        (fun _ ↦ logisticGLMMRandomEffectLaw) θ) =
      glmmJointLikelihood (fun _ ↦ logisticGLMMRandomEffectLaw)
        (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i)
        yobs θ) ∧
    (∀ i, 0 < extendedLikelihoodRatio logisticGLMMPriorDensity M₀.density Ψ yobs (samples i)) ∧
    IsProbDist (extendedNormalizedWeight logisticGLMMPriorDensity M₀.density Ψ yobs samples) ∧
    IsProbDist (mpmcilStep logisticGLMMPriorDensity Ψ yobs M₀ samples).weights ∧
    (∀ d', 0 < (mpmcilStep logisticGLMMPriorDensity Ψ yobs M₀ samples).weights d') ∧
    (∀ d',
      ((mpmcilStep logisticGLMMPriorDensity Ψ yobs M₀ samples).components d').cov.PosSemidef) := by
  dsimp only
  let Ψ : (Fin 537 → Fin 500 → ℝ) → (Fin 537 → Fin 4 → Bool) →
      EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun x y θ ↦ glmmProductMCEstimator (fun _ ↦ 500)
      (fun i θ α_i y_i ↦ logisticGLMMCondLikelihood sixCityCenteredAge (S i) θ α_i y_i) x y θ
  let M₀ := stdGaussianMixtureProposal 4
  have hM₀_wf := isWellFormedGaussianProposal_std 4
  have hw_pos_pt : ∀ i,
      0 < extendedLikelihoodRatio logisticGLMMPriorDensity M₀.density Ψ yobs (samples i) :=
    fun i ↦ by
      rw [extendedLikelihoodRatio_apply]
      have hψ := (sixCityGLMM_mcEstimator_unbiased_and_pos S yobs (samples i).1).2.1 (samples i).2
      exact div_pos (mul_pos (logisticGLMMPriorDensity_pos _) hψ.1)
        (M₀.density_pos hM₀_wf.1 hM₀_wf.2.2 _)
  have hw_nn : ∀ i,
      0 ≤ extendedLikelihoodRatio logisticGLMMPriorDensity M₀.density Ψ yobs (samples i) :=
    fun i ↦ (hw_pos_pt i).le
  have hw_sum_pos :
      0 < ∑ i : Fin (N + 1),
        extendedLikelihoodRatio logisticGLMMPriorDensity M₀.density Ψ yobs (samples i) :=
    Finset.sum_pos (fun i _ ↦ hw_pos_pt i) Finset.univ_nonempty
  refine ⟨sixCityGLMM_marginalEvidence_pos S yobs,
    fun θ ↦ (sixCityGLMM_mcEstimator_unbiased_and_pos S yobs θ).2.2.2.2.1,
    hw_pos_pt, isProbDist_extendedNormalizedWeight hw_nn hw_sum_pos,
    isProbDist_mpmcilStep_weights hM₀_wf.1 hM₀_wf.2.2 hw_nn hw_sum_pos,
    mpmcilStep_weights_pos hM₀_wf.1 hM₀_wf.2.1 hM₀_wf.2.2 hw_nn hw_sum_pos,
    posSemidef_mpmcilStep_cov hM₀_wf.1 hw_nn⟩

end Section4Instantiations

end Papers.arxiv_2112_00420
