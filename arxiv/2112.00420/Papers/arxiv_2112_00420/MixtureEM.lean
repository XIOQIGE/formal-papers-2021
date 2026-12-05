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

public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Mixture EM Foundations, Cross-Entropy Monotonicity, and Multivariate Gaussian M-Steps

Formalization of Section 3 (`\label{sec:main}`, lines 282–373) and Algorithm 1 updates
(lines 433–438) of Zhijian He, Shifeng Huo, and Tianhui Yang, *An adaptive mixture-population
Monte Carlo method for likelihood-free inference* (`arXiv:2112.00420v1`), covering:

1. Mixture density nonnegativity, strict positivity, normalization, cross-entropy $L(\alpha,\eta)$,
   and equivalence between minimizing $\mathrm{KL}(\pi \Vert q_{(\alpha,\eta)})$ and maximizing $L$.
2. Joint density $f(z,\theta) = \alpha_z q_z(\theta;\eta_z)$, Jensen's inequality for
   $\ell(g,\alpha,\eta) \le L(\alpha,\eta)$, mixture posterior responsibilities
   $f(z \mid \theta,\alpha,\eta)$, and tightness at the posterior responsibilities.
3. Decomposition of $\ell$ into the EM $Q$-objective minus the responsibility cross-term, splitting
   of $Q$ into weight and component objectives, monotonic ascent of $L$ and descent of
   $\mathrm{KL}$ along EM iterations, and Gibbs' inequality for unique weight M-step optimality.
4. `GaussianComponent`, `stdGaussianComponent`, and `gaussianMixtureDensity`, the Euclidean outer
   product and trace identity, a general probability-measure Gaussian log-likelihood optimality
   theorem via `InformationTheory.klDiv`, and unique global optimality for both the population
   and self-normalized importance-sampling multivariate Gaussian M-step updates.

## Main declarations

- **Mixture densities & cross-entropy**: `Papers.arxiv_2112_00420.mixtureDensity_nonneg`,
  `IsProbDist.mixtureDensity_nonneg`, `mixtureDensity_pos`,
  `integrable_mixtureDensity`, `integral_mixtureDensity_eq_one`,
  `Papers.arxiv_2112_00420.mixtureCrossEntropy`,
  `Papers.arxiv_2112_00420.densityKLDiv_mixtureDensity_eq_sub_mixtureCrossEntropy`,
  `Papers.arxiv_2112_00420.densityKLDiv_mixtureDensity_le_iff_mixtureCrossEntropy_ge`.
- **Joint density, EM lower bound & responsibilities**: `mixtureJointDensity`,
  `Papers.arxiv_2112_00420.sum_mixtureJointDensity_eq_mixtureDensity`,
  `Papers.arxiv_2112_00420.integral_mixtureJointDensity_eq_weight`,
  `Papers.arxiv_2112_00420.emLowerBound`, `Papers.arxiv_2112_00420.emLowerBoundConst`,
  `Papers.arxiv_2112_00420.sum_mul_log_div_le_log_mixtureDensity`,
  `Papers.arxiv_2112_00420.emLowerBound_le_mixtureCrossEntropy`,
  `Papers.arxiv_2112_00420.emLowerBoundConst_le_mixtureCrossEntropy`,
  `mixtureResponsibility`, `mixtureResponsibility_nonneg`,
  `mixtureResponsibility_pos`, `mixtureResponsibility_le_one`,
  `Papers.arxiv_2112_00420.sum_mixtureResponsibility_eq_one`,
  `Papers.arxiv_2112_00420.isProbDist_mixtureResponsibility`,
  `Papers.arxiv_2112_00420.emLowerBound_mixtureResponsibility_eq`.
- **EM $Q$-function, monotonicity & weight M-step**: `Papers.arxiv_2112_00420.emQObjective`,
  `Papers.arxiv_2112_00420.emRespEntropy`, `Papers.arxiv_2112_00420.emWeightObjective`,
  `Papers.arxiv_2112_00420.emComponentObjective`,
  `Papers.arxiv_2112_00420.emLowerBound_eq_emQObjective_sub_emRespEntropy`,
  `Papers.arxiv_2112_00420.emQObjective_eq_emWeightObjective_add_sum_emComponentObjective`,
  `Papers.arxiv_2112_00420.mixtureCrossEntropy_le_of_emLowerBound_le`,
  `Papers.arxiv_2112_00420.mixtureCrossEntropy_le_of_emQObjective_le`,
  `Papers.arxiv_2112_00420.monotone_mixtureCrossEntropy_of_em_step`,
  `antitone_densityKLDiv_of_em_step`, `emWeightUpdate`,
  `Papers.arxiv_2112_00420.integrable_mul_mixtureResponsibility`,
  `Papers.arxiv_2112_00420.isProbDist_emWeightUpdate`, `Papers.arxiv_2112_00420.emWeightUpdate_pos`,
  `Papers.arxiv_2112_00420.sum_mul_log_le_self`, `Papers.arxiv_2112_00420.sum_mul_log_eq_self_iff`,
  `Papers.arxiv_2112_00420.emWeightObjective_le_emWeightUpdate`,
  `Papers.arxiv_2112_00420.emWeightObjective_eq_emWeightUpdate_iff`.
- **Gaussian mixtures & M-steps**: `Papers.arxiv_2112_00420.GaussianComponent`,
  `GaussianComponent.density`, `GaussianComponent.density_pos`,
  `Papers.arxiv_2112_00420.GaussianComponent.integral_density_eq_one`,
  `Papers.arxiv_2112_00420.stdGaussianComponent`, `Papers.arxiv_2112_00420.gaussianMixtureDensity`,
  `Papers.arxiv_2112_00420.euclideanOuter`, `Papers.arxiv_2112_00420.isSymm_euclideanOuter`,
  `isHermitian_euclideanOuter`, `posSemidef_euclideanOuter`,
  `trace_mul_euclideanOuter`, `populationGaussianMean`,
  `populationGaussianCov`, `isSymm_populationGaussianCov`,
  `posSemidef_populationGaussianCov`, `sampleGaussianMean`,
  `Papers.arxiv_2112_00420.sampleGaussianCov`, `Papers.arxiv_2112_00420.isSymm_sampleGaussianCov`,
  `Papers.arxiv_2112_00420.posSemidef_sampleGaussianCov`,
  `Papers.arxiv_2112_00420.integrable_log_multivariateGaussianPDFReal`,
  `Papers.arxiv_2112_00420.integral_log_multivariateGaussianPDFReal_sub_eq_toReal_klDiv`,
  `Papers.arxiv_2112_00420.integral_log_multivariateGaussianPDFReal_le`,
  `Papers.arxiv_2112_00420.integral_log_multivariateGaussianPDFReal_eq_iff`,
  `Papers.arxiv_2112_00420.populationGaussianMStep_le`,
  `Papers.arxiv_2112_00420.populationGaussianMStep_eq_iff`,
  `sampleGaussianMStep_le`, `sampleGaussianMStep_eq_iff`.

## Source correspondence

`MPMC-IL-arXiv.tex`, Section 3 (`\label{sec:main}`,
lines 282–373) and Algorithm 1 updates (lines 433–438), `arXiv:2112.00420v1`:
- Eq. (`\label{KL}`) and $L(\alpha,\eta)$ (lines 283–291): `mixtureDensity_nonneg`,
  `mixtureDensity_pos`, `integral_mixtureDensity_eq_one`, `mixtureCrossEntropy`,
  `densityKLDiv_mixtureDensity_eq_sub_mixtureCrossEntropy`,
  `densityKLDiv_mixtureDensity_le_iff_mixtureCrossEntropy_ge`.
- Joint density, `\label{eq:ell}`, Eq. (9), and Eq. (10) (lines 294–315): `mixtureJointDensity`,
  `sum_mixtureJointDensity_eq_mixtureDensity`, `integral_mixtureJointDensity_eq_weight`,
  `emLowerBound`, `emLowerBoundConst`, `sum_mul_log_div_le_log_mixtureDensity`,
  `emLowerBound_le_mixtureCrossEntropy`, `emLowerBoundConst_le_mixtureCrossEntropy`,
  `mixtureResponsibility`, `isProbDist_mixtureResponsibility`,
  `emLowerBound_mixtureResponsibility_eq`.
- `\label{eq:emiter}`–`\label{eq:alphaIS}` (lines 317–345): `emQObjective`, `emRespEntropy`,
  `emWeightObjective`, `emComponentObjective`,
  `emLowerBound_eq_emQObjective_sub_emRespEntropy`,
  `emQObjective_eq_emWeightObjective_add_sum_emComponentObjective`,
  `mixtureCrossEntropy_le_of_emLowerBound_le`, `mixtureCrossEntropy_le_of_emQObjective_le`,
  `monotone_mixtureCrossEntropy_of_em_step`, `antitone_densityKLDiv_of_em_step`,
  `emWeightUpdate`, `isProbDist_emWeightUpdate`, `emWeightUpdate_pos`,
  `emWeightObjective_le_emWeightUpdate`, `emWeightObjective_eq_emWeightUpdate_iff`.
- Gaussian M-steps `\label{eq:etaIS}`, `\label{eq:etaIS2}`, Eqs. (19)–(20) (with unnumbered
  lines 363–366), and Algorithm 1 step 8 (lines 362–373, 433–438): `GaussianComponent`,
  `GaussianComponent.density`,
  `stdGaussianComponent`, `gaussianMixtureDensity`, `euclideanOuter`, `populationGaussianMean`,
  `populationGaussianCov`, `sampleGaussianMean`, `sampleGaussianCov`, `isSymm_sampleGaussianCov`,
  `posSemidef_sampleGaussianCov`, `integral_log_multivariateGaussianPDFReal_sub_eq_toReal_klDiv`,
  `integral_log_multivariateGaussianPDFReal_le`, `integral_log_multivariateGaussianPDFReal_eq_iff`,
  `populationGaussianMStep_le`, `populationGaussianMStep_eq_iff`, `sampleGaussianMStep_le`,
  `sampleGaussianMStep_eq_iff`.

-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2112_00420

/-! ### 1. Mixture Densities and Cross-Entropy Equivalence -/

section MixtureDensities

variable {Θ : Type*} {D : ℕ}

/-- A finite mixture density $\sum_d \alpha_d q_d(\theta)$ is nonnegative when all weights and
component densities at $\theta$ are nonnegative. -/
theorem mixtureDensity_nonneg {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} {θ : Θ}
    (hα : ∀ d, 0 ≤ α d) (hq : ∀ d, 0 ≤ q d θ) : 0 ≤ mixtureDensity α q θ := by
  rw [mixtureDensity_apply]
  exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (hα d) (hq d)

/-- A finite mixture density with `ProbabilityTheory.IsProbDist` weights is nonnegative when
all component densities at $\theta$ are nonnegative. -/
theorem IsProbDist.mixtureDensity_nonneg {α : Fin D → ℝ} (hα : IsProbDist α) {q : Fin D → Θ → ℝ}
    {θ : Θ} (hq : ∀ d, 0 ≤ q d θ) : 0 ≤ mixtureDensity α q θ :=
  Papers.arxiv_2112_00420.mixtureDensity_nonneg hα.nonneg hq

/-- A finite mixture density with `ProbabilityTheory.IsProbDist` weights is strictly positive at
$\theta$ when every component density $q_d(\theta)$ is strictly positive. -/
theorem mixtureDensity_pos {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} {θ : Θ}
    (hα : IsProbDist α) (hq : ∀ d, 0 < q d θ) : 0 < mixtureDensity α q θ := by
  obtain ⟨d₀, hd₀⟩ := hα.exists_pos
  rw [mixtureDensity_apply]
  exact Finset.sum_pos' (fun d _ ↦ mul_nonneg (hα.nonneg d) (hq d).le)
    ⟨d₀, Finset.mem_univ d₀, mul_pos hd₀ (hq d₀)⟩

end MixtureDensities

section MixtureCrossEntropy

variable {Θ : Type*} [MeasurableSpace Θ]

/-- A finite linear combination of integrable component densities is integrable. -/
theorem integrable_mixtureDensity {ν : Measure Θ} {D : ℕ} (α : Fin D → ℝ) {q : Fin D → Θ → ℝ}
    (hq : ∀ d, Integrable (q d) ν) : Integrable (mixtureDensity α q) ν := by
  have h_eq : mixtureDensity α q = fun θ ↦ ∑ d : Fin D, α d * q d θ := by
    ext θ; exact mixtureDensity_apply α q θ
  rw [h_eq]
  exact integrable_finsetSum Finset.univ fun d _ ↦ (hq d).const_mul (α d)

/-- A finite mixture density with `ProbabilityTheory.IsProbDist` weights and integrable unit-mass
components integrates to $1$. -/
theorem integral_mixtureDensity_eq_one {ν : Measure Θ} {D : ℕ} {α : Fin D → ℝ}
    {q : Fin D → Θ → ℝ} (hα : IsProbDist α) (hq_int : ∀ d, Integrable (q d) ν)
    (hq_one : ∀ d, ∫ θ, q d θ ∂ν = 1) : ∫ θ, mixtureDensity α q θ ∂ν = 1 := by
  simp_rw [mixtureDensity_apply]
  rw [integral_finsetSum Finset.univ fun d _ ↦ (hq_int d).const_mul (α d)]
  simp_rw [integral_const_mul, hq_one, mul_one]
  exact hα.sum_eq_one

/-- The mixture cross-entropy objective $L(\alpha, \eta) =
\int_\Theta \pi(\theta) \log q_{(\alpha,\eta)}(\theta)\,\mathrm{d}\nu(\theta)$. -/
noncomputable def mixtureCrossEntropy (ν : Measure Θ) (π : Θ → ℝ) {D : ℕ} (α : Fin D → ℝ)
    (q : Fin D → Θ → ℝ) : ℝ :=
  ∫ θ, π θ * Real.log (mixtureDensity α q θ) ∂ν

lemma mixtureCrossEntropy_def (ν : Measure Θ) (π : Θ → ℝ) {D : ℕ} (α : Fin D → ℝ)
    (q : Fin D → Θ → ℝ) :
    mixtureCrossEntropy ν π α q = ∫ θ, π θ * Real.log (mixtureDensity α q θ) ∂ν := rfl

/-- Decomposition of $\mathrm{KL}(\pi \Vert q_{(\alpha,\eta)})$ into the target differential
entropy integral minus `ProbabilityTheory.mixtureCrossEntropy`. -/
theorem densityKLDiv_mixtureDensity_eq_sub_mixtureCrossEntropy {ν : Measure Θ} {π : Θ → ℝ}
    {D : ℕ} {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} (hπ : ∀ θ, 0 ≤ π θ)
    (hq : ∀ θ, π θ = 0 ∨ 0 < mixtureDensity α q θ)
    (hint_π : Integrable (fun θ ↦ π θ * Real.log (π θ)) ν)
    (hint_q : Integrable (fun θ ↦ π θ * Real.log (mixtureDensity α q θ)) ν) :
    InformationTheory.densityKLDiv ν π (mixtureDensity α q) =
      (∫ θ, π θ * Real.log (π θ) ∂ν) - mixtureCrossEntropy ν π α q := by
  rw [InformationTheory.densityKLDiv_def, mixtureCrossEntropy_def, ← integral_sub hint_π hint_q]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  by_cases hπ0 : π θ = 0
  · simp [hπ0]
  · have hπ_pos : 0 < π θ := lt_of_le_of_ne (hπ θ) (Ne.symm hπ0)
    have hq_pos : 0 < mixtureDensity α q θ := (hq θ).resolve_left hπ0
    rw [Real.log_div hπ_pos.ne' hq_pos.ne']
    ring

/-- Minimizing $\mathrm{KL}(\pi \Vert q_{(\alpha,\eta)})$ is equivalent to maximizing
`ProbabilityTheory.mixtureCrossEntropy`. -/
theorem densityKLDiv_mixtureDensity_le_iff_mixtureCrossEntropy_ge {ν : Measure Θ} {π : Θ → ℝ}
    {D₁ D₂ : ℕ} {α₁ : Fin D₁ → ℝ} {q₁ : Fin D₁ → Θ → ℝ} {α₂ : Fin D₂ → ℝ}
    {q₂ : Fin D₂ → Θ → ℝ} (hπ : ∀ θ, 0 ≤ π θ)
    (hq₁ : ∀ θ, π θ = 0 ∨ 0 < mixtureDensity α₁ q₁ θ)
    (hq₂ : ∀ θ, π θ = 0 ∨ 0 < mixtureDensity α₂ q₂ θ)
    (hint_π : Integrable (fun θ ↦ π θ * Real.log (π θ)) ν)
    (hint_q₁ : Integrable (fun θ ↦ π θ * Real.log (mixtureDensity α₁ q₁ θ)) ν)
    (hint_q₂ : Integrable (fun θ ↦ π θ * Real.log (mixtureDensity α₂ q₂ θ)) ν) :
    InformationTheory.densityKLDiv ν π (mixtureDensity α₁ q₁) ≤
        InformationTheory.densityKLDiv ν π (mixtureDensity α₂ q₂) ↔
      mixtureCrossEntropy ν π α₂ q₂ ≤ mixtureCrossEntropy ν π α₁ q₁ := by
  rw [densityKLDiv_mixtureDensity_eq_sub_mixtureCrossEntropy hπ hq₁ hint_π hint_q₁,
    densityKLDiv_mixtureDensity_eq_sub_mixtureCrossEntropy hπ hq₂ hint_π hint_q₂]
  exact sub_le_sub_iff_left _

end MixtureCrossEntropy

/-! ### 2. Joint Density, EM Lower Bound, and Responsibilities -/

section JointAndResp

variable {Θ : Type*} {D : ℕ}

/-- The joint component-parameter density $f(z, \theta) = \alpha_z q_z(\theta)$. -/
def mixtureJointDensity (α : Fin D → ℝ) (q : Fin D → Θ → ℝ) (z : Fin D) (θ : Θ) : ℝ :=
  α z * q z θ

lemma mixtureJointDensity_def (α : Fin D → ℝ) (q : Fin D → Θ → ℝ) :
    mixtureJointDensity α q = fun z θ ↦ α z * q z θ := rfl

@[simp, grind =]
lemma mixtureJointDensity_apply (α : Fin D → ℝ) (q : Fin D → Θ → ℝ) (z : Fin D) (θ : Θ) :
    mixtureJointDensity α q z θ = α z * q z θ := rfl

/-- Marginalizing `ProbabilityTheory.mixtureJointDensity` over the component indicator $z$
recovers `ProbabilityTheory.mixtureDensity`. -/
theorem sum_mixtureJointDensity_eq_mixtureDensity (α : Fin D → ℝ) (q : Fin D → Θ → ℝ)
    (θ : Θ) : ∑ z : Fin D, mixtureJointDensity α q z θ = mixtureDensity α q θ := by
  simp [mixtureJointDensity_apply, mixtureDensity_apply]

/-- Integrating `ProbabilityTheory.mixtureJointDensity α q z` over $\theta$ recovers the mixing
weight $\alpha_z$ whenever component $z$ integrates to $1$. -/
theorem integral_mixtureJointDensity_eq_weight [MeasurableSpace Θ] {ν : Measure Θ}
    (α : Fin D → ℝ) {q : Fin D → Θ → ℝ} {z : Fin D} (hq_one : ∫ θ, q z θ ∂ν = 1) :
    ∫ θ, mixtureJointDensity α q z θ ∂ν = α z := by
  simp_rw [mixtureJointDensity_apply]
  rw [integral_const_mul, hq_one, mul_one]

/-- Pointwise finite Jensen inequality for the mixture log-likelihood:
$\sum_z w_z \log(\alpha_z q_z(\theta) / w_z) \le \log \sum_z \alpha_z q_z(\theta)$. -/
theorem sum_mul_log_div_le_log_mixtureDensity {w α : Fin D → ℝ} {q : Fin D → Θ → ℝ} {θ : Θ}
    (hw : IsProbDist w) (hw_pos : ∀ z, 0 < w z) (hα : ∀ z, 0 < α z) (hq : ∀ z, 0 < q z θ) :
    ∑ z : Fin D, w z * Real.log (α z * q z θ / w z) ≤ Real.log (mixtureDensity α q θ) := by
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := w) (p := fun z ↦ α z * q z θ / w z)
    (fun z _ ↦ hw.nonneg z) hw.sum_eq_one
    (fun z _ ↦ Set.mem_Ioi.mpr (div_pos (mul_pos (hα z) (hq z)) (hw_pos z)))
  have hsum : ∑ z : Fin D, w z • (α z * q z θ / w z) = mixtureDensity α q θ := by
    rw [mixtureDensity_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [smul_eq_mul, mul_div_cancel₀ _ (hw_pos z).ne']
  rw [hsum] at hjensen
  simpa only [smul_eq_mul] using hjensen

/-- Mixture posterior responsibility $f(z \mid \theta, \alpha, \eta) =
\alpha_z q_z(\theta) / q_{(\alpha,\eta)}(\theta)$. -/
noncomputable def mixtureResponsibility (α : Fin D → ℝ) (q : Fin D → Θ → ℝ)
    (θ : Θ) (z : Fin D) : ℝ :=
  α z * q z θ / mixtureDensity α q θ

lemma mixtureResponsibility_def (α : Fin D → ℝ) (q : Fin D → Θ → ℝ) :
    mixtureResponsibility α q = fun θ z ↦ α z * q z θ / mixtureDensity α q θ := rfl

@[simp, grind =]
lemma mixtureResponsibility_apply (α : Fin D → ℝ) (q : Fin D → Θ → ℝ) (θ : Θ) (z : Fin D) :
    mixtureResponsibility α q θ z = α z * q z θ / mixtureDensity α q θ := rfl

/-- Every mixture responsibility is nonnegative when weights and densities are nonnegative. -/
theorem mixtureResponsibility_nonneg {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} {θ : Θ} {z : Fin D}
    (hα : ∀ d, 0 ≤ α d) (hq : ∀ d, 0 ≤ q d θ) : 0 ≤ mixtureResponsibility α q θ z := by
  rw [mixtureResponsibility_apply]
  exact div_nonneg (mul_nonneg (hα z) (hq z)) (mixtureDensity_nonneg hα hq)

/-- Every mixture responsibility is strictly positive when the component weight and density are
strictly positive and all other terms are nonnegative. -/
theorem mixtureResponsibility_pos {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} {θ : Θ} {z : Fin D}
    (hα : ∀ d, 0 ≤ α d) (hq : ∀ d, 0 ≤ q d θ) (hαz : 0 < α z) (hqz : 0 < q z θ) :
    0 < mixtureResponsibility α q θ z := by
  rw [mixtureResponsibility_apply]
  refine div_pos (mul_pos hαz hqz) ?_
  rw [mixtureDensity_apply]
  exact Finset.sum_pos' (fun d _ ↦ mul_nonneg (hα d) (hq d))
    ⟨z, Finset.mem_univ z, mul_pos hαz hqz⟩

/-- Every mixture responsibility is at most $1$ when weights and densities are nonnegative. -/
theorem mixtureResponsibility_le_one {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} {θ : Θ} {z : Fin D}
    (hα : ∀ d, 0 ≤ α d) (hq : ∀ d, 0 ≤ q d θ) : mixtureResponsibility α q θ z ≤ 1 := by
  rw [mixtureResponsibility_apply]
  by_cases hM : mixtureDensity α q θ = 0
  · rw [mixtureDensity_apply] at hM; simp [hM]
  · have hM_pos : 0 < mixtureDensity α q θ :=
      lt_of_le_of_ne (mixtureDensity_nonneg hα hq) (Ne.symm hM)
    rw [div_le_one hM_pos, mixtureDensity_apply]
    exact Finset.single_le_sum (fun d _ ↦ mul_nonneg (hα d) (hq d)) (Finset.mem_univ z)

/-- The mixture responsibilities at $\theta$ sum to $1$ whenever the mixture density is nonzero. -/
theorem sum_mixtureResponsibility_eq_one {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} {θ : Θ}
    (hM : mixtureDensity α q θ ≠ 0) : ∑ z : Fin D, mixtureResponsibility α q θ z = 1 := by
  simp_rw [mixtureResponsibility_apply]
  rw [← Finset.sum_div, ← mixtureDensity_apply, div_self hM]

/-- At any $\theta$, the mixture responsibilities form a `ProbabilityTheory.IsProbDist` whenever
`IsProbDist α` and all component densities at $\theta$ are strictly positive. -/
theorem isProbDist_mixtureResponsibility {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} {θ : Θ}
    (hα : IsProbDist α) (hq : ∀ d, 0 < q d θ) : IsProbDist (mixtureResponsibility α q θ) :=
  isProbDist_iff.mpr
    ⟨fun _ ↦ mixtureResponsibility_nonneg hα.nonneg fun d ↦ (hq d).le,
      sum_mixtureResponsibility_eq_one (mixtureDensity_pos hα hq).ne'⟩

end JointAndResp

section EMLowerBound

variable {Θ : Type*} [MeasurableSpace Θ] {D : ℕ}

/-- The EM variational lower bound $\ell(g, \alpha, \eta) =
\int_\Theta \pi(\theta) \sum_z g(\theta, z) \log(\alpha_z q_z(\theta) / g(\theta, z))\,
\mathrm{d}\nu(\theta)$. -/
noncomputable def emLowerBound (ν : Measure Θ) (π : Θ → ℝ) (g : Θ → Fin D → ℝ)
    (α : Fin D → ℝ) (q : Fin D → Θ → ℝ) : ℝ :=
  ∫ θ, π θ * (∑ z : Fin D, g θ z * Real.log (α z * q z θ / g θ z)) ∂ν

lemma emLowerBound_def (ν : Measure Θ) (π : Θ → ℝ) (g : Θ → Fin D → ℝ) (α : Fin D → ℝ)
    (q : Fin D → Θ → ℝ) :
    emLowerBound ν π g α q =
      ∫ θ, π θ * (∑ z : Fin D, g θ z * Real.log (α z * q z θ / g θ z)) ∂ν := rfl

/-- The EM variational lower bound specialized to a $\theta$-independent PMF `g : Fin D → ℝ`. -/
noncomputable def emLowerBoundConst (ν : Measure Θ) (π : Θ → ℝ) (g : Fin D → ℝ)
    (α : Fin D → ℝ) (q : Fin D → Θ → ℝ) : ℝ :=
  emLowerBound ν π (fun _ ↦ g) α q

lemma emLowerBoundConst_def (ν : Measure Θ) (π : Θ → ℝ) (g : Fin D → ℝ) (α : Fin D → ℝ)
    (q : Fin D → Θ → ℝ) :
    emLowerBoundConst ν π g α q =
      ∫ θ, π θ * (∑ z : Fin D, g z * Real.log (α z * q z θ / g z)) ∂ν := rfl

/-- Bridge equating `ProbabilityTheory.emLowerBoundConst` to `ProbabilityTheory.emLowerBound`
with a constant PMF `fun _ ↦ g`. -/
lemma emLowerBoundConst_eq_emLowerBound (ν : Measure Θ) (π : Θ → ℝ) (g : Fin D → ℝ)
    (α : Fin D → ℝ) (q : Fin D → Θ → ℝ) :
    emLowerBoundConst ν π g α q = emLowerBound ν π (fun _ ↦ g) α q := rfl

/-- Integrated Jensen inequality: `ProbabilityTheory.emLowerBound` is at most
`ProbabilityTheory.mixtureCrossEntropy`. -/
theorem emLowerBound_le_mixtureCrossEntropy {ν : Measure Θ} {π : Θ → ℝ} {g : Θ → Fin D → ℝ}
    {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} (hπ : ∀ θ, 0 ≤ π θ)
    (hg_prob : ∀ θ, IsProbDist (g θ)) (hg_pos : ∀ θ z, 0 < g θ z) (hα : ∀ z, 0 < α z)
    (hq : ∀ z θ, 0 < q z θ)
    (hint_lb : Integrable
      (fun θ ↦ π θ * ∑ z : Fin D, g θ z * Real.log (α z * q z θ / g θ z)) ν)
    (hint_ce : Integrable (fun θ ↦ π θ * Real.log (mixtureDensity α q θ)) ν) :
    emLowerBound ν π g α q ≤ mixtureCrossEntropy ν π α q := by
  rw [emLowerBound_def, mixtureCrossEntropy_def]
  exact integral_mono hint_lb hint_ce fun θ ↦
    mul_le_mul_of_nonneg_left
      (sum_mul_log_div_le_log_mixtureDensity (hg_prob θ) (hg_pos θ) hα (fun z ↦ hq z θ))
      (hπ θ)

/-- Integrated Jensen inequality for a $\theta$-independent PMF `g : Fin D → ℝ`. -/
theorem emLowerBoundConst_le_mixtureCrossEntropy {ν : Measure Θ} {π : Θ → ℝ} {g : Fin D → ℝ}
    {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hg_prob : IsProbDist g)
    (hg_pos : ∀ z, 0 < g z) (hα : ∀ z, 0 < α z) (hq : ∀ z θ, 0 < q z θ)
    (hint_lb : Integrable
      (fun θ ↦ π θ * ∑ z : Fin D, g z * Real.log (α z * q z θ / g z)) ν)
    (hint_ce : Integrable (fun θ ↦ π θ * Real.log (mixtureDensity α q θ)) ν) :
    emLowerBoundConst ν π g α q ≤ mixtureCrossEntropy ν π α q :=
  emLowerBound_le_mixtureCrossEntropy hπ (fun _ ↦ hg_prob) (fun _ ↦ hg_pos) hα hq
    hint_lb hint_ce

private lemma emLowerBound_mixtureResponsibility_eq_of_ne_zero (ν : Measure Θ) (π : Θ → ℝ)
    {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} (hM : ∀ θ, π θ = 0 ∨ mixtureDensity α q θ ≠ 0) :
    emLowerBound ν π (mixtureResponsibility α q) α q = mixtureCrossEntropy ν π α q := by
  rw [emLowerBound_def, mixtureCrossEntropy_def]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rcases hM θ with hπ0 | hne
  · simp [hπ0]
  · congr 1
    have hterm : ∀ z : Fin D,
        mixtureResponsibility α q θ z *
            Real.log (α z * q z θ / mixtureResponsibility α q θ z) =
          mixtureResponsibility α q θ z * Real.log (mixtureDensity α q θ) := fun z ↦ by
      by_cases hz : α z * q z θ = 0
      · simp [mixtureResponsibility_apply, hz]
      · have hdiv : α z * q z θ / mixtureResponsibility α q θ z = mixtureDensity α q θ := by
          rw [mixtureResponsibility_apply, div_div_eq_mul_div, mul_comm (α z * q z θ),
            mul_div_cancel_right₀ _ hz]
        rw [hdiv]
    simp_rw [hterm, ← Finset.sum_mul, sum_mixtureResponsibility_eq_one hne, one_mul]

/-- Tightness of the EM lower bound at the mixture posterior responsibilities:
$\ell(f(\cdot \mid \cdot, \alpha, \eta), \alpha, \eta) = L(\alpha, \eta)$. -/
theorem emLowerBound_mixtureResponsibility_eq (ν : Measure Θ) (π : Θ → ℝ) {α : Fin D → ℝ}
    {q : Fin D → Θ → ℝ} (hα : IsProbDist α) (hq : ∀ d θ, 0 < q d θ) :
    emLowerBound ν π (mixtureResponsibility α q) α q = mixtureCrossEntropy ν π α q :=
  emLowerBound_mixtureResponsibility_eq_of_ne_zero ν π fun θ ↦
    Or.inr (mixtureDensity_pos hα fun d ↦ hq d θ).ne'

end EMLowerBound

/-! ### 3. EM $Q$-Function, Ascent Monotonicity, and Weight M-Step -/

section EMQAndWeightMStep

variable {Θ : Type*} [MeasurableSpace Θ] {D : ℕ}

/-- The EM auxiliary $Q$-objective $Q(g, \alpha, \eta) =
\int_\Theta \pi(\theta) \sum_z g(\theta, z) \log(\alpha_z q_z(\theta))\,\mathrm{d}\nu(\theta)$. -/
noncomputable def emQObjective (ν : Measure Θ) (π : Θ → ℝ) (g : Θ → Fin D → ℝ)
    (α : Fin D → ℝ) (q : Fin D → Θ → ℝ) : ℝ :=
  ∫ θ, π θ * (∑ z : Fin D, g θ z * Real.log (α z * q z θ)) ∂ν

lemma emQObjective_def (ν : Measure Θ) (π : Θ → ℝ) (g : Θ → Fin D → ℝ) (α : Fin D → ℝ)
    (q : Fin D → Θ → ℝ) :
    emQObjective ν π g α q =
      ∫ θ, π θ * (∑ z : Fin D, g θ z * Real.log (α z * q z θ)) ∂ν := rfl

/-- The responsibility cross-term $\int_\Theta \pi(\theta) \sum_z g(\theta, z) \log g(\theta, z)
\,\mathrm{d}\nu(\theta)$ subtracted from `ProbabilityTheory.emQObjective` in
`ProbabilityTheory.emLowerBound`. -/
noncomputable def emRespEntropy (ν : Measure Θ) (π : Θ → ℝ) (g : Θ → Fin D → ℝ) : ℝ :=
  ∫ θ, π θ * (∑ z : Fin D, g θ z * Real.log (g θ z)) ∂ν

lemma emRespEntropy_def (ν : Measure Θ) (π : Θ → ℝ) (g : Θ → Fin D → ℝ) :
    emRespEntropy ν π g = ∫ θ, π θ * (∑ z : Fin D, g θ z * Real.log (g θ z)) ∂ν := rfl

/-- The weight-optimization part of the EM $Q$-objective:
$\sum_d \bigl(\int_\Theta \pi(\theta) g(\theta, d)\,\mathrm{d}\nu(\theta)\bigr) \log \alpha_d$. -/
noncomputable def emWeightObjective (ν : Measure Θ) (π : Θ → ℝ) (g : Θ → Fin D → ℝ)
    (α : Fin D → ℝ) : ℝ :=
  ∑ d : Fin D, (∫ θ, π θ * g θ d ∂ν) * Real.log (α d)

lemma emWeightObjective_def (ν : Measure Θ) (π : Θ → ℝ) (g : Θ → Fin D → ℝ) (α : Fin D → ℝ) :
    emWeightObjective ν π g α = ∑ d : Fin D, (∫ θ, π θ * g θ d ∂ν) * Real.log (α d) := rfl

/-- The single-component optimization part of the EM $Q$-objective:
$\int_\Theta \pi(\theta) g(\theta, d) \log q_d(\theta)\,\mathrm{d}\nu(\theta)$. -/
noncomputable def emComponentObjective (ν : Measure Θ) (π : Θ → ℝ) (g : Θ → Fin D → ℝ)
    (d : Fin D) (qd : Θ → ℝ) : ℝ :=
  ∫ θ, π θ * (g θ d * Real.log (qd θ)) ∂ν

lemma emComponentObjective_def (ν : Measure Θ) (π : Θ → ℝ) (g : Θ → Fin D → ℝ) (d : Fin D)
    (qd : Θ → ℝ) :
    emComponentObjective ν π g d qd = ∫ θ, π θ * (g θ d * Real.log (qd θ)) ∂ν := rfl

/-- Decomposition $\ell(g, \alpha, \eta) = Q(g, \alpha, \eta) -
\mathbb{E}_\pi[\sum_z g(\theta, z) \log g(\theta, z)]$. -/
theorem emLowerBound_eq_emQObjective_sub_emRespEntropy {ν : Measure Θ} {π : Θ → ℝ}
    {g : Θ → Fin D → ℝ} {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} (hg : ∀ θ z, 0 < g θ z)
    (hα : ∀ z, 0 < α z) (hq : ∀ z θ, 0 < q z θ)
    (hint_q : Integrable (fun θ ↦ π θ * ∑ z : Fin D, g θ z * Real.log (α z * q z θ)) ν)
    (hint_ent : Integrable (fun θ ↦ π θ * ∑ z : Fin D, g θ z * Real.log (g θ z)) ν) :
    emLowerBound ν π g α q = emQObjective ν π g α q - emRespEntropy ν π g := by
  rw [emLowerBound_def, emQObjective_def, emRespEntropy_def, ← integral_sub hint_q hint_ent]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  have hsum : ∑ z : Fin D, g θ z * Real.log (α z * q z θ / g θ z) =
      (∑ z : Fin D, g θ z * Real.log (α z * q z θ)) -
        ∑ z : Fin D, g θ z * Real.log (g θ z) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Real.log_div (mul_pos (hα z) (hq z θ)).ne' (hg θ z).ne']
    ring
  dsimp only
  rw [hsum, mul_sub]

/-- Decomposition of `ProbabilityTheory.emQObjective` into `ProbabilityTheory.emWeightObjective`
plus the sum of `ProbabilityTheory.emComponentObjective` over all components. -/
theorem emQObjective_eq_emWeightObjective_add_sum_emComponentObjective {ν : Measure Θ}
    {π : Θ → ℝ} {g : Θ → Fin D → ℝ} {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} (hα : ∀ d, 0 < α d)
    (hq : ∀ d θ, 0 < q d θ) (hint_w : ∀ d, Integrable (fun θ ↦ π θ * g θ d) ν)
    (hint_c : ∀ d, Integrable (fun θ ↦ π θ * (g θ d * Real.log (q d θ))) ν) :
    emQObjective ν π g α q =
      emWeightObjective ν π g α + ∑ d : Fin D, emComponentObjective ν π g d (q d) := by
  have hint_term : ∀ d : Fin D, Integrable (fun θ ↦
      (π θ * g θ d) * Real.log (α d) + π θ * (g θ d * Real.log (q d θ))) ν := fun d ↦
    ((hint_w d).mul_const (Real.log (α d))).add (hint_c d)
  have hpt : ∀ θ : Θ, π θ * (∑ z : Fin D, g θ z * Real.log (α z * q z θ)) =
      ∑ d : Fin D, ((π θ * g θ d) * Real.log (α d) + π θ * (g θ d * Real.log (q d θ))) := by
    intro θ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Real.log_mul (hα d).ne' (hq d θ).ne']
    ring
  rw [emQObjective_def, emWeightObjective_def]
  simp_rw [emComponentObjective_def, hpt]
  rw [integral_finsetSum Finset.univ fun d _ ↦ hint_term d, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_add ((hint_w d).mul_const (Real.log (α d))) (hint_c d), integral_mul_const]

/-- One-step ascent of `ProbabilityTheory.mixtureCrossEntropy` whenever the EM lower bound
does not decrease. -/
theorem mixtureCrossEntropy_le_of_emLowerBound_le {ν : Measure Θ} {π : Θ → ℝ}
    {α α' : Fin D → ℝ} {q q' : Fin D → Θ → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hα : IsProbDist α)
    (hα_pos : ∀ d, 0 < α d) (hq : ∀ d θ, 0 < q d θ) (hα'_pos : ∀ d, 0 < α' d)
    (hq' : ∀ d θ, 0 < q' d θ)
    (hint_lb : Integrable (fun θ ↦ π θ * ∑ z : Fin D,
      mixtureResponsibility α q θ z *
        Real.log (α' z * q' z θ / mixtureResponsibility α q θ z)) ν)
    (hint_ce' : Integrable (fun θ ↦ π θ * Real.log (mixtureDensity α' q' θ)) ν)
    (hstep : emLowerBound ν π (mixtureResponsibility α q) α q ≤
      emLowerBound ν π (mixtureResponsibility α q) α' q') :
    mixtureCrossEntropy ν π α q ≤ mixtureCrossEntropy ν π α' q' := by
  calc
    mixtureCrossEntropy ν π α q
      = emLowerBound ν π (mixtureResponsibility α q) α q :=
          (emLowerBound_mixtureResponsibility_eq ν π hα hq).symm
    _ ≤ emLowerBound ν π (mixtureResponsibility α q) α' q' := hstep
    _ ≤ mixtureCrossEntropy ν π α' q' :=
          emLowerBound_le_mixtureCrossEntropy hπ
            (fun θ ↦ isProbDist_mixtureResponsibility hα fun d ↦ hq d θ)
            (fun θ z ↦ mixtureResponsibility_pos hα.nonneg (fun d ↦ (hq d θ).le)
              (hα_pos z) (hq z θ))
            hα'_pos hq' hint_lb hint_ce'

/-- One-step ascent of `ProbabilityTheory.mixtureCrossEntropy` whenever the EM $Q$-objective
does not decrease. -/
theorem mixtureCrossEntropy_le_of_emQObjective_le {ν : Measure Θ} {π : Θ → ℝ}
    {α α' : Fin D → ℝ} {q q' : Fin D → Θ → ℝ} (hπ : ∀ θ, 0 ≤ π θ) (hα : IsProbDist α)
    (hα_pos : ∀ d, 0 < α d) (hq : ∀ d θ, 0 < q d θ) (hα'_pos : ∀ d, 0 < α' d)
    (hq' : ∀ d θ, 0 < q' d θ)
    (hint_q : Integrable (fun θ ↦ π θ * ∑ z : Fin D,
      mixtureResponsibility α q θ z * Real.log (α z * q z θ)) ν)
    (hint_q' : Integrable (fun θ ↦ π θ * ∑ z : Fin D,
      mixtureResponsibility α q θ z * Real.log (α' z * q' z θ)) ν)
    (hint_ent : Integrable (fun θ ↦ π θ * ∑ z : Fin D,
      mixtureResponsibility α q θ z * Real.log (mixtureResponsibility α q θ z)) ν)
    (hint_ce' : Integrable (fun θ ↦ π θ * Real.log (mixtureDensity α' q' θ)) ν)
    (hstep : emQObjective ν π (mixtureResponsibility α q) α q ≤
      emQObjective ν π (mixtureResponsibility α q) α' q') :
    mixtureCrossEntropy ν π α q ≤ mixtureCrossEntropy ν π α' q' := by
  have hg_pos : ∀ θ z, 0 < mixtureResponsibility α q θ z := fun θ z ↦
    mixtureResponsibility_pos hα.nonneg (fun d ↦ (hq d θ).le) (hα_pos z) (hq z θ)
  have hint_lb : Integrable (fun θ ↦ π θ * ∑ z : Fin D,
      mixtureResponsibility α q θ z *
        Real.log (α' z * q' z θ / mixtureResponsibility α q θ z)) ν := by
    refine (hint_q'.sub hint_ent).congr (ae_of_all _ fun θ ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Real.log_div (mul_pos (hα'_pos z) (hq' z θ)).ne' (hg_pos θ z).ne']
    ring
  have hlb_step : emLowerBound ν π (mixtureResponsibility α q) α q ≤
      emLowerBound ν π (mixtureResponsibility α q) α' q' := by
    rw [emLowerBound_eq_emQObjective_sub_emRespEntropy hg_pos hα_pos hq hint_q hint_ent,
      emLowerBound_eq_emQObjective_sub_emRespEntropy hg_pos hα'_pos hq' hint_q' hint_ent]
    exact sub_le_sub_right hstep _
  exact mixtureCrossEntropy_le_of_emLowerBound_le hπ hα hα_pos hq hα'_pos hq'
    hint_lb hint_ce' hlb_step

/-- Along any EM iteration sequence $(\alpha^t, q^t)_{t \ge 0}$ non-decreasing the $Q$-objective
at each step, $t \mapsto L(\alpha^t, q^t)$ is monotone nondecreasing. -/
theorem monotone_mixtureCrossEntropy_of_em_step {ν : Measure Θ} {π : Θ → ℝ}
    (α : ℕ → Fin D → ℝ) (q : ℕ → Fin D → Θ → ℝ) (hπ : ∀ θ, 0 ≤ π θ)
    (hα_prob : ∀ t, IsProbDist (α t)) (hα_pos : ∀ t d, 0 < α t d)
    (hq_pos : ∀ t d θ, 0 < q t d θ)
    (hint_ce : ∀ t, Integrable (fun θ ↦ π θ * Real.log (mixtureDensity (α t) (q t) θ)) ν)
    (hint_q : ∀ t s, Integrable (fun θ ↦ π θ * ∑ z : Fin D,
      mixtureResponsibility (α t) (q t) θ z * Real.log (α s z * q s z θ)) ν)
    (hint_ent : ∀ t, Integrable (fun θ ↦ π θ * ∑ z : Fin D,
      mixtureResponsibility (α t) (q t) θ z *
        Real.log (mixtureResponsibility (α t) (q t) θ z)) ν)
    (hstep : ∀ t,
      emQObjective ν π (mixtureResponsibility (α t) (q t)) (α t) (q t) ≤
        emQObjective ν π (mixtureResponsibility (α t) (q t)) (α (t + 1)) (q (t + 1))) :
    Monotone (fun t ↦ mixtureCrossEntropy ν π (α t) (q t)) :=
  monotone_nat_of_le_succ fun t ↦
    mixtureCrossEntropy_le_of_emQObjective_le hπ (hα_prob t) (hα_pos t) (hq_pos t)
      (hα_pos (t + 1)) (hq_pos (t + 1)) (hint_q t t) (hint_q t (t + 1))
      (hint_ent t) (hint_ce (t + 1)) (hstep t)

/-- Along any EM iteration sequence $(\alpha^t, q^t)_{t \ge 0}$ non-decreasing the $Q$-objective
at each step, $t \mapsto \mathrm{KL}(\pi \Vert q_{(\alpha^t, q^t)})$ is antitone. -/
theorem antitone_densityKLDiv_of_em_step {ν : Measure Θ} {π : Θ → ℝ}
    (α : ℕ → Fin D → ℝ) (q : ℕ → Fin D → Θ → ℝ) (hπ : ∀ θ, 0 ≤ π θ)
    (hα_prob : ∀ t, IsProbDist (α t)) (hα_pos : ∀ t d, 0 < α t d)
    (hq_pos : ∀ t d θ, 0 < q t d θ)
    (hint_π : Integrable (fun θ ↦ π θ * Real.log (π θ)) ν)
    (hint_ce : ∀ t, Integrable (fun θ ↦ π θ * Real.log (mixtureDensity (α t) (q t) θ)) ν)
    (hint_q : ∀ t s, Integrable (fun θ ↦ π θ * ∑ z : Fin D,
      mixtureResponsibility (α t) (q t) θ z * Real.log (α s z * q s z θ)) ν)
    (hint_ent : ∀ t, Integrable (fun θ ↦ π θ * ∑ z : Fin D,
      mixtureResponsibility (α t) (q t) θ z *
        Real.log (mixtureResponsibility (α t) (q t) θ z)) ν)
    (hstep : ∀ t,
      emQObjective ν π (mixtureResponsibility (α t) (q t)) (α t) (q t) ≤
        emQObjective ν π (mixtureResponsibility (α t) (q t)) (α (t + 1)) (q (t + 1))) :
    Antitone (fun t ↦ InformationTheory.densityKLDiv ν π (mixtureDensity (α t) (q t))) := by
  intro s t hst
  have hmono := monotone_mixtureCrossEntropy_of_em_step α q hπ hα_prob hα_pos hq_pos
    hint_ce hint_q hint_ent hstep hst
  exact (densityKLDiv_mixtureDensity_le_iff_mixtureCrossEntropy_ge hπ
    (fun θ ↦ Or.inr (mixtureDensity_pos (hα_prob t) fun d ↦ hq_pos t d θ))
    (fun θ ↦ Or.inr (mixtureDensity_pos (hα_prob s) fun d ↦ hq_pos s d θ))
    hint_π (hint_ce t) (hint_ce s)).mpr hmono

/-- The exact population EM weight M-step update $\alpha_d^{t+1} =
\int_\Theta \pi(\theta) f(d \mid \theta, \alpha^t, \eta^t)\,\mathrm{d}\nu(\theta)$. -/
noncomputable def emWeightUpdate (ν : Measure Θ) (π : Θ → ℝ) (α : Fin D → ℝ)
    (q : Fin D → Θ → ℝ) (d : Fin D) : ℝ :=
  ∫ θ, π θ * mixtureResponsibility α q θ d ∂ν

lemma emWeightUpdate_def (ν : Measure Θ) (π : Θ → ℝ) (α : Fin D → ℝ) (q : Fin D → Θ → ℝ) :
    emWeightUpdate ν π α q = fun d ↦ ∫ θ, π θ * mixtureResponsibility α q θ d ∂ν := rfl

@[simp, grind =]
lemma emWeightUpdate_apply (ν : Measure Θ) (π : Θ → ℝ) (α : Fin D → ℝ) (q : Fin D → Θ → ℝ)
    (d : Fin D) : emWeightUpdate ν π α q d = ∫ θ, π θ * mixtureResponsibility α q θ d ∂ν := rfl

/-- Integrability of the responsibility-weighted density $\theta \mapsto \pi(\theta)
f(d \mid \theta, \alpha, q)$ under $\nu$. -/
theorem integrable_mul_mixtureResponsibility {ν : Measure Θ} {π : Θ → ℝ} (hπ : Integrable π ν)
    {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} (hα : ∀ d, 0 ≤ α d) (hq_nonneg : ∀ d θ, 0 ≤ q d θ)
    (hq_meas : ∀ d, AEMeasurable (q d) ν) (d : Fin D) :
    Integrable (fun θ ↦ π θ * mixtureResponsibility α q θ d) ν := by
  have hm_mix : AEMeasurable (mixtureDensity α q) ν := by
    have h_eq : mixtureDensity α q = fun θ ↦ ∑ d' : Fin D, α d' * q d' θ := by
      ext θ; exact mixtureDensity_apply α q θ
    rw [h_eq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun d' _ ↦
      aemeasurable_const.mul (hq_meas d')
  have hm_resp : AEMeasurable (fun θ ↦ mixtureResponsibility α q θ d) ν := by
    have h_eq : (fun θ ↦ mixtureResponsibility α q θ d) =
        fun θ ↦ (α d * q d θ) / mixtureDensity α q θ := by
      ext θ; exact mixtureResponsibility_apply α q θ d
    rw [h_eq]
    exact (aemeasurable_const.mul (hq_meas d)).div hm_mix
  refine hπ.abs.mono' (hπ.aestronglyMeasurable.mul hm_resp.aestronglyMeasurable)
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mixtureResponsibility_nonneg hα fun d' ↦ hq_nonneg d' θ)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (mixtureResponsibility_le_one hα fun d' ↦ hq_nonneg d' θ)

/-- The EM weight update `ProbabilityTheory.emWeightUpdate` defines a probability distribution
on `Fin D`. -/
theorem isProbDist_emWeightUpdate {ν : Measure Θ} {π : Θ → ℝ} (hπ_nonneg : ∀ θ, 0 ≤ π θ)
    (hπ_int : Integrable π ν) (hπ_one : ∫ θ, π θ ∂ν = 1) {α : Fin D → ℝ}
    {q : Fin D → Θ → ℝ} (hα : IsProbDist α) (hq_pos : ∀ d θ, 0 < q d θ)
    (hq_meas : ∀ d, AEMeasurable (q d) ν) : IsProbDist (emWeightUpdate ν π α q) := by
  rw [isProbDist_iff]
  refine ⟨fun d ↦ ?_, ?_⟩
  · rw [emWeightUpdate_apply]
    exact integral_nonneg fun θ ↦
      mul_nonneg (hπ_nonneg θ) (mixtureResponsibility_nonneg hα.nonneg fun d' ↦ (hq_pos d' θ).le)
  · simp_rw [emWeightUpdate_apply]
    rw [← integral_finsetSum Finset.univ fun d _ ↦
      integrable_mul_mixtureResponsibility hπ_int hα.nonneg (fun d' θ ↦ (hq_pos d' θ).le)
        hq_meas d]
    have h_eq : (fun θ ↦ ∑ d : Fin D, π θ * mixtureResponsibility α q θ d) = π := by
      ext θ
      rw [← Finset.mul_sum, sum_mixtureResponsibility_eq_one
        (mixtureDensity_pos hα fun d' ↦ hq_pos d' θ).ne', mul_one]
    rw [h_eq, hπ_one]

/-- Each coordinate $d$ with $\alpha_d > 0$ receives strictly positive updated weight under
`ProbabilityTheory.emWeightUpdate`. -/
theorem emWeightUpdate_pos {ν : Measure Θ} {π : Θ → ℝ} (hπ_nonneg : ∀ θ, 0 ≤ π θ)
    (hπ_int : Integrable π ν) (hπ_one : ∫ θ, π θ ∂ν = 1) {α : Fin D → ℝ}
    {q : Fin D → Θ → ℝ} (hα : ∀ d', 0 ≤ α d') (hq_pos : ∀ d' θ, 0 < q d' θ)
    (hq_meas : ∀ d', AEMeasurable (q d') ν) {d : Fin D} (hαd : 0 < α d) :
    0 < emWeightUpdate ν π α q d := by
  rw [emWeightUpdate_apply]
  have hint := integrable_mul_mixtureResponsibility hπ_int hα (fun d' θ ↦ (hq_pos d' θ).le)
    hq_meas d
  have hnn : ∀ θ, 0 ≤ π θ * mixtureResponsibility α q θ d := fun θ ↦
    mul_nonneg (hπ_nonneg θ) (mixtureResponsibility_nonneg hα fun d' ↦ (hq_pos d' θ).le)
  refine lt_of_le_of_ne (integral_nonneg hnn) (fun h0 ↦ ?_)
  have hae : (fun θ ↦ π θ * mixtureResponsibility α q θ d) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) hint).mp h0.symm
  have hπ_ae : π =ᵐ[ν] 0 := hae.mono fun θ hθ ↦ by
    have hr_pos : 0 < mixtureResponsibility α q θ d :=
      mixtureResponsibility_pos hα (fun d' ↦ (hq_pos d' θ).le) hαd (hq_pos d θ)
    exact (mul_eq_zero.mp hθ).resolve_right hr_pos.ne'
  have h_int0 : ∫ θ, π θ ∂ν = 0 := by rw [integral_congr_ae hπ_ae]; simp
  linarith

private lemma mul_log_sub_mul_log_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log b - a * Real.log a ≤ b - a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [hb.le]
  · have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    rw [Real.log_div hb.ne' ha_pos.ne'] at hmul
    rw [mul_sub, mul_sub a (b / a) 1, mul_div_cancel₀ _ ha_pos.ne', mul_one] at hmul
    exact hmul

private lemma mul_log_sub_mul_log_eq_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log b - a * Real.log a = b - a ↔ b = a := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, sub_zero] at heq; exact heq.symm
    · by_contra hne
      have hdiv_ne : b / a ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq ha_pos.ne').mp h)
      have hlt : Real.log (b / a) < b / a - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hb ha_pos) hdiv_ne
      have hmul := mul_lt_mul_of_pos_left hlt ha_pos
      rw [Real.log_div hb.ne' ha_pos.ne'] at hmul
      rw [mul_sub, mul_sub a (b / a) 1, mul_div_cancel₀ _ ha_pos.ne', mul_one] at hmul
      linarith
  · rintro rfl; ring

/-- **Gibbs' inequality on finite simplices**: for probability distributions $p, q$ with $q > 0$,
$\sum_i p_i \log q_i \le \sum_i p_i \log p_i$. -/
theorem sum_mul_log_le_self {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) (hq_pos : ∀ i, 0 < q i) :
    ∑ i, p i * Real.log (q i) ≤ ∑ i, p i * Real.log (p i) := by
  have hsub : ∑ i, (p i * Real.log (q i) - p i * Real.log (p i)) ≤ ∑ i, (q i - p i) :=
    Finset.sum_le_sum fun i _ ↦ mul_log_sub_mul_log_le (hp.nonneg i) (hq_pos i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq.sum_eq_one, hp.sum_eq_one, sub_self]
    at hsub
  linarith

/-- **Equality case in Gibbs' inequality**: for probability distributions $p, q$ with $q > 0$,
$\sum_i p_i \log q_i = \sum_i p_i \log p_i$ if and only if $q = p$. -/
theorem sum_mul_log_eq_self_iff {ι : Type*} [Fintype ι] {p q : ι → ℝ} (hp : IsProbDist p)
    (hq : IsProbDist q) (hq_pos : ∀ i, 0 < q i) :
    ∑ i, p i * Real.log (q i) = ∑ i, p i * Real.log (p i) ↔ q = p := by
  refine ⟨fun heq ↦ ?_, fun hqp ↦ by rw [hqp]⟩
  have hsum : ∑ i, ((q i - p i) - (p i * Real.log (q i) - p i * Real.log (p i))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hq.sum_eq_one, hp.sum_eq_one, sub_self, heq, sub_self, sub_self]
  have hterm : ∀ i ∈ Finset.univ,
      0 ≤ (q i - p i) - (p i * Real.log (q i) - p i * Real.log (p i)) := fun i _ ↦
    sub_nonneg.mpr (mul_log_sub_mul_log_le (hp.nonneg i) (hq_pos i))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum
  ext i
  have hi := hall i (Finset.mem_univ i)
  rw [sub_eq_zero] at hi
  exact (mul_log_sub_mul_log_eq_iff (hp.nonneg i) (hq_pos i)).mp hi.symm

/-- Global optimality of `ProbabilityTheory.emWeightUpdate` over all positive simplex weight
vectors $\alpha'$. -/
theorem emWeightObjective_le_emWeightUpdate {ν : Measure Θ} {π : Θ → ℝ}
    (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hπ_int : Integrable π ν) (hπ_one : ∫ θ, π θ ∂ν = 1)
    {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} (hα : IsProbDist α) (hq_pos : ∀ d θ, 0 < q d θ)
    (hq_meas : ∀ d, AEMeasurable (q d) ν) {α' : Fin D → ℝ} (hα' : IsProbDist α')
    (hα'_pos : ∀ d, 0 < α' d) :
    emWeightObjective ν π (mixtureResponsibility α q) α' ≤
      emWeightObjective ν π (mixtureResponsibility α q) (emWeightUpdate ν π α q) := by
  have hp := isProbDist_emWeightUpdate hπ_nonneg hπ_int hπ_one hα hq_pos hq_meas
  simpa only [emWeightObjective_def, emWeightUpdate_apply] using
    sum_mul_log_le_self hp hα' hα'_pos

/-- Uniqueness of `ProbabilityTheory.emWeightUpdate` as the global maximizer of
`ProbabilityTheory.emWeightObjective` over positive simplex weight vectors $\alpha'$. -/
theorem emWeightObjective_eq_emWeightUpdate_iff {ν : Measure Θ} {π : Θ → ℝ}
    (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hπ_int : Integrable π ν) (hπ_one : ∫ θ, π θ ∂ν = 1)
    {α : Fin D → ℝ} {q : Fin D → Θ → ℝ} (hα : IsProbDist α) (hq_pos : ∀ d θ, 0 < q d θ)
    (hq_meas : ∀ d, AEMeasurable (q d) ν) {α' : Fin D → ℝ} (hα' : IsProbDist α')
    (hα'_pos : ∀ d, 0 < α' d) :
    emWeightObjective ν π (mixtureResponsibility α q) α' =
        emWeightObjective ν π (mixtureResponsibility α q) (emWeightUpdate ν π α q) ↔
      α' = emWeightUpdate ν π α q := by
  have hp := isProbDist_emWeightUpdate hπ_nonneg hπ_int hπ_one hα hq_pos hq_meas
  simpa only [emWeightObjective_def, emWeightUpdate_apply] using
    sum_mul_log_eq_self_iff hp hα' hα'_pos

end EMQAndWeightMStep

/-! ### 4. Gaussian Mixture Carrier and Multivariate Gaussian M-Step Optimality -/

section GaussianMixtures

/-- Mean vector and covariance matrix parameterizing a `p`-dimensional Gaussian component
`N(μ_d, Σ_d)`. -/
@[ext]
structure GaussianComponent (p : ℕ) where
  /-- Component mean vector `μ_d ∈ ℝ^p`. -/
  mean : EuclideanSpace ℝ (Fin p)
  /-- Component covariance matrix `Σ_d ∈ ℝ^{p × p}`. -/
  cov : Matrix (Fin p) (Fin p) ℝ

section GaussianComponentAPI

variable {p : ℕ}

/-- The Lebesgue density of a `p`-dimensional Gaussian component `N(η.mean, η.cov)`. -/
noncomputable def GaussianComponent.density (η : GaussianComponent p) :
    EuclideanSpace ℝ (Fin p) → ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal η.mean η.cov

lemma GaussianComponent.density_def (η : GaussianComponent p) :
    η.density = TauCeti.Probability.multivariateGaussianPDFReal η.mean η.cov := rfl

@[simp, grind =]
lemma GaussianComponent.density_apply (η : GaussianComponent p) (θ : EuclideanSpace ℝ (Fin p)) :
    η.density θ = TauCeti.Probability.multivariateGaussianPDFReal η.mean η.cov θ := rfl

/-- Every `GaussianComponent` density is nonnegative. -/
theorem GaussianComponent.density_nonneg (η : GaussianComponent p)
    (θ : EuclideanSpace ℝ (Fin p)) : 0 ≤ η.density θ :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg η.mean η.cov θ

/-- Every `GaussianComponent` with positive-definite covariance has strictly positive density
everywhere. -/
theorem GaussianComponent.density_pos {η : GaussianComponent p} (hη : η.cov.PosDef)
    (θ : EuclideanSpace ℝ (Fin p)) : 0 < η.density θ :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hη.det_pos η.mean θ

/-- Every `GaussianComponent` density is measurable. -/
@[fun_prop]
theorem GaussianComponent.measurable_density (η : GaussianComponent p) : Measurable η.density :=
  TauCeti.Probability.measurable_multivariateGaussianPDFReal η.mean η.cov

/-- Every `GaussianComponent` with positive-definite covariance has an integrable density. -/
theorem GaussianComponent.integrable_density {η : GaussianComponent p} (hη : η.cov.PosDef) :
    Integrable η.density volume := by
  have hwith := TauCeti.Probability.multivariateGaussian_eq_withDensity hη η.mean
  rw [TauCeti.Probability.multivariateGaussianPDF_def] at hwith
  rw [GaussianComponent.density_def]
  exact TauCeti.Probability.integrable_of_eq_withDensity hwith
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal η.mean η.cov).aemeasurable
    (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg η.mean η.cov))

/-- The density of every `GaussianComponent` with positive-definite covariance integrates to $1$
against Lebesgue measure. -/
theorem GaussianComponent.integral_density_eq_one {η : GaussianComponent p} (hη : η.cov.PosDef) :
    ∫ θ, η.density θ ∂volume = 1 := by
  have hwith := TauCeti.Probability.multivariateGaussian_eq_withDensity hη η.mean
  rw [TauCeti.Probability.multivariateGaussianPDF_def] at hwith
  have h1 : (1 : ℝ) =
      ∫ _ : EuclideanSpace ℝ (Fin p), (1 : ℝ) ∂multivariateGaussian η.mean η.cov := by
    simp
  rw [hwith, TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal η.mean η.cov).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg η.mean η.cov))] at h1
  simpa only [smul_eq_mul, mul_one, GaussianComponent.density_apply] using h1.symm

/-- The standard `p`-dimensional Gaussian component `N(0, I_p)`. -/
def stdGaussianComponent (p : ℕ) : GaussianComponent p := ⟨0, 1⟩

lemma stdGaussianComponent_def (p : ℕ) : stdGaussianComponent p = ⟨0, 1⟩ := rfl
@[simp] lemma stdGaussianComponent_mean (p : ℕ) : (stdGaussianComponent p).mean = 0 := rfl
@[simp] lemma stdGaussianComponent_cov (p : ℕ) : (stdGaussianComponent p).cov = 1 := rfl

/-- The covariance matrix of `ProbabilityTheory.stdGaussianComponent` is positive definite. -/
theorem stdGaussianComponent_posDef (p : ℕ) : (stdGaussianComponent p).cov.PosDef :=
  Matrix.PosDef.one

/-- The Gaussian mixture density $\sum_{d=1}^D \alpha_d \mathcal{N}(\theta; \mu_d, \Sigma_d)$. -/
noncomputable def gaussianMixtureDensity {D : ℕ} (α : Fin D → ℝ)
    (η : Fin D → GaussianComponent p) : EuclideanSpace ℝ (Fin p) → ℝ :=
  mixtureDensity α (fun d ↦ (η d).density)

lemma gaussianMixtureDensity_def {D : ℕ} (α : Fin D → ℝ) (η : Fin D → GaussianComponent p) :
    gaussianMixtureDensity α η = mixtureDensity α (fun d ↦ (η d).density) := rfl

@[simp, grind =]
lemma gaussianMixtureDensity_apply {D : ℕ} (α : Fin D → ℝ) (η : Fin D → GaussianComponent p)
    (θ : EuclideanSpace ℝ (Fin p)) :
    gaussianMixtureDensity α η θ = mixtureDensity α (fun d ↦ (η d).density) θ := rfl

/-- Every Gaussian mixture with `IsProbDist` weights and positive-definite component covariances
has strictly positive density everywhere. -/
theorem gaussianMixtureDensity_pos {D : ℕ} {α : Fin D → ℝ} {η : Fin D → GaussianComponent p}
    (hα : IsProbDist α) (hη : ∀ d, (η d).cov.PosDef) (θ : EuclideanSpace ℝ (Fin p)) :
    0 < gaussianMixtureDensity α η θ :=
  mixtureDensity_pos hα fun d ↦ GaussianComponent.density_pos (hη d) θ

/-- Every Gaussian mixture with `IsProbDist` weights and positive-definite component covariances
integrates to $1$ against Lebesgue measure. -/
theorem integral_gaussianMixtureDensity_eq_one {D : ℕ} {α : Fin D → ℝ}
    {η : Fin D → GaussianComponent p} (hα : IsProbDist α) (hη : ∀ d, (η d).cov.PosDef) :
    ∫ θ, gaussianMixtureDensity α η θ ∂volume = 1 :=
  integral_mixtureDensity_eq_one hα (fun d ↦ (η d).integrable_density (hη d))
    fun d ↦ (η d).integral_density_eq_one (hη d)

/-- The Euclidean outer product $v v^\top$ of a vector $v \in \mathbb{R}^p$. -/
def euclideanOuter (v : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ v i * v j

lemma euclideanOuter_def (v : EuclideanSpace ℝ (Fin p)) :
    euclideanOuter v = Matrix.of fun i j ↦ v i * v j := rfl

@[simp, grind =]
lemma euclideanOuter_apply (v : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    euclideanOuter v i j = v i * v j := rfl

/-- Every Euclidean outer product $v v^\top$ is symmetric. -/
theorem isSymm_euclideanOuter (v : EuclideanSpace ℝ (Fin p)) : (euclideanOuter v).IsSymm := by
  ext i j; simp [mul_comm]

/-- Every Euclidean outer product $v v^\top$ is Hermitian. -/
theorem isHermitian_euclideanOuter (v : EuclideanSpace ℝ (Fin p)) :
    (euclideanOuter v).IsHermitian := isSymm_euclideanOuter v

/-- Every Euclidean outer product $v v^\top$ is positive semidefinite. -/
theorem posSemidef_euclideanOuter (v : EuclideanSpace ℝ (Fin p)) :
    (euclideanOuter v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_euclideanOuter v) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (euclideanOuter v).mulVec x = (∑ i : Fin p, x i * v i) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, euclideanOuter_apply, sq]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  exact sq_nonneg _

/-- Trace identity for the Euclidean outer product:
$\mathrm{tr}(B v v^\top) = \langle v, B v \rangle$. -/
theorem trace_mul_euclideanOuter (B : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : (B * euclideanOuter v).trace = ⟪v, B.toEuclideanLin v⟫ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, euclideanOuter_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change B i j * (v.ofLp j * v.ofLp i) = (B i j * v.ofLp j) * v.ofLp i
  ring

end GaussianComponentAPI

section GaussianOpt

variable {p : ℕ}

/-- The population Gaussian EM mean update
$\mu_d^{t+1} = \mathbb{E}_{\theta\sim\pi}[f(d \mid \theta, \alpha^t, \eta^t)\theta] /
\alpha_d^{t+1}$. -/
noncomputable def populationGaussianMean {D : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin p))) (π : EuclideanSpace ℝ (Fin p) → ℝ)
    (α : Fin D → ℝ) (q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ) (d : Fin D) :
    EuclideanSpace ℝ (Fin p) :=
  (emWeightUpdate ν π α q d)⁻¹ • ∫ θ, (π θ * mixtureResponsibility α q θ d) • θ ∂ν

lemma populationGaussianMean_def {D : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin p)))
    (π : EuclideanSpace ℝ (Fin p) → ℝ) (α : Fin D → ℝ)
    (q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ) (d : Fin D) :
    populationGaussianMean ν π α q d =
      (emWeightUpdate ν π α q d)⁻¹ • ∫ θ, (π θ * mixtureResponsibility α q θ d) • θ ∂ν := rfl

/-- The population Gaussian EM covariance update $\Sigma_d^{t+1} = \mathbb{E}_{\theta\sim\pi}[
f(d \mid \theta, \alpha^t, \eta^t)(\theta - \mu_d^{t+1})(\theta - \mu_d^{t+1})^\top] /
\alpha_d^{t+1}$. -/
noncomputable def populationGaussianCov {D : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin p))) (π : EuclideanSpace ℝ (Fin p) → ℝ)
    (α : Fin D → ℝ) (q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ) (d : Fin D) :
    Matrix (Fin p) (Fin p) ℝ :=
  let μ := populationGaussianMean ν π α q d
  (emWeightUpdate ν π α q d)⁻¹ •
    Matrix.of fun i j ↦
      ∫ θ, (π θ * mixtureResponsibility α q θ d) * euclideanOuter (θ - μ) i j ∂ν

lemma populationGaussianCov_def {D : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin p)))
    (π : EuclideanSpace ℝ (Fin p) → ℝ) (α : Fin D → ℝ)
    (q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ) (d : Fin D) :
    populationGaussianCov ν π α q d =
      (emWeightUpdate ν π α q d)⁻¹ •
        Matrix.of fun i j ↦
          ∫ θ, (π θ * mixtureResponsibility α q θ d) *
            euclideanOuter (θ - populationGaussianMean ν π α q d) i j ∂ν := rfl

/-- The population Gaussian EM covariance matrix is symmetric. -/
theorem isSymm_populationGaussianCov {D : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin p)))
    (π : EuclideanSpace ℝ (Fin p) → ℝ) (α : Fin D → ℝ)
    (q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ) (d : Fin D) :
    (populationGaussianCov ν π α q d).IsSymm := by
  ext i j
  simp only [populationGaussianCov_def, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, euclideanOuter_apply]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  ring

/-- The weighted sample Gaussian EM mean update
$\hat\mu = (\sum_i \gamma_i)^{-1} \sum_i \gamma_i \theta_i$. -/
noncomputable def sampleGaussianMean {N : ℕ} (γ : Fin N → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (∑ i, γ i)⁻¹ • ∑ i, γ i • θ i

lemma sampleGaussianMean_def {N : ℕ} (γ : Fin N → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin p)) :
    sampleGaussianMean γ θ = (∑ i, γ i)⁻¹ • ∑ i, γ i • θ i := rfl

/-- The weighted sample Gaussian EM covariance update centered at `μ`:
$\hat\Sigma = (\sum_i \gamma_i)^{-1} \sum_i \gamma_i (\theta_i - \mu)(\theta_i - \mu)^\top$. -/
noncomputable def sampleGaussianCov {N : ℕ} (γ : Fin N → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin p)) (μ : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  (∑ i, γ i)⁻¹ • ∑ i, γ i • euclideanOuter (θ i - μ)

lemma sampleGaussianCov_def {N : ℕ} (γ : Fin N → ℝ) (θ : Fin N → EuclideanSpace ℝ (Fin p))
    (μ : EuclideanSpace ℝ (Fin p)) :
    sampleGaussianCov γ θ μ = (∑ i, γ i)⁻¹ • ∑ i, γ i • euclideanOuter (θ i - μ) := rfl

/-- Every weighted sample Gaussian EM covariance matrix is symmetric. -/
theorem isSymm_sampleGaussianCov {N : ℕ} (γ : Fin N → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin p)) (μ : EuclideanSpace ℝ (Fin p)) :
    (sampleGaussianCov γ θ μ).IsSymm := by
  ext a b
  simp only [sampleGaussianCov_def, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
    euclideanOuter_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Every weighted sample Gaussian EM covariance matrix with nonnegative weights is positive
semidefinite. -/
theorem posSemidef_sampleGaussianCov {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ i, 0 ≤ γ i)
    (θ : Fin N → EuclideanSpace ℝ (Fin p)) (μ : EuclideanSpace ℝ (Fin p)) :
    (sampleGaussianCov γ θ μ).PosSemidef := by
  rw [sampleGaussianCov_def]
  exact (Matrix.posSemidef_sum Finset.univ fun i _ ↦
    (posSemidef_euclideanOuter (θ i - μ)).smul (hγ i)).smul
    (inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦ hγ i))

private lemma log_multivariateGaussianPDFReal_eq (m : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin p)) :
    Real.log (multivariateGaussianPDFReal m S x) =
      -(p : ℝ) / 2 * Real.log (2 * Real.pi) - 2⁻¹ * Real.log S.det -
        2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  have hdet : 0 < S.det := hS.det_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (Real.rpow_pos_of_pos h2π _).ne' (Real.rpow_pos_of_pos hdet _).ne',
    Real.log_rpow h2π, Real.log_rpow hdet, Real.log_exp, Fintype.card_fin]
  ring

/-- Under any square-integrable probability measure `P` on `EuclideanSpace ℝ (Fin p)`, the
log-density of a nondegenerate multivariate Gaussian is `P`-integrable. -/
theorem integrable_log_multivariateGaussianPDFReal
    {P : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    Integrable (fun x ↦ Real.log (multivariateGaussianPDFReal m S x)) P := by
  have h_eq : (fun x ↦ Real.log (multivariateGaussianPDFReal m S x)) =
      fun x ↦ (-(p : ℝ) / 2 * Real.log (2 * Real.pi) - 2⁻¹ * Real.log S.det) -
        2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
    funext (log_multivariateGaussianPDFReal_eq m hS)
  rw [h_eq]
  exact (integrable_const _).sub
    ((InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hP S⁻¹ m).const_mul _)

private lemma integral_log_multivariateGaussianPDFReal_eq
    {P : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    ∫ x, Real.log (multivariateGaussianPDFReal m S x) ∂P =
      -(p : ℝ) / 2 * Real.log (2 * Real.pi) - 2⁻¹ * Real.log S.det -
        2⁻¹ * ((S⁻¹ * TauCeti.covMatrix P).trace +
          ⟪m - ∫ y, y ∂P, S⁻¹.toEuclideanLin (m - ∫ y, y ∂P)⟫) := by
  have h_eq : (fun x ↦ Real.log (multivariateGaussianPDFReal m S x)) =
      fun x ↦ (-(p : ℝ) / 2 * Real.log (2 * Real.pi) - 2⁻¹ * Real.log S.det) -
        2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
    funext (log_multivariateGaussianPDFReal_eq m hS)
  have hquad := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hP S⁻¹ m
  have hneg : ⟪(∫ y, y ∂P) - m, S⁻¹.toEuclideanLin ((∫ y, y ∂P) - m)⟫ =
      ⟪m - ∫ y, y ∂P, S⁻¹.toEuclideanLin (m - ∫ y, y ∂P)⟫ := by
    have hsub : (∫ y, y ∂P) - m = -(m - ∫ y, y ∂P) := by abel
    rw [hsub, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [h_eq, integral_sub (integrable_const _) (hquad.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul,
    InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hP hS.inv.isHermitian m,
    hneg]

/-- **Exact Gaussian log-likelihood regret identity**: for any square-integrable probability
measure `P` with mean $m^*$ and positive-definite covariance $S^*$, the log-likelihood gap
between `N(m*, S*)` and `N(m, S)` under `P` equals `(klDiv (N(m*, S*)) (N(m, S))).toReal`. -/
theorem integral_log_multivariateGaussianPDFReal_sub_eq_toReal_klDiv
    {P : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hS_star : (TauCeti.covMatrix P).PosDef)
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    (∫ x, Real.log (multivariateGaussianPDFReal (∫ y, y ∂P) (TauCeti.covMatrix P) x) ∂P) -
        (∫ x, Real.log (multivariateGaussianPDFReal m S x) ∂P) =
      (InformationTheory.klDiv
        (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))
        (multivariateGaussian m S)).toReal := by
  set m_star := ∫ y, y ∂P
  set S_star := TauCeti.covMatrix P
  have hinv_star : S_star⁻¹ * S_star = 1 :=
    Matrix.nonsing_inv_mul S_star (isUnit_iff_ne_zero.mpr hS_star.det_pos.ne')
  rw [integral_log_multivariateGaussianPDFReal_eq hP m_star hS_star,
    integral_log_multivariateGaussianPDFReal_eq hP m hS,
    InformationTheory.toReal_klDiv_multivariateGaussian m_star m hS_star hS,
    hinv_star, Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero,
    Real.log_div hS.det_pos.ne' hS_star.det_pos.ne', Fintype.card_fin]
  ring

/-- **Global optimality of moment-matched Gaussian log-likelihood**: among all nondegenerate
multivariate Gaussians `N(m, S)`, the expected log-density under `P` is maximized at
`(∫ y, y ∂P, TauCeti.covMatrix P)`. -/
theorem integral_log_multivariateGaussianPDFReal_le
    {P : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hS_star : (TauCeti.covMatrix P).PosDef)
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    ∫ x, Real.log (multivariateGaussianPDFReal m S x) ∂P ≤
      ∫ x, Real.log (multivariateGaussianPDFReal (∫ y, y ∂P) (TauCeti.covMatrix P) x) ∂P := by
  have hkl : 0 ≤ (InformationTheory.klDiv
      (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian m S)).toReal := ENNReal.toReal_nonneg
  rw [← integral_log_multivariateGaussianPDFReal_sub_eq_toReal_klDiv hP hS_star m hS] at hkl
  linarith

/-- **Unique global attainment of moment-matched Gaussian log-likelihood**: equality holds in
`ProbabilityTheory.integral_log_multivariateGaussianPDFReal_le` if and only if
`m = ∫ y, y ∂P ∧ S = TauCeti.covMatrix P`. -/
theorem integral_log_multivariateGaussianPDFReal_eq_iff
    {P : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hS_star : (TauCeti.covMatrix P).PosDef)
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    ∫ x, Real.log (multivariateGaussianPDFReal m S x) ∂P =
        ∫ x, Real.log (multivariateGaussianPDFReal (∫ y, y ∂P) (TauCeti.covMatrix P) x) ∂P ↔
      m = ∫ y, y ∂P ∧ S = TauCeti.covMatrix P := by
  refine ⟨fun heq ↦ ?_, fun ⟨hm, hScov⟩ ↦ by rw [hm, hScov]⟩
  have hkl0 : (InformationTheory.klDiv
      (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian m S)).toReal = 0 := by
    rw [← integral_log_multivariateGaussianPDFReal_sub_eq_toReal_klDiv hP hS_star m hS, heq,
      sub_self]
  have hne_top := InformationTheory.klDiv_multivariateGaussian_ne_top
    (m₁ := ∫ y, y ∂P) (m₂ := m) hS_star hS
  have hkl_zero : InformationTheory.klDiv
      (multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P))
      (multivariateGaussian m S) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hkl0 |>.resolve_right hne_top
  have hlaw_eq : multivariateGaussian (∫ y, y ∂P) (TauCeti.covMatrix P) =
      multivariateGaussian m S :=
    InformationTheory.klDiv_eq_zero_iff.mp hkl_zero
  have hm_eq : ∫ y, y ∂P = m := by
    have hmean := congrArg (fun μ ↦ ∫ x, x ∂μ) hlaw_eq
    simpa only [integral_id_multivariateGaussian] using hmean
  have hS_eq : TauCeti.covMatrix P = S := by
    have hcov := congrArg TauCeti.covMatrix hlaw_eq
    simpa only [covMatrix_multivariateGaussian _ hS_star.posSemidef,
      covMatrix_multivariateGaussian _ hS.posSemidef] using hcov
  exact ⟨hm_eq.symm, hS_eq.symm⟩

section PopulationMStep

private noncomputable def populationRespMeasure {D : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin p))) (π : EuclideanSpace ℝ (Fin p) → ℝ)
    (α : Fin D → ℝ) (q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ) (d : Fin D) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  ν.withDensity fun θ ↦
    ENNReal.ofReal ((π θ * mixtureResponsibility α q θ d) / emWeightUpdate ν π α q d)

private lemma populationRespDensity_nonneg {D : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} {π : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : Fin D → ℝ} {q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ} {d : Fin D}
    (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hα_nonneg : ∀ d', 0 ≤ α d')
    (hq_nonneg : ∀ d' θ, 0 ≤ q d' θ) (hw_pos : 0 < emWeightUpdate ν π α q d) (θ : _) :
    0 ≤ (π θ * mixtureResponsibility α q θ d) / emWeightUpdate ν π α q d :=
  div_nonneg (mul_nonneg (hπ_nonneg θ)
    (mixtureResponsibility_nonneg hα_nonneg fun d' ↦ hq_nonneg d' θ)) hw_pos.le

private lemma populationRespDensity_aemeasurable {D : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} {π : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : Fin D → ℝ} {q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ} {d : Fin D}
    (hint_w : Integrable (fun θ ↦ π θ * mixtureResponsibility α q θ d) ν) :
    AEMeasurable (fun θ ↦
      (π θ * mixtureResponsibility α q θ d) / emWeightUpdate ν π α q d) ν :=
  (hint_w.div_const (emWeightUpdate ν π α q d)).aestronglyMeasurable.aemeasurable

private lemma isProbabilityMeasure_populationRespMeasure {D : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} {π : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : Fin D → ℝ} {q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ} {d : Fin D}
    (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hα_nonneg : ∀ d', 0 ≤ α d')
    (hq_nonneg : ∀ d' θ, 0 ≤ q d' θ) (hw_pos : 0 < emWeightUpdate ν π α q d)
    (hint_w : Integrable (fun θ ↦ π θ * mixtureResponsibility α q θ d) ν) :
    IsProbabilityMeasure (populationRespMeasure ν π α q d) where
  measure_univ := by
    let W := emWeightUpdate ν π α q d
    rw [populationRespMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint_w.div_const W)
        (ae_of_all _ (populationRespDensity_nonneg hπ_nonneg hα_nonneg hq_nonneg hw_pos)),
      integral_div, show ∫ θ, π θ * mixtureResponsibility α q θ d ∂ν = W from rfl,
      div_self hw_pos.ne', ENNReal.ofReal_one]

private lemma memLp_id_populationRespMeasure {D : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} {π : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : Fin D → ℝ} {q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ} {d : Fin D}
    (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hα_nonneg : ∀ d', 0 ≤ α d')
    (hq_nonneg : ∀ d' θ, 0 ≤ q d' θ) (hw_pos : 0 < emWeightUpdate ν π α q d)
    (hint_w : Integrable (fun θ ↦ π θ * mixtureResponsibility α q θ d) ν)
    (hint_sq : Integrable (fun θ ↦ (π θ * mixtureResponsibility α q θ d) * ‖θ‖ ^ 2) ν) :
    MemLp id 2 (populationRespMeasure ν π α q d) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, populationRespMeasure,
    integrable_withDensity_ofReal_iff (populationRespDensity_aemeasurable hint_w)
      (ae_of_all _ (populationRespDensity_nonneg hπ_nonneg hα_nonneg hq_nonneg hw_pos))]
  refine (hint_sq.const_mul (emWeightUpdate ν π α q d)⁻¹).congr (ae_of_all _ fun θ ↦ ?_)
  simp only [id_eq, smul_eq_mul]
  ring

private lemma integral_populationRespMeasure_eq {D : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} {π : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : Fin D → ℝ} {q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ} {d : Fin D}
    (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hα_nonneg : ∀ d', 0 ≤ α d')
    (hq_nonneg : ∀ d' θ, 0 ≤ q d' θ) (hw_pos : 0 < emWeightUpdate ν π α q d)
    (hint_w : Integrable (fun θ ↦ π θ * mixtureResponsibility α q θ d) ν)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin p) → F) :
    ∫ θ, f θ ∂(populationRespMeasure ν π α q d) =
      (emWeightUpdate ν π α q d)⁻¹ •
        ∫ θ, (π θ * mixtureResponsibility α q θ d) • f θ ∂ν := by
  rw [populationRespMeasure, integral_withDensity_ofReal
      (populationRespDensity_aemeasurable hint_w)
      (ae_of_all _ (populationRespDensity_nonneg hπ_nonneg hα_nonneg hq_nonneg hw_pos)),
    ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [smul_smul, div_eq_inv_mul]

private lemma covMatrix_populationRespMeasure {D : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} {π : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : Fin D → ℝ} {q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ} {d : Fin D}
    (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hα_nonneg : ∀ d', 0 ≤ α d')
    (hq_nonneg : ∀ d' θ, 0 ≤ q d' θ) (hw_pos : 0 < emWeightUpdate ν π α q d)
    (hint_w : Integrable (fun θ ↦ π θ * mixtureResponsibility α q θ d) ν)
    (hint_sq : Integrable (fun θ ↦ (π θ * mixtureResponsibility α q θ d) * ‖θ‖ ^ 2) ν) :
    TauCeti.covMatrix (populationRespMeasure ν π α q d) = populationGaussianCov ν π α q d := by
  have _ : IsProbabilityMeasure (populationRespMeasure ν π α q d) :=
    isProbabilityMeasure_populationRespMeasure hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w
  have hP : MemLp id 2 (populationRespMeasure ν π α q d) :=
    memLp_id_populationRespMeasure hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w hint_sq
  have hmean_id : ∫ θ, θ ∂(populationRespMeasure ν π α q d) = populationGaussianMean ν π α q d :=
    integral_populationRespMeasure_eq hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w id
  have hcoord : ∀ i : Fin p,
      MemLp (fun θ : EuclideanSpace ℝ (Fin p) ↦ θ i) 2 (populationRespMeasure ν π α q d) :=
    fun i ↦ by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        hP.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hmean : ∀ i : Fin p,
      ∫ θ, θ i ∂(populationRespMeasure ν π α q d) = populationGaussianMean ν π α q d i :=
    fun i ↦ by
      rw [← hmean_id]
      exact (eval_integral_piLp (q := 2) (fun j ↦ (hcoord j).integrable one_le_two) i).symm
  ext i j
  rw [TauCeti.covMatrix_apply, covariance, hmean i, hmean j,
    integral_populationRespMeasure_eq hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w,
    populationGaussianCov_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, smul_eq_mul]
  congr 1

private lemma integral_log_populationRespMeasure_eq {D : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} {π : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : Fin D → ℝ} {q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ} {d : Fin D}
    (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hα_nonneg : ∀ d', 0 ≤ α d')
    (hq_nonneg : ∀ d' θ, 0 ≤ q d' θ) (hw_pos : 0 < emWeightUpdate ν π α q d)
    (hint_w : Integrable (fun θ ↦ π θ * mixtureResponsibility α q θ d) ν)
    (m₀ : EuclideanSpace ℝ (Fin p)) (S₀ : Matrix (Fin p) (Fin p) ℝ) :
    ∫ θ, Real.log (multivariateGaussianPDFReal m₀ S₀ θ) ∂(populationRespMeasure ν π α q d) =
      (emWeightUpdate ν π α q d)⁻¹ *
        emComponentObjective ν π (mixtureResponsibility α q) d
          (multivariateGaussianPDFReal m₀ S₀) := by
  rw [emComponentObjective_def]
  simpa only [smul_eq_mul, mul_assoc] using
    integral_populationRespMeasure_eq hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w
      fun θ ↦ Real.log (multivariateGaussianPDFReal m₀ S₀ θ)

/-- The population Gaussian EM covariance matrix is positive semidefinite when weights, target,
and component densities are nonnegative, the component weight is positive, and second moments
are integrable. -/
theorem posSemidef_populationGaussianCov {D : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} {π : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : Fin D → ℝ} {q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ} {d : Fin D}
    (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hα_nonneg : ∀ d', 0 ≤ α d')
    (hq_nonneg : ∀ d' θ, 0 ≤ q d' θ) (hw_pos : 0 < emWeightUpdate ν π α q d)
    (hint_w : Integrable (fun θ ↦ π θ * mixtureResponsibility α q θ d) ν)
    (hint_sq : Integrable (fun θ ↦ (π θ * mixtureResponsibility α q θ d) * ‖θ‖ ^ 2) ν) :
    (populationGaussianCov ν π α q d).PosSemidef := by
  have _ : IsProbabilityMeasure (populationRespMeasure ν π α q d) :=
    isProbabilityMeasure_populationRespMeasure hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w
  have hP : MemLp id 2 (populationRespMeasure ν π α q d) :=
    memLp_id_populationRespMeasure hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w hint_sq
  rw [← covMatrix_populationRespMeasure hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w hint_sq]
  exact TauCeti.posSemidef_covMatrix (populationRespMeasure ν π α q d) hP

/-- **Global optimality of the population Gaussian EM M-step**: among all nondegenerate
multivariate Gaussians `N(m, S)`, `ProbabilityTheory.emComponentObjective` at component `d` is
maximized at `(populationGaussianMean ν π α q d, populationGaussianCov ν π α q d)`. -/
theorem populationGaussianMStep_le {D : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} {π : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : Fin D → ℝ} {q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ} {d : Fin D}
    (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hα_nonneg : ∀ d', 0 ≤ α d')
    (hq_nonneg : ∀ d' θ, 0 ≤ q d' θ) (hw_pos : 0 < emWeightUpdate ν π α q d)
    (hint_w : Integrable (fun θ ↦ π θ * mixtureResponsibility α q θ d) ν)
    (hint_sq : Integrable (fun θ ↦ (π θ * mixtureResponsibility α q θ d) * ‖θ‖ ^ 2) ν)
    (hS_star : (populationGaussianCov ν π α q d).PosDef)
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    emComponentObjective ν π (mixtureResponsibility α q) d (multivariateGaussianPDFReal m S) ≤
      emComponentObjective ν π (mixtureResponsibility α q) d
        (multivariateGaussianPDFReal
          (populationGaussianMean ν π α q d) (populationGaussianCov ν π α q d)) := by
  let P := populationRespMeasure ν π α q d
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_populationRespMeasure hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w
  have hP : MemLp id 2 P :=
    memLp_id_populationRespMeasure hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w hint_sq
  have hm_eq : ∫ θ, θ ∂P = populationGaussianMean ν π α q d :=
    integral_populationRespMeasure_eq hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w id
  have hcov_eq : TauCeti.covMatrix P = populationGaussianCov ν π α q d :=
    covMatrix_populationRespMeasure hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w hint_sq
  have hle := integral_log_multivariateGaussianPDFReal_le hP (by rwa [hcov_eq]) m hS
  rw [hm_eq, hcov_eq,
    integral_log_populationRespMeasure_eq hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w m S,
    integral_log_populationRespMeasure_eq hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w _ _] at hle
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hw_pos)).mp hle

/-- **Unique global attainment of the population Gaussian EM M-step**: equality holds in
`ProbabilityTheory.populationGaussianMStep_le` if and only if
`m = populationGaussianMean ν π α q d ∧ S = populationGaussianCov ν π α q d`. -/
theorem populationGaussianMStep_eq_iff {D : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} {π : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : Fin D → ℝ} {q : Fin D → EuclideanSpace ℝ (Fin p) → ℝ} {d : Fin D}
    (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hα_nonneg : ∀ d', 0 ≤ α d')
    (hq_nonneg : ∀ d' θ, 0 ≤ q d' θ) (hw_pos : 0 < emWeightUpdate ν π α q d)
    (hint_w : Integrable (fun θ ↦ π θ * mixtureResponsibility α q θ d) ν)
    (hint_sq : Integrable (fun θ ↦ (π θ * mixtureResponsibility α q θ d) * ‖θ‖ ^ 2) ν)
    (hS_star : (populationGaussianCov ν π α q d).PosDef)
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    emComponentObjective ν π (mixtureResponsibility α q) d (multivariateGaussianPDFReal m S) =
        emComponentObjective ν π (mixtureResponsibility α q) d
          (multivariateGaussianPDFReal
            (populationGaussianMean ν π α q d) (populationGaussianCov ν π α q d)) ↔
      m = populationGaussianMean ν π α q d ∧ S = populationGaussianCov ν π α q d := by
  let P := populationRespMeasure ν π α q d
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_populationRespMeasure hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w
  have hP : MemLp id 2 P :=
    memLp_id_populationRespMeasure hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w hint_sq
  have hm_eq : ∫ θ, θ ∂P = populationGaussianMean ν π α q d :=
    integral_populationRespMeasure_eq hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w id
  have hcov_eq : TauCeti.covMatrix P = populationGaussianCov ν π α q d :=
    covMatrix_populationRespMeasure hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w hint_sq
  have heq := integral_log_multivariateGaussianPDFReal_eq_iff hP (by rwa [hcov_eq]) m hS
  rw [hm_eq, hcov_eq,
    integral_log_populationRespMeasure_eq hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w m S,
    integral_log_populationRespMeasure_eq hπ_nonneg hα_nonneg hq_nonneg hw_pos hint_w _ _,
    mul_right_inj' (inv_pos.mpr hw_pos).ne'] at heq
  exact heq

end PopulationMStep

section SampleMStep

private noncomputable def sampleWeightedMeasure {N : ℕ} (γ : Fin N → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin p)) : Measure (EuclideanSpace ℝ (Fin p)) :=
  mixtureMeasure (fun i ↦ γ i / ∑ j, γ j) (fun i ↦ Measure.dirac (θ i))

private lemma isProbabilityMeasure_sampleWeightedMeasure {N : ℕ} {γ : Fin N → ℝ}
    (hγ_nonneg : ∀ i, 0 ≤ γ i) (hγ_pos : 0 < ∑ i, γ i)
    (θ : Fin N → EuclideanSpace ℝ (Fin p)) :
    IsProbabilityMeasure (sampleWeightedMeasure γ θ) :=
  isProbabilityMeasure_mixtureMeasure
    (fun i ↦ div_nonneg (hγ_nonneg i) hγ_pos.le)
    (by rw [← Finset.sum_div, div_self hγ_pos.ne'])
    (fun i ↦ Measure.dirac (θ i))

private lemma integrable_sampleWeightedMeasure {N : ℕ} {γ : Fin N → ℝ}
    (θ : Fin N → EuclideanSpace ℝ (Fin p)) {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin p) → E) :
    Integrable f (sampleWeightedMeasure γ θ) := by
  rw [sampleWeightedMeasure, mixtureMeasure_def, integrable_finsetSum_measure]
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_sampleWeightedMeasure {N : ℕ} {γ : Fin N → ℝ}
    (hγ_nonneg : ∀ i, 0 ≤ γ i) (hγ_pos : 0 < ∑ i, γ i)
    (θ : Fin N → EuclideanSpace ℝ (Fin p)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : EuclideanSpace ℝ (Fin p) → E) :
    ∫ x, f x ∂(sampleWeightedMeasure γ θ) = (∑ j, γ j)⁻¹ • ∑ i : Fin N, γ i • f (θ i) := by
  have h_toReal (i : Fin N) :
      (ENNReal.ofReal (γ i / ∑ j, γ j)).toReal = (∑ j, γ j)⁻¹ * γ i := by
    rw [ENNReal.toReal_ofReal (div_nonneg (hγ_nonneg i) hγ_pos.le), div_eq_inv_mul]
  rw [sampleWeightedMeasure, mixtureMeasure_def, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac, h_toReal, ← smul_smul, ← Finset.smul_sum]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma memLp_id_sampleWeightedMeasure {N : ℕ} (γ : Fin N → ℝ)
    (θ : Fin N → EuclideanSpace ℝ (Fin p)) :
    MemLp id 2 (sampleWeightedMeasure γ θ) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  exact integrable_sampleWeightedMeasure θ _

private lemma covMatrix_sampleWeightedMeasure {N : ℕ} {γ : Fin N → ℝ}
    (hγ_nonneg : ∀ i, 0 ≤ γ i) (hγ_pos : 0 < ∑ i, γ i)
    (θ : Fin N → EuclideanSpace ℝ (Fin p)) :
    TauCeti.covMatrix (sampleWeightedMeasure γ θ) =
      sampleGaussianCov γ θ (sampleGaussianMean γ θ) := by
  have _ : IsProbabilityMeasure (sampleWeightedMeasure γ θ) :=
    isProbabilityMeasure_sampleWeightedMeasure hγ_nonneg hγ_pos θ
  have hmean_id : ∫ x, x ∂(sampleWeightedMeasure γ θ) = sampleGaussianMean γ θ := by
    simpa [sampleGaussianMean_def] using
      integral_sampleWeightedMeasure hγ_nonneg hγ_pos θ id
  have hmean_coord : ∀ a : Fin p,
      ∫ x, x a ∂(sampleWeightedMeasure γ θ) = sampleGaussianMean γ θ a := fun a ↦ by
    rw [← hmean_id]
    exact (eval_integral_piLp (q := 2)
      (fun j ↦ integrable_sampleWeightedMeasure θ (fun x ↦ x j)) a).symm
  ext a b
  rw [TauCeti.covMatrix_apply, covariance, hmean_coord a, hmean_coord b,
    integral_sampleWeightedMeasure hγ_nonneg hγ_pos θ
      fun x ↦ (x a - sampleGaussianMean γ θ a) * (x b - sampleGaussianMean γ θ b),
    sampleGaussianCov_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp [euclideanOuter_apply, smul_eq_mul]

private lemma integral_log_sampleWeightedMeasure_eq {N : ℕ} {γ : Fin N → ℝ}
    (hγ_nonneg : ∀ i, 0 ≤ γ i) (hγ_pos : 0 < ∑ i, γ i)
    (θ : Fin N → EuclideanSpace ℝ (Fin p))
    (m₀ : EuclideanSpace ℝ (Fin p)) (S₀ : Matrix (Fin p) (Fin p) ℝ) :
    ∫ x, Real.log (multivariateGaussianPDFReal m₀ S₀ x) ∂(sampleWeightedMeasure γ θ) =
      (∑ j, γ j)⁻¹ * ∑ i : Fin N, γ i * Real.log (multivariateGaussianPDFReal m₀ S₀ (θ i)) := by
  simpa only [smul_eq_mul] using integral_sampleWeightedMeasure hγ_nonneg hγ_pos θ
    fun x ↦ Real.log (multivariateGaussianPDFReal m₀ S₀ x)

/-- **Global optimality of the self-normalized IS sample Gaussian M-step**: among all
nondegenerate multivariate Gaussians `N(m, S)`, the weighted sample log-likelihood
$\sum_{i=1}^N \gamma_i \log \mathcal{N}(\theta_i; m, S)$ is uniquely maximized at
`(sampleGaussianMean γ θ, sampleGaussianCov γ θ (sampleGaussianMean γ θ))`. -/
theorem sampleGaussianMStep_le {N : ℕ} {γ : Fin N → ℝ} (hγ_nonneg : ∀ i, 0 ≤ γ i)
    (hγ_pos : 0 < ∑ i, γ i) (θ : Fin N → EuclideanSpace ℝ (Fin p))
    (hS_star : (sampleGaussianCov γ θ (sampleGaussianMean γ θ)).PosDef)
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    ∑ i : Fin N, γ i * Real.log (multivariateGaussianPDFReal m S (θ i)) ≤
      ∑ i : Fin N, γ i * Real.log (multivariateGaussianPDFReal
        (sampleGaussianMean γ θ) (sampleGaussianCov γ θ (sampleGaussianMean γ θ)) (θ i)) := by
  let P := sampleWeightedMeasure γ θ
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_sampleWeightedMeasure hγ_nonneg hγ_pos θ
  have hP : MemLp id 2 P := memLp_id_sampleWeightedMeasure γ θ
  have hm_eq : ∫ x, x ∂P = sampleGaussianMean γ θ := by
    simpa [P, sampleGaussianMean_def] using integral_sampleWeightedMeasure hγ_nonneg hγ_pos θ id
  have hcov_eq : TauCeti.covMatrix P = sampleGaussianCov γ θ (sampleGaussianMean γ θ) :=
    covMatrix_sampleWeightedMeasure hγ_nonneg hγ_pos θ
  have hle := integral_log_multivariateGaussianPDFReal_le hP (by rwa [hcov_eq]) m hS
  rw [hm_eq, hcov_eq,
    integral_log_sampleWeightedMeasure_eq hγ_nonneg hγ_pos θ m S,
    integral_log_sampleWeightedMeasure_eq hγ_nonneg hγ_pos θ _ _] at hle
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hγ_pos)).mp hle

/-- **Unique global attainment of the self-normalized IS sample Gaussian M-step**: equality holds
in `ProbabilityTheory.sampleGaussianMStep_le` if and only if
`m = sampleGaussianMean γ θ ∧ S = sampleGaussianCov γ θ (sampleGaussianMean γ θ)`. -/
theorem sampleGaussianMStep_eq_iff {N : ℕ} {γ : Fin N → ℝ} (hγ_nonneg : ∀ i, 0 ≤ γ i)
    (hγ_pos : 0 < ∑ i, γ i) (θ : Fin N → EuclideanSpace ℝ (Fin p))
    (hS_star : (sampleGaussianCov γ θ (sampleGaussianMean γ θ)).PosDef)
    (m : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    ∑ i : Fin N, γ i * Real.log (multivariateGaussianPDFReal m S (θ i)) =
        ∑ i : Fin N, γ i * Real.log (multivariateGaussianPDFReal
          (sampleGaussianMean γ θ) (sampleGaussianCov γ θ (sampleGaussianMean γ θ)) (θ i)) ↔
      m = sampleGaussianMean γ θ ∧ S = sampleGaussianCov γ θ (sampleGaussianMean γ θ) := by
  let P := sampleWeightedMeasure γ θ
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_sampleWeightedMeasure hγ_nonneg hγ_pos θ
  have hP : MemLp id 2 P := memLp_id_sampleWeightedMeasure γ θ
  have hm_eq : ∫ x, x ∂P = sampleGaussianMean γ θ := by
    simpa [P, sampleGaussianMean_def] using integral_sampleWeightedMeasure hγ_nonneg hγ_pos θ id
  have hcov_eq : TauCeti.covMatrix P = sampleGaussianCov γ θ (sampleGaussianMean γ θ) :=
    covMatrix_sampleWeightedMeasure hγ_nonneg hγ_pos θ
  have heq := integral_log_multivariateGaussianPDFReal_eq_iff hP (by rwa [hcov_eq]) m hS
  rw [hm_eq, hcov_eq,
    integral_log_sampleWeightedMeasure_eq hγ_nonneg hγ_pos θ m S,
    integral_log_sampleWeightedMeasure_eq hγ_nonneg hγ_pos θ _ _,
    mul_right_inj' (inv_pos.mpr hγ_pos).ne'] at heq
  exact heq

end SampleMStep

end GaussianOpt

end GaussianMixtures

end Papers.arxiv_2112_00420
