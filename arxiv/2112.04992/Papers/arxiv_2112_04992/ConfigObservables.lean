module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2112_04992.MarkedConfig
public import Papers.arxiv_2112_04992.PotentialCharacteristics
public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import PaperLib.Probability.MarkovProcess.ConvergenceDetermining

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.GeneratingFunction

/-!
# Configuration Observables, Convolution, Poisson Measures, and Convergence Criteria

Formalization of Section 2.3 (first part) of Jasińska–Kozitsky:

- **Exponential observables (`configObs`, `configObsFamily`)**:
  $F^\theta(\hat{\gamma}) = \exp(-\sum_{\hat{x} \in \hat{\gamma}} g(\hat{x})) \in (0, 1]$,
  its finite-product representation $\prod_{\hat{x} \in \hat{\gamma}} (1 + \theta(\hat{x}))$,
  multiplicativity under $\theta_1 \star \theta_2$ and $\hat{\gamma}_1 \cup \hat{\gamma}_2$,
  insertion/erasure identities, continuity, and boundedness in $C_b(\widehat{\Gamma})$ and
  $B_b(\widehat{\Gamma})$.
- **Configuration convolution (`configConv`)**: associative commutative convolution
  $\mu_1 \star \mu_2$ of measures on $\widehat{\Gamma}$ and the product formula
  $(\mu_1 \star \mu_2)(F^\theta) = \mu_1(F^\theta)\mu_2(F^\theta)$.
- **Poisson measures (`poissonMarkedConfig`)**: explicit shell-product construction of
  $\pi_\varrho$ for intensity measures $\varrho$ finite on compact spatial strips $K \times
  \mathbb{R}_+$, together with the Laplace functional identity
  $\pi_\varrho(F^\theta) = \exp(\int \theta\, d\varrho)$ and the zero-intensity case.
- **Separation and Borel generation (Propositions 2.9 & 2.10(i),(iii),(iv))**:
  $\mathcal{F}_\Theta$ is strongly separating, convergence-determining, separating, and generates
  $\mathcal{B}(\widehat{\Gamma})$. (Proposition 2.10(ii) on $bp$-closure lives in
  `ConfigBpClosure.lean`.)

## Main declarations

- `Papers.arxiv_2112_04992.configObs`, `Papers.arxiv_2112_04992.configObsBCF`,
  `Papers.arxiv_2112_04992.configObsBorel`, `Papers.arxiv_2112_04992.configObsFamily`,
  `Papers.arxiv_2112_04992.configObs_eq_prod_of_support_subset_compact`.
- `Papers.arxiv_2112_04992.configConv`,
  `Papers.arxiv_2112_04992.integral_configObs_configConv`.
- `Papers.arxiv_2112_04992.poissonMarkedConfig`,
  `Papers.arxiv_2112_04992.isProbabilityMeasure_poissonMarkedConfig`,
  `Papers.arxiv_2112_04992.integral_exp_neg_markedSum_poissonMarkedConfig`,
  `Papers.arxiv_2112_04992.integral_configObs_poissonMarkedConfig`,
  `Papers.arxiv_2112_04992.poissonMarkedConfig_zero`.
- `Papers.arxiv_2112_04992.isStronglySeparating_configObsFamily`,
  `Papers.arxiv_2112_04992.isConvergenceDetermining_configObsFamily`,
  `Papers.arxiv_2112_04992.isSeparating_configObsFamily`,
  `Papers.arxiv_2112_04992.borel_eq_generateFrom_configObsFamily`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 2.3):
- `\label{JJ}`, `\label{N10j}`: `configObs`, `configObs_star`, `configObsFamily`,
  `configObs_eq_prod_of_support_subset_compact`.
- `\label{N7j}`: `poissonMarkedConfig`, `integral_configObs_poissonMarkedConfig`.
- `\label{Conv}`, `\label{N11j}`: `configConv`, `integral_configObs_configConv`.
- `\label{N2jpn}`, `\label{N11ju}`: `isStronglySeparating_configObsFamily`,
  `isConvergenceDetermining_configObsFamily`.
- `\label{N2pn}` (i),(iii),(iv): `borel_eq_generateFrom_configObsFamily`,
  `isSeparating_configObsFamily`, `isConvergenceDetermining_configObsFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Exponential observables `F^θ` and family `ℱ_Θ` -/

section Observables

variable {X : Type*} [TopologicalSpace X]

/-- Exponential configuration observable $F^\theta(\hat{\gamma}) =
\exp(-\sum_{\hat{x} \in \hat{\gamma}} g(\hat{x}))$. -/
def configObs (V : SpatialTestFamily X) (σ : AgeExponentSeq) (θ : TestPotentialIdx)
    (γ : MarkedConfig V σ) : ℝ :=
  Real.exp (-markedSum γ (testPotentialG V.toSpatialTestSeq σ θ))

/-- Definitional unfolding of `configObs`. -/
theorem configObs_def (V : SpatialTestFamily X) (σ : AgeExponentSeq) (θ : TestPotentialIdx)
    (γ : MarkedConfig V σ) :
    configObs V σ θ γ = Real.exp (-markedSum γ (testPotentialG V.toSpatialTestSeq σ θ)) := by
  rfl

@[simp, grind =] theorem configObs_empty (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) : configObs V σ θ ∅ = 1 := by
  simp [configObs_def]

/-- Strict positivity $0 < F^\theta(\hat{\gamma})$. -/
theorem configObs_pos (V : SpatialTestFamily X) (σ : AgeExponentSeq) (θ : TestPotentialIdx)
    (γ : MarkedConfig V σ) : 0 < configObs V σ θ γ :=
  Real.exp_pos _

/-- Upper bound $F^\theta(\hat{\gamma}) \le 1$. -/
theorem configObs_le_one (V : SpatialTestFamily X) (σ : AgeExponentSeq) (θ : TestPotentialIdx)
    (γ : MarkedConfig V σ) : configObs V σ θ γ ≤ 1 := by
  rw [configObs_def, Real.exp_le_one_iff, neg_nonpos]
  exact markedSum_nonneg γ (testPotentialG_nonneg V.toSpatialTestSeq σ θ)

/-- Multiplicativity under star composition: $F^{\theta_1 \star \theta_2} = F^{\theta_1}
F^{\theta_2}$. -/
theorem configObs_star (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ₁ θ₂ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    configObs V σ (θ₁.star θ₂) γ = configObs V σ θ₁ γ * configObs V σ θ₂ γ := by
  obtain ⟨K₁, hK₁, hsupp₁⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ₁
  obtain ⟨K₂, hK₂, hsupp₂⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ₂
  let K : Set X := K₁ ∪ K₂
  have hK : IsCompact K := hK₁.union hK₂
  have hs₁ : ∀ x ∉ K, ∀ α, testPotentialG V.toSpatialTestSeq σ θ₁ x α = 0 :=
    fun x hx α ↦ hsupp₁ x (fun h ↦ hx (Or.inl h)) α
  have hs₂ : ∀ x ∉ K, ∀ α, testPotentialG V.toSpatialTestSeq σ θ₂ x α = 0 :=
    fun x hx α ↦ hsupp₂ x (fun h ↦ hx (Or.inr h)) α
  have hs12 : ∀ x ∉ K, ∀ α, testPotentialG V.toSpatialTestSeq σ (θ₁.star θ₂) x α = 0 :=
    fun x hx α ↦ by rw [testPotentialG_star, hs₁ x hx α, hs₂ x hx α, add_zero]
  have hsum : markedSum γ (testPotentialG V.toSpatialTestSeq σ (θ₁.star θ₂)) =
      markedSum γ (testPotentialG V.toSpatialTestSeq σ θ₁) +
        markedSum γ (testPotentialG V.toSpatialTestSeq σ θ₂) := by
    rw [markedSum_eq_sum_of_support_subset_compact γ hK hs12,
      markedSum_eq_sum_of_support_subset_compact γ hK hs₁,
      markedSum_eq_sum_of_support_subset_compact γ hK hs₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [testPotentialG_star]
  rw [configObs_def, configObs_def, configObs_def, hsum, neg_add, Real.exp_add]

/-- Multiplicativity under configuration superposition: $F^\theta(\hat{\gamma}_1 \cup
\hat{\gamma}_2) = F^\theta(\hat{\gamma}_1) F^\theta(\hat{\gamma}_2)$. -/
theorem configObs_markedUnion (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (γ₁ γ₂ : MarkedConfig V σ) :
    configObs V σ θ (markedUnion γ₁ γ₂) = configObs V σ θ γ₁ * configObs V σ θ γ₂ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  rw [configObs_def, configObs_def, configObs_def,
    markedSum_markedUnion_of_support_subset_compact γ₁ γ₂ hK hsupp, neg_add, Real.exp_add]

/-- Single-particle evaluation $F^\theta(\{(x, \alpha)\}) = 1 + \theta(x, \alpha)$. -/
theorem configObs_markedSingleton (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) :
    configObs V σ θ (markedSingleton V σ x α) =
      1 + testPotentialTheta V.toSpatialTestSeq σ θ x α := by
  rw [configObs_def, markedSum_markedSingleton, one_add_testPotentialTheta]

/-- Insertion identity $F^\theta(\hat{\gamma} \cup (x, \alpha)) =
(1 + \theta(x, \alpha)) F^\theta(\hat{\gamma})$. -/
theorem configObs_markedInsert (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (x : X) (α : ℝ≥0) (γ : MarkedConfig V σ) :
    configObs V σ θ (markedInsert x α γ) =
      (1 + testPotentialTheta V.toSpatialTestSeq σ θ x α) * configObs V σ θ γ := by
  rw [markedInsert_def, configObs_markedUnion, configObs_markedSingleton, mul_comm]

/-- Erasure identity: for $(x, \alpha) \in \hat{\gamma}$,
$F^\theta(\hat{\gamma} \setminus (x, \alpha)) - F^\theta(\hat{\gamma}) =
-\theta(x, \alpha) F^\theta(\hat{\gamma} \setminus (x, \alpha))$. -/
theorem configObs_markedErase (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) {x : X} {α : ℝ≥0} {γ : MarkedConfig V σ}
    (hmem : α ∈ (γ.marks x).ages) :
    configObs V σ θ (markedErase x α γ) - configObs V σ θ γ =
      -testPotentialTheta V.toSpatialTestSeq σ θ x α * configObs V σ θ (markedErase x α γ) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  have hsum := markedSum_markedErase_of_support_subset_compact hmem hK hsupp
  have hγ : configObs V σ θ γ =
      (1 + testPotentialTheta V.toSpatialTestSeq σ θ x α) *
        configObs V σ θ (markedErase x α γ) := by
    rw [configObs_def, configObs_def, one_add_testPotentialTheta, ← Real.exp_add]
    congr 1; linarith
  rw [hγ]; ring

private lemma exp_neg_multiset_sum (m : Multiset ℝ≥0) (g : ℝ≥0 → ℝ) :
    Real.exp (-(m.map g).sum) = (m.map fun α ↦ Real.exp (-g α)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, neg_add, Real.exp_add, ih]

/-- Finite-product representation
$F^\theta(\hat{\gamma}) = \prod_{\hat{x} \in \hat{\gamma}} (1 + \theta(\hat{x}))$
over any compact set supporting `testPotentialG V.toSpatialTestSeq σ θ`. -/
theorem configObs_eq_prod_of_support_subset_compact (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) (θ : TestPotentialIdx) (γ : MarkedConfig V σ) {K : Set X}
    (hK : IsCompact K)
    (hsupp : ∀ x ∉ K, ∀ α, testPotentialG V.toSpatialTestSeq σ θ x α = 0) :
    configObs V σ θ γ = ∏ x ∈ (γ.locallyFinite hK).toFinset,
      ((γ.marks x).ages.map fun α ↦ 1 + testPotentialTheta V.toSpatialTestSeq σ θ x α).prod := by
  rw [configObs_def, markedSum_eq_sum_of_support_subset_compact γ hK hsupp,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [exp_neg_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun α _ ↦ (one_add_testPotentialTheta _ _ _ _ _).symm

end Observables

section ObservableSpaces

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]

/-- Continuity of `configObs V σ θ : MarkedConfig V σ → ℝ`. -/
theorem continuous_configObs (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) : Continuous (configObs V σ θ) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  exact Real.continuous_exp.comp (continuous_markedSum_compactAge V σ
    (continuous_testPotentialG_compactAge V.toSpatialTestSeq σ θ) hK hsupp).neg

/-- `configObs V σ θ` bundled as a bounded continuous function `MarkedConfig V σ →ᵇ ℝ`. -/
def configObsBCF (V : SpatialTestFamily X) (σ : AgeExponentSeq) (θ : TestPotentialIdx) :
    MarkedConfig V σ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (configObs V σ θ)
    (continuous_configObs V σ θ) 1 fun γ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (configObs_pos V σ θ γ)]
      exact configObs_le_one V σ θ γ

/-- Definitional unfolding of `configObsBCF`. -/
theorem configObsBCF_def (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) :
    configObsBCF V σ θ = BoundedContinuousFunction.ofNormedAddCommGroup (configObs V σ θ)
      (continuous_configObs V σ θ) 1 fun γ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (configObs_pos V σ θ γ)]
        exact configObs_le_one V σ θ γ := by rfl

@[simp, grind =] theorem configObsBCF_apply (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    configObsBCF V σ θ γ = configObs V σ θ γ := by rfl

/-- Multiplicativity of `configObsBCF` under star composition. -/
theorem configObsBCF_star (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ₁ θ₂ : TestPotentialIdx) :
    configObsBCF V σ (θ₁.star θ₂) = configObsBCF V σ θ₁ * configObsBCF V σ θ₂ := by
  ext γ; simp [configObs_star]

/-- `configObs V σ θ` bundled as a bounded Borel map `BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
def configObsBorel (V : SpatialTestFamily X) (σ : AgeExponentSeq) (θ : TestPotentialIdx) :
    BoundedBorelMap (MarkedConfig V σ) ℝ :=
  BoundedBorelMap.ofBoundedContinuousFunction (configObsBCF V σ θ)

/-- Definitional unfolding of `configObsBorel`. -/
theorem configObsBorel_def (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) :
    configObsBorel V σ θ = BoundedBorelMap.ofBoundedContinuousFunction (configObsBCF V σ θ) := by
  rfl

@[simp, grind =] theorem configObsBorel_apply (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    configObsBorel V σ θ γ = configObs V σ θ γ := by
  rw [configObsBorel_def, BoundedBorelMap.ofBoundedContinuousFunction_apply, configObsBCF_apply]

/-- The countable family $\mathcal{F}_\Theta = \{F^\theta : \theta \in \Theta\} \subset
C_b(\widehat{\Gamma})$. -/
def configObsFamily (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    Set (MarkedConfig V σ →ᵇ ℝ) :=
  Set.range (configObsBCF V σ)

/-- Definitional unfolding of `configObsFamily`. -/
theorem configObsFamily_def (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    configObsFamily V σ = Set.range (configObsBCF V σ) := by rfl

@[simp, grind =] theorem mem_configObsFamily_iff (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {f : MarkedConfig V σ →ᵇ ℝ} :
    f ∈ configObsFamily V σ ↔ ∃ θ : TestPotentialIdx, configObsBCF V σ θ = f := by rfl

/-- $\mathcal{F}_\Theta$ is closed under pointwise multiplication. -/
theorem configObsFamily_mul_mem (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {f g : MarkedConfig V σ →ᵇ ℝ} (hf : f ∈ configObsFamily V σ)
    (hg : g ∈ configObsFamily V σ) : f * g ∈ configObsFamily V σ := by
  rcases hf with ⟨θ₁, rfl⟩
  rcases hg with ⟨θ₂, rfl⟩
  exact ⟨θ₁.star θ₂, configObsBCF_star V σ θ₁ θ₂⟩

/-- Every observable `configObs V σ θ` is integrable under any finite Borel measure. -/
theorem integrable_configObs (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (μ : Measure (MarkedConfig V σ)) [IsFiniteMeasure μ] :
    Integrable (configObs V σ θ) μ :=
  (configObsBCF V σ θ).integrable μ

end ObservableSpaces

/-! ### Measurability criterion and configuration convolution -/

section Convolution

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]

private lemma measurable_markedConfig_iff {α : Type*} [MeasurableSpace α]
    {V : SpatialTestFamily X} {σ : AgeExponentSeq} {f : α → MarkedConfig V σ} :
    Measurable f ↔ ∀ s k n : ℕ+,
      Measurable fun a ↦ markedSum (f a) (compoundTestG V.toSpatialTestSeq σ s k n) := by
  let Φ : MarkedConfig V σ → (ℕ+ × ℕ+ × ℕ+ → ℝ) :=
    fun γ p ↦ markedSum γ (compoundTestG V.toSpatialTestSeq σ p.1 p.2.1 p.2.2)
  have hΦ_cont : Continuous Φ := continuous_pi fun ⟨s, k, n⟩ ↦ by
    refine continuous_markedSum_compactAge V σ ?_ (V.hasCompactSupport_seq s) ?_
    · simp_rw [compoundTestG_def]
      exact ((V.continuous_seq s).comp continuous_fst).mul
        ((isContAgeDiff_markTestW σ k n).continuous.comp continuous_snd)
    · intro x hx _
      rw [compoundTestG_def,
        show V s x = 0 from by_contra fun h ↦ hx (subset_tsupport (V s) h), zero_mul]
  have hΦ_inj : Function.Injective Φ := fun γ₁ γ₂ h ↦ by
    refine eq_of_dist_eq_zero ?_
    rw [markedConfig_dist_def, markedConfigDist_def]
    have hzero : ∀ p : ℕ+ × ℕ+ × ℕ+, markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ₁ γ₂ = 0 :=
      fun p ↦ by
        have hp : markedSum γ₁ (compoundTestG V.toSpatialTestSeq σ p.1 p.2.1 p.2.2) =
            markedSum γ₂ (compoundTestG V.toSpatialTestSeq σ p.1 p.2.1 p.2.2) :=
          congrFun h p
        rw [markedConfigDistPart_def, hp, sub_self, abs_zero]
    simp [hzero]
  have hΦ_emb : MeasurableEmbedding Φ := hΦ_cont.measurableEmbedding hΦ_inj
  rw [← hΦ_emb.measurable_comp_iff, measurable_pi_iff]
  exact ⟨fun h s k n ↦ h (s, k, n), fun h ⟨s, k, n⟩ ↦ h s k n⟩

/-- Convolution $\mu_1 \star \mu_2$ of measures on $\widehat{\Gamma}$, pushed forward along
$\hat{\gamma}_1 \cup \hat{\gamma}_2$. -/
def configConv {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (μ₁ μ₂ : Measure (MarkedConfig V σ)) : Measure (MarkedConfig V σ) :=
  (μ₁.prod μ₂).map fun p ↦ markedUnion p.1 p.2

/-- Definitional unfolding of `configConv`. -/
theorem configConv_def {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (μ₁ μ₂ : Measure (MarkedConfig V σ)) :
    configConv μ₁ μ₂ = (μ₁.prod μ₂).map fun p ↦ markedUnion p.1 p.2 := by rfl

/-- Convolution of probability measures on $\widehat{\Gamma}$ is a probability measure. -/
instance {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (μ₁ μ₂ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure (configConv μ₁ μ₂) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_markedUnion V σ).measurable.aemeasurable).mpr inferInstance

/-- Convolution of finite measures on $\widehat{\Gamma}$ is a finite measure. -/
instance {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (μ₁ μ₂ : Measure (MarkedConfig V σ)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    IsFiniteMeasure (configConv μ₁ μ₂) := by
  rw [configConv_def]; infer_instance

/-- Convolution of `SFinite` measures on $\widehat{\Gamma}$ is `SFinite`. -/
instance {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (μ₁ μ₂ : Measure (MarkedConfig V σ)) [SFinite μ₁] [SFinite μ₂] :
    SFinite (configConv μ₁ μ₂) := by
  rw [configConv_def]; infer_instance

/-- Commutativity $\mu_1 \star \mu_2 = \mu_2 \star \mu_1$. -/
theorem configConv_comm {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (μ₁ μ₂ : Measure (MarkedConfig V σ)) [SFinite μ₁] [SFinite μ₂] :
    configConv μ₁ μ₂ = configConv μ₂ μ₁ := by
  rw [configConv_def, configConv_def, ← Measure.prod_swap,
    Measure.map_map (continuous_markedUnion V σ).measurable measurable_swap]
  congr 1; funext ⟨γ₁, γ₂⟩; exact markedUnion_comm γ₂ γ₁

/-- Left unit $\delta_\varnothing \star \mu = \mu$. -/
theorem configConv_dirac_empty_left {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (μ : Measure (MarkedConfig V σ)) [SFinite μ] :
    configConv (Measure.dirac ∅) μ = μ := by
  rw [configConv_def, Measure.dirac_prod,
    Measure.map_map (continuous_markedUnion V σ).measurable measurable_prodMk_left]
  simp [Function.comp_def]

/-- Right unit $\mu \star \delta_\varnothing = \mu$. -/
theorem configConv_dirac_empty_right {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (μ : Measure (MarkedConfig V σ)) [SFinite μ] :
    configConv μ (Measure.dirac ∅) = μ := by
  rw [configConv_comm, configConv_dirac_empty_left]

/-- Associativity $(\mu_1 \star \mu_2) \star \mu_3 = \mu_1 \star (\mu_2 \star \mu_3)$. -/
theorem configConv_assoc {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (μ₁ μ₂ μ₃ : Measure (MarkedConfig V σ)) [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] :
    configConv (configConv μ₁ μ₂) μ₃ = configConv μ₁ (configConv μ₂ μ₃) := by
  have hunion : Measurable fun p : MarkedConfig V σ × MarkedConfig V σ ↦ markedUnion p.1 p.2 :=
    (continuous_markedUnion V σ).measurable
  rw [configConv_def, configConv_def, configConv_def, configConv_def]
  have hL : ((μ₁.prod μ₂).map fun p ↦ markedUnion p.1 p.2).prod μ₃ =
      ((μ₁.prod μ₂).prod μ₃).map (Prod.map (fun p ↦ markedUnion p.1 p.2) id) := by
    rw [← Measure.map_prod_map (μ₁.prod μ₂) μ₃ hunion measurable_id, Measure.map_id]
  have hR : μ₁.prod ((μ₂.prod μ₃).map fun p ↦ markedUnion p.1 p.2) =
      (μ₁.prod (μ₂.prod μ₃)).map (Prod.map id fun p ↦ markedUnion p.1 p.2) := by
    rw [← Measure.map_prod_map μ₁ (μ₂.prod μ₃) measurable_id hunion, Measure.map_id]
  rw [hL, hR, Measure.map_map hunion (hunion.prodMap measurable_id),
    Measure.map_map hunion (measurable_id.prodMap hunion),
    ← Measure.prodAssoc_prod (μ := μ₁) (ν := μ₂) (τ := μ₃),
    Measure.map_map (hunion.comp (measurable_id.prodMap hunion))
      MeasurableEquiv.prodAssoc.measurable]
  congr 1; funext ⟨⟨γ₁, γ₂⟩, γ₃⟩; exact markedUnion_assoc γ₁ γ₂ γ₃

/-- Integration formula for configuration convolution. -/
theorem integral_configConv {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    {μ₁ μ₂ : Measure (MarkedConfig V σ)} {F : MarkedConfig V σ → ℝ}
    (hF : AEStronglyMeasurable F (configConv μ₁ μ₂)) :
    ∫ γ, F γ ∂configConv μ₁ μ₂ = ∫ p, F (markedUnion p.1 p.2) ∂(μ₁.prod μ₂) := by
  rw [configConv_def, integral_map (continuous_markedUnion V σ).measurable.aemeasurable hF]

/-- Integration formula for configuration convolution on bounded Borel observables. -/
theorem integral_configConv_boundedBorel {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (μ₁ μ₂ : Measure (MarkedConfig V σ)) (F : BoundedBorelMap (MarkedConfig V σ) ℝ) :
    ∫ γ, F γ ∂configConv μ₁ μ₂ = ∫ p, F (markedUnion p.1 p.2) ∂(μ₁.prod μ₂) :=
  integral_configConv F.measurable.aestronglyMeasurable

/-- Product formula $(\mu_1 \star \mu_2)(F^\theta) = \mu_1(F^\theta)\mu_2(F^\theta)$. -/
theorem integral_configObs_configConv {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (μ₁ μ₂ : Measure (MarkedConfig V σ)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (θ : TestPotentialIdx) :
    ∫ γ, configObs V σ θ γ ∂configConv μ₁ μ₂ =
      (∫ γ, configObs V σ θ γ ∂μ₁) * (∫ γ, configObs V σ θ γ ∂μ₂) := by
  rw [integral_configConv (continuous_configObs V σ θ).measurable.aestronglyMeasurable]
  simp_rw [configObs_markedUnion]
  exact integral_prod_mul (configObs V σ θ) (configObs V σ θ)

end Convolution

/-! ### Poisson configuration measures `π_ϱ` -/

section Poisson

private def poissonExhaustion (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [LocallyCompactSpace X] : CompactExhaustion X :=
  CompactExhaustion.choice X

private def poissonShellSet (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [LocallyCompactSpace X] (n : ℕ) : Set (X × ℝ≥0) :=
  disjointed (fun k ↦ (poissonExhaustion X k : Set X) ×ˢ Set.univ) n

private def poissonShellList (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [LocallyCompactSpace X] (n : ℕ) (ωn : ℕ × (ℕ → X × ℝ≥0)) : Multiset (X × ℝ≥0) :=
  by classical exact ((Finset.range ωn.1).val.map ωn.2).filter (· ∈ poissonShellSet (X := X) n)

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]

private lemma pairwise_disjoint_poissonShellSet :
    Pairwise (Disjoint on poissonShellSet (X := X)) :=
  disjoint_disjointed _

private lemma notMem_poissonShellSet_of_mem_exhaustion {k n : ℕ} (hkn : k < n) {x : X}
    (hx : x ∈ poissonExhaustion X k) (α : ℝ≥0) :
    (x, α) ∉ poissonShellSet (X := X) n := by
  rw [poissonShellSet, disjointed_apply]
  intro hmem
  exact hmem.2 (Finset.le_sup (f := fun j ↦ (poissonExhaustion X j : Set X) ×ˢ Set.univ)
    (Finset.mem_Iio.mpr hkn) ⟨hx, trivial⟩)

variable [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma measurableSet_poissonShellSet (n : ℕ) :
    MeasurableSet (poissonShellSet (X := X) n) :=
  MeasurableSet.disjointed (fun k ↦
    ((poissonExhaustion X).isCompact k).isClosed.measurableSet.prod MeasurableSet.univ) n

private def poissonToMarkedConfig (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (ω : ∀ _ : ℕ, ℕ × (ℕ → X × ℝ≥0)) : MarkedConfig V σ where
  marks x := by
    classical
    exact ⟨∑ n ∈ Finset.range ((poissonExhaustion X).find x + 1),
      ((poissonShellList X n (ω n)).filter (fun p ↦ p.1 = x)).map Prod.snd⟩
  locallyFinite K hK := by
    classical
    obtain ⟨N, hN⟩ := (poissonExhaustion X).exists_superset_of_isCompact hK
    let S : Finset X := (Finset.range (N + 1)).biUnion fun n ↦
      (Finset.range (ω n).1).image fun i ↦ ((ω n).2 i).1
    refine S.finite_toSet.subset fun x ⟨hxK, hne⟩ ↦ ?_
    have hsum_ne : (∑ n ∈ Finset.range ((poissonExhaustion X).find x + 1),
        ((poissonShellList X n (ω n)).filter (fun p ↦ p.1 = x)).map Prod.snd) ≠ 0 := by
      intro h0; exact hne (MarkSpace.ext h0)
    obtain ⟨n, _, hn_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hfilt_ne : (poissonShellList X n (ω n)).filter (fun p ↦ p.1 = x) ≠ 0 := by
      intro h0; exact hn_ne (by simp [h0])
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hfilt_ne
    rw [Multiset.mem_filter, poissonShellList, Multiset.mem_filter, Multiset.mem_map] at hp
    rcases hp with ⟨⟨⟨i, hi, rfl⟩, hpD⟩, hpx⟩
    have hn_le : n ≤ N := by
      by_contra hgt
      have hlt : N < n := Nat.lt_of_not_ge hgt
      have hxN : (ω n).2 i ∈ poissonShellSet (X := X) n := hpD
      rw [← Prod.eta ((ω n).2 i), hpx] at hxN
      exact notMem_poissonShellSet_of_mem_exhaustion hlt (hN hxK) _ hxN
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨i, Finset.mem_val.mp hi, hpx⟩⟩)

private lemma multiset_filter_sum_eq_sum {α : Type*} [DecidableEq α] {K : Set α} {T : Finset α}
    (c : Multiset (α × ℝ≥0)) {g : α → ℝ≥0 → ℝ} (hKT : ∀ p ∈ c, p.1 ∈ K → p.1 ∈ T)
    (hg : ∀ x ∉ K, ∀ β, g x β = 0) :
    ∑ x ∈ T, ((c.filter (fun p ↦ p.1 = x)).map fun p ↦ g p.1 p.2).sum =
      (c.map fun p ↦ g p.1 p.2).sum := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons p c ih =>
    have ih' := ih (fun q hq hqK ↦ hKT q (Multiset.mem_cons_of_mem hq) hqK)
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih']
    by_cases hpT : p.1 ∈ T
    · rw [← Finset.add_sum_erase _ _ hpT, ← Finset.add_sum_erase _ _ hpT]
      have hself : ((Multiset.filter (fun q ↦ q.1 = p.1) (p ::ₘ c)).map
          fun q ↦ g q.1 q.2).sum = g p.1 p.2 +
          ((c.filter (fun q ↦ q.1 = p.1)).map fun q ↦ g q.1 q.2).sum := by
        simp
      have hrest : ∑ x ∈ T.erase p.1,
          ((Multiset.filter (fun q ↦ q.1 = x) (p ::ₘ c)).map fun q ↦ g q.1 q.2).sum =
          ∑ x ∈ T.erase p.1, ((c.filter (fun q ↦ q.1 = x)).map fun q ↦ g q.1 q.2).sum := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : p.1 ≠ x := (Finset.ne_of_mem_erase hx).symm
        simp [hne]
      rw [hself, hrest]; ring
    · have hpK : p.1 ∉ K := fun hK ↦ hpT (hKT p (Multiset.mem_cons_self _ _) hK)
      rw [hg p.1 hpK p.2, zero_add]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : p.1 ≠ x := fun heq ↦ hpT (heq ▸ hx)
      simp [hne]

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma markedSum_poissonToMarkedConfig {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    (ω : ∀ _ : ℕ, ℕ × (ℕ → X × ℝ≥0)) {g : X → ℝ≥0 → ℝ} {K : Set X} (hK : IsCompact K)
    (hg : ∀ x ∉ K, ∀ α, g x α = 0) {N : ℕ} (hKN : K ⊆ poissonExhaustion X N) :
    markedSum (poissonToMarkedConfig V σ ω) g = ∑ n ∈ Finset.range (N + 1),
      ∑ i ∈ Finset.range (ω n).1,
        (poissonShellSet (X := X) n).indicator (fun p : X × ℝ≥0 ↦ g p.1 p.2) ((ω n).2 i) := by
  classical
  let γ := poissonToMarkedConfig V σ ω
  let T : Finset X := (γ.locallyFinite hK).toFinset
  rw [markedSum_eq_sum_of_support_subset_compact γ hK hg]
  have hloc : ∀ x ∈ T, (γ.marks x).ages =
      ∑ n ∈ Finset.range (N + 1),
        ((poissonShellList X n (ω n)).filter (fun p ↦ p.1 = x)).map Prod.snd := fun x hx ↦ by
    have hxK : x ∈ K := ((Set.Finite.mem_toFinset _).mp hx).1
    let M : ℕ := max ((poissonExhaustion X).find x) N
    have h_ext : ∀ (A : ℕ), A ≤ M → (∀ n ≥ A + 1,
        ((poissonShellList X n (ω n)).filter (fun p ↦ p.1 = x)).map Prod.snd = 0) →
        ∑ n ∈ Finset.range (A + 1),
          ((poissonShellList X n (ω n)).filter (fun p ↦ p.1 = x)).map Prod.snd =
        ∑ n ∈ Finset.range (M + 1),
          ((poissonShellList X n (ω n)).filter (fun p ↦ p.1 = x)).map Prod.snd :=
      fun A hAM_le hzero ↦ by
        have hAM : A + 1 ≤ M + 1 := Nat.succ_le_succ hAM_le
        rw [← Finset.sum_subset (Finset.range_mono hAM)]
        intro n hn hnA
        rw [Finset.mem_range, not_lt] at hnA
        exact hzero n hnA
    have hzero_find : ∀ n ≥ (poissonExhaustion X).find x + 1,
        ((poissonShellList X n (ω n)).filter (fun p ↦ p.1 = x)).map Prod.snd = 0 :=
      fun n hn ↦ by
        rw [Multiset.map_eq_zero, Multiset.filter_eq_nil]
        intro p hp hp1
        rw [poissonShellList, Multiset.mem_filter] at hp
        have hp' : (x, p.2) ∈ poissonShellSet (X := X) n := by
          simpa [← hp1, Prod.mk.eta] using hp.2
        exact notMem_poissonShellSet_of_mem_exhaustion (Nat.lt_of_succ_le hn)
          ((poissonExhaustion X).mem_find x) p.2 hp'
    have hzero_N : ∀ n ≥ N + 1,
        ((poissonShellList X n (ω n)).filter (fun p ↦ p.1 = x)).map Prod.snd = 0 :=
      fun n hn ↦ by
        rw [Multiset.map_eq_zero, Multiset.filter_eq_nil]
        intro p hp hp1
        rw [poissonShellList, Multiset.mem_filter] at hp
        have hp' : (x, p.2) ∈ poissonShellSet (X := X) n := by
          simpa [← hp1, Prod.mk.eta] using hp.2
        exact notMem_poissonShellSet_of_mem_exhaustion (Nat.lt_of_succ_le hn)
          (hKN hxK) p.2 hp'
    change ∑ n ∈ Finset.range ((poissonExhaustion X).find x + 1), _ = _
    exact (h_ext _ (le_max_left _ _) hzero_find).trans
      (h_ext _ (le_max_right _ _) hzero_N).symm
  have h1 : ∑ x ∈ T, ((γ.marks x).ages.map (g x)).sum =
      ∑ x ∈ T, ∑ n ∈ Finset.range (N + 1),
        (((poissonShellList X n (ω n)).filter (fun p ↦ p.1 = x)).map
          fun p ↦ g p.1 p.2).sum := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hloc x hx, ← Multiset.mapAddMonoidHom_apply (g x), map_sum, Multiset.sum_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Multiset.mapAddMonoidHom_apply, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    rw [Multiset.mem_filter] at hp
    simp [hp.2]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hKT : ∀ p ∈ poissonShellList X n (ω n), p.1 ∈ K → p.1 ∈ T := fun p hp hpK ↦ by
    have hp_mem : p ∈ poissonShellList X n (ω n) := hp
    rw [Set.Finite.mem_toFinset]; refine ⟨hpK, fun h0 ↦ ?_⟩
    rw [poissonShellList, Multiset.mem_filter] at hp
    have hn_le : n ≤ (poissonExhaustion X).find p.1 := by
      by_contra hgt
      have hp' : (p.1, p.2) ∈ poissonShellSet (X := X) n := by simpa using hp.2
      exact notMem_poissonShellSet_of_mem_exhaustion (Nat.lt_of_not_ge hgt)
        ((poissonExhaustion X).mem_find p.1) p.2 hp'
    have hmem : p.2 ∈ (γ.marks p.1).ages := by
      change p.2 ∈ ∑ m ∈ Finset.range ((poissonExhaustion X).find p.1 + 1), _
      rw [Multiset.mem_sum]
      refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le), Multiset.mem_map.mpr ?_⟩
      exact ⟨p, Multiset.mem_filter.mpr ⟨hp_mem, rfl⟩, rfl⟩
    rw [h0] at hmem; simp at hmem
  rw [multiset_filter_sum_eq_sum (poissonShellList X n (ω n)) hKT hg, poissonShellList,
    Multiset.filter_map, Multiset.map_map, ← Finset.filter_val]
  change (∑ i ∈ (Finset.range (ω n).1).filter (fun i ↦ (ω n).2 i ∈ poissonShellSet (X := X) n),
    g ((ω n).2 i).1 ((ω n).2 i).2) = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.indicator_apply]

private lemma measurable_poissonToMarkedConfig (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    Measurable (poissonToMarkedConfig V σ) := by
  rw [measurable_markedConfig_iff]
  intro s k n
  obtain ⟨N, hN⟩ := (poissonExhaustion X).exists_superset_of_isCompact (V.hasCompactSupport_seq s)
  have hsupp : ∀ x ∉ tsupport (V s), ∀ α : ℝ≥0,
      compoundTestG V.toSpatialTestSeq σ s k n x α = 0 := fun x hx _ ↦ by
    rw [compoundTestG_def,
      show V s x = 0 from by_contra fun h ↦ hx (subset_tsupport (V s) h), zero_mul]
  rw [show (fun ω ↦ markedSum (poissonToMarkedConfig V σ ω)
      (compoundTestG V.toSpatialTestSeq σ s k n)) =
      fun ω ↦ ∑ m ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (ω m).1,
        (poissonShellSet (X := X) m).indicator
          (fun p : X × ℝ≥0 ↦ compoundTestG V.toSpatialTestSeq σ s k n p.1 p.2)
          ((ω m).2 i) from
    funext fun ω ↦ markedSum_poissonToMarkedConfig ω (V.hasCompactSupport_seq s) hsupp hN]
  refine Finset.measurable_sum _ fun m _ ↦ ?_
  have hg_meas : Measurable fun p : X × ℝ≥0 ↦
      compoundTestG V.toSpatialTestSeq σ s k n p.1 p.2 := by
    simp_rw [compoundTestG_def]
    exact ((V.continuous_seq s).measurable.comp measurable_fst).mul
      (((isContAgeDiff_markTestW σ k n).continuous.comp
        continuous_ofNNReal_compactAge).measurable.comp measurable_snd)
  have hfm : Measurable fun p : X × ℝ≥0 ↦
      (poissonShellSet (X := X) m).indicator
        (fun p : X × ℝ≥0 ↦ compoundTestG V.toSpatialTestSeq σ s k n p.1 p.2) p :=
    hg_meas.indicator (measurableSet_poissonShellSet m)
  let F : ℕ × (ℕ → X × ℝ≥0) → ℝ := fun q ↦
    ∑ i ∈ Finset.range q.1,
      (poissonShellSet (X := X) m).indicator
        (fun p : X × ℝ≥0 ↦ compoundTestG V.toSpatialTestSeq σ s k n p.1 p.2) (q.2 i)
  have hF : Measurable F := measurable_from_prod_countable_right fun K ↦
    Finset.measurable_sum (Finset.range K) fun i _ ↦ hfm.comp (measurable_pi_apply i)
  exact hF.comp (measurable_pi_apply m)

private def poissonShellQ (ρ : Measure (X × ℝ≥0)) (hX : Nonempty X) (n : ℕ) :
    Measure (X × ℝ≥0) := by
  classical
  exact if ρ (poissonShellSet (X := X) n) = 0 ∨ ρ (poissonShellSet (X := X) n) = ⊤ then
    Measure.dirac (hX.some, 0)
  else
    (ρ (poissonShellSet (X := X) n))⁻¹ • ρ.restrict (poissonShellSet (X := X) n)

omit [OpensMeasurableSpace X] in
private lemma isProbabilityMeasure_poissonShellQ (ρ : Measure (X × ℝ≥0)) (hX : Nonempty X)
    (n : ℕ) : IsProbabilityMeasure (poissonShellQ ρ hX n) := by
  dsimp only [poissonShellQ]
  split_ifs with h
  · infer_instance
  · push Not at h
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, ENNReal.inv_mul_cancel h.1 h.2]

private def poissonShellLaw (ρ : Measure (X × ℝ≥0)) (hX : Nonempty X) (n : ℕ) :
    Measure (ℕ × (ℕ → X × ℝ≥0)) :=
  (poissonMeasure (ρ (poissonShellSet (X := X) n)).toNNReal).prod
    (Measure.infinitePi fun _ ↦ poissonShellQ ρ hX n)

omit [OpensMeasurableSpace X] in
private lemma isProbabilityMeasure_poissonShellLaw (ρ : Measure (X × ℝ≥0)) (hX : Nonempty X)
    (n : ℕ) : IsProbabilityMeasure (poissonShellLaw ρ hX n) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (poissonShellQ ρ hX n) :=
    fun _ ↦ isProbabilityMeasure_poissonShellQ ρ hX n
  dsimp only [poissonShellLaw]
  infer_instance

/-- Poisson marked configuration measure $\pi_\varrho$ with intensity measure `ρ`. -/
def poissonMarkedConfig (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (ρ : Measure (X × ℝ≥0)) : Measure (MarkedConfig V σ) := by
  classical
  exact if _hρ : ∀ K : Set X, IsCompact K → ρ (K ×ˢ Set.univ) < ⊤ then
    if hX : Nonempty X then
      (Measure.infinitePi (poissonShellLaw ρ hX)).map (poissonToMarkedConfig V σ)
    else Measure.dirac ∅
  else 0

omit [OpensMeasurableSpace X] in
private lemma poissonMarkedConfig_def (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (ρ : Measure (X × ℝ≥0)) :
    poissonMarkedConfig V σ ρ = by
      classical
      exact if _hρ : ∀ K : Set X, IsCompact K → ρ (K ×ˢ Set.univ) < ⊤ then
        if hX : Nonempty X then
          (Measure.infinitePi (poissonShellLaw ρ hX)).map (poissonToMarkedConfig V σ)
        else Measure.dirac ∅
      else 0 := by rfl

/-- When `ρ` is finite on compact spatial strips, `poissonMarkedConfig V σ ρ` is a probability
measure. -/
theorem isProbabilityMeasure_poissonMarkedConfig (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {ρ : Measure (X × ℝ≥0)}
    (hρ : ∀ K : Set X, IsCompact K → ρ (K ×ˢ Set.univ) < ⊤) :
    IsProbabilityMeasure (poissonMarkedConfig V σ ρ) := by
  rw [poissonMarkedConfig_def, dite_eq_left hρ]
  split_ifs with hX
  · have : ∀ n, IsProbabilityMeasure (poissonShellLaw ρ hX n) :=
      isProbabilityMeasure_poissonShellLaw ρ hX
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_poissonToMarkedConfig V σ).aemeasurable).mpr inferInstance
  · infer_instance

omit [LocallyCompactSpace X] in
/-- Integrability of `p ↦ exp (-g p.1 p.2) - 1` against any intensity measure `ρ` finite on
compact spatial strips, for nonnegative measurable `g` with compact spatial support. -/
theorem integrable_exp_neg_sub_one_prod {g : X → ℝ≥0 → ℝ}
    (hg_meas : Measurable (Function.uncurry g)) (hg_nn : ∀ x α, 0 ≤ g x α)
    {K : Set X} (hK : IsCompact K) (hg_supp : ∀ x ∉ K, ∀ α, g x α = 0)
    {ρ : Measure (X × ℝ≥0)} (hρ : ∀ K : Set X, IsCompact K → ρ (K ×ˢ Set.univ) < ⊤) :
    Integrable (fun p : X × ℝ≥0 ↦ Real.exp (-g p.1 p.2) - 1) ρ := by
  have hKU : MeasurableSet (K ×ˢ (Set.univ : Set ℝ≥0)) :=
    hK.isClosed.measurableSet.prod MeasurableSet.univ
  have : IsFiniteMeasure (ρ.restrict (K ×ˢ Set.univ)) := ⟨by simpa using hρ K hK⟩
  have hθ_meas : Measurable fun p : X × ℝ≥0 ↦ Real.exp (-g p.1 p.2) - 1 :=
    (Real.continuous_exp.measurable.comp hg_meas.neg).sub measurable_const
  have h_ind_eq : (K ×ˢ (Set.univ : Set ℝ≥0)).indicator
      (fun p : X × ℝ≥0 ↦ Real.exp (-g p.1 p.2) - 1) =
      fun p : X × ℝ≥0 ↦ Real.exp (-g p.1 p.2) - 1 := by
    ext p; by_cases hp : p ∈ K ×ˢ (Set.univ : Set ℝ≥0)
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, hg_supp p.1 (fun h ↦ hp ⟨h, trivial⟩) p.2,
        neg_zero, Real.exp_zero, sub_self]
  rw [← h_ind_eq, integrable_indicator_iff hKU]
  refine Integrable.of_bound hθ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hpos : 0 < Real.exp (-g p.1 p.2) := Real.exp_pos _
  have hle : Real.exp (-g p.1 p.2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg_nn p.1 p.2))
  exact ⟨by linarith, by linarith⟩

omit [PolishSpace X] [LocallyCompactSpace X] in
private lemma measurable_testPotentialG_prod (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) :
    Measurable fun p : X × ℝ≥0 ↦ testPotentialG V.toSpatialTestSeq σ θ p.1 p.2 := by
  have hterm : ∀ q : ℕ+ × ℕ+ × ℕ+,
      Measurable fun p : X × ℝ≥0 ↦
        compoundTestG V.toSpatialTestSeq σ q.1 q.2.1 q.2.2 p.1 p.2 := fun q ↦ by
    simp_rw [compoundTestG_def]
    exact ((V.continuous_seq q.1).measurable.comp measurable_fst).mul
      (((isContAgeDiff_markTestW σ q.2.1 q.2.2).continuous.comp
        continuous_ofNNReal_compactAge).measurable.comp measurable_snd)
  rw [show (fun p : X × ℝ≥0 ↦ testPotentialG V.toSpatialTestSeq σ θ p.1 p.2) =
      fun p ↦ (θ.terms.map fun q ↦
        compoundTestG V.toSpatialTestSeq σ q.1 q.2.1 q.2.2 p.1 p.2).sum from
    funext fun p ↦ testPotentialG_def V.toSpatialTestSeq σ θ p.1 p.2]
  induction θ.terms using Multiset.induction_on with
  | empty => simp [measurable_const]
  | cons q m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hterm q).add ih

omit [LocallyCompactSpace X] in
/-- Integrability of `testPotentialTheta` on `X × ℝ≥0` against any intensity measure `ρ`
finite on compact spatial strips. -/
theorem integrable_testPotentialTheta_prod (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) {ρ : Measure (X × ℝ≥0)}
    (hρ : ∀ K : Set X, IsCompact K → ρ (K ×ˢ Set.univ) < ⊤) :
    Integrable (fun p : X × ℝ≥0 ↦ testPotentialTheta V.toSpatialTestSeq σ θ p.1 p.2) ρ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  simpa only [testPotentialTheta_def] using integrable_exp_neg_sub_one_prod
    (measurable_testPotentialG_prod V σ θ) (testPotentialG_nonneg V.toSpatialTestSeq σ θ)
    hK hsupp hρ

private lemma integral_exp_neg_markedSum_poissonMarkedConfig_aux (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {g : X → ℝ≥0 → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_gamma : Measurable fun γ : MarkedConfig V σ ↦ markedSum γ g)
    (hg_nn : ∀ x α, 0 ≤ g x α) {K : Set X} (hK : IsCompact K)
    (hg_supp : ∀ x ∉ K, ∀ α, g x α = 0) {ρ : Measure (X × ℝ≥0)}
    (hρ : ∀ K : Set X, IsCompact K → ρ (K ×ˢ Set.univ) < ⊤) :
    ∫ γ, Real.exp (-markedSum γ g) ∂poissonMarkedConfig V σ ρ =
      Real.exp (∫ p : X × ℝ≥0, (Real.exp (-g p.1 p.2) - 1) ∂ρ) := by
  have hint_θ := integrable_exp_neg_sub_one_prod hg_meas hg_nn hK hg_supp hρ
  rw [poissonMarkedConfig_def, dite_eq_left hρ]
  split_ifs with hX
  · have : ∀ n, IsProbabilityMeasure (poissonShellLaw ρ hX n) :=
      isProbabilityMeasure_poissonShellLaw ρ hX
    have : ∀ n, IsProbabilityMeasure (poissonShellQ ρ hX n) :=
      isProbabilityMeasure_poissonShellQ ρ hX
    obtain ⟨N, hN⟩ := (poissonExhaustion X).exists_superset_of_isCompact hK
    have hsupp_θ : ∀ x ∉ K, ∀ α, Real.exp (-g x α) - 1 = 0 := fun x hx α ↦ by
      rw [hg_supp x hx α, neg_zero, Real.exp_zero, sub_self]
    have hg_meas' : Measurable fun γ : MarkedConfig V σ ↦ Real.exp (-markedSum γ g) :=
      Real.continuous_exp.measurable.comp hg_gamma.neg
    rw [integral_map (measurable_poissonToMarkedConfig V σ).aemeasurable
      hg_meas'.aestronglyMeasurable]
    let Sfn : ℕ → ℕ × (ℕ → X × ℝ≥0) → ℝ := fun n ωn ↦
      Real.exp (-∑ i ∈ Finset.range ωn.1,
        (poissonShellSet (X := X) n).indicator (fun p : X × ℝ≥0 ↦ g p.1 p.2) (ωn.2 i))
    have hSfn_eq : ∀ ω : ∀ _ : ℕ, ℕ × (ℕ → X × ℝ≥0),
        Real.exp (-markedSum (poissonToMarkedConfig V σ ω) g) =
          ∏ n ∈ Finset.range (N + 1), Sfn n (ω n) := fun ω ↦ by
      rw [markedSum_poissonToMarkedConfig ω hK hg_supp hN, ← Finset.sum_neg_distrib,
        Real.exp_sum]
    simp_rw [hSfn_eq]
    have hSfn_meas : ∀ n : ℕ, Measurable (Sfn n) := fun n ↦ by
      refine Real.continuous_exp.measurable.comp (Measurable.neg ?_)
      have hm : Measurable fun p : X × ℝ≥0 ↦
          (poissonShellSet (X := X) n).indicator (fun p : X × ℝ≥0 ↦ g p.1 p.2) p :=
        hg_meas.indicator (measurableSet_poissonShellSet n)
      exact measurable_from_prod_countable_right fun k ↦
        Finset.measurable_sum (Finset.range k) fun i _ ↦ hm.comp (measurable_pi_apply i)
    have hind := iIndepFun_infinitePi (P := poissonShellLaw ρ hX) hSfn_meas
    have hind_fin : iIndepFun (fun (n : Fin (N + 1)) (ω : ∀ _ : ℕ, ℕ × (ℕ → X × ℝ≥0)) ↦
        Sfn n (ω n)) (Measure.infinitePi (poissonShellLaw ρ hX)) :=
      hind.precomp Fin.val_injective
    have hprod_indep : (∫ ω, ∏ n ∈ Finset.range (N + 1), Sfn n (ω n)
        ∂Measure.infinitePi (poissonShellLaw ρ hX)) =
        ∏ n ∈ Finset.range (N + 1),
          ∫ ωn, Sfn n ωn ∂poissonShellLaw ρ hX n := by
      have h_fin_eq : (fun ω : ∀ _ : ℕ, ℕ × (ℕ → X × ℝ≥0) ↦
            ∏ n ∈ Finset.range (N + 1), Sfn n (ω n)) =
          fun ω ↦ ∏ n : Fin (N + 1), Sfn n (ω n) :=
        funext fun ω ↦ (Fin.prod_univ_eq_prod_range (fun n ↦ Sfn n (ω n)) (N + 1)).symm
      have hint_prod := hind_fin.integral_fun_prod_eq_prod_integral
        fun n ↦ ((hSfn_meas n).comp (measurable_pi_apply (n : ℕ))).aestronglyMeasurable
      rw [h_fin_eq, hint_prod,
        Fin.prod_univ_eq_prod_range (fun n ↦ ∫ ω, Sfn n (ω n)
          ∂Measure.infinitePi (poissonShellLaw ρ hX)) (N + 1)]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [← (measurePreserving_eval_infinitePi (poissonShellLaw ρ hX) n).map_eq,
        integral_map (measurable_pi_apply n).aemeasurable (hSfn_meas n).aestronglyMeasurable]
    rw [hprod_indep]
    have hshell : ∀ n : ℕ, (∫ ωn, Sfn n ωn ∂poissonShellLaw ρ hX n) =
        Real.exp (∫ p, (poissonShellSet (X := X) n).indicator
          (fun p : X × ℝ≥0 ↦ Real.exp (-g p.1 p.2) - 1) p ∂ρ) :=
      fun n ↦ by
        let h_n : X × ℝ≥0 → ℝ :=
          (poissonShellSet (X := X) n).indicator (fun p : X × ℝ≥0 ↦ g p.1 p.2)
        have hh_meas : Measurable h_n := hg_meas.indicator (measurableSet_poissonShellSet n)
        have hexp_h_meas : Measurable fun p : X × ℝ≥0 ↦ Real.exp (-h_n p) :=
          Real.continuous_exp.measurable.comp hh_meas.neg
        have hSfn_bd : Integrable (Sfn n) (poissonShellLaw ρ hX n) :=
          Integrable.of_bound (hSfn_meas n).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun ωn ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
              exact Finset.sum_nonneg fun i _ ↦
                Set.indicator_nonneg (fun _ _ ↦ hg_nn _ _) _)
        rw [poissonShellLaw, integral_prod _ hSfn_bd]
        have h_inner : ∀ k : ℕ,
            (∫ x : ℕ → X × ℝ≥0, Sfn n (k, x) ∂Measure.infinitePi fun _ ↦ poissonShellQ ρ hX n) =
              (∫ p, Real.exp (-h_n p) ∂poissonShellQ ρ hX n) ^ k := fun k ↦ by
          have hk_eq : (fun x : ℕ → X × ℝ≥0 ↦ Sfn n (k, x)) =
              fun x ↦ ∏ i ∈ Finset.range k, Real.exp (-h_n (x i)) := by
            ext x; simp [Sfn, h_n, ← Finset.sum_neg_distrib, Real.exp_sum]
          rw [hk_eq]
          have hind_x := iIndepFun_infinitePi
            (P := fun _ : ℕ ↦ poissonShellQ ρ hX n) (fun _ ↦ hexp_h_meas)
          have hind_xf := hind_x.precomp (Fin.val_injective (n := k))
          have hpx := hind_xf.integral_fun_prod_eq_prod_integral
            fun i ↦ (hexp_h_meas.comp (measurable_pi_apply (i : ℕ))).aestronglyMeasurable
          have h_fin_x : (fun x : ℕ → X × ℝ≥0 ↦
                ∏ i ∈ Finset.range k, Real.exp (-h_n (x i))) =
              fun x ↦ ∏ i : Fin k, Real.exp (-h_n (x i)) :=
            funext fun x ↦ (Fin.prod_univ_eq_prod_range (fun i ↦ Real.exp (-h_n (x i))) k).symm
          rw [h_fin_x, hpx]
          have hconst : ∀ i : Fin k, (∫ x : ℕ → X × ℝ≥0, Real.exp (-h_n (x (i : ℕ)))
                ∂Measure.infinitePi fun _ ↦ poissonShellQ ρ hX n) =
              ∫ p, Real.exp (-h_n p) ∂poissonShellQ ρ hX n := fun i ↦ by
            have hmp := measurePreserving_eval_infinitePi
              (fun _ : ℕ ↦ poissonShellQ ρ hX n) (i : ℕ)
            conv_rhs =>
              rw [← hmp.map_eq, integral_map (measurable_pi_apply (i : ℕ)).aemeasurable
                hexp_h_meas.aestronglyMeasurable]
          simp_rw [hconst, Finset.prod_const, Finset.card_fin]
        simp_rw [h_inner]
        let r : ℝ≥0 := (ρ (poissonShellSet (X := X) n)).toNNReal
        let z : ℝ := ∫ p, Real.exp (-h_n p) ∂poissonShellQ ρ hX n
        have hpgf : ∫ k : ℕ, z ^ k ∂poissonMeasure r = Real.exp ((r : ℝ) * (z - 1)) := by
          simpa only [id_eq] using
            (TauCeti.Probability.pgf_def id (poissonMeasure r) z).symm.trans
              (TauCeti.Probability.pgf_poissonMeasure r z)
        rw [hpgf]
        congr 1
        have hρ_lt : ρ (poissonShellSet (X := X) n) < ⊤ :=
          (measure_mono (disjointed_subset _ n)).trans_lt (hρ _ ((poissonExhaustion X).isCompact n))
        have hz_sub : z - 1 = ∫ p, (poissonShellSet (X := X) n).indicator
            (fun p : X × ℝ≥0 ↦ Real.exp (-g p.1 p.2) - 1) p
            ∂poissonShellQ ρ hX n := by
          have hint_eh : Integrable (fun p ↦ Real.exp (-h_n p)) (poissonShellQ ρ hX n) :=
            Integrable.of_bound hexp_h_meas.aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun p ↦ by
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
                exact Set.indicator_nonneg (fun _ _ ↦ hg_nn _ _) _)
          conv_lhs =>
            dsimp only [z]
            rw [show (1 : ℝ) = ∫ _, (1 : ℝ) ∂poissonShellQ ρ hX n by simp,
              ← integral_sub hint_eh (integrable_const 1)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          dsimp [h_n]
          by_cases hp : p ∈ poissonShellSet (X := X) n
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]; simp
        rw [hz_sub]
        by_cases hρ0 : ρ (poissonShellSet (X := X) n) = 0
        · have hr0 : (r : ℝ) = 0 := by simp [r, hρ0]
          rw [hr0, zero_mul]
          have hres0 : ρ.restrict (poissonShellSet (X := X) n) = 0 := by
            rw [Measure.restrict_eq_zero]; exact hρ0
          rw [integral_indicator (measurableSet_poissonShellSet n), hres0, integral_zero_measure]
        · have hQ_eq : poissonShellQ ρ hX n =
              (ρ (poissonShellSet (X := X) n))⁻¹ • ρ.restrict (poissonShellSet (X := X) n) := by
            dsimp [poissonShellQ]; rw [ite_eq_right (not_or.mpr ⟨hρ0, hρ_lt.ne⟩)]
          rw [hQ_eq, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
            show (r : ℝ) = (ρ (poissonShellSet (X := X) n)).toReal from
              ENNReal.coe_toNNReal_eq_toReal _,
            ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hρ0, hρ_lt.ne⟩), one_mul]
          simp_rw [integral_indicator (measurableSet_poissonShellSet n)]
          rw [Measure.restrict_restrict (measurableSet_poissonShellSet n), Set.inter_self]
    simp_rw [hshell, ← Real.exp_sum]
    congr 1
    have hint_ind : ∀ n : ℕ, Integrable ((poissonShellSet (X := X) n).indicator
        (fun p : X × ℝ≥0 ↦ Real.exp (-g p.1 p.2) - 1)) ρ := fun n ↦
      hint_θ.indicator (measurableSet_poissonShellSet n)
    rw [← integral_finsetSum _ fun n _ ↦ hint_ind n]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    have hdisj : Pairwise (Disjoint on fun n ↦ poissonShellSet (X := X) n) :=
      pairwise_disjoint_poissonShellSet
    dsimp only
    rw [← Finset.indicator_biUnion_apply (Finset.range (N + 1)) (poissonShellSet (X := X))
      (fun _ _ _ _ h ↦ hdisj h)]
    have hbiU : (⋃ n ∈ Finset.range (N + 1), poissonShellSet (X := X) n) =
        ⋃ n ∈ Finset.range (N + 1), (poissonExhaustion X n : Set X) ×ˢ Set.univ := by
      ext q; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, poissonShellSet]
      constructor
      · rintro ⟨n, hn, hq⟩; exact ⟨n, hn, disjointed_subset _ n hq⟩
      · rintro ⟨n, hn, hq⟩
        classical
        have hex : ∃ j : ℕ, q ∈ (poissonExhaustion X j : Set X) ×ˢ Set.univ := ⟨n, hq⟩
        let m := Nat.find hex
        have hm_le : m ≤ n := Nat.find_min' hex hq
        refine ⟨m, lt_of_le_of_lt hm_le hn, ?_⟩
        rw [disjointed_apply]
        refine ⟨Nat.find_spec hex, fun hsup ↦ ?_⟩
        have hsub : (Finset.Iio m).sup
              (fun k ↦ (poissonExhaustion X k : Set X) ×ˢ (Set.univ : Set ℝ≥0)) ⊆
            ⋃ k ∈ Finset.Iio m, (poissonExhaustion X k : Set X) ×ˢ (Set.univ : Set ℝ≥0) := by
          refine Finset.sup_le fun k hk x hx ↦ ?_
          exact Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩
        obtain ⟨k, hk, hqk⟩ := Set.mem_iUnion₂.mp (hsub hsup)
        exact Nat.find_min hex (Finset.mem_Iio.mp hk) hqk
    by_cases hpK : p.1 ∈ K
    · rw [Set.indicator_of_mem]
      rw [hbiU]; exact Set.mem_iUnion₂.mpr ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N),
        ⟨hN hpK, trivial⟩⟩
    · rw [hsupp_θ p.1 hpK p.2]
      by_cases hmem : p ∈ ⋃ n ∈ Finset.range (N + 1), poissonShellSet (X := X) n
      · rw [Set.indicator_of_mem hmem, hsupp_θ p.1 hpK p.2]
      · exact Set.indicator_of_notMem hmem _
  · have : IsEmpty X := not_nonempty_iff.mp hX
    rw [Measure.eq_zero_of_isEmpty ρ]
    simp

/-- General Laplace functional formula for the Poisson measure $\pi_\varrho$: for any nonnegative
measurable potential `g` with compact spatial support,
$\pi_\varrho(\exp(-\sum g)) = \exp(\int (e^{-g} - 1)\, d\varrho)$. -/
theorem integral_exp_neg_markedSum_poissonMarkedConfig [BorelSpace X] (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {g : X → ℝ≥0 → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_nn : ∀ x α, 0 ≤ g x α) {K : Set X} (hK : IsCompact K)
    (hg_supp : ∀ x ∉ K, ∀ α, g x α = 0) {ρ : Measure (X × ℝ≥0)}
    (hρ : ∀ K : Set X, IsCompact K → ρ (K ×ˢ Set.univ) < ⊤) :
    ∫ γ, Real.exp (-markedSum γ g) ∂poissonMarkedConfig V σ ρ =
      Real.exp (∫ p : X × ℝ≥0, (Real.exp (-g p.1 p.2) - 1) ∂ρ) :=
  integral_exp_neg_markedSum_poissonMarkedConfig_aux V σ hg_meas
    (measurable_markedSum V σ hg_meas hK hg_supp) hg_nn hK hg_supp hρ

/-- Laplace functional formula for the Poisson measure $\pi_\varrho(F^\theta) =
\exp(\int \theta\, d\varrho)$. -/
theorem integral_configObs_poissonMarkedConfig (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) {ρ : Measure (X × ℝ≥0)}
    (hρ : ∀ K : Set X, IsCompact K → ρ (K ×ˢ Set.univ) < ⊤) :
    ∫ γ, configObs V σ θ γ ∂poissonMarkedConfig V σ ρ =
      Real.exp (∫ p : X × ℝ≥0, testPotentialTheta V.toSpatialTestSeq σ θ p.1 p.2 ∂ρ) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  have hL : (fun γ ↦ configObs V σ θ γ) =
      fun γ ↦ Real.exp (-markedSum γ (testPotentialG V.toSpatialTestSeq σ θ)) :=
    funext (configObs_def V σ θ)
  have hR : (fun p : X × ℝ≥0 ↦ testPotentialTheta V.toSpatialTestSeq σ θ p.1 p.2) =
      fun p ↦ Real.exp (-testPotentialG V.toSpatialTestSeq σ θ p.1 p.2) - 1 :=
    funext fun p ↦ testPotentialTheta_def V.toSpatialTestSeq σ θ p.1 p.2
  have hgamma : Measurable fun γ : MarkedConfig V σ ↦
      markedSum γ (testPotentialG V.toSpatialTestSeq σ θ) :=
    (continuous_markedSum_compactAge V σ
      (continuous_testPotentialG_compactAge V.toSpatialTestSeq σ θ) hK hsupp).measurable
  rw [hL, hR]
  exact integral_exp_neg_markedSum_poissonMarkedConfig_aux V σ
    (measurable_testPotentialG_prod V σ θ) hgamma
    (testPotentialG_nonneg V.toSpatialTestSeq σ θ) hK hsupp hρ

omit [OpensMeasurableSpace X] in
/-- Zero intensity produces the Dirac mass at the empty configuration:
`poissonMarkedConfig V σ 0 = Measure.dirac ∅`. -/
theorem poissonMarkedConfig_zero (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    poissonMarkedConfig V σ (0 : Measure (X × ℝ≥0)) = Measure.dirac ∅ := by
  have h0 : ∀ K : Set X, IsCompact K → (0 : Measure (X × ℝ≥0)) (K ×ˢ Set.univ) < ⊤ :=
    fun _ _ ↦ by simp
  rw [poissonMarkedConfig_def, dite_eq_left h0]
  split_ifs with hX
  · have : ∀ n, IsProbabilityMeasure (poissonShellLaw 0 hX n) :=
      isProbabilityMeasure_poissonShellLaw 0 hX
    have hae_coord : ∀ n : ℕ, ∀ᵐ ω ∂Measure.infinitePi (poissonShellLaw 0 hX), (ω n).1 = 0 :=
      fun n ↦ by
        have hmp := measurePreserving_eval_infinitePi (poissonShellLaw 0 hX) n
        have : ∀ m : ℕ, IsProbabilityMeasure (poissonShellQ 0 hX n) :=
          fun _ ↦ isProbabilityMeasure_poissonShellQ 0 hX n
        have hf : Measure.map Prod.fst (poissonShellLaw 0 hX n) = Measure.dirac 0 := by
          dsimp [poissonShellLaw]
          rw [Measure.map_fst_prod]
          simp [TauCeti.Probability.poissonMeasure_zero]
        have hae : ∀ᵐ k : ℕ ∂Measure.map Prod.fst (poissonShellLaw 0 hX n), k = 0 := by
          rw [hf]; simp
        have hae_n : ∀ᵐ p : ℕ × (ℕ → X × ℝ≥0) ∂poissonShellLaw 0 hX n, p.1 = 0 :=
          ae_of_ae_map measurable_fst.aemeasurable hae
        exact ae_of_ae_map (measurable_pi_apply n).aemeasurable (hmp.map_eq.symm ▸ hae_n)
    have hae_all : ∀ᵐ ω ∂Measure.infinitePi (poissonShellLaw 0 hX),
        poissonToMarkedConfig V σ ω = ∅ := by
      filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
      classical
      refine MarkedConfig.ext (funext fun x ↦ MarkSpace.ext ?_)
      change ∑ n ∈ Finset.range ((poissonExhaustion X).find x + 1),
        ((poissonShellList X n (ω n)).filter (fun p : X × ℝ≥0 ↦ p.1 = x)).map Prod.snd = 0
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      simp [poissonShellList, hω n]
    rw [Measure.map_congr hae_all, Measure.map_const, measure_univ, one_smul]
  · rfl

end Poisson

/-! ### Propositions 2.9 & 2.10: Separation, Borel generation, and `bp`-density -/

section ConvergenceCriteria

/-- Single-triple test potential index $\theta_{s,k,n}$. -/
def TestPotentialIdx.single (p : ℕ+ × ℕ+ × ℕ+) : TestPotentialIdx :=
  ⟨{p}, Multiset.singleton_ne_zero p⟩

@[simp, grind =] theorem TestPotentialIdx.single_terms (p : ℕ+ × ℕ+ × ℕ+) :
    (TestPotentialIdx.single p).terms = {p} := by rfl

@[simp, grind =] theorem testPotentialG_single {X : Type*} [TopologicalSpace X]
    (v : SpatialTestSeq X) (σ : AgeExponentSeq) (p : ℕ+ × ℕ+ × ℕ+) (x : X) (α : ℝ≥0) :
    testPotentialG v σ (TestPotentialIdx.single p) x α =
      compoundTestG v σ p.1 p.2.1 p.2.2 x α := by
  simp [testPotentialG_def]

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]

private abbrev wt3Obs (p : ℕ+ × ℕ+ × ℕ+) : ℝ :=
  (2 : ℝ) ^ (-((p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) : ℕ) : ℤ)

private lemma exists_finset_tail_wt3_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Finset (ℕ+ × ℕ+ × ℕ+), G.Nonempty ∧
      (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, wt3Obs p.1) < ε := by
  obtain ⟨G₀, hG₀⟩ := eventually_atTop.mp ((tendsto_order.mp summable_two_zpow_neg_triple.hasSum).1
    (1 - ε) (by rw [tsum_two_zpow_neg_triple]; linarith))
  let G : Finset (ℕ+ × ℕ+ × ℕ+) := insert (1, 1, 1) G₀
  have hG_ge : 1 - ε < ∑ p ∈ G, wt3Obs p := by
    refine (hG₀ G₀ le_rfl).trans_le ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
      fun _ _ _ ↦ by positivity
  have hsplit := summable_two_zpow_neg_triple.sum_add_tsum_compl (s := G)
  rw [tsum_two_zpow_neg_triple] at hsplit
  change ∑ p ∈ G, wt3Obs p + (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, wt3Obs p.1) = 1 at hsplit
  exact ⟨G, Finset.insert_nonempty _ _, by linarith⟩

private lemma exp_neg_sub_exp_neg_ge {a b η : ℝ} (hη : 0 < η) (hdiff : η < |a - b|) :
    Real.exp (-a) * (1 - Real.exp (-η)) ≤ |Real.exp (-a) - Real.exp (-b)| := by
  rcases le_or_gt a b with hab | hba
  · have hba_ge : η < b - a := by rwa [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at hdiff
    have hexp_le : Real.exp (-b) ≤ Real.exp (-a) * Real.exp (-η) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab)))]
    linarith
  · have hab_ge : η < a - b := by rwa [abs_of_pos (sub_pos.mpr hba)] at hdiff
    have hexp_ge : Real.exp (-a) * Real.exp η ≤ Real.exp (-b) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hba))), neg_sub]
    have h1 : 1 - Real.exp (-η) ≤ Real.exp η - 1 := by
      have hpos : 0 ≤ 1 - Real.exp (-η) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      calc 1 - Real.exp (-η)
          ≤ Real.exp η * (1 - Real.exp (-η)) :=
            le_mul_of_one_le_left hpos (Real.one_le_exp hη.le)
        _ = Real.exp η - Real.exp η * Real.exp (-η) := mul_one_sub _ _
        _ = Real.exp η - 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos_a : 0 < Real.exp (-a) := Real.exp_pos _
    calc Real.exp (-a) * (1 - Real.exp (-η))
        ≤ Real.exp (-a) * (Real.exp η - 1) := mul_le_mul_of_nonneg_left h1 hpos_a.le
      _ = Real.exp (-a) * Real.exp η - Real.exp (-a) := mul_sub_one _ _
      _ ≤ Real.exp (-b) - Real.exp (-a) := sub_le_sub_right hexp_ge _

/-- Proposition 2.9: $\mathcal{F}_\Theta$ strongly separates points of
$\widehat{\Gamma}$. -/
theorem isStronglySeparating_configObsFamily (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    ProbabilityMeasure.IsStronglySeparating (configObsFamily V σ) := by
  classical
  rw [ProbabilityMeasure.isStronglySeparating_iff]
  intro γ ε hε
  obtain ⟨G, hG_ne, hG_tail⟩ := exists_finset_tail_wt3_lt (half_pos hε)
  let S : Finset (MarkedConfig V σ →ᵇ ℝ) :=
    G.image fun p ↦ configObsBCF V σ (TestPotentialIdx.single p)
  have hS_sub : (↑S : Set (MarkedConfig V σ →ᵇ ℝ)) ⊆ configObsFamily V σ := by
    intro f hf
    rw [Finset.mem_coe, Finset.mem_image] at hf
    rcases hf with ⟨p, _, rfl⟩
    exact (mem_configObsFamily_iff V σ).mpr ⟨TestPotentialIdx.single p, rfl⟩
  let δ : ℝ :=
    G.inf' hG_ne fun p ↦ configObs V σ (TestPotentialIdx.single p) γ * (1 - Real.exp (-(ε / 2)))
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact mul_pos (configObs_pos V σ _ γ) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  refine ⟨S, hS_sub, δ, hδ_pos, fun γ' hγ' ↦ ?_⟩
  have hdist_ge : ε ≤ dist γ γ' := by simpa [Metric.mem_ball, dist_comm] using hγ'
  have hex_p : ∃ p ∈ G, ε / 2 < markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' := by
    by_contra hall; push Not at hall
    have hsplit := (summable_markedConfigDist V σ γ γ').sum_add_tsum_compl (s := G)
    let term : ℕ+ × ℕ+ × ℕ+ → ℝ := fun p ↦
      wt3Obs p * (markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' /
        (1 + markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ'))
    have hhead : ∑ p ∈ G, term p ≤ ε / 2 := by
      refine (Finset.sum_le_sum (g := fun p ↦ wt3Obs p * (ε / 2)) fun p hp ↦ ?_).trans ?_
      · have hd : 0 ≤ markedConfigDistPart V σ p.1 p.2.1 p.2.2 γ γ' := by
          rw [markedConfigDistPart_def]; exact abs_nonneg _
        exact mul_le_mul_of_nonneg_left ((div_le_self hd (by linarith)).trans (hall p hp))
          (by positivity)
      · rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (half_pos hε).le
          ((summable_two_zpow_neg_triple.sum_le_tsum G fun _ _ ↦ by positivity).trans_eq
            tsum_two_zpow_neg_triple)
    have htail : (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, term p.1) < ε / 2 := by
      refine (Summable.tsum_le_tsum (fun p ↦ ?_)
        ((summable_markedConfigDist V σ γ γ').subtype _)
        (summable_two_zpow_neg_triple.subtype _)).trans_lt hG_tail
      have hd : 0 ≤ markedConfigDistPart V σ p.1.1 p.1.2.1 p.1.2.2 γ γ' := by
        rw [markedConfigDistPart_def]; exact abs_nonneg _
      exact mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))
    have hdist_eq : dist γ γ' = (∑ p ∈ G, term p) +
        ∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, term p.1 := by
      rw [markedConfig_dist_def, markedConfigDist_def]
      exact hsplit.symm
    linarith
  obtain ⟨p, hpG, hpart⟩ := hex_p
  refine ⟨configObsBCF V σ (TestPotentialIdx.single p),
    Finset.mem_image_of_mem _ hpG, ?_⟩
  rw [configObsBCF_apply, configObsBCF_apply, abs_sub_comm]
  have hδ_le : configObs V σ (TestPotentialIdx.single p) γ * (1 - Real.exp (-(ε / 2))) ≥ δ :=
    Finset.inf'_le _ hpG
  refine hδ_le.trans ?_
  rw [configObs_def, configObs_def]
  refine exp_neg_sub_exp_neg_ge (half_pos hε) ?_
  have h_eq : testPotentialG V.toSpatialTestSeq σ (TestPotentialIdx.single p) =
      compoundTestG V.toSpatialTestSeq σ p.1 p.2.1 p.2.2 :=
    funext fun x ↦ funext fun α ↦ testPotentialG_single _ _ p x α
  rw [h_eq]
  rw [markedConfigDistPart_def] at hpart
  exact hpart

/-- Proposition 2.9 / 2.10(iv):
$\mathcal{F}_\Theta$ is convergence-determining on $\widehat{\Gamma}$. -/
theorem isConvergenceDetermining_configObsFamily (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) :
    ProbabilityMeasure.IsConvergenceDetermining (configObsFamily V σ) :=
  ProbabilityMeasure.isConvergenceDetermining_of_isStronglySeparating
    (isStronglySeparating_configObsFamily V σ)
    (fun _ hf _ hg ↦ configObsFamily_mul_mem V σ hf hg)

/-- Proposition 2.10(iii): $\mathcal{F}_\Theta$ separates Borel probability
measures on $\widehat{\Gamma}$. -/
theorem isSeparating_configObsFamily (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    ProbabilityMeasure.IsSeparating (configObsFamily V σ) :=
  ProbabilityMeasure.isSeparating_of_isConvergenceDetermining
    (isConvergenceDetermining_configObsFamily V σ)

/-- Proposition 2.10(i): the Borel $\sigma$-algebra on $\widehat{\Gamma}$
is generated by $\mathcal{F}_\Theta$. -/
theorem borel_eq_generateFrom_configObsFamily (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    borel (MarkedConfig V σ) = MeasurableSpace.generateFrom
      {s : Set (MarkedConfig V σ) | ∃ f ∈ configObsFamily V σ, ∃ U : Set ℝ,
        IsOpen U ∧ s = (f : MarkedConfig V σ → ℝ) ⁻¹' U} :=
  ProbabilityMeasure.borel_eq_generateFrom_of_isStronglySeparating
    (isStronglySeparating_configObsFamily V σ)

/-- Pullback supremum formulation of $\mathcal{B}(\widehat{\Gamma}) = \sigma(\mathcal{F}_\Theta)$.
-/
theorem borel_eq_biSup_comap_configObsFamily (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    borel (MarkedConfig V σ) =
      ⨆ f ∈ configObsFamily V σ, MeasurableSpace.comap (f : MarkedConfig V σ → ℝ) inferInstance :=
  ProbabilityMeasure.borel_eq_biSup_comap_of_isStronglySeparating
    (isStronglySeparating_configObsFamily V σ)

end ConvergenceCriteria

end

end Papers.arxiv_2112_04992
