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

public import Papers.arxiv_2112_04992.KolmogorovHilleYosida

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Fokker–Planck Equation and Explicit Evolution Solution

Formalization of Definition 5.1 and the existence half of
Lemma 5.2 in Jasińska–Kozitsky (`arXiv:2112.04992v1`,
Section 5.1, lines 1923–2005) under standard Lean axioms:

- **Fokker–Planck equation**: `IsFokkerPlanckSolution`,
  `integral_isFokkerPlanckSolution_sub`, and `lipschitz_integral_isFokkerPlanckSolution`.
- **Semigroup integral & flow identity**:
  `integral_boundedBorelMap_evolvedMeasure`, `integral_evolvedObs_evolvedMeasure`,
  `markovObsSemigroup_sub_eq_intervalIntegral`, and `isFokkerPlanckSolution_evolvedMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Fokker–Planck equation -/

section FokkerPlanck

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]

/-- Definition 5.1: a family $t \mapsto \nu_t \in \mathcal{P}(\widehat{\Gamma})$
solves the Fokker–Planck equation `(FPE)` with initial distribution $\mu_0$ if $\nu_0 = \mu_0$,
$t \mapsto \nu_t(F)$ is measurable for all $F \in C_{\mathrm{b}}(\widehat{\Gamma})$, and
$\nu_t(F) = \mu_0(F) + \int_0^t \nu_s(LF)\, ds$ for all $F \in \mathcal{D}(L)$ and $t \ge 0$. -/
def IsFokkerPlanckSolution (μ₀ : Measure (MarkedConfig V σ))
    (ν : ℝ≥0 → Measure (MarkedConfig V σ)) : Prop :=
  (∀ t : ℝ≥0, IsProbabilityMeasure (ν t)) ∧
  ν 0 = μ₀ ∧
  (∀ F : MarkedConfig V σ →ᵇ ℝ, Measurable fun t : ℝ≥0 ↦ ∫ γ, F γ ∂(ν t)) ∧
  ∀ (F : (kolmogorovOpPMap V σ hm χ).domain) (t : ℝ≥0),
    ∫ γ, ((F : ↥(kolmogorovBanachSpace V σ hm χ)) :
        BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν t) =
      ∫ γ, ((F : ↥(kolmogorovBanachSpace V σ hm χ)) :
          BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂μ₀ +
        ∫ s in (0 : ℝ)..(t : ℝ), ∫ γ,
          ((kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ)) :
            BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν (Real.toNNReal s))

/-- Definitional unfolding of `IsFokkerPlanckSolution`. -/
theorem isFokkerPlanckSolution_def (μ₀ : Measure (MarkedConfig V σ))
    (ν : ℝ≥0 → Measure (MarkedConfig V σ)) :
    IsFokkerPlanckSolution V σ hm χ μ₀ ν =
      ((∀ t : ℝ≥0, IsProbabilityMeasure (ν t)) ∧
      ν 0 = μ₀ ∧
      (∀ F : MarkedConfig V σ →ᵇ ℝ, Measurable fun t : ℝ≥0 ↦ ∫ γ, F γ ∂(ν t)) ∧
      ∀ (F : (kolmogorovOpPMap V σ hm χ).domain) (t : ℝ≥0),
        ∫ γ, ((F : ↥(kolmogorovBanachSpace V σ hm χ)) :
            BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν t) =
          ∫ γ, ((F : ↥(kolmogorovBanachSpace V σ hm χ)) :
              BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂μ₀ +
            ∫ s in (0 : ℝ)..(t : ℝ), ∫ γ,
              ((kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ)) :
                BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν (Real.toNNReal s))) := by rfl

/-- Equivalence characterization of `IsFokkerPlanckSolution`. -/
@[simp, grind =] theorem isFokkerPlanckSolution_iff {μ₀ : Measure (MarkedConfig V σ)}
    {ν : ℝ≥0 → Measure (MarkedConfig V σ)} :
    IsFokkerPlanckSolution V σ hm χ μ₀ ν ↔
      (∀ t : ℝ≥0, IsProbabilityMeasure (ν t)) ∧
      ν 0 = μ₀ ∧
      (∀ F : MarkedConfig V σ →ᵇ ℝ, Measurable fun t : ℝ≥0 ↦ ∫ γ, F γ ∂(ν t)) ∧
      ∀ (F : (kolmogorovOpPMap V σ hm χ).domain) (t : ℝ≥0),
        ∫ γ, ((F : ↥(kolmogorovBanachSpace V σ hm χ)) :
            BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν t) =
          ∫ γ, ((F : ↥(kolmogorovBanachSpace V σ hm χ)) :
              BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂μ₀ +
            ∫ s in (0 : ℝ)..(t : ℝ), ∫ γ,
              ((kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ)) :
                BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν (Real.toNNReal s)) := by rfl

omit [MeasurableSpace X] [BorelSpace X] in
private lemma measurable_integral_boundedBorelMap_of_cond
    {V : SpatialTestFamily X} {σ : AgeExponentSeq} {ν : ℝ≥0 → Measure (MarkedConfig V σ)}
    (hprob : ∀ t : ℝ≥0, IsProbabilityMeasure (ν t))
    (hobs : ∀ θ : TestPotentialIdx,
      Measurable fun t : ℝ≥0 ↦ ∫ γ, configObs V σ θ γ ∂(ν t))
    (G : BoundedBorelMap (MarkedConfig V σ) ℝ) :
    Measurable fun t : ℝ≥0 ↦ ∫ γ, G γ ∂(ν t) := by
  let T : Set (BoundedBorelMap (MarkedConfig V σ) ℝ) :=
    {H | Measurable fun t : ℝ≥0 ↦ ∫ γ, H γ ∂(ν t)}
  let S : Submodule ℝ (BoundedBorelMap (MarkedConfig V σ) ℝ) :=
    Submodule.span ℝ (BoundedBorelMap.ofBoundedContinuousFunction '' configObsFamily V σ)
  have hS_sub : (S : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) ⊆ T := by
    intro H hH
    induction hH using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨f, hf, rfl⟩
      rcases (mem_configObsFamily_iff V σ).mp hf with ⟨θ, rfl⟩
      change Measurable fun t : ℝ≥0 ↦
        ∫ γ, BoundedBorelMap.ofBoundedContinuousFunction (configObsBCF V σ θ) γ ∂(ν t)
      simpa only [BoundedBorelMap.ofBoundedContinuousFunction_apply, configObsBCF_apply] using
        hobs θ
    | zero =>
      change Measurable fun t : ℝ≥0 ↦ ∫ γ, (0 : BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν t)
      simp [measurable_const]
    | add x y _ _ ihx ihy =>
      change Measurable fun t : ℝ≥0 ↦ ∫ γ, (x + y) γ ∂(ν t)
      have hrew : (fun t : ℝ≥0 ↦ ∫ γ, (x + y) γ ∂(ν t)) =
          fun t : ℝ≥0 ↦ (∫ γ, x γ ∂(ν t)) + ∫ γ, y γ ∂(ν t) := funext fun t ↦ by
        have := hprob t
        simp only [BoundedBorelMap.add_apply]
        exact integral_add (x.integrable (ν t)) (y.integrable (ν t))
      rw [hrew]
      exact ihx.add ihy
    | smul c x _ ihx =>
      change Measurable fun t : ℝ≥0 ↦ ∫ γ, (c • x) γ ∂(ν t)
      have hrew : (fun t : ℝ≥0 ↦ ∫ γ, (c • x) γ ∂(ν t)) =
          fun t : ℝ≥0 ↦ c * ∫ γ, x γ ∂(ν t) := funext fun t ↦ by
        simp only [BoundedBorelMap.smul_apply, smul_eq_mul]
        exact integral_const_mul c _
      rw [hrew]
      exact ihx.const_mul c
  have hT_bp : IsBpClosed T := by
    rw [isBpClosed_iff]
    intro f g hf ⟨C, hC⟩ hpt
    have htend : ∀ t : ℝ≥0,
        Filter.Tendsto (fun n ↦ ∫ γ, f n γ ∂(ν t)) Filter.atTop (𝓝 (∫ γ, g γ ∂(ν t))) :=
      fun t ↦ by
        have := hprob t
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
          (fun n ↦ (f n).measurable.aestronglyMeasurable) (integrable_const C)
          (fun n ↦ Filter.Eventually.of_forall fun γ ↦ ?_) (Filter.Eventually.of_forall hpt)
        exact le_trans (by simpa [Real.norm_eq_abs] using (f n).norm_coe_le_norm γ) (hC n)
    exact measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr htend)
  have hmem : G ∈ bpClosure (S : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := by
    rw [bpClosure_span_configObsFamily_eq_univ V σ]; exact Set.mem_univ G
  exact bpClosure_minimal hS_sub hT_bp hmem

omit [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Norm bound on the expectation of a bounded Borel map against a probability measure. -/
theorem abs_integral_boundedBorelMap_le {E : Type*} [MeasurableSpace E]
    (G : BoundedBorelMap E ℝ) (μ : Measure E) [IsProbabilityMeasure μ] :
    |∫ γ, G γ ∂μ| ≤ ‖G‖ := by
  refine (abs_integral_le_integral_abs).trans ?_
  have hint : Integrable (fun γ ↦ |G γ|) μ := (G.integrable μ).abs
  exact (integral_mono hint (integrable_const ‖G‖) fun γ ↦ by
    simpa [Real.norm_eq_abs] using G.norm_coe_le_norm γ).trans_eq (by simp)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Measurability of $t \mapsto \nu_t(G)$ for every bounded Borel observable
$G \in B(\widehat{\Gamma})$ via the $bp$-closure of $\mathcal{F}_\Theta$. -/
theorem measurable_integral_boundedBorelMap {V : SpatialTestFamily X} {σ : AgeExponentSeq}
    {ν : ℝ≥0 → Measure (MarkedConfig V σ)} (hprob : ∀ t : ℝ≥0, IsProbabilityMeasure (ν t))
    (hmeas : ∀ F : MarkedConfig V σ →ᵇ ℝ, Measurable fun t : ℝ≥0 ↦ ∫ γ, F γ ∂(ν t))
    (G : BoundedBorelMap (MarkedConfig V σ) ℝ) :
    Measurable fun t : ℝ≥0 ↦ ∫ γ, G γ ∂(ν t) :=
  measurable_integral_boundedBorelMap_of_cond hprob
    (fun θ ↦ by simpa only [configObsBCF_apply] using hmeas (configObsBCF V σ θ)) G

omit [MeasurableSpace X] [BorelSpace X] in
private lemma intervalIntegrable_integral_boundedBorelMap {V : SpatialTestFamily X}
    {σ : AgeExponentSeq} {ν : ℝ≥0 → Measure (MarkedConfig V σ)}
    (hprob : ∀ t : ℝ≥0, IsProbabilityMeasure (ν t))
    (hmeas : ∀ F : MarkedConfig V σ →ᵇ ℝ, Measurable fun t : ℝ≥0 ↦ ∫ γ, F γ ∂(ν t))
    (G : BoundedBorelMap (MarkedConfig V σ) ℝ) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ ∫ γ, G γ ∂(ν (Real.toNNReal s))) volume a b := by
  have hm : Measurable fun s : ℝ ↦ ∫ γ, G γ ∂(ν (Real.toNNReal s)) :=
    (measurable_integral_boundedBorelMap hprob hmeas G).comp continuous_real_toNNReal.measurable
  refine (intervalIntegrable_const (c := ‖G‖)).mono_fun' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  have := hprob (Real.toNNReal s)
  dsimp only
  rw [Real.norm_eq_abs]
  exact abs_integral_boundedBorelMap_le G (ν (Real.toNNReal s))

/-- Increment identity $\nu_{t_2}(F) - \nu_{t_1}(F) = \int_{t_1}^{t_2} \nu_s(LF)\, ds$ for any
solution of `(FPE)` (`arXiv:2112.04992v1`, Section 5.1). -/
theorem integral_isFokkerPlanckSolution_sub
    {μ₀ : Measure (MarkedConfig V σ)} {ν : ℝ≥0 → Measure (MarkedConfig V σ)}
    (hν : IsFokkerPlanckSolution V σ hm χ μ₀ ν)
    (F : (kolmogorovOpPMap V σ hm χ).domain) (t₁ t₂ : ℝ≥0) :
    ∫ γ, ((F : ↥(kolmogorovBanachSpace V σ hm χ)) :
        BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν t₂) -
      ∫ γ, ((F : ↥(kolmogorovBanachSpace V σ hm χ)) :
          BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν t₁) =
        ∫ s in (t₁ : ℝ)..(t₂ : ℝ), ∫ γ,
          ((kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ)) :
            BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν (Real.toNNReal s)) := by
  rw [isFokkerPlanckSolution_iff] at hν
  rcases hν with ⟨hprob, _, hmeas, hfp⟩
  let LF : BoundedBorelMap (MarkedConfig V σ) ℝ :=
    (kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ))
  have hint1 := intervalIntegrable_integral_boundedBorelMap hprob hmeas LF 0 (t₁ : ℝ)
  have hint2 := intervalIntegrable_integral_boundedBorelMap hprob hmeas LF (t₁ : ℝ) (t₂ : ℝ)
  rw [hfp F t₂, hfp F t₁, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  ring

/-- For any solution $\nu$ of `(FPE)` and any $F \in \mathcal{D}(L)$, the map
$t \mapsto \nu_t(F)$ is Lipschitz continuous with constant $\|LF\|$ on $\mathbb{R}_+$. -/
theorem lipschitz_integral_isFokkerPlanckSolution
    {μ₀ : Measure (MarkedConfig V σ)} {ν : ℝ≥0 → Measure (MarkedConfig V σ)}
    (hν : IsFokkerPlanckSolution V σ hm χ μ₀ ν)
    (F : (kolmogorovOpPMap V σ hm χ).domain) :
    LipschitzWith ‖(kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ))‖₊
      fun t : ℝ≥0 ↦
        ∫ γ, ((F : ↥(kolmogorovBanachSpace V σ hm χ)) :
          BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(ν t) := by
  refine LipschitzWith.of_dist_le_mul fun t₂ t₁ ↦ ?_
  let LF : BoundedBorelMap (MarkedConfig V σ) ℝ :=
    (kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ))
  have hsub := integral_isFokkerPlanckSolution_sub V σ hm χ hν F t₁ t₂
  rw [Real.dist_eq, hsub, NNReal.dist_eq]
  have hbd : ∀ s : ℝ, |∫ γ, LF γ ∂(ν (Real.toNNReal s))| ≤ ‖LF‖ := fun s ↦ by
    have := ((isFokkerPlanckSolution_iff V σ hm χ).mp hν).1 (Real.toNNReal s)
    exact abs_integral_boundedBorelMap_le LF (ν (Real.toNNReal s))
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t₁ : ℝ)) (b := (t₂ : ℝ))
    (C := ‖LF‖) fun s _ ↦ by rw [Real.norm_eq_abs]; exact hbd s
  rw [Real.norm_eq_abs] at hle
  exact hle.trans_eq rfl

end FokkerPlanck

/-! ### Semigroup evolution and existence for `(FPE)` -/

section EvolutionSolution

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]

/-- Semigroup integration identity for `evolvedMeasure` on bounded Borel maps:
$\mu_t(G) = \mu_0(P_t G)$. -/
theorem integral_boundedBorelMap_evolvedMeasure (t : ℝ≥0)
    (μ₀ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₀]
    (G : BoundedBorelMap (MarkedConfig V σ) ℝ) :
    ∫ γ, G γ ∂(evolvedMeasure V σ hm χ t μ₀) =
      ∫ γ, markovBorelOp V σ hm χ t G γ ∂μ₀ := by
  have hk : Measurable fun γ ↦ transitionKernel V σ hm χ (t, γ) :=
    (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure (μ₀.bind fun γ ↦ transitionKernel V σ hm χ (t, γ)) :=
    isProbabilityMeasure_bind hk.aemeasurable (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  rw [evolvedMeasure_eq_bind_transitionKernel V σ hm χ t μ₀,
    Measure.integral_bind hk.aemeasurable (G.integrable _)]
  simp only [markovBorelOp_apply]

/-- Flow evaluation identity `\label{Q100}`: $\mu_t(F_s^\theta) = \mu_0(F_{t+s}^\theta)$. -/
theorem integral_evolvedObs_evolvedMeasure (θ : TestPotentialIdx) (t s : ℝ≥0)
    (μ₀ : Measure (MarkedConfig V σ)) [IsFiniteMeasure μ₀] :
    ∫ γ, evolvedObs V σ hm χ θ s γ ∂(evolvedMeasure V σ hm χ t μ₀) =
      ∫ γ, evolvedObs V σ hm χ θ (t + s) γ ∂μ₀ := by
  have h1 : (fun γ : MarkedConfig V σ ↦ evolvedObs V σ hm χ θ s γ) =
      fun γ ↦ Real.exp (arrivalExponent V σ m χ θ s) *
        Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ s)) :=
    funext fun γ ↦ by rw [evolvedObs_apply, evolvedObsFun_def]
  have h2 : (fun γ : MarkedConfig V σ ↦ evolvedObs V σ hm χ θ (t + s) γ) =
      fun γ ↦ Real.exp (arrivalExponent V σ m χ θ (t + s)) *
        Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ (t + s))) :=
    funext fun γ ↦ by rw [evolvedObs_apply, evolvedObsFun_def]
  rw [h1, integral_const_mul, integral_exp_neg_evolvedPotential_evolvedMeasure V σ hm χ θ t s μ₀,
    h2, integral_const_mul, ← mul_assoc, ← Real.exp_add, arrivalExponent_add V σ hm χ θ t s]
  congr 2
  refine congrArg (arrivalExponent V σ m χ θ s + ·) ?_
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [arrivalRate_def, add_comm s (Real.toNNReal u)]

/-- Fundamental theorem of calculus identity for `markovObsSemigroup` on $\mathcal{D}(L)$:
$S_{\mathrm{obs}}(t) F - F = \int_0^t S_{\mathrm{obs}}(u) LF\, du$. -/
theorem markovObsSemigroup_sub_eq_intervalIntegral
    (F : (kolmogorovOpPMap V σ hm χ).domain) (t : ℝ≥0) :
    markovObsSemigroup V σ hm χ t (F : ↥(kolmogorovBanachSpace V σ hm χ)) -
        (F : ↥(kolmogorovBanachSpace V σ hm χ)) =
      ∫ u in (0 : ℝ)..(t : ℝ),
        markovObsSemigroup V σ hm χ (Real.toNNReal u) (kolmogorovOpPMap V σ hm χ F) := by
  let S := (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup
  obtain ⟨F_S, hF_val, hF_op⟩ := LinearPMap.exists_of_le (kolmogorovOpPMap_le_generator V σ hm χ) F
  let F_S' : S.domain := ⟨F_S.1, by rw [← S.generator_domain]; exact F_S.2⟩
  let z : ↥(kolmogorovBanachSpace V σ hm χ) := kolmogorovOpPMap V σ hm χ F
  have hz_eq : S.generator ⟨F_S', by rw [S.generator_domain]; exact F_S'.property⟩ = z := by
    have hsub : (⟨F_S', by rw [S.generator_domain]; exact F_S'.property⟩ : S.generator.domain) =
        F_S := Subtype.ext rfl
    rw [hsub, ← hF_op]
  have hu_cont : ContinuousOn (fun r : ℝ ↦ S.realOperator r (F_S' : _)) (Set.Icc 0 (t : ℝ)) :=
    (S.realOperator_continuousOn_Ici F_S').mono Set.Icc_subset_Ici_self
  have hu_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) (t : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ S.realOperator s (F_S' : _)) (S.realOperator r z)
        (Set.Ioi r) r := fun r hr ↦ by
    have hd := (S.realOperator_hasDerivWithinAt_map_generator F_S' hr.1.le).mono
      Set.Ioi_subset_Ici_self
    rwa [hz_eq] at hd
  have hz_cont : Continuous fun u : ℝ ↦ S.realOperator u z := S.continuous_realOperator_apply z
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.coe_nonneg
    hu_cont hu_deriv (hz_cont.intervalIntegrable 0 (t : ℝ))
  have h0 : S.realOperator 0 (F_S' : _) = (F : ↥(kolmogorovBanachSpace V σ hm χ)) := by
    rw [S.realOperator_zero_apply F_S']; exact hF_val.symm
  have ht : S.realOperator (t : ℝ) (F_S' : _) =
      markovObsSemigroup V σ hm χ t (F : ↥(kolmogorovBanachSpace V σ hm χ)) := by
    rw [S.realOperator_def, Real.toNNReal_coe]
    have hval : (F_S' : ↥(kolmogorovBanachSpace V σ hm χ)) =
        (F : ↥(kolmogorovBanachSpace V σ hm χ)) := hF_val.symm
    change S t (F_S' : _) = S t (F : _)
    rw [hval]
  rw [h0, ht] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [S.realOperator_def]; rfl

/-- Existence half of Lemma 5.2: for every
$\mu_0 \in \mathcal{P}(\widehat{\Gamma})$, $t \mapsto \mu_t$ (`evolvedMeasure`) solves `(FPE)`. -/
theorem isFokkerPlanckSolution_evolvedMeasure
    (μ₀ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₀] :
    IsFokkerPlanckSolution V σ hm χ μ₀ (fun t ↦ evolvedMeasure V σ hm χ t μ₀) := by
  rw [isFokkerPlanckSolution_iff]
  refine ⟨fun t ↦ inferInstance, evolvedMeasure_zero V σ hm χ μ₀, fun F ↦ ?_, fun F t ↦ ?_⟩
  · have hobs : ∀ θ : TestPotentialIdx,
        Measurable fun r : ℝ≥0 ↦
          ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ r μ₀) := fun θ ↦ by
      have hcont : Continuous fun r : ℝ≥0 ↦
          ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ r μ₀) := by
        have hrew : (fun r : ℝ≥0 ↦
              ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ r μ₀)) =
            fun r : ℝ≥0 ↦ ∫ γ, evolvedObs V σ hm χ θ r γ ∂μ₀ := funext fun r ↦ by
          rw [integral_configObs_evolvedMeasure]
          have h1 : (∫ α in (0 : ℝ)..(r : ℝ),
              ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ) =
              arrivalExponent V σ m χ θ r := by
            simp_rw [← arrivalRate_def, arrivalExponent_def]
          rw [h1, ← integral_const_mul]
          congr 1; ext γ; rw [evolvedObs_apply, evolvedObsFun_def]
        rw [hrew]
        refine continuous_of_dominated (μ := μ₀) (bound := fun _ ↦ (1 : ℝ))
          (fun r ↦ (evolvedObs V σ hm χ θ r).measurable.aestronglyMeasurable)
          (fun r ↦ Filter.Eventually.of_forall fun γ ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (evolvedObs_pos V σ hm χ θ r γ)]
            exact evolvedObs_le_one V σ hm χ θ r γ)
          (integrable_const 1) (Filter.Eventually.of_forall fun γ ↦ ?_)
        simpa [Function.comp_def, BoundedBorelMap.evalCLM_apply] using
          (BoundedBorelMap.evalCLM γ).continuous.comp (continuous_evolvedObs_norm V σ hm χ θ)
      exact hcont.measurable
    simpa only [BoundedBorelMap.ofBoundedContinuousFunction_apply] using
      measurable_integral_boundedBorelMap_of_cond (fun _ ↦ inferInstance) hobs
        (BoundedBorelMap.ofBoundedContinuousFunction F)
  · let Φlin : ↥(kolmogorovBanachSpace V σ hm χ) →ₗ[ℝ] ℝ :=
      { toFun := fun G ↦ ∫ γ, (G : BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂μ₀
        map_add' := fun G₁ G₂ ↦ by
          change ∫ γ, (G₁.1 γ + G₂.1 γ) ∂μ₀ = (∫ γ, G₁.1 γ ∂μ₀) + ∫ γ, G₂.1 γ ∂μ₀
          exact integral_add (G₁.1.integrable μ₀) (G₂.1.integrable μ₀)
        map_smul' := fun c G ↦ by
          change ∫ γ, c * G.1 γ ∂μ₀ = c * ∫ γ, G.1 γ ∂μ₀
          exact integral_const_mul c _ }
    let Φ : ↥(kolmogorovBanachSpace V σ hm χ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous Φlin 1 fun G ↦ by
        change ‖∫ γ, G.1 γ ∂μ₀‖ ≤ 1 * ‖G‖
        rw [one_mul, Real.norm_eq_abs]
        exact abs_integral_boundedBorelMap_le G.1 μ₀
    have hc : Continuous fun u : ℝ ↦
        markovObsSemigroup V σ hm χ (Real.toNNReal u) (kolmogorovOpPMap V σ hm χ F) :=
      ((markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.continuous_realOperator_apply
        (kolmogorovOpPMap V σ hm χ F)).congr fun u ↦ by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]; rfl
    have hcomm := Φ.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 (t : ℝ))
    have hsub_Φ := congrArg Φ (markovObsSemigroup_sub_eq_intervalIntegral V σ hm χ F t)
    rw [map_sub, ← hcomm] at hsub_Φ
    have hL : Φ (markovObsSemigroup V σ hm χ t (F : ↥(kolmogorovBanachSpace V σ hm χ))) =
        ∫ γ, ((F : ↥(kolmogorovBanachSpace V σ hm χ)) :
          BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(evolvedMeasure V σ hm χ t μ₀) := by
      change ∫ γ, (markovObsSemigroup V σ hm χ t (F : ↥(kolmogorovBanachSpace V σ hm χ)) :
        BoundedBorelMap _ ℝ) γ ∂μ₀ = _
      rw [markovObsSemigroup_apply, integral_boundedBorelMap_evolvedMeasure]
    have h0 : Φ (F : ↥(kolmogorovBanachSpace V σ hm χ)) =
        ∫ γ, ((F : ↥(kolmogorovBanachSpace V σ hm χ)) :
          BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂μ₀ := rfl
    have hR : (∫ u in (0 : ℝ)..(t : ℝ),
        Φ (markovObsSemigroup V σ hm χ (Real.toNNReal u) (kolmogorovOpPMap V σ hm χ F))) =
        ∫ u in (0 : ℝ)..(t : ℝ), ∫ γ,
          ((kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ)) :
            BoundedBorelMap (MarkedConfig V σ) ℝ) γ ∂(evolvedMeasure V σ hm χ
              (Real.toNNReal u) μ₀) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        change ∫ γ, (markovObsSemigroup V σ hm χ (Real.toNNReal u) (kolmogorovOpPMap V σ hm χ F) :
          BoundedBorelMap _ ℝ) γ ∂μ₀ = _
        rw [markovObsSemigroup_apply, integral_boundedBorelMap_evolvedMeasure]
    rw [hL, h0, hR] at hsub_Φ
    linarith

end EvolutionSolution

end

end Papers.arxiv_2112_04992
