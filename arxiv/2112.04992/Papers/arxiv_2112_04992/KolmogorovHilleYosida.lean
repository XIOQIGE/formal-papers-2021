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

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Papers.arxiv_2112_04992.KolmogorovResolvent
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Domain Closure $\mathcal{D}(L)$, Hille–Yosida Theorem, and Martingale Problem Definition

Formalization of the pre-domain $\mathcal{D}_0(L)$, the graph-norm closure $\mathcal{D}(L)$
(Definition 3.6 `\label{N4df}`), Lemma 3.7, Theorem 3.8 (`\label{i1tm}` and
repaired `\label{i7}` with counterexample), and Definitions 4.1–4.2 in Jasińska–Kozitsky
(`arXiv:2112.04992v1`, lines 1664–1888):

- **Pre-domain $\mathcal{D}_0(L)$ and action of $L$**: `kolmogorovPreDomainGen`,
  `kolmogorovPreDomain₀`, `kolmogorovPreOp`, `kolmogorovPreOp_apply_eq_kolmogorovOp`.
- **Closure $\mathcal{D}(L)$**: `kolmogorovGraphNorm`,
  `kolmogorovOpPMap`, `kolmogorovDomain`, `isClosed_kolmogorovOpPMap`,
  `kolmogorovObsSpan₀_le_kolmogorovDomain`, `dense_kolmogorovDomain`,
  `isMDissipative_kolmogorovOpPMap`, `mem_resolventSet_kolmogorovOpPMap`,
  `norm_resolvent_kolmogorovOpPMap_le`, `kolmogorovOpPMap_eq_generator`.
- **Theorem 3.8 (`\label{i1tm}`, repaired `\label{i7}`)**: `kolmogorovSemigroup`,
  `kolmogorovSemigroup_eq_markovObsSemigroup`, `norm_kolmogorovSemigroup_eq_one`,
  `existsUnique_isClassicalSolution_kolmogorovOpPMap`, `isClassicalSolution_shiftedEvolvedObs`,
  and `not_eq_naive_i7_real`.
- **Martingale problem & stationary distributions**:
  `kolmogorovDomainSet`, `kolmogorovDomainOp`, `IsAgeStructuredMartingaleSolution`,
  `IsAgeStructuredMartingaleProblemInitial`, `IsStationaryMarkedDist`,
  `isStationaryMarkedDist_iff_evolvedMeasure_eq`.

## Formalization Notes

- In Theorem 3.8 (`\label{i7}`, `arXiv:2112.04992v1`, lines 1725–1729), the authors wrote
  $\exp(\int_0^t \int_X \theta_s(x, \alpha)\, \chi(dx)\, d\alpha) F^{\theta_{t+s}}(\hat{\gamma})$
  without the survival factor $e^{-M(x, \alpha)}$ inside the integral (compare `\label{Di7}` at
  line 1042 and `\label{Do8}` at line 1573). Even on `ℝ` with `χ = volume` and `m ≡ 1` at
  `s = 0`, `t = 1`, and `γ = ∅`, the missing $e^{-\alpha}$ factor makes the stated expression
  strictly differ from the true classical solution (`not_eq_naive_i7_real`).
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Pre-domain `𝒟₀(L)` and faithful Kolmogorov action (`arXiv:2112.04992v1`, L1664–1680) -/

section PreDomain

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]

/-- Generating subset $\{F_{\lambda, \theta_s} : \lambda > 0, s \ge 0, \theta \in \Theta\}$ inside
$\mathcal{C}$. -/
def kolmogorovPreDomainGen : Set ↥(kolmogorovBanachSpace V σ hm χ) :=
  {F | ∃ (θ : TestPotentialIdx) (s : ℝ≥0) (lam : ℝ) (hlam : 0 < lam),
    F = resolventEvolvedObsC V σ hm χ θ s hlam}

/-- Definitional unfolding of `kolmogorovPreDomainGen`. -/
theorem kolmogorovPreDomainGen_def :
    kolmogorovPreDomainGen V σ hm χ =
      {F | ∃ (θ : TestPotentialIdx) (s : ℝ≥0) (lam : ℝ) (hlam : 0 < lam),
        F = resolventEvolvedObsC V σ hm χ θ s hlam} := by rfl

/-- Membership characterization for `kolmogorovPreDomainGen`. -/
@[simp, grind =] theorem mem_kolmogorovPreDomainGen_iff
    {F : ↥(kolmogorovBanachSpace V σ hm χ)} :
    F ∈ kolmogorovPreDomainGen V σ hm χ ↔
      ∃ (θ : TestPotentialIdx) (s : ℝ≥0) (lam : ℝ) (hlam : 0 < lam),
        F = resolventEvolvedObsC V σ hm χ θ s hlam := by rfl

/-- Pre-domain $\mathcal{D}_0(L) = \mathrm{span}_{\mathbb{R}} \{F_{\lambda, \theta_s} :
\lambda > 0, s \ge 0, \theta \in \Theta\} \subseteq \mathcal{C}$ (`arXiv:2112.04992v1`,
lines 1664–1666). -/
def kolmogorovPreDomain₀ : Submodule ℝ ↥(kolmogorovBanachSpace V σ hm χ) :=
  Submodule.span ℝ (kolmogorovPreDomainGen V σ hm χ)

/-- Definitional unfolding of `kolmogorovPreDomain₀`. -/
theorem kolmogorovPreDomain₀_def :
    kolmogorovPreDomain₀ V σ hm χ = Submodule.span ℝ (kolmogorovPreDomainGen V σ hm χ) := by rfl

/-- Every element of $\mathcal{D}_0(L)$ belongs to the domain of the generator of
`markovObsSemigroup`. -/
theorem kolmogorovPreDomain₀_le_generator_domain :
    kolmogorovPreDomain₀ V σ hm χ ≤
      (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator.domain := by
  refine Submodule.span_le.mpr ?_
  rintro F ⟨θ, s, lam, hlam, rfl⟩
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
  exact resolventEvolvedObs_mem_generator_domain V σ hm χ θ s hlam

/-- Pre-operator $(L, \mathcal{D}_0(L))$ obtained by restricting the generator of
`markovObsSemigroup` to $\mathcal{D}_0(L)$. -/
def kolmogorovPreOp :
    ↥(kolmogorovBanachSpace V σ hm χ) →ₗ.[ℝ] ↥(kolmogorovBanachSpace V σ hm χ) :=
  (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator.domRestrict
    (kolmogorovPreDomain₀ V σ hm χ)

/-- Definitional unfolding of `kolmogorovPreOp`. -/
theorem kolmogorovPreOp_def :
    kolmogorovPreOp V σ hm χ =
      (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator.domRestrict
        (kolmogorovPreDomain₀ V σ hm χ) := by rfl

/-- Domain of `kolmogorovPreOp` equals `kolmogorovPreDomain₀`. -/
@[simp, grind =] theorem kolmogorovPreOp_domain :
    (kolmogorovPreOp V σ hm χ).domain = kolmogorovPreDomain₀ V σ hm χ := by
  rw [kolmogorovPreOp_def, LinearPMap.domRestrict_domain]
  exact inf_of_le_left (kolmogorovPreDomain₀_le_generator_domain V σ hm χ)

/-- Ordering `kolmogorovPreOp ≤ generator`. -/
theorem kolmogorovPreOp_le_generator :
    kolmogorovPreOp V σ hm χ ≤
      (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator :=
  LinearPMap.domRestrict_le

/-- Action of `kolmogorovPreOp` on resolvent generators matches Lemma 3.4. -/
theorem kolmogorovPreOp_resolventEvolvedObsC (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    kolmogorovPreOp V σ hm χ ⟨resolventEvolvedObsC V σ hm χ θ s hlam, by
        rw [kolmogorovPreOp_domain]
        exact Submodule.subset_span ⟨θ, s, lam, hlam, rfl⟩⟩ =
      ⟨kolmogorovOpResolventEvolvedObsBorel V σ hm χ θ s hlam,
        kolmogorovOpResolventEvolvedObsBorel_mem_kolmogorovBanachSpace V σ hm χ θ s hlam⟩ := by
  have hle := kolmogorovPreOp_le_generator V σ hm χ
  have hgen := markovObsSemigroup_generator_resolventEvolvedObs_eq V σ hm χ θ s hlam
  obtain ⟨y, hy_eq, hpy⟩ := LinearPMap.exists_of_le hle
    ⟨resolventEvolvedObsC V σ hm χ θ s hlam, by
      rw [kolmogorovPreOp_domain]; exact Submodule.subset_span ⟨θ, s, lam, hlam, rfl⟩⟩
  have hy_sub : y = ⟨resolventEvolvedObsC V σ hm χ θ s hlam, by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
      exact resolventEvolvedObs_mem_generator_domain V σ hm χ θ s hlam⟩ :=
    Subtype.ext hy_eq.symm
  rw [hy_sub] at hpy
  rw [hpy, hgen]
  ext γ
  simp [resolventEvolvedObs_def, kolmogorovOpResolventEvolvedObsBorel_def]

private def IsKolmogorovRegular (F : BoundedBorelMap (MarkedConfig V σ) ℝ) : Prop :=
  (∀ (γ₀ : MarkedConfig V σ) (x : X) (α : ℝ≥0),
    DifferentiableWithinAt ℝ
      (fun u : ℝ ↦ F (markedInsert x (Real.toNNReal u) γ₀)) (Set.Ici 0) (α : ℝ)) ∧
  (∃ K : Set X, IsCompact K ∧
    (∀ x ∉ K, ∀ (β : ℝ≥0) (γ₀ : MarkedConfig V σ), F (markedInsert x β γ₀) = F γ₀) ∧
    (∀ x ∉ K, ∀ (α : ℝ≥0) (γ : MarkedConfig V σ), F (markedErase x α γ) = F γ)) ∧
  (∃ Φ : X → ℝ, Integrable Φ χ ∧
    ∀ (x : X) (γ : MarkedConfig V σ), |F (markedInsert x 0 γ) - F γ| ≤ Φ x)

omit [BorelSpace X] [IsFiniteMeasureOnCompacts χ] in
private lemma isKolmogorovRegular_zero :
    IsKolmogorovRegular V σ χ (0 : BoundedBorelMap (MarkedConfig V σ) ℝ) := by
  refine ⟨fun _ _ _ ↦ differentiableWithinAt_const _,
    ⟨∅, isCompact_empty, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩,
    ⟨0, integrable_zero _ _ χ, fun _ _ ↦ by simp⟩⟩

omit [BorelSpace X] [IsFiniteMeasureOnCompacts χ] in
private lemma isKolmogorovRegular_add {F₁ F₂ : BoundedBorelMap (MarkedConfig V σ) ℝ}
    (h₁ : IsKolmogorovRegular V σ χ F₁) (h₂ : IsKolmogorovRegular V σ χ F₂) :
    IsKolmogorovRegular V σ χ (F₁ + F₂) := by
  rcases h₁ with ⟨hd₁, ⟨K₁, hK₁, hins₁, her₁⟩, ⟨Φ₁, hI₁, hb₁⟩⟩
  rcases h₂ with ⟨hd₂, ⟨K₂, hK₂, hins₂, her₂⟩, ⟨Φ₂, hI₂, hb₂⟩⟩
  refine ⟨fun γ₀ x α ↦ ?_, ⟨K₁ ∪ K₂, hK₁.union hK₂, fun x hx β γ₀ ↦ ?_,
    fun x hx α γ ↦ ?_⟩, ⟨Φ₁ + Φ₂, hI₁.add hI₂, fun x γ ↦ ?_⟩⟩
  · simp_rw [BoundedBorelMap.add_apply]; exact (hd₁ γ₀ x α).fun_add (hd₂ γ₀ x α)
  · simp [BoundedBorelMap.add_apply, hins₁ x (fun h ↦ hx (Or.inl h)) β γ₀,
      hins₂ x (fun h ↦ hx (Or.inr h)) β γ₀]
  · simp [BoundedBorelMap.add_apply, her₁ x (fun h ↦ hx (Or.inl h)) α γ,
      her₂ x (fun h ↦ hx (Or.inr h)) α γ]
  · rw [BoundedBorelMap.add_apply, BoundedBorelMap.add_apply, Pi.add_apply,
      show F₁ (markedInsert x 0 γ) + F₂ (markedInsert x 0 γ) - (F₁ γ + F₂ γ) =
        (F₁ (markedInsert x 0 γ) - F₁ γ) + (F₂ (markedInsert x 0 γ) - F₂ γ) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hb₁ x γ) (hb₂ x γ))

omit [BorelSpace X] [IsFiniteMeasureOnCompacts χ] in
private lemma isKolmogorovRegular_smul (c : ℝ) {F : BoundedBorelMap (MarkedConfig V σ) ℝ}
    (h : IsKolmogorovRegular V σ χ F) :
    IsKolmogorovRegular V σ χ (c • F) := by
  rcases h with ⟨hd, ⟨K, hK, hins, her⟩, ⟨Φ, hI, hb⟩⟩
  refine ⟨fun γ₀ x α ↦ ?_, ⟨K, hK, fun x hx β γ₀ ↦ ?_, fun x hx α γ ↦ ?_⟩,
    ⟨fun x ↦ |c| * Φ x, hI.const_mul |c|, fun x γ ↦ ?_⟩⟩
  · simpa [BoundedBorelMap.smul_apply, smul_eq_mul] using (hd γ₀ x α).const_mul c
  · simp [BoundedBorelMap.smul_apply, smul_eq_mul, hins x hx β γ₀]
  · simp [BoundedBorelMap.smul_apply, smul_eq_mul, her x hx α γ]
  · rw [BoundedBorelMap.smul_apply, BoundedBorelMap.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x γ) (abs_nonneg c)

omit [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma exists_isCompact_support_evolvedPotential_loc (θ : TestPotentialIdx) :
    ∃ K : Set X, IsCompact K ∧ ∀ r : ℝ≥0, ∀ x ∉ K, ∀ α : ℝ≥0,
      evolvedPotential V.toSpatialTestSeq σ m θ r x α = 0 := by
  obtain ⟨K, hK, hs⟩ := exists_isCompact_support_evolvedTheta V.toSpatialTestSeq σ m θ
  exact ⟨K, hK, fun r x hx α ↦ by
    rw [evolvedPotential_def, hs x hx r α, add_zero, Real.log_one, neg_zero]⟩

omit [IsFiniteMeasureOnCompacts χ] in
private lemma shiftedEvolvedObs_markedInsert_not_mem (θ : TestPotentialIdx) (s r : ℝ≥0)
    {K : Set X} (hsupp : ∀ q : ℝ≥0, ∀ y ∉ K, ∀ α : ℝ≥0,
      evolvedPotential V.toSpatialTestSeq σ m θ q y α = 0)
    {x : X} (hx : x ∉ K) (β : ℝ≥0) (γ₀ : MarkedConfig V σ) (hK : IsCompact K) :
    shiftedEvolvedObs V σ hm χ θ s r (markedInsert x β γ₀) =
      shiftedEvolvedObs V σ hm χ θ s r γ₀ := by
  rw [shiftedEvolvedObs_apply, shiftedEvolvedObs_apply, evolvedObs_apply, evolvedObs_apply,
    evolvedObsFun_def, evolvedObsFun_def,
    markedSum_markedInsert_of_support_subset_compact x β γ₀ hK (hsupp (r + s)),
    hsupp (r + s) x hx β, add_zero]

omit [IsFiniteMeasureOnCompacts χ] in
private lemma shiftedEvolvedObs_markedErase_not_mem (θ : TestPotentialIdx) (s r : ℝ≥0)
    {K : Set X} (hsupp : ∀ q : ℝ≥0, ∀ y ∉ K, ∀ α : ℝ≥0,
      evolvedPotential V.toSpatialTestSeq σ m θ q y α = 0)
    {x : X} (hx : x ∉ K) (α : ℝ≥0) (γ : MarkedConfig V σ) (hK : IsCompact K) :
    shiftedEvolvedObs V σ hm χ θ s r (markedErase x α γ) =
      shiftedEvolvedObs V σ hm χ θ s r γ := by
  rw [shiftedEvolvedObs_apply, shiftedEvolvedObs_apply, evolvedObs_apply, evolvedObs_apply,
    evolvedObsFun_def, evolvedObsFun_def]
  congr 2; congr 1
  by_cases hmem : α ∈ (γ.marks x).ages
  · rw [markedSum_markedErase_of_support_subset_compact hmem hK (hsupp (r + s)),
      hsupp (r + s) x hx α, sub_zero]
  · have her : markedErase x α γ = γ := by
      ext y; by_cases hy : y = x
      · subst hy; simp [Multiset.erase_of_notMem hmem]
      · simp [hy]
    rw [her]

private lemma isKolmogorovRegular_resolventEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    IsKolmogorovRegular V σ χ (resolventEvolvedObs V σ hm χ θ s hlam) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedPotential_loc V σ (m := m) θ
  refine ⟨fun γ₀ x α ↦
    (hasDerivWithinAt_resolventEvolvedObs_age V σ hm χ θ s hlam γ₀ x α).differentiableWithinAt,
    ⟨K, hK, fun x hx β γ₀ ↦ ?_, fun x hx α γ ↦ ?_⟩,
    ⟨fun x ↦ (1 / lam) * testPotentialG V.toSpatialTestSeq σ θ x 0,
      (integrable_testPotentialG χ V.toSpatialTestSeq σ θ 0).const_mul _, fun x γ ↦ ?_⟩⟩
  · rw [resolventEvolvedObs_apply_integral, resolventEvolvedObs_apply_integral]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [shiftedEvolvedObs_markedInsert_not_mem V σ hm χ θ s (Real.toNNReal t) hsupp hx β γ₀ hK]
  · rw [resolventEvolvedObs_apply_integral, resolventEvolvedObs_apply_integral]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [shiftedEvolvedObs_markedErase_not_mem V σ hm χ θ s (Real.toNNReal t) hsupp hx α γ hK]
  · rw [resolventEvolvedObs_apply_integral, resolventEvolvedObs_apply_integral,
      ← integral_sub
        (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam (markedInsert x 0 γ))
        (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ)]
    have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Set.Ioi 0) := by
      simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hlam
    have hint_diff : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) *
        shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x 0 γ) -
        Real.exp (-(lam * t)) * shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ)
        (Set.Ioi 0) :=
      (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam (markedInsert x 0 γ)).sub
        (integrableOn_exp_mul_shiftedEvolvedObs V σ hm χ θ s hlam γ)
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        |Real.exp (-(lam * t)) *
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x 0 γ) -
          Real.exp (-(lam * t)) * shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ| ≤
        testPotentialG V.toSpatialTestSeq σ θ x 0 * Real.exp (-(lam * t)) := fun t _ ↦ by
      have hfactor : Real.exp (-(lam * t)) *
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) (markedInsert x 0 γ) -
          Real.exp (-(lam * t)) * shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ =
          Real.exp (-(lam * t)) *
            shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ *
            evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x 0 := by
        rw [shiftedEvolvedObs_apply, shiftedEvolvedObs_apply, evolvedObs_apply, evolvedObs_apply,
          evolvedObsFun_def, evolvedObsFun_def,
          markedSum_markedInsert_of_support_subset_compact x 0 γ hK (hsupp _), neg_add,
          Real.exp_add, exp_neg_evolvedPotential V.toSpatialTestSeq σ hm θ _ x 0]
        ring
      rw [hfactor, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (shiftedEvolvedObs_pos V σ hm χ θ s _ γ)]
      have hF1 : Real.exp (-(lam * t)) *
          shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t) γ ≤ Real.exp (-(lam * t)) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (shiftedEvolvedObs_le_one V σ hm χ θ s _ γ)
      have hth : |evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x 0| ≤
          testPotentialG V.toSpatialTestSeq σ θ x 0 := by
        let p := evolvedPotential V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x 0
        rw [abs_of_nonpos (evolvedTheta_nonpos V.toSpatialTestSeq σ m θ _ x 0),
          show -evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal t + s) x 0 =
            1 - Real.exp (-p) by
            linarith [exp_neg_evolvedPotential V.toSpatialTestSeq σ hm θ
              (Real.toNNReal t + s) x 0]]
        exact (show 1 - Real.exp (-p) ≤ p by linarith [Real.add_one_le_exp (-p)]).trans
          (evolvedPotential_le_testPotentialG_zero V.toSpatialTestSeq σ hm θ _ x 0)
      exact (mul_le_mul hF1 hth (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    have hmono := (abs_integral_le_integral_abs).trans
      (setIntegral_mono_on hint_diff.abs (hbase.const_mul _) measurableSet_Ioi hpt)
    have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) = 1 / lam := by
      simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hlam
    rw [integral_const_mul, hval] at hmono
    exact hmono.trans_eq (mul_comm _ _)

omit [MeasurableSpace X] [BorelSpace X] in
private lemma continuous_markedInsert_left (γ : MarkedConfig V σ) :
    Continuous fun x : X ↦ markedInsert x 0 γ := by
  have hsing : Continuous fun x : X ↦ markedSingleton V σ x 0 := by
    have hcomp : (fun x : X ↦ markedSingleton V σ x 0) =
        (fun p : X × CompactAge ↦ markedSingleton V σ p.1 p.2.toNNReal) ∘
          fun x : X ↦ (x, CompactAge.ofNNReal 0) := by ext x; simp
    rw [hcomp]
    exact (continuous_markedSingleton_compactAge V σ).comp
      (continuous_id.prodMk continuous_const)
  rw [show (fun x : X ↦ markedInsert x 0 γ) =
      (fun p : MarkedConfig V σ × MarkedConfig V σ ↦ markedUnion p.1 p.2) ∘
        fun x ↦ (γ, markedSingleton V σ x 0) from funext fun x ↦ markedInsert_def x 0 γ]
  exact (continuous_markedUnion V σ).comp (continuous_const.prodMk hsing)

omit [IsFiniteMeasureOnCompacts χ] in
private lemma regular_kolmogorov_hypotheses {F : BoundedBorelMap (MarkedConfig V σ) ℝ}
    (hF : IsKolmogorovRegular V σ χ F) (γ : MarkedConfig V σ) :
    (∀ x, ∀ α ∈ (γ.marks x).ages, DifferentiableWithinAt ℝ
      (fun u : ℝ ↦ F (markedInsert x (Real.toNNReal u) (markedErase x α γ)))
      (Set.Ici 0) (α : ℝ)) ∧
    (Summable fun x ↦ ((γ.marks x).ages.map fun α ↦
      ageDeriv (fun β ↦ F (markedInsert x β (markedErase x α γ))) α).sum) ∧
    (Summable fun x ↦ ((γ.marks x).ages.map fun α ↦
      m x α * (F (markedErase x α γ) - F γ)).sum) ∧
    Integrable (fun x ↦ F (markedInsert x 0 γ) - F γ) χ := by
  rcases hF with ⟨hd, ⟨K, hK, hins, her⟩, ⟨Φ, hI, hb⟩⟩
  refine ⟨fun x α _ ↦ hd (markedErase x α γ) x α, ?_, ?_, ?_⟩
  · refine summable_markedSum_of_support_subset_compact γ hK fun x hx α ↦ ?_
    have hconst : (fun u : ℝ ↦ F (markedInsert x (Real.toNNReal u) (markedErase x α γ))) =
        fun _ ↦ F (markedErase x α γ) := funext fun u ↦ hins x hx (Real.toNNReal u) _
    rw [ageDeriv_def, hconst]; simp
  · refine summable_markedSum_of_support_subset_compact γ hK fun x hx α ↦ ?_
    rw [her x hx α γ, sub_self, mul_zero]
  · have hmeas : Measurable fun x : X ↦ F (markedInsert x 0 γ) - F γ :=
      (F.measurable.comp (continuous_markedInsert_left V σ γ).measurable).sub measurable_const
    exact hI.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ hb x γ)

/-- Pre-domain regularity, summability, integrability, and exact agreement of `kolmogorovPreOp`
with `kolmogorovOp m χ` for every element $F \in \mathcal{D}_0(L)$. -/
theorem kolmogorovPreOp_apply_eq_kolmogorovOp
    (F : ↥(kolmogorovPreDomain₀ V σ hm χ)) (γ : MarkedConfig V σ) :
    ((kolmogorovPreOp V σ hm χ ⟨F.1, by rw [kolmogorovPreOp_domain]; exact F.2⟩ :
        ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ) γ =
      kolmogorovOp m χ ((F.1 : BoundedBorelMap (MarkedConfig V σ) ℝ) : MarkedConfig V σ → ℝ) γ := by
  have hind : ∀ x ∈ kolmogorovPreDomain₀ V σ hm χ,
      IsKolmogorovRegular V σ χ (x : BoundedBorelMap (MarkedConfig V σ) ℝ) ∧
      ∀ hx : x ∈ kolmogorovPreDomain₀ V σ hm χ,
        ((kolmogorovPreOp V σ hm χ ⟨x, by rw [kolmogorovPreOp_domain]; exact hx⟩ :
          ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ) γ =
          kolmogorovOp m χ ((x : BoundedBorelMap (MarkedConfig V σ) ℝ) :
            MarkedConfig V σ → ℝ) γ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases (mem_kolmogorovPreDomainGen_iff V σ hm χ).mp hy with ⟨θ, s, lam, hlam, rfl⟩
      have hreg := isKolmogorovRegular_resolventEvolvedObs V σ hm χ θ s hlam
      rw [resolventEvolvedObs_def] at hreg
      refine ⟨hreg, fun hx' ↦ ?_⟩
      have hpre := kolmogorovPreOp_resolventEvolvedObsC V σ hm χ θ s hlam
      have harg : (⟨resolventEvolvedObsC V σ hm χ θ s hlam, by
          rw [kolmogorovPreOp_domain]; exact hx'⟩ : (kolmogorovPreOp V σ hm χ).domain) =
          ⟨resolventEvolvedObsC V σ hm χ θ s hlam, by
            rw [kolmogorovPreOp_domain]
            exact Submodule.subset_span ⟨θ, s, lam, hlam, rfl⟩⟩ := rfl
      rw [harg, hpre]
      have hres := kolmogorovOpResolventEvolvedObsBorel_apply V σ hm χ θ s hlam γ
      rw [resolventEvolvedObs_def] at hres
      exact hres
    | zero =>
      refine ⟨isKolmogorovRegular_zero V σ χ, fun hx' ↦ ?_⟩
      have h0 : (⟨0, by rw [kolmogorovPreOp_domain]; exact hx'⟩ :
          (kolmogorovPreOp V σ hm χ).domain) = 0 := rfl
      rw [h0, (kolmogorovPreOp V σ hm χ).map_zero]
      simp
    | add x y hx hy ihx ihy =>
      obtain ⟨hx_reg, hx_eq⟩ := ihx
      obtain ⟨hy_reg, hy_eq⟩ := ihy
      refine ⟨isKolmogorovRegular_add V σ χ hx_reg hy_reg, fun hxy ↦ ?_⟩
      have hsplit : (⟨x + y, by rw [kolmogorovPreOp_domain]; exact hxy⟩ :
          (kolmogorovPreOp V σ hm χ).domain) =
          ⟨x, by rw [kolmogorovPreOp_domain]; exact hx⟩ +
            ⟨y, by rw [kolmogorovPreOp_domain]; exact hy⟩ := rfl
      rw [hsplit, (kolmogorovPreOp V σ hm χ).map_add, Submodule.coe_add,
        BoundedBorelMap.add_apply, hx_eq hx, hy_eq hy]
      obtain ⟨hdx, hs1x, hs2x, hix⟩ := regular_kolmogorov_hypotheses V σ χ hx_reg γ
      obtain ⟨hdy, hs1y, hs2y, hiy⟩ := regular_kolmogorov_hypotheses V σ χ hy_reg γ
      have hcoe : ((x + y : ↥(kolmogorovBanachSpace V σ hm χ)) :
          BoundedBorelMap (MarkedConfig V σ) ℝ) =
          (x : BoundedBorelMap (MarkedConfig V σ) ℝ) +
            (y : BoundedBorelMap (MarkedConfig V σ) ℝ) := rfl
      rw [hcoe]
      change _ = kolmogorovOp m χ (⇑(x : BoundedBorelMap _ _) + ⇑(y : BoundedBorelMap _ _)) γ
      rw [kolmogorovOp_add m χ hdx hdy hs1x hs1y hs2x hs2y hix hiy]
    | smul c x hx ihx =>
      obtain ⟨hx_reg, hx_eq⟩ := ihx
      refine ⟨isKolmogorovRegular_smul V σ χ c hx_reg, fun hcx ↦ ?_⟩
      have hsplit : (⟨c • x, by rw [kolmogorovPreOp_domain]; exact hcx⟩ :
          (kolmogorovPreOp V σ hm χ).domain) =
          c • ⟨x, by rw [kolmogorovPreOp_domain]; exact hx⟩ := rfl
      rw [hsplit, (kolmogorovPreOp V σ hm χ).map_smul, SetLike.val_smul,
        BoundedBorelMap.smul_apply, smul_eq_mul, hx_eq hx]
      have hcoe : ((c • x : ↥(kolmogorovBanachSpace V σ hm χ)) :
          BoundedBorelMap (MarkedConfig V σ) ℝ) =
          c • (x : BoundedBorelMap (MarkedConfig V σ) ℝ) := rfl
      rw [hcoe]
      change _ = kolmogorovOp m χ (c • ⇑(x : BoundedBorelMap _ _)) γ
      rw [kolmogorovOp_smul]
  exact (hind F.1 F.2).2 F.2

end PreDomain

/-! ### Closure `(L, 𝒟(L))` and Hille–Yosida -/

section DomainClosureAndHilleYosida

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]

/-- Graph-norm $\|F\|_L = \|F\| + \|LF\|$ on $\mathcal{D}_0(L)$. -/
def kolmogorovGraphNorm (F : ↥(kolmogorovPreDomain₀ V σ hm χ)) : ℝ :=
  ‖(F.1 : BoundedBorelMap (MarkedConfig V σ) ℝ)‖ +
    ‖((kolmogorovPreOp V σ hm χ ⟨F.1, by rw [kolmogorovPreOp_domain]; exact F.2⟩ :
      ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ)‖

/-- Definitional unfolding of `kolmogorovGraphNorm`. -/
theorem kolmogorovGraphNorm_def (F : ↥(kolmogorovPreDomain₀ V σ hm χ)) :
    kolmogorovGraphNorm V σ hm χ F =
      ‖(F.1 : BoundedBorelMap (MarkedConfig V σ) ℝ)‖ +
        ‖((kolmogorovPreOp V σ hm χ ⟨F.1, by rw [kolmogorovPreOp_domain]; exact F.2⟩ :
          ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ)‖ := by rfl

/-- Graph-norm convergence `kolmogorovGraphNorm (F n - F) → 0` characterizes product-topology
convergence `(F n, L(F n)) → (F, L F)` defining the graph closure. -/
theorem tendsto_kolmogorovGraphNorm_iff {ι : Type*} {l : Filter ι}
    (u : ι → ↥(kolmogorovPreDomain₀ V σ hm χ)) (F : ↥(kolmogorovPreDomain₀ V σ hm χ)) :
    Filter.Tendsto (fun i ↦ kolmogorovGraphNorm V σ hm χ (u i - F)) l (𝓝 0) ↔
      Filter.Tendsto (fun i ↦ u i - F) l (𝓝 0) ∧
        Filter.Tendsto (fun i ↦ kolmogorovPreOp V σ hm χ
          ⟨(u i - F).1, by rw [kolmogorovPreOp_domain]; exact (u i - F).2⟩) l (𝓝 0) := by
  let a : ι → ℝ := fun i ↦ ‖u i - F‖
  let b : ι → ℝ := fun i ↦ ‖kolmogorovPreOp V σ hm χ
    ⟨(u i - F).1, by rw [kolmogorovPreOp_domain]; exact (u i - F).2⟩‖
  have hsum_eq : ∀ i, kolmogorovGraphNorm V σ hm χ (u i - F) = a i + b i := fun _ ↦ rfl
  constructor
  · intro hsum
    have h' := hsum.congr hsum_eq
    exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun i ↦ le_add_of_nonneg_right (norm_nonneg _)) h'),
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun i ↦ le_add_of_nonneg_left (norm_nonneg _)) h')⟩
  · rintro ⟨hu, hL⟩
    have hadd := (tendsto_zero_iff_norm_tendsto_zero.mp hu).add
      (tendsto_zero_iff_norm_tendsto_zero.mp hL)
    rw [add_zero] at hadd
    exact hadd.congr fun i ↦ (hsum_eq i).symm

/-- Closed Kolmogorov operator $(L, \mathcal{D}(L))$ on $\mathcal{C}$, defined as the
graph-norm closure of `(kolmogorovPreOp V σ hm χ, 𝒟₀(L))` (Definition 3.6 `\label{N4df}`). -/
def kolmogorovOpPMap :
    ↥(kolmogorovBanachSpace V σ hm χ) →ₗ.[ℝ] ↥(kolmogorovBanachSpace V σ hm χ) :=
  (kolmogorovPreOp V σ hm χ).closure

/-- Definitional unfolding of `kolmogorovOpPMap`. -/
theorem kolmogorovOpPMap_def :
    kolmogorovOpPMap V σ hm χ = (kolmogorovPreOp V σ hm χ).closure := by rfl

/-- Domain $\mathcal{D}(L) \subseteq \mathcal{C}$ of the closed Kolmogorov operator
(Definition 3.6 `\label{N4df}`). -/
def kolmogorovDomain : Submodule ℝ ↥(kolmogorovBanachSpace V σ hm χ) :=
  (kolmogorovOpPMap V σ hm χ).domain

/-- Definitional unfolding of `kolmogorovDomain`. -/
theorem kolmogorovDomain_def :
    kolmogorovDomain V σ hm χ = (kolmogorovOpPMap V σ hm χ).domain := by rfl

/-- `kolmogorovPreOp` is closable because it extends to the closed semigroup generator. -/
theorem isClosable_kolmogorovPreOp : (kolmogorovPreOp V σ hm χ).IsClosable :=
  (markovObsSemigroup V σ hm
    χ).toStronglyContinuousSemigroup.isClosed_generator.isClosable.leIsClosable
    (kolmogorovPreOp_le_generator V σ hm χ)

/-- `kolmogorovOpPMap` is a closed operator in $\mathcal{C}$ (Lemma 3.7 `\label{Bo1pn}`). -/
theorem isClosed_kolmogorovOpPMap : (kolmogorovOpPMap V σ hm χ).IsClosed :=
  (isClosable_kolmogorovPreOp V σ hm χ).closure_isClosed

private lemma generator_closure_eq_self :
    (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator.closure =
      (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator := by
  let G := (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator
  have hG_closed := (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.isClosed_generator
  have hgraph : G.closure.graph = G.graph := by
    refine Submodule.ext fun p ↦ ?_
    rw [← SetLike.mem_coe, ← SetLike.mem_coe,
      ← hG_closed.isClosable.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe,
      hG_closed.closure_eq]
  refine LinearPMap.ext ?_ ?_
  · ext x; simp only [LinearPMap.mem_domain_iff]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, by rwa [← hgraph]⟩
    · rintro ⟨y, hy⟩; exact ⟨y, by rwa [hgraph]⟩
  · intro x hx₁ hx₂
    have hmem : (x, G.closure ⟨x, hx₁⟩) ∈ G.graph := by
      rw [← hgraph]; exact (LinearPMap.mem_graph_iff G.closure).mpr ⟨⟨x, hx₁⟩, rfl, rfl⟩
    rcases (LinearPMap.mem_graph_iff G).mp hmem with ⟨z, hz1, hz2⟩
    dsimp only at hz1 hz2
    have hz_eq : z = ⟨x, hx₂⟩ := Subtype.ext hz1
    rw [← hz2, hz_eq]

/-- Ordering `kolmogorovOpPMap ≤ generator`. -/
theorem kolmogorovOpPMap_le_generator :
    kolmogorovOpPMap V σ hm χ ≤
      (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator := by
  have hG_closable :=
    (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.isClosed_generator.isClosable
  have hmono := hG_closable.closure_mono (kolmogorovPreOp_le_generator V σ hm χ)
  rwa [generator_closure_eq_self V σ hm χ] at hmono

/-- Inclusion $\mathcal{D}_0(L) \subseteq \mathcal{D}(L)$. -/
theorem kolmogorovPreDomain₀_le_kolmogorovDomain :
    kolmogorovPreDomain₀ V σ hm χ ≤ kolmogorovDomain V σ hm χ := by
  rw [← kolmogorovPreOp_domain V σ hm χ, kolmogorovDomain_def, kolmogorovOpPMap_def]
  exact (LinearPMap.le_closure (kolmogorovPreOp V σ hm χ)).1

/-- Inclusion of every shifted observable $F^{\theta_s}$ ($s \ge 0$) into $\mathcal{D}(L)$ via
Lemma 3.5. -/
theorem shiftedEvolvedObs_mem_kolmogorovDomain (θ : TestPotentialIdx) (s : ℝ≥0) :
    (⟨shiftedEvolvedObs V σ hm χ θ s 0,
      shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩ :
        ↥(kolmogorovBanachSpace V σ hm χ)) ∈ kolmogorovDomain V σ hm χ ∧
      ∀ hmem : (⟨shiftedEvolvedObs V σ hm χ θ s 0,
        shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩ :
          ↥(kolmogorovBanachSpace V σ hm χ)) ∈ (kolmogorovOpPMap V σ hm χ).domain,
        kolmogorovOpPMap V σ hm χ ⟨_, hmem⟩ =
          ⟨kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0,
            kolmogorovOpShiftedEvolvedObsBorel_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩ := by
  let A := kolmogorovPreOp V σ hm χ
  have hA_clos := isClosable_kolmogorovPreOp V σ hm χ
  let lam_n : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hlam_pos : ∀ n : ℕ, 0 < lam_n n := fun n ↦ by dsimp [lam_n]; positivity
  let u : ℕ → ↥(kolmogorovBanachSpace V σ hm χ) := fun n ↦
    lam_n n • resolventEvolvedObsC V σ hm χ θ s (hlam_pos n)
  let v : ℕ → ↥(kolmogorovBanachSpace V σ hm χ) := fun n ↦
    lam_n n • ⟨kolmogorovOpResolventEvolvedObsBorel V σ hm χ θ s (hlam_pos n),
      kolmogorovOpResolventEvolvedObsBorel_mem_kolmogorovBanachSpace V σ hm χ θ s (hlam_pos n)⟩
  have hu_mem : ∀ n : ℕ, u n ∈ A.domain := fun n ↦ by
    rw [kolmogorovPreOp_domain]
    exact Submodule.smul_mem _ (lam_n n)
      (Submodule.subset_span ⟨θ, s, lam_n n, hlam_pos n, rfl⟩)
  have hv_eq : ∀ n : ℕ, A ⟨u n, hu_mem n⟩ = v n := fun n ↦ by
    have hsplit : (⟨u n, hu_mem n⟩ : A.domain) =
        lam_n n • ⟨resolventEvolvedObsC V σ hm χ θ s (hlam_pos n), by
          rw [kolmogorovPreOp_domain]
          exact Submodule.subset_span ⟨θ, s, lam_n n, hlam_pos n, rfl⟩⟩ := rfl
    rw [hsplit, A.map_smul]
    congr 1; exact kolmogorovPreOp_resolventEvolvedObsC V σ hm χ θ s (hlam_pos n)
  have hpair_mem : ∀ n : ℕ, (u n, v n) ∈ A.graph := fun n ↦
    (LinearPMap.mem_graph_iff A).mpr ⟨⟨u n, hu_mem n⟩, rfl, hv_eq n⟩
  have hlam_tend : Filter.Tendsto lam_n Filter.atTop Filter.atTop :=
    tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  let F₀ : ↥(kolmogorovBanachSpace V σ hm χ) :=
    ⟨shiftedEvolvedObs V σ hm χ θ s 0, shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩
  let LF₀ : ↥(kolmogorovBanachSpace V σ hm χ) :=
    ⟨kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0,
      kolmogorovOpShiftedEvolvedObsBorel_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩
  have hu_tend : Filter.Tendsto u Filter.atTop (𝓝 F₀) :=
    tendsto_subtype_rng.mpr (((tendsto_smul_resolventEvolvedObs_atTop V σ hm χ θ s).comp
      hlam_tend).congr fun n ↦ by
        simp only [Function.comp_def, hlam_pos n, ↓reduceDIte, u, resolventEvolvedObs_def]; rfl)
  have hv_tend : Filter.Tendsto v Filter.atTop (𝓝 LF₀) :=
    tendsto_subtype_rng.mpr (((tendsto_smul_kolmogorovOp_resolventEvolvedObs_atTop V σ hm χ θ
      s).comp hlam_tend).congr fun n ↦ by
        simp only [Function.comp_def, hlam_pos n, ↓reduceDIte, v]; rfl)
  have hpt_closure : (F₀, LF₀) ∈ (kolmogorovOpPMap V σ hm χ).graph := by
    rw [kolmogorovOpPMap_def, ← hA_clos.graph_closure_eq_closure_graph,
      ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto (hu_tend.prodMk_nhds hv_tend)
      (Filter.Eventually.of_forall hpair_mem)
  rcases (LinearPMap.mem_graph_iff (kolmogorovOpPMap V σ hm χ)).mp hpt_closure with
    ⟨z, hz1, hz2⟩
  dsimp only at hz1 hz2
  have hmem : F₀ ∈ kolmogorovDomain V σ hm χ := by
    rw [kolmogorovDomain_def, ← hz1]; exact z.2
  refine ⟨hmem, fun hmem' ↦ ?_⟩
  have hz_eq : z = ⟨F₀, hmem'⟩ := Subtype.ext hz1
  rw [← hz_eq, hz2]

/-- Inclusion $\mathcal{C}_0 \subseteq \mathcal{D}(L)$. -/
theorem kolmogorovObsSpan₀_le_kolmogorovDomain :
    kolmogorovObsSpan₀ V σ hm χ ≤
      (kolmogorovDomain V σ hm χ).map (kolmogorovBanachSpace V σ hm χ).subtype := by
  rw [kolmogorovObsSpan₀_def, Submodule.span_le]
  intro F hF
  rcases (mem_kolmogorovObsGen_iff V σ hm χ).mp hF with ⟨θ, s, _, rfl⟩
  exact ⟨⟨shiftedEvolvedObs V σ hm χ θ (s : ℝ≥0) 0,
      shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ (s : ℝ≥0) 0⟩,
    (shiftedEvolvedObs_mem_kolmogorovDomain V σ hm χ θ (s : ℝ≥0)).1, rfl⟩

/-- $\mathcal{D}(L)$ is dense in $\mathcal{C}$ (Lemma 3.7 `\label{Bo1pn}`). -/
theorem dense_kolmogorovDomain :
    Dense (kolmogorovDomain V σ hm χ : Set ↥(kolmogorovBanachSpace V σ hm χ)) := by
  rw [Metric.dense_iff]
  intro F ε hε
  let f : BoundedBorelMap (MarkedConfig V σ) ℝ := F.1
  have hF_cl : f ∈
      closure (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := by
    have hf2 : f ∈ kolmogorovBanachSpace V σ hm χ := F.2
    rw [kolmogorovBanachSpace_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hf2
    exact hf2
  obtain ⟨G, hG_mem, hGF⟩ := Metric.mem_closure_iff.mp hF_cl ε hε
  obtain ⟨G', hG'_dom, rfl⟩ := kolmogorovObsSpan₀_le_kolmogorovDomain V σ hm χ hG_mem
  exact ⟨G', mem_ball.mpr (by simpa [Subtype.dist_eq, dist_comm, f] using hGF), hG'_dom⟩

/-- `kolmogorovOpPMap` is dissipative on $\mathcal{C}$. -/
theorem isDissipative_kolmogorovOpPMap :
    TauCeti.Semigroups.IsDissipative (kolmogorovOpPMap V σ hm χ) :=
  (markovObsSemigroup V σ hm χ).isDissipative_generator.of_le
    (kolmogorovOpPMap_le_generator V σ hm χ)

/-- Range of $\lambda I - L$ on $\mathcal{D}(L)$ is closed in $\mathcal{C}$. -/
private lemma isClosed_range_smul_sub_kolmogorovOpPMap {lam : ℝ} (hlam : 0 < lam) :
    IsClosed (Set.range fun F : (kolmogorovOpPMap V σ hm χ).domain ↦
      lam • (F : ↥(kolmogorovBanachSpace V σ hm χ)) - kolmogorovOpPMap V σ hm χ F) := by
  let A := kolmogorovOpPMap V σ hm χ
  have hdiss := isDissipative_kolmogorovOpPMap V σ hm χ
  have hclosed := isClosed_kolmogorovOpPMap V σ hm χ
  refine IsSeqClosed.isClosed fun y yn hyn hy ↦ ?_
  choose xn hxn using hyn
  have hx_cauchy : CauchySeq fun n ↦ (xn n : ↥(kolmogorovBanachSpace V σ hm χ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (lam * ε) (mul_pos hlam hε)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hj_eq : lam • (xn j : ↥(kolmogorovBanachSpace V σ hm χ)) - A (xn j) = y j := hxn j
    have hk_eq : lam • (xn k : ↥(kolmogorovBanachSpace V σ hm χ)) - A (xn k) = y k := hxn k
    have hdiff : lam • ((xn j - xn k : A.domain) : ↥(kolmogorovBanachSpace V σ hm χ)) -
        A (xn j - xn k) = y j - y k := by
      rw [A.map_sub, Submodule.coe_sub, smul_sub, ← hj_eq, ← hk_eq]; abel
    have hbd := hdiss.norm_le_of_smul_sub_eq hlam hdiff
    rw [dist_eq_norm, ← Submodule.coe_sub]
    calc ‖((xn j - xn k : A.domain) : ↥(kolmogorovBanachSpace V σ hm χ))‖
        ≤ ‖y j - y k‖ / lam := hbd
      _ < (lam * ε) / lam := by
          refine div_lt_div_of_pos_right ?_ hlam
          simpa [dist_eq_norm] using hN j hj k hk
      _ = ε := mul_div_cancel_left₀ ε hlam.ne'
  obtain ⟨x, hx_tend⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hAx_tend : Filter.Tendsto (fun n ↦ A (xn n)) Filter.atTop (𝓝 (lam • x - yn)) := by
    have heq : (fun n ↦ A (xn n)) = fun n ↦
        lam • (xn n : ↥(kolmogorovBanachSpace V σ hm χ)) - y n := funext fun n ↦ by
      have hn : lam • (xn n : ↥(kolmogorovBanachSpace V σ hm χ)) - A (xn n) = y n := hxn n
      rw [← hn]; abel
    rw [heq]; exact (tendsto_const_nhds.smul hx_tend).sub hy
  have hpair_mem : ∀ n, ((xn n : ↥(kolmogorovBanachSpace V σ hm χ)), A (xn n)) ∈ A.graph :=
    fun n ↦ (LinearPMap.mem_graph_iff A).mpr ⟨xn n, rfl, rfl⟩
  have hclosed_set : IsClosed (A.graph : Set (↥(kolmogorovBanachSpace V σ hm χ) ×
      ↥(kolmogorovBanachSpace V σ hm χ))) := hclosed
  have hlim_mem : (x, lam • x - yn) ∈ A.graph :=
    hclosed_set.mem_of_tendsto (hx_tend.prodMk_nhds hAx_tend)
      (Filter.Eventually.of_forall hpair_mem)
  rcases (LinearPMap.mem_graph_iff A).mp hlim_mem with ⟨z, hz1, hz2⟩
  dsimp only at hz1 hz2
  refine ⟨z, ?_⟩
  dsimp only; rw [hz1, hz2]; abel

private lemma kolmogorovOpPMap_resolventEvolvedObsC (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ hdom : resolventEvolvedObsC V σ hm χ θ s hlam ∈ (kolmogorovOpPMap V σ hm χ).domain,
      lam • resolventEvolvedObsC V σ hm χ θ s hlam -
          kolmogorovOpPMap V σ hm χ ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hdom⟩ =
        ⟨shiftedEvolvedObs V σ hm χ θ s 0,
          shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩ := by
  have hdom_pre : resolventEvolvedObsC V σ hm χ θ s hlam ∈ (kolmogorovPreOp V σ hm χ).domain := by
    rw [kolmogorovPreOp_domain]
    exact Submodule.subset_span ⟨θ, s, lam, hlam, rfl⟩
  have hdom_cl : resolventEvolvedObsC V σ hm χ θ s hlam ∈ (kolmogorovOpPMap V σ hm χ).domain :=
    kolmogorovPreDomain₀_le_kolmogorovDomain V σ hm χ
      (by rw [kolmogorovPreOp_domain] at hdom_pre; exact hdom_pre)
  obtain ⟨z, hz1, hz2⟩ := LinearPMap.exists_of_le
    (LinearPMap.le_closure (kolmogorovPreOp V σ hm χ))
    ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hdom_pre⟩
  refine ⟨hdom_cl, ?_⟩
  have hz_eq : z = ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hdom_cl⟩ := Subtype.ext hz1.symm
  change lam • resolventEvolvedObsC V σ hm χ θ s hlam -
      (kolmogorovPreOp V σ hm χ).closure ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hdom_cl⟩ = _
  rw [← hz_eq, ← hz2, kolmogorovPreOp_resolventEvolvedObsC V σ hm χ θ s hlam]
  ext γ
  simp [resolventEvolvedObs_def, kolmogorovOpResolventEvolvedObsBorel_def]

/-- For every $\lambda > 0$, $\lambda I - L : \mathcal{D}(L) \to \mathcal{C}$ is surjective. -/
theorem surjective_smul_sub_kolmogorovOpPMap {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective fun F : (kolmogorovOpPMap V σ hm χ).domain ↦
      lam • (F : ↥(kolmogorovBanachSpace V σ hm χ)) - kolmogorovOpPMap V σ hm χ F := by
  intro y
  let A := kolmogorovOpPMap V σ hm χ
  let Rset : Set ↥(kolmogorovBanachSpace V σ hm χ) :=
    Set.range fun F : A.domain ↦ lam • (F : ↥(kolmogorovBanachSpace V σ hm χ)) - A F
  have hR_zero : (0 : ↥(kolmogorovBanachSpace V σ hm χ)) ∈ Rset :=
    ⟨0, by simp [A.map_zero]⟩
  have hR_add : ∀ a b, a ∈ Rset → b ∈ Rset → a + b ∈ Rset := by
    rintro a b ⟨F₁, rfl⟩ ⟨F₂, rfl⟩
    refine ⟨F₁ + F₂, ?_⟩
    dsimp only; rw [A.map_add, Submodule.coe_add, smul_add]; abel
  have hR_smul : ∀ (c : ℝ) a, a ∈ Rset → c • a ∈ Rset := by
    rintro c a ⟨F, rfl⟩
    refine ⟨c • F, ?_⟩
    dsimp only; rw [A.map_smul, SetLike.val_smul, smul_sub, smul_comm]
  let Rsub : Submodule ℝ ↥(kolmogorovBanachSpace V σ hm χ) :=
    { carrier := Rset, zero_mem' := hR_zero,
      add_mem' := fun {a b} ↦ hR_add a b, smul_mem' := fun c {a} ↦ hR_smul c a }
  have hgen_sub : ∀ (θ : TestPotentialIdx) (s : ℝ≥0),
      (⟨shiftedEvolvedObs V σ hm χ θ s 0,
        shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩ :
          ↥(kolmogorovBanachSpace V σ hm χ)) ∈ Rsub := fun θ s ↦ by
    obtain ⟨hdom_cl, hL⟩ := kolmogorovOpPMap_resolventEvolvedObsC V σ hm χ θ s hlam
    change _ ∈ Rset; exact ⟨⟨resolventEvolvedObsC V σ hm χ θ s hlam, hdom_cl⟩, hL⟩
  let fy : BoundedBorelMap (MarkedConfig V σ) ℝ := y.1
  have hy_cl : fy ∈
      closure (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := by
    have hy2 : fy ∈ kolmogorovBanachSpace V σ hm χ := y.2
    rw [kolmogorovBanachSpace_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hy2
    exact hy2
  have hR_dense : y ∈ Rset := by
    have hy_dense : y ∈ closure Rset := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨G, hG_mem, hGy⟩ := Metric.mem_closure_iff.mp hy_cl ε hε
      have hG_sub : ∀ G ∈ kolmogorovObsSpan₀ V σ hm χ,
          ∃ G' : ↥(kolmogorovBanachSpace V σ hm χ),
            (G' : BoundedBorelMap (MarkedConfig V σ) ℝ) = G ∧ G' ∈ Rsub := by
        intro G₀ hG₀
        rw [kolmogorovObsSpan₀_def] at hG₀
        induction hG₀ using Submodule.span_induction with
        | mem a ha =>
          rcases (mem_kolmogorovObsGen_iff V σ hm χ).mp ha with ⟨θ, s, _, rfl⟩
          exact ⟨_, rfl, hgen_sub θ (s : ℝ≥0)⟩
        | zero => exact ⟨0, rfl, Rsub.zero_mem⟩
        | add a b _ _ iha ihb =>
          rcases iha with ⟨a', ha', haR⟩; rcases ihb with ⟨b', hb', hbR⟩
          exact ⟨a' + b', by simp [ha', hb'], Rsub.add_mem haR hbR⟩
        | smul c a _ iha =>
          rcases iha with ⟨a', ha', haR⟩
          exact ⟨c • a', by simp [ha'], Rsub.smul_mem c haR⟩
      obtain ⟨G', hG'_eq, hG'_mem⟩ := hG_sub G hG_mem
      have hG'_set : G' ∈ Rset := hG'_mem
      exact ⟨G', hG'_set, by simpa [Subtype.dist_eq, hG'_eq, dist_comm, fy] using hGy⟩
    rwa [(isClosed_range_smul_sub_kolmogorovOpPMap V σ hm χ hlam).closure_eq] at hy_dense
  exact hR_dense

/-- `kolmogorovOpPMap` is m-dissipative on $\mathcal{C}$ (Lemma 3.7 `\label{Bo1pn}`). -/
theorem isMDissipative_kolmogorovOpPMap :
    TauCeti.Semigroups.IsMDissipative (kolmogorovOpPMap V σ hm χ) :=
  (isDissipative_kolmogorovOpPMap V σ hm χ).isMDissipative zero_lt_one
    (surjective_smul_sub_kolmogorovOpPMap V σ hm χ zero_lt_one)

/-- Every $\lambda > 0$ lies in the resolvent set of `(L, 𝒟(L))` (Lemma 3.7 `\label{Bo1pn}`). -/
theorem mem_resolventSet_kolmogorovOpPMap {lam : ℝ} (hlam : 0 < lam) :
    lam ∈ LinearPMap.resolventSet (kolmogorovOpPMap V σ hm χ) :=
  (isMDissipative_kolmogorovOpPMap V σ hm χ).mem_resolventSet hlam

/-- Resolvent operator norm bound $\|R_\lambda(L)\| \le 1/\lambda$ for $\lambda > 0$ (Lemma 3.7
`\label{Bo1pn}`). -/
theorem norm_resolvent_kolmogorovOpPMap_le {lam : ℝ} (hlam : 0 < lam) :
    ‖LinearPMap.resolvent (kolmogorovOpPMap V σ hm χ) lam‖ ≤ 1 / lam := by
  simpa only [one_div] using (isMDissipative_kolmogorovOpPMap V σ hm χ).norm_resolvent_le hlam

/-- Resolvent action $R_\lambda(L) F^{\theta_s} = F_{\lambda, \theta_s}$ for $\lambda > 0$ and
$s \ge 0$ (Lemma 3.7 `\label{Bo1pn}`). -/
theorem resolvent_kolmogorovOpPMap_shiftedEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) {lam : ℝ}
    (hlam : 0 < lam) :
    LinearPMap.resolvent (kolmogorovOpPMap V σ hm χ) lam
        ⟨shiftedEvolvedObs V σ hm χ θ s 0,
          shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩ =
      resolventEvolvedObsC V σ hm χ θ s hlam := by
  obtain ⟨hdom_cl, hL⟩ := kolmogorovOpPMap_resolventEvolvedObsC V σ hm χ θ s hlam
  have hinv := LinearPMap.resolvent_smul_sub_apply
    (mem_resolventSet_kolmogorovOpPMap V σ hm χ hlam)
    ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hdom_cl⟩
  change LinearPMap.resolvent (kolmogorovOpPMap V σ hm χ) lam
    (lam • resolventEvolvedObsC V σ hm χ θ s hlam -
      kolmogorovOpPMap V σ hm χ ⟨resolventEvolvedObsC V σ hm χ θ s hlam, hdom_cl⟩) = _ at hinv
  rwa [hL] at hinv

/-- Equality of `(L, 𝒟(L))` with the infinitesimal generator of `markovObsSemigroup`. -/
theorem kolmogorovOpPMap_eq_generator :
    kolmogorovOpPMap V σ hm χ =
      (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator := by
  let A := kolmogorovOpPMap V σ hm χ
  let G := (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator
  have hle := kolmogorovOpPMap_le_generator V σ hm χ
  refine LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun x hxG ↦ ?_)
  obtain ⟨z, hz⟩ := surjective_smul_sub_kolmogorovOpPMap V σ hm χ zero_lt_one
    ((1 : ℝ) • x - G ⟨x, hxG⟩)
  obtain ⟨z', hz'1, hz'2⟩ := LinearPMap.exists_of_le hle z
  have hG_inj := (markovObsSemigroup V σ hm χ).isDissipative_generator.smul_sub_injective
    zero_lt_one
  have hGeq :
      (1 : ℝ) • (z' : ↥(kolmogorovBanachSpace V σ hm χ)) - G z' = (1 : ℝ) • x - G ⟨x, hxG⟩ := by
    rw [← hz'1, ← hz'2]; exact hz
  have hsub : z' = ⟨x, hxG⟩ := hG_inj hGeq
  have hzx : (z : ↥(kolmogorovBanachSpace V σ hm χ)) = x := by
    rw [hz'1]; exact congrArg Subtype.val hsub
  rw [← hzx]; exact z.2

/-- Hille–Yosida $C_0$-contraction semigroup $S(t) : \mathcal{C} \to_{\mathrm{L}} \mathcal{C}$
generated by $(L, \mathcal{D}(L))$ (Theorem 3.8 `\label{i1tm}`). -/
def kolmogorovSemigroup :
    TauCeti.Semigroups.ContractionSemigroup ↥(kolmogorovBanachSpace V σ hm χ) :=
  let hres : ∀ lam : ℝ, 0 < lam → lam ∈ LinearPMap.resolventSet (kolmogorovOpPMap V σ hm χ) :=
    fun _ hlam ↦ mem_resolventSet_kolmogorovOpPMap V σ hm χ hlam
  let hpow : ∀ n : ℕ, 1 ≤ n → ∀ lam : ℝ, 0 < lam →
      ‖LinearPMap.resolvent (kolmogorovOpPMap V σ hm χ) lam ^ n‖ ≤ 1 / (lam - 0) ^ n :=
    fun n _ lam hlam ↦ by
      rw [sub_zero, one_div, ← inv_pow]
      exact (norm_pow_le' _ (by omega)).trans
        (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_resolvent_kolmogorovOpPMap_le V σ hm χ hlam).trans_eq (one_div lam)) n)
  let S := TauCeti.Semigroups.hilleYosidaSemigroup (A := kolmogorovOpPMap V σ hm χ)
    (M := 1) (omega := 0) le_rfl hres hpow (dense_kolmogorovDomain V σ hm χ)
  have hS_gen : S.generator = kolmogorovOpPMap V σ hm χ :=
    TauCeti.Semigroups.hilleYosidaSemigroup_generator
      le_rfl hres hpow (dense_kolmogorovDomain V σ hm χ)
  have hS_eq : S = (markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
      (hS_gen.trans (kolmogorovOpPMap_eq_generator V σ hm χ))
  { toStronglyContinuousSemigroup := S
    contracting := fun t ↦ by
      rw [hS_eq]
      exact (markovObsSemigroup V σ hm χ).contracting t }

/-- Generator of `kolmogorovSemigroup` equals `kolmogorovOpPMap`. -/
theorem kolmogorovSemigroup_generator :
    (kolmogorovSemigroup V σ hm χ).toStronglyContinuousSemigroup.generator =
      kolmogorovOpPMap V σ hm χ := by
  dsimp only [kolmogorovSemigroup]
  exact TauCeti.Semigroups.hilleYosidaSemigroup_generator
    le_rfl _ _ (dense_kolmogorovDomain V σ hm χ)

/-- Identification of the Hille–Yosida semigroup with `markovObsSemigroup`. -/
theorem kolmogorovSemigroup_eq_markovObsSemigroup :
    kolmogorovSemigroup V σ hm χ = markovObsSemigroup V σ hm χ :=
  TauCeti.Semigroups.ContractionSemigroup.eq_of_generator_eq
    ((kolmogorovSemigroup_generator V σ hm χ).trans
      (kolmogorovOpPMap_eq_generator V σ hm χ))

/-- Exact semigroup operator norm $\|S(t)\| = 1$ (Theorem 3.8 `\label{i1tm}`). -/
theorem norm_kolmogorovSemigroup_eq_one (t : ℝ≥0) :
    ‖kolmogorovSemigroup V σ hm χ t‖ = 1 := by
  rw [kolmogorovSemigroup_eq_markovObsSemigroup]
  exact norm_markovObsSemigroup_eq_one V σ hm χ t

/-- Theorem 3.8: for each $F \in \mathcal{D}(L)$, there is a unique
continuously differentiable classical solution $t \mapsto F_t \in \mathcal{D}(L) \subset
\mathcal{C}$ of the Kolmogorov Cauchy problem $\partial_t F_t = L F_t$, $F_0 = F$, namely
$F_t = S(t) F$. -/
theorem existsUnique_isClassicalSolution_kolmogorovOpPMap
    (F : (kolmogorovOpPMap V σ hm χ).domain) :
    ∃ u : ℝ → ↥(kolmogorovBanachSpace V σ hm χ),
      TauCeti.Semigroups.IsClassicalSolution (kolmogorovOpPMap V σ hm χ)
        (F : ↥(kolmogorovBanachSpace V σ hm χ)) u ∧
      (∀ v : ℝ → ↥(kolmogorovBanachSpace V σ hm χ),
        TauCeti.Semigroups.IsClassicalSolution (kolmogorovOpPMap V σ hm χ)
          (F : ↥(kolmogorovBanachSpace V σ hm χ)) v → Set.EqOn v u (Set.Ici 0)) ∧
      (∀ t : ℝ≥0, u (t : ℝ) =
        kolmogorovSemigroup V σ hm χ t (F : ↥(kolmogorovBanachSpace V σ hm χ))) := by
  have hgen := kolmogorovSemigroup_generator V σ hm χ
  let S := (kolmogorovSemigroup V σ hm χ).toStronglyContinuousSemigroup
  let F_S : S.domain := ⟨F.1, by
    rw [← TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain, hgen]; exact F.2⟩
  let u : ℝ → ↥(kolmogorovBanachSpace V σ hm χ) := fun t ↦ S.realOperator t F_S
  have hu_S : TauCeti.Semigroups.IsClassicalSolution S.generator
      (F_S : ↥(kolmogorovBanachSpace V σ hm χ)) u :=
    S.isClassicalSolution_realOperator F_S
  have hu_sol : TauCeti.Semigroups.IsClassicalSolution (kolmogorovOpPMap V σ hm χ)
      (F : ↥(kolmogorovBanachSpace V σ hm χ)) u := by
    change TauCeti.Semigroups.IsClassicalSolution (kolmogorovOpPMap V σ hm χ)
      (F_S : ↥(kolmogorovBanachSpace V σ hm χ)) u
    rwa [← hgen]
  refine ⟨u, hu_sol, fun v hv ↦ ?_, fun t ↦ ?_⟩
  · have hv' : TauCeti.Semigroups.IsClassicalSolution S.generator
        (F_S : ↥(kolmogorovBanachSpace V σ hm χ)) v := by
      change TauCeti.Semigroups.IsClassicalSolution (kolmogorovOpPMap V σ hm χ)
        (F_S : ↥(kolmogorovBanachSpace V σ hm χ)) v at hv
      rw [← hgen] at hv; exact hv
    exact TauCeti.Semigroups.IsClassicalSolution.unique hv' hu_S
  · dsimp only [u]
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_coe]
    rfl

/-- Repaired Theorem 3.8 explicit solution: starting from $F^{\theta_s}$ ($s \ge 0$,
$\theta \in \Theta$), the unique classical solution is $F_t^{\theta_s} = \exp(\int_0^t \int_X
\theta_s(x, \alpha) e^{-M(x, \alpha)}\, \chi(dx)\, d\alpha) F^{\theta_{t+s}}$. -/
theorem isClassicalSolution_shiftedEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) :
    let F₀ : ↥(kolmogorovBanachSpace V σ hm χ) :=
      ⟨shiftedEvolvedObs V σ hm χ θ s 0,
        shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s 0⟩
    let u : ℝ → ↥(kolmogorovBanachSpace V σ hm χ) := fun t ↦
      ⟨shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal t),
        shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s (Real.toNNReal t)⟩
    TauCeti.Semigroups.IsClassicalSolution (kolmogorovOpPMap V σ hm χ) F₀ u ∧
    ∀ (t : ℝ≥0) (γ : MarkedConfig V σ),
      (u (t : ℝ) : BoundedBorelMap (MarkedConfig V σ) ℝ) γ =
        Real.exp (∫ α in (0 : ℝ)..(t : ℝ), ∫ x,
          evolvedTheta V.toSpatialTestSeq σ m θ s x (Real.toNNReal α) *
            Real.exp (-cumHazard m x (Real.toNNReal α)) ∂χ) *
          Real.exp (-markedSum γ (evolvedPotential V.toSpatialTestSeq σ m θ (t + s))) := by
  intro F₀ u
  have hF₀_dom : F₀ ∈ (kolmogorovOpPMap V σ hm χ).domain :=
    (shiftedEvolvedObs_mem_kolmogorovDomain V σ hm χ θ s).1
  obtain ⟨u', hu'_sol, hu'_uniq, hu'_eval⟩ :=
    existsUnique_isClassicalSolution_kolmogorovOpPMap V σ hm χ ⟨F₀, hF₀_dom⟩
  have hu_eq : ∀ t : ℝ≥0, u (t : ℝ) = u' (t : ℝ) := fun t ↦ by
    rw [hu'_eval t, kolmogorovSemigroup_eq_markovObsSemigroup]
    apply Subtype.ext
    dsimp only [u]
    rw [markovObsSemigroup_apply, Real.toNNReal_coe]
    change shiftedEvolvedObs V σ hm χ θ s t =
      markovBorelOp V σ hm χ t (shiftedEvolvedObs V σ hm χ θ s 0)
    rw [markovBorelOp_shiftedEvolvedObs_zero]
  have hu_eqOn : Set.EqOn u u' (Set.Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    have h1 := hu_eq (Real.toNNReal t)
    rwa [Real.coe_toNNReal t ht] at h1
  have hu_sol : TauCeti.Semigroups.IsClassicalSolution (kolmogorovOpPMap V σ hm χ) F₀ u := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff] at hu'_sol ⊢
    obtain ⟨hu'0, u'd, hu'd_cont, hu'd_step⟩ := hu'_sol
    refine ⟨?_, u'd, hu'd_cont, fun t ht ↦ ?_⟩
    · change ⟨shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal 0), _⟩ = F₀; simp [F₀]
    · obtain ⟨hut, hderiv, heval⟩ := hu'd_step t ht
      have heq_t : u t = u' t := hu_eqOn ht
      refine ⟨heq_t ▸ hut, hderiv.congr (fun r (hr : 0 ≤ r) ↦ hu_eqOn hr) heq_t, ?_⟩
      convert heval using 2
      exact Subtype.ext heq_t
  refine ⟨hu_sol, fun t γ ↦ ?_⟩
  simp only [u, Real.toNNReal_coe]
  exact shiftedEvolvedObs_eval V σ hm χ θ s t γ

/-- Erratum counterexample to `(\ref{i7})` (`arXiv:2112.04992v1`, lines 1725–1729): on `ℝ` with
`χ = volume`, `m ≡ 1`, `s = 0`, `t = 1`, and `γ = ∅`, omitting $e^{-M(x, \alpha)} = e^{-\alpha}$
gives a strictly smaller value than the true solution $F_1^{\theta_0}(\varnothing)$. -/
theorem not_eq_naive_i7_real :
    let V := canonicalSpatialTestFamily ℝ
    let σ := canonicalAgeExponentSeq
    let χ : Measure ℝ := volume
    let m : ℝ → ℝ≥0 → ℝ := fun _ _ ↦ 1
    ∃ θ : TestPotentialIdx,
      shiftedEvolvedObs V σ isDepartureRate_const_one χ θ 0 1 ∅ ≠
        Real.exp (∫ α in (0 : ℝ)..(1 : ℝ),
          ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ 0 x (Real.toNNReal α) ∂χ) *
          Real.exp (-markedSum (∅ : MarkedConfig V σ)
            (evolvedPotential V.toSpatialTestSeq σ m θ (1 + 0))) := by
  intro V σ χ m
  obtain ⟨s, c, hc_pos, hge⟩ := V.exists_ge_on_compact (isCompact_singleton (x := (0 : ℝ)))
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp
    ((V.continuous_seq s).continuousAt (x := 0)) (c / 2) (half_pos hc_pos)
  let θ : TestPotentialIdx := TestPotentialIdx.single (s, 1, 1)
  refine ⟨θ, ?_⟩
  rw [shiftedEvolvedObs_eval V σ isDepartureRate_const_one χ θ 0 1 ∅, markedSum_empty, neg_zero,
    Real.exp_zero, mul_one, mul_one]
  refine ne_of_gt (Real.exp_lt_exp.mpr ?_)
  have hm_eq : ∀ (x : ℝ) (α : ℝ≥0), cumHazard m x α = (α : ℝ) := fun x α ↦ by
    simp [cumHazard_def, m]
  let fNaive : ℝ → ℝ := fun α ↦
    ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ 0 x (Real.toNNReal α) ∂χ
  let fTrue : ℝ → ℝ := fun α ↦ Real.exp (-(Real.toNNReal α : ℝ)) * fNaive α
  have hfTrue_eq : ∀ α : ℝ,
      (∫ x, evolvedTheta V.toSpatialTestSeq σ (fun _ _ ↦ 1) θ 0 x (Real.toNNReal α) *
        Real.exp (-cumHazard (fun _ _ ↦ 1) x (Real.toNNReal α)) ∂χ) = fTrue α := fun α ↦ by
    have hrew : (fun x ↦ evolvedTheta V.toSpatialTestSeq σ m θ 0 x (Real.toNNReal α) *
          Real.exp (-cumHazard m x (Real.toNNReal α))) =
        fun x ↦ Real.exp (-(Real.toNNReal α : ℝ)) *
          evolvedTheta V.toSpatialTestSeq σ m θ 0 x (Real.toNNReal α) := by
      ext x; rw [hm_eq, mul_comm]
    change (∫ x, evolvedTheta V.toSpatialTestSeq σ m θ 0 x (Real.toNNReal α) *
      Real.exp (-cumHazard m x (Real.toNNReal α)) ∂χ) = fTrue α
    rw [hrew, integral_const_mul]
  have hL_eq : (∫ α in (0 : ℝ)..(1 : ℝ),
      ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ 0 x (Real.toNNReal α) ∂χ) =
      ∫ α in (0 : ℝ)..(1 : ℝ), fNaive α := rfl
  have hR_eq : (∫ u in (0 : ℝ)..((1 : ℝ≥0) : ℝ),
      ∫ x, evolvedTheta V.toSpatialTestSeq σ (fun _ _ ↦ 1) θ 0 x (Real.toNNReal u) *
        Real.exp (-cumHazard (fun _ _ ↦ 1) x (Real.toNNReal u)) ∂χ) =
      ∫ u in (0 : ℝ)..(1 : ℝ), fTrue u := by
    rw [NNReal.coe_one]
    exact intervalIntegral.integral_congr fun u _ ↦ hfTrue_eq u
  rw [hL_eq, hR_eq]
  have hfNaive_cont : Continuous fNaive := by
    obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_evolvedTheta V.toSpatialTestSeq σ m θ
    have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
    have hb_int : Integrable (K.indicator (fun _ : ℝ ↦ (1 : ℝ))) χ := by
      rw [integrable_indicator_iff hK_meas]
      exact integrableOn_const hK.measure_lt_top.ne eNorm_ne_top
    refine continuous_of_dominated (μ := χ) (bound := K.indicator (fun _ : ℝ ↦ (1 : ℝ)))
      (fun α ↦ ((continuous_evolvedTheta V.toSpatialTestSeq σ isDepartureRate_const_one θ).comp
        (continuous_const.prodMk (continuous_id.prodMk
          continuous_const))).measurable.aestronglyMeasurable)
      (fun α ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx, abs_of_nonpos
            (evolvedTheta_nonpos V.toSpatialTestSeq σ m θ 0 x _)]
          linarith [one_add_evolvedTheta_pos V.toSpatialTestSeq σ
            isDepartureRate_const_one θ 0 x (Real.toNNReal α)]
        · rw [Set.indicator_of_notMem hx, hsupp x hx, abs_zero])
      hb_int
      (Filter.Eventually.of_forall fun x ↦
        (continuous_evolvedTheta V.toSpatialTestSeq σ isDepartureRate_const_one θ).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_real_toNNReal)))
  have hfTrue_cont : Continuous fTrue :=
    (Real.continuous_exp.comp (NNReal.continuous_coe.comp continuous_real_toNNReal).neg).mul
      hfNaive_cont
  have hfNaive_nonpos : ∀ α : ℝ, fNaive α ≤ 0 := fun α ↦
    integral_nonpos fun x ↦ evolvedTheta_nonpos V.toSpatialTestSeq σ m θ 0 x (Real.toNNReal α)
  have hf_le : ∀ α : ℝ, fNaive α ≤ fTrue α := fun α ↦ by
    have hexp_le : Real.exp (-(Real.toNNReal α : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.toNNReal α).coe_nonneg)
    have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hexp_le) (hfNaive_nonpos α)
    dsimp only [fTrue]; linarith
  have hfNaive_neg_half : fNaive (1 / 2) < 0 := by
    let αh : ℝ≥0 := Real.toNNReal (1 / 2)
    let wpos : ℝ := (c / 2) * markTestW σ 1 1 αh
    have hwpos : 0 < wpos := mul_pos (half_pos hc_pos) (markTestW_pos σ 1 1 αh)
    let η : ℝ := 1 - Real.exp (-wpos)
    have hη_pos : 0 < η := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hwpos))
    have hball_le : ∀ x : ℝ, (Metric.ball (0 : ℝ) δ).indicator (fun _ ↦ η) x ≤
        -evolvedTheta V.toSpatialTestSeq σ m θ 0 x αh := fun x ↦ by
      by_cases hx : x ∈ Metric.ball (0 : ℝ) δ
      · rw [Set.indicator_of_mem hx, evolvedTheta_zero, testPotentialTheta_def,
          testPotentialG_single, compoundTestG_def]
        have hx_dist : |V s x - V s 0| < c / 2 := by
          simpa [Real.dist_eq] using hδ_spec (by simpa [Metric.mem_ball] using hx)
        have hVx : c / 2 < V s x := by
          have hc0 : c ≤ V s 0 := hge 0 rfl
          linarith [(abs_lt.mp hx_dist).1]
        have hgw : wpos ≤ V s x * markTestW σ 1 1 αh :=
          mul_le_mul_of_nonneg_right hVx.le (markTestW_pos σ 1 1 αh).le
        have hexp : Real.exp (-(V s x * markTestW σ 1 1 αh)) ≤ Real.exp (-wpos) :=
          Real.exp_le_exp.mpr (neg_le_neg hgw)
        dsimp only [η]; linarith
      · rw [Set.indicator_of_notMem hx, neg_nonneg]
        exact evolvedTheta_nonpos V.toSpatialTestSeq σ m θ 0 x αh
    have hind_int : Integrable ((Metric.ball (0 : ℝ) δ).indicator (fun _ ↦ η)) χ := by
      rw [integrable_indicator_iff measurableSet_ball]
      exact integrableOn_const (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top) eNorm_ne_top
    have hrhs_int : Integrable (fun x ↦ -evolvedTheta V.toSpatialTestSeq σ m θ 0 x αh) χ :=
      (integrable_evolvedTheta χ V.toSpatialTestSeq σ isDepartureRate_const_one θ 0 αh).neg
    have hint_le := integral_mono hind_int hrhs_int hball_le
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul] at hint_le
    have hvol : 0 < χ.real (Metric.ball (0 : ℝ) δ) := by
      rw [measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
      positivity
    have hneg_f : -fNaive (1 / 2) = ∫ x, -evolvedTheta V.toSpatialTestSeq σ m θ 0 x αh ∂χ := by
      dsimp only [fNaive]; exact (integral_neg _).symm
    nlinarith [mul_pos hvol hη_pos]
  have hf_lt_half : fNaive (1 / 2) < fTrue (1 / 2) := by
    have hexp_lt : Real.exp (-(Real.toNNReal (1 / 2 : ℝ) : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [Real.coe_toNNReal _ (by norm_num)]; norm_num)
    have hpos_prod := mul_pos (sub_pos.mpr hexp_lt) (neg_pos.mpr hfNaive_neg_half)
    dsimp only [fTrue]; linarith
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    hfNaive_cont.continuousOn hfTrue_cont.continuousOn (fun α _ ↦ hf_le α)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hf_lt_half⟩

end DomainClosureAndHilleYosida

/-! ### Martingale problem and stationary distributions -/

section MartingaleAndStationaryDefs

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]

/-- Function set $\mathcal{D}(L) \subseteq (\widehat{\Gamma} \to \mathbb{R})$ viewed inside the
ambient space of real-valued functions on $\widehat{\Gamma}$ (for `IsMartingaleProblemSolution`). -/
def kolmogorovDomainSet : Set (MarkedConfig V σ → ℝ) :=
  {f | ∃ F ∈ kolmogorovDomain V σ hm χ, ⇑(F : BoundedBorelMap (MarkedConfig V σ) ℝ) = f}

/-- Definitional unfolding of `kolmogorovDomainSet`. -/
theorem kolmogorovDomainSet_def :
    kolmogorovDomainSet V σ hm χ =
      {f | ∃ F ∈ kolmogorovDomain V σ hm χ, ⇑(F : BoundedBorelMap (MarkedConfig V σ) ℝ) = f} :=
  by rfl

/-- Membership characterization for `kolmogorovDomainSet`. -/
@[simp, grind =] theorem mem_kolmogorovDomainSet_iff {f : MarkedConfig V σ → ℝ} :
    f ∈ kolmogorovDomainSet V σ hm χ ↔
      ∃ F ∈ kolmogorovDomain V σ hm χ, ⇑(F : BoundedBorelMap (MarkedConfig V σ) ℝ) = f := by rfl

/-- Totalized generator action `(L F : MarkedConfig V σ → ℝ)` on `MarkedConfig V σ → ℝ` for
`ProbabilityTheory.IsMartingaleProblemSolution`. -/
def kolmogorovDomainOp (f : MarkedConfig V σ → ℝ) : MarkedConfig V σ → ℝ := by
  classical
  exact if hf : f ∈ kolmogorovDomainSet V σ hm χ then
    ⇑((kolmogorovOpPMap V σ hm χ ⟨hf.choose, hf.choose_spec.1⟩ :
      ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ)
  else 0

/-- Coercion membership in `kolmogorovDomainSet`. -/
theorem coe_mem_kolmogorovDomainSet (F : (kolmogorovOpPMap V σ hm χ).domain) :
    ⇑((F : ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ) ∈
      kolmogorovDomainSet V σ hm χ :=
  ⟨F.1, F.2, rfl⟩

/-- Exact evaluation of `kolmogorovDomainOp` on `F : (kolmogorovOpPMap V σ hm χ).domain`. -/
@[simp, grind =] theorem kolmogorovDomainOp_coe (F : (kolmogorovOpPMap V σ hm χ).domain) :
    kolmogorovDomainOp V σ hm χ
        ⇑((F : ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ) =
      ⇑((kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ)) :
        BoundedBorelMap (MarkedConfig V σ) ℝ) := by
  classical
  have hmem := coe_mem_kolmogorovDomainSet V σ hm χ F
  dsimp only [kolmogorovDomainOp]
  rw [dite_eq_left hmem]
  have hsub : (⟨hmem.choose, hmem.choose_spec.1⟩ : (kolmogorovOpPMap V σ hm χ).domain) = F := by
    apply Subtype.ext; apply Subtype.ext
    ext γ; exact congrFun hmem.choose_spec.2 γ
  rw [hsub]

/-- On $\mathcal{D}_0(L)$, `kolmogorovDomainOp` agrees pointwise with `kolmogorovOp`. -/
theorem kolmogorovDomainOp_of_mem_preDomain₀ (F : ↥(kolmogorovPreDomain₀ V σ hm χ))
    (γ : MarkedConfig V σ) :
    kolmogorovDomainOp V σ hm χ ⇑(F.1 : BoundedBorelMap (MarkedConfig V σ) ℝ) γ =
      kolmogorovOp m χ ⇑(F.1 : BoundedBorelMap (MarkedConfig V σ) ℝ) γ := by
  have hF_dom : F.1 ∈ (kolmogorovOpPMap V σ hm χ).domain :=
    kolmogorovPreDomain₀_le_kolmogorovDomain V σ hm χ F.2
  have hcoe : ⇑(F.1 : BoundedBorelMap (MarkedConfig V σ) ℝ) =
      ⇑(((⟨F.1, hF_dom⟩ : (kolmogorovOpPMap V σ hm χ).domain) :
        ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ) := rfl
  rw [hcoe, kolmogorovDomainOp_coe V σ hm χ ⟨F.1, hF_dom⟩]
  obtain ⟨z, hz1, hz2⟩ :=
    LinearPMap.exists_of_le (LinearPMap.le_closure (kolmogorovPreOp V σ hm χ))
      ⟨F.1, by rw [kolmogorovPreOp_domain]; exact F.2⟩
  have hcl : (kolmogorovPreOp V σ hm χ).closure ⟨F.1, hF_dom⟩ =
      (kolmogorovPreOp V σ hm χ).closure z := by
    congr 1; exact Subtype.ext hz1
  change (((kolmogorovPreOp V σ hm χ).closure ⟨F.1, hF_dom⟩ :
    ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ) γ = _
  rw [hcl, ← hz2]
  exact kolmogorovPreOp_apply_eq_kolmogorovOp V σ hm χ F γ

/-- Evaluation of `kolmogorovDomainOp` on shifted observables $F^{\theta_s}$. -/
theorem kolmogorovDomainOp_shiftedEvolvedObs (θ : TestPotentialIdx) (s : ℝ≥0) :
    kolmogorovDomainOp V σ hm χ ⇑(shiftedEvolvedObs V σ hm χ θ s 0) =
      ⇑(kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s 0) := by
  have h := shiftedEvolvedObs_mem_kolmogorovDomain V σ hm χ θ s
  let F : (kolmogorovOpPMap V σ hm χ).domain := ⟨_, h.1⟩
  have heq := kolmogorovDomainOp_coe V σ hm χ F
  have h2 := h.2 h.1
  rw [h2] at heq
  exact heq

/-- Every element of `kolmogorovDomainSet` comes with a bounded Borel representative in
$\mathcal{C}$ for both `f` and `kolmogorovDomainOp f`. -/
theorem exists_rep_kolmogorovDomainSet {f : MarkedConfig V σ → ℝ}
    (hf : f ∈ kolmogorovDomainSet V σ hm χ) :
    ∃ F : (kolmogorovOpPMap V σ hm χ).domain,
      ⇑((F : ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ) = f ∧
      ⇑((kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ)) :
        BoundedBorelMap (MarkedConfig V σ) ℝ) = kolmogorovDomainOp V σ hm χ f := by
  rcases hf with ⟨F₀, hF₀, rfl⟩
  let F : (kolmogorovOpPMap V σ hm χ).domain := ⟨F₀, hF₀⟩
  exact ⟨F, rfl, (kolmogorovDomainOp_coe V σ hm χ F).symm⟩

/-- Definition 4.1: $(P, \mathcal{F}, \mathcal{X})$ is a solution of the
martingale problem for $(L, \mathcal{D}(L))$ if `(Ω, mΩ, P)` is a probability space,
$\mathcal{X}$ is jointly measurable and $\mathcal{F}$-adapted, $\int_0^t G(\mathcal{X}(u))\, du$
is $\mathcal{F}_t$-measurable for all $t \ge 0$ and $G \in B(\widehat{\Gamma})$, and
$\mathcal{X}$ solves `ProbabilityTheory.IsMartingaleProblemSolution` for `(L, 𝒟(L))`. -/
def IsAgeStructuredMartingaleSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (𝒳 : ℝ≥0 → Ω → MarkedConfig V σ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
  Measurable (Function.uncurry 𝒳) ∧
  Adapted ℱ 𝒳 ∧
  (∀ (t : ℝ≥0) (G : BoundedBorelMap (MarkedConfig V σ) ℝ),
    Measurable[ℱ t] (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), G (𝒳 (Real.toNNReal u) ω))) ∧
  ProbabilityTheory.IsMartingaleProblemSolution
    (kolmogorovDomainOp V σ hm χ) (kolmogorovDomainSet V σ hm χ) ℱ 𝒳 P

/-- Definitional unfolding of `IsAgeStructuredMartingaleSolution`. -/
theorem isAgeStructuredMartingaleSolution_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (𝒳 : ℝ≥0 → Ω → MarkedConfig V σ) (P : Measure Ω) :
    IsAgeStructuredMartingaleSolution V σ hm χ ℱ 𝒳 P =
      (IsProbabilityMeasure P ∧ Measurable (Function.uncurry 𝒳) ∧ Adapted ℱ 𝒳 ∧
        (∀ (t : ℝ≥0) (G : BoundedBorelMap (MarkedConfig V σ) ℝ),
          Measurable[ℱ t] (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), G (𝒳 (Real.toNNReal u) ω))) ∧
        ProbabilityTheory.IsMartingaleProblemSolution
          (kolmogorovDomainOp V σ hm χ) (kolmogorovDomainSet V σ hm χ) ℱ 𝒳 P) := by rfl

/-- Equivalence between `IsAgeStructuredMartingaleSolution` and the paper's unshifted martingale
characterization $\mathcal{M}(t) := F(\mathcal{X}(t)) - \int_0^t (LF)(\mathcal{X}(u))\, du$ for
every $F \in \mathcal{D}(L)$. -/
theorem isAgeStructuredMartingaleSolution_iff_martingale_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (𝒳 : ℝ≥0 → Ω → MarkedConfig V σ) (P : Measure Ω) :
    IsAgeStructuredMartingaleSolution V σ hm χ ℱ 𝒳 P ↔
      IsProbabilityMeasure P ∧
      Measurable (Function.uncurry 𝒳) ∧
      Adapted ℱ 𝒳 ∧
      (∀ (t : ℝ≥0) (G : BoundedBorelMap (MarkedConfig V σ) ℝ),
        Measurable[ℱ t] (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), G (𝒳 (Real.toNNReal u) ω))) ∧
      ∀ F : (kolmogorovOpPMap V σ hm χ).domain,
        Martingale (fun t ω ↦ (F.1 : BoundedBorelMap (MarkedConfig V σ) ℝ) (𝒳 t ω) -
          ∫ u in (0 : ℝ)..(t : ℝ),
            ((kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ)) :
              BoundedBorelMap (MarkedConfig V σ) ℝ) (𝒳 (Real.toNNReal u) ω)) ℱ P := by
  constructor
  · rintro ⟨hP, hmeas, hadp, hint, hsol⟩
    refine ⟨hP, hmeas, hadp, hint, fun F ↦ ?_⟩
    let Fb : BoundedBorelMap (MarkedConfig V σ) ℝ := F.1
    let LF : BoundedBorelMap (MarkedConfig V σ) ℝ :=
      (kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ))
    have hF₀_sm : StronglyMeasurable[ℱ 0] fun ω ↦ Fb (𝒳 0 ω) :=
      (Fb.measurable.comp (hadp 0)).stronglyMeasurable
    have hF₀_int : Integrable (fun ω ↦ Fb (𝒳 0 ω)) P :=
      Integrable.of_bound (hF₀_sm.mono (ℱ.le 0)).aestronglyMeasurable ‖Fb‖
        (Filter.Eventually.of_forall fun ω ↦ Fb.norm_coe_le_norm (𝒳 0 ω))
    refine ((hsol (coe_mem_kolmogorovDomainSet V σ hm χ F)).2.add
      (martingale_const_fun ℱ P hF₀_sm hF₀_int)).congr (fun t ↦ ?_)
      fun t ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    · exact ((Fb.measurable.comp (hadp t)).stronglyMeasurable).sub (hint t LF).stronglyMeasurable
    · simp only [Pi.add_apply, dynkinProcess_apply]
      rw [kolmogorovDomainOp_coe]
      change ((Fb (𝒳 t ω) - Fb (𝒳 0 ω) -
        ∫ u in (0 : ℝ)..(t : ℝ), LF (𝒳 (Real.toNNReal u) ω)) + Fb (𝒳 0 ω)) = _
      ring
  · rintro ⟨hP, hmeas, hadp, hint, hmart⟩
    refine ⟨hP, hmeas, hadp, hint, fun f hf ↦ ?_⟩
    obtain ⟨F, rfl, hL⟩ := exists_rep_kolmogorovDomainSet V σ hm χ hf
    let Fb : BoundedBorelMap (MarkedConfig V σ) ℝ := F.1
    let LF : BoundedBorelMap (MarkedConfig V σ) ℝ :=
      (kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ))
    refine ⟨fun t ↦ Filter.Eventually.of_forall fun ω ↦ ?_, ?_⟩
    · have hu_meas : Measurable fun u : ℝ ↦
          kolmogorovDomainOp V σ hm χ ⇑Fb (𝒳 (Real.toNNReal u) ω) := by
        rw [kolmogorovDomainOp_coe]
        exact LF.measurable.comp (hmeas.comp
          (continuous_real_toNNReal.measurable.prodMk measurable_const))
      refine (intervalIntegrable_const (c := ‖LF‖)).mono_fun'
        hu_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [kolmogorovDomainOp_coe]
      exact LF.norm_coe_le_norm _
    · have hF₀_sm : StronglyMeasurable[ℱ 0] fun ω ↦ Fb (𝒳 0 ω) :=
        (Fb.measurable.comp (hadp 0)).stronglyMeasurable
      have hF₀_int : Integrable (fun ω ↦ Fb (𝒳 0 ω)) P :=
        Integrable.of_bound (hF₀_sm.mono (ℱ.le 0)).aestronglyMeasurable ‖Fb‖
          (Filter.Eventually.of_forall fun ω ↦ Fb.norm_coe_le_norm (𝒳 0 ω))
      refine ((hmart F).sub (martingale_const_fun ℱ P hF₀_sm hF₀_int)).congr (fun t ↦ ?_)
        fun t ↦ Filter.Eventually.of_forall fun ω ↦ ?_
      · have h1 := (Fb.measurable.comp (hadp t)).stronglyMeasurable
        have h2 := hF₀_sm.mono (ℱ.mono (zero_le (a := t)))
        have h3 : StronglyMeasurable[ℱ t] fun ω ↦
            ∫ u in (0 : ℝ)..(t : ℝ),
              kolmogorovDomainOp V σ hm χ ⇑Fb (𝒳 (Real.toNNReal u) ω) := by
          dsimp only [Fb]
          simp_rw [kolmogorovDomainOp_coe]
          exact (hint t LF).stronglyMeasurable
        exact (h1.sub h2).sub h3
      · simp only [Pi.sub_apply, dynkinProcess_apply]
        rw [kolmogorovDomainOp_coe]
        change (Fb (𝒳 t ω) - ∫ u in (0 : ℝ)..(t : ℝ), LF (𝒳 (Real.toNNReal u) ω)) -
          Fb (𝒳 0 ω) = _
        ring

/-- Solution of the martingale problem for $(L, \mathcal{D}(L), \mu_0)$ with specified initial
distribution $\mu_0 \in \mathcal{P}(\widehat{\Gamma})$ (Definition 4.1 `\label{Jundf}`). -/
def IsAgeStructuredMartingaleProblemInitial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ₀ : Measure (MarkedConfig V σ)) (ℱ : Filtration ℝ≥0 mΩ)
    (𝒳 : ℝ≥0 → Ω → MarkedConfig V σ) (P : Measure Ω) : Prop :=
  IsAgeStructuredMartingaleSolution V σ hm χ ℱ 𝒳 P ∧ P.map (𝒳 0) = μ₀

/-- Definitional unfolding of `IsAgeStructuredMartingaleProblemInitial`. -/
theorem isAgeStructuredMartingaleProblemInitial_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ₀ : Measure (MarkedConfig V σ)) (ℱ : Filtration ℝ≥0 mΩ)
    (𝒳 : ℝ≥0 → Ω → MarkedConfig V σ) (P : Measure Ω) :
    IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀ ℱ 𝒳 P =
      (IsAgeStructuredMartingaleSolution V σ hm χ ℱ 𝒳 P ∧ P.map (𝒳 0) = μ₀) := by rfl

/-- Definition 4.2: $\mu \in \mathcal{P}(\widehat{\Gamma})$ is a stationary
distribution if for every $n \in \mathbb{N}$ and $0 < s_1 < \dots < s_n$, the shifted
marginals (\ref{G1}) at $(t + s_1, \dots, t + s_n)$ are independent of $t \ge 0$. -/
def IsStationaryMarkedDist (μ : Measure (MarkedConfig V σ)) : Prop :=
  IsProbabilityMeasure μ ∧
  ∀ (n : ℕ) (s : Fin n → ℝ≥0), StrictMono s → (∀ i, 0 < s i) → ∀ t : ℝ≥0,
    markovFinLaw V σ hm χ (fun i ↦ t + s i) μ = markovFinLaw V σ hm χ s μ

private lemma markovStepMeasure_add_shift :
    ∀ (n : ℕ) (t u₀ : ℝ≥0) (u : Fin n → ℝ≥0) (γ : MarkedConfig V σ),
      markovStepMeasure V σ hm χ n (t + u₀) (fun i ↦ t + u i) γ =
        markovStepMeasure V σ hm χ n u₀ u γ
  | 0, _, _, _, _ => by simp [markovStepMeasure_zero]
  | n + 1, t, u₀, u, γ => by
    rw [markovStepMeasure_succ, markovStepMeasure_succ, add_tsub_add_eq_tsub_left]
    congr 1; funext γ₁; congr 1
    exact markovStepMeasure_add_shift n t (u 0) (fun i ↦ u i.succ) γ₁

private lemma map_zero_markovFinLaw_singleton (r : ℝ≥0) (μ : Measure (MarkedConfig V σ))
    [IsProbabilityMeasure μ] :
    (markovFinLaw V σ hm χ (fun _ : Fin 1 ↦ r) μ).map
        (fun x : Fin 1 → MarkedConfig V σ ↦ x 0) =
      evolvedMeasure V σ hm χ r μ := by
  have hm0 : Measurable (fun x : Fin 1 → MarkedConfig V σ ↦ x 0) := measurable_pi_apply 0
  rw [markovFinLaw_def, Measure.map_bind (measurable_markovStepMeasure V σ hm χ 1 0 _).aemeasurable
    hm0.aemeasurable, evolvedMeasure_eq_bind_transitionKernel]
  congr 1; funext γ₀
  rw [markovStepMeasure_succ, tsub_zero]
  have h0 : (fun γ₁ : MarkedConfig V σ ↦
      (markovStepMeasure V σ hm χ 0 r (fun _ : Fin 0 ↦ r) γ₁).map
        (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁)) =
      fun γ₁ ↦ Measure.dirac (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ Fin.elim0) :=
    funext fun γ₁ ↦ by rw [markovStepMeasure_zero, Measure.map_dirac]
  change ((transitionKernel V σ hm χ (r, γ₀)).bind fun γ₁ ↦
    (markovStepMeasure V σ hm χ 0 r (fun _ ↦ r) γ₁).map
      (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁)).map (fun x ↦ x 0) = _
  have hm_dirac : Measurable fun γ₁ : MarkedConfig V σ ↦
      Measure.dirac (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ Fin.elim0) :=
    Measure.measurable_dirac.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i; exact measurable_id)
  rw [h0, Measure.map_bind hm_dirac.aemeasurable hm0.aemeasurable]
  simp only [Measure.map_dirac, Fin.cons_zero]
  exact Measure.bind_dirac

/-- Stationarity equivalence (`arXiv:2112.04992v1`, lines 1882–1887):
a probability measure $\mu$ is stationary if and only if $\mu_t = \int p_t^{\hat{\gamma}}\,
\mu(d\hat{\gamma}) = \mu$ for every $t \ge 0$. -/
theorem isStationaryMarkedDist_iff_evolvedMeasure_eq (μ : Measure (MarkedConfig V σ)) :
    IsStationaryMarkedDist V σ hm χ μ ↔
      IsProbabilityMeasure μ ∧ ∀ t : ℝ≥0, evolvedMeasure V σ hm χ t μ = μ := by
  constructor
  · rintro ⟨hP, hstat⟩
    refine ⟨hP, fun t ↦ ?_⟩
    have hsep : ∀ θ : TestPotentialIdx,
        ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ t μ) =
          ∫ γ, configObs V σ θ γ ∂μ := fun θ ↦ by
      have heq_n : ∀ n : ℕ,
          ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ (t + (1 : ℝ≥0) / (n + 1)) μ) =
            ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ ((1 : ℝ≥0) / (n + 1)) μ) :=
        fun n ↦ by
          have hlaw := hstat 1 (fun _ ↦ (1 : ℝ≥0) / (n + 1))
            (fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij)
            (fun _ ↦ div_pos one_pos (by positivity)) t
          have hm_eq : evolvedMeasure V σ hm χ (t + (1 : ℝ≥0) / (n + 1)) μ =
              evolvedMeasure V σ hm χ ((1 : ℝ≥0) / (n + 1)) μ := by
            rw [← map_zero_markovFinLaw_singleton V σ hm χ (t + (1 : ℝ≥0) / (n + 1)) μ,
              ← map_zero_markovFinLaw_singleton V σ hm χ ((1 : ℝ≥0) / (n + 1)) μ, hlaw]
          rw [hm_eq]
      have hcont_eval : Continuous fun r : ℝ≥0 ↦
          ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ r μ) := by
        have hrew : (fun r : ℝ≥0 ↦ ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ r μ)) =
            fun r : ℝ≥0 ↦ ∫ γ, evolvedObs V σ hm χ θ r γ ∂μ := funext fun r ↦ by
          rw [integral_configObs_evolvedMeasure]
          have h1 : (∫ α in (0 : ℝ)..(r : ℝ),
              ∫ x, evolvedTheta V.toSpatialTestSeq σ m θ (Real.toNNReal α) x 0 ∂χ) =
              arrivalExponent V σ m χ θ r := by
            simp_rw [← arrivalRate_def, arrivalExponent_def]
          rw [h1, ← integral_const_mul]
          congr 1; ext γ; rw [evolvedObs_apply, evolvedObsFun_def]
        rw [hrew]
        refine continuous_of_dominated (μ := μ) (bound := fun _ ↦ (1 : ℝ))
          (fun r ↦ (evolvedObs V σ hm χ θ r).measurable.aestronglyMeasurable)
          (fun r ↦ Filter.Eventually.of_forall fun γ ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (evolvedObs_pos V σ hm χ θ r γ)]
            exact evolvedObs_le_one V σ hm χ θ r γ)
          (integrable_const 1) (Filter.Eventually.of_forall fun γ ↦ ?_)
        simpa [Function.comp_def, BoundedBorelMap.evalCLM_apply] using
          (BoundedBorelMap.evalCLM γ).continuous.comp (continuous_evolvedObs_norm V σ hm χ θ)
      have hseq : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 1))
          Filter.atTop (𝓝 0) :=
        NNReal.tendsto_coe.mp (by
          simpa only [NNReal.coe_zero] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr
              (fun n ↦ by push_cast; rfl))
      have hL : Filter.Tendsto (fun n : ℕ ↦
          ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ (t + (1 : ℝ≥0) / (n + 1)) μ))
          Filter.atTop (𝓝 (∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ t μ))) :=
        (hcont_eval.continuousAt).tendsto.comp (by simpa using tendsto_const_nhds.add hseq)
      have hR : Filter.Tendsto (fun n : ℕ ↦
          ∫ γ, configObs V σ θ γ ∂(evolvedMeasure V σ hm χ ((1 : ℝ≥0) / (n + 1)) μ))
          Filter.atTop (𝓝 (∫ γ, configObs V σ θ γ ∂μ)) := by
        simpa [Function.comp_def, evolvedMeasure_zero] using
          (hcont_eval.continuousAt).tendsto.comp hseq
      exact tendsto_nhds_unique (hL.congr heq_n) hR
    let P₁ : ProbabilityMeasure (MarkedConfig V σ) := ⟨evolvedMeasure V σ hm χ t μ, inferInstance⟩
    let P₂ : ProbabilityMeasure (MarkedConfig V σ) := ⟨μ, hP⟩
    have hP_eq : P₁ = P₂ := ProbabilityMeasure.isSeparating_iff.mp
      (isSeparating_configObsFamily V σ) fun f hf ↦ by
        rcases (mem_configObsFamily_iff V σ).mp hf with ⟨θ, rfl⟩
        change ∫ γ, configObsBCF V σ θ γ ∂(evolvedMeasure V σ hm χ t μ) =
          ∫ γ, configObsBCF V σ θ γ ∂μ
        simp only [configObsBCF_apply]; exact hsep θ
    exact congrArg ProbabilityMeasure.toMeasure hP_eq
  · rintro ⟨hP, hinv⟩
    refine ⟨hP, fun n s hs _ t ↦ ?_⟩
    cases n with
    | zero => simp [markovFinLaw_def, markovStepMeasure_zero]
    | succ k =>
      have hker_t : Measurable fun γ₀ ↦ transitionKernel V σ hm χ (t, γ₀) :=
        (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
      have hker_s0 : Measurable fun γ ↦ transitionKernel V σ hm χ (s 0, γ) :=
        (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
      have htail_m : Measurable fun γ₁ : MarkedConfig V σ ↦
          (markovStepMeasure V σ hm χ k (s 0) (fun i ↦ s i.succ) γ₁).map
            (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁) := by
        let κ := markovStepMeasure V σ hm χ k (s 0) (fun i ↦ s i.succ)
        have hκ : Measurable κ := measurable_markovStepMeasure V σ hm χ k (s 0) _
        let K : Kernel (MarkedConfig V σ) (Fin k → MarkedConfig V σ) := ⟨κ, hκ⟩
        have : IsMarkovKernel K := ⟨fun γ₁ ↦ by change IsProbabilityMeasure (κ γ₁); infer_instance⟩
        have hm_cons : ∀ γ₁,
            Measurable (Fin.cons (α := fun _ ↦ MarkedConfig V σ) (n := k) γ₁) := fun _ ↦
          measurable_pi_iff.mpr fun i ↦
            Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i
        refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
        have hsec : ∀ γ₁, (K γ₁).map (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁) B =
            ∫⁻ y, B.indicator (fun _ ↦ (1 : ℝ≥0∞))
              (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ y) ∂K γ₁ := fun γ₁ ↦ by
          rw [Measure.map_apply (hm_cons γ₁) hB, ← lintegral_indicator_one ((hm_cons γ₁) hB)]
          rfl
        have hind : Measurable fun p : MarkedConfig V σ × (Fin k → MarkedConfig V σ) ↦
            B.indicator (fun _ ↦ (1 : ℝ≥0∞))
              (Fin.cons (α := fun _ ↦ MarkedConfig V σ) p.1 p.2) :=
          (measurable_one.indicator hB).comp (measurable_pi_iff.mpr fun i ↦
            Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i)
        have hm_int := hind.lintegral_kernel_prod_right' (κ := K)
        simp_rw [← hsec] at hm_int
        exact hm_int
      have hshift : (fun γ₁ : MarkedConfig V σ ↦
            (markovStepMeasure V σ hm χ k (t + s 0) (fun i ↦ t + s i.succ) γ₁).map
              (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁)) =
          fun γ₁ ↦ (markovStepMeasure V σ hm χ k (s 0) (fun i ↦ s i.succ) γ₁).map
            (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁) := funext fun γ₁ ↦ by
        rw [markovStepMeasure_add_shift]
      rw [markovFinLaw_def, markovFinLaw_def]
      have hlhs : (fun γ₀ : MarkedConfig V σ ↦
          markovStepMeasure V σ hm χ (k + 1) 0 (fun i ↦ t + s i) γ₀) =
          fun γ₀ ↦ (transitionKernel V σ hm χ (t, γ₀)).bind fun γ' ↦
            markovStepMeasure V σ hm χ (k + 1) 0 s γ' := funext fun γ₀ ↦ by
        rw [markovStepMeasure_succ, tsub_zero, hshift, add_comm t (s 0),
          ← transitionKernel_comp V σ hm χ (s 0) t γ₀,
          Measure.bind_bind hker_s0.aemeasurable htail_m.aemeasurable]
        congr 1; funext γ'
        rw [markovStepMeasure_succ, tsub_zero]
      rw [hlhs, ← Measure.bind_bind hker_t.aemeasurable
        (measurable_markovStepMeasure V σ hm χ (k + 1) 0 s).aemeasurable,
        ← evolvedMeasure_eq_bind_transitionKernel V σ hm χ t μ, hinv t]

end MartingaleAndStationaryDefs

end

end Papers.arxiv_2112_04992
