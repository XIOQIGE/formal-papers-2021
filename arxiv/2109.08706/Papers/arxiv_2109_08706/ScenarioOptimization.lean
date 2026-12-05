module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Dario Paccagnan, Maximilian
   Schiffer, Marco Pavone, "Online Traffic Routing: Deterministic Limits and Data-driven
   Enhancements", arXiv:2109.08706 (v1), https://arxiv.org/abs/2109.08706. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08706.ScenarioProgram
public import Papers.arxiv_2109_08706.ScenarioPolynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Scenario Optimization Guarantees, Non-Degeneracy, and Degenerate-Safe Risk Bounds

This module formalizes under standard Lean axioms the probabilistic risk-and-complexity theory of
scenario convex optimization from `arXiv:2109.08706v1`, building on `ScenarioProgram` and
`ScenarioPolynomial`:

1. **Garatti--Campi Risk-and-Complexity Theorem**: Under `IsNonDegenerate`, for `K > d` and
   `β ∈ (0, 1)`, the violation risk $V(\pi^*(\omega))$ lies in
   $[\underline{\varepsilon}(s^*(\omega)), \bar{\varepsilon}(s^*(\omega))]$ with probability at
   least $1 - \beta$ (`garatti_campi_risk_complexity`).
2. **Arbitrary-Dimension Non-Degenerate Witness**: Coordinate-clipped box program on $[0, 1]^d$
   for every `0 < d` satisfying `HasUniqueSubsampleMinimizers` and `IsNonDegenerate` under
   `unitCubeMeasure d` (`nondegenerateBoxProgram`,
   `exists_nondegenerate_scenarioProgram_witness`).
3. **Degenerate LP Counterexample Without Non-Degeneracy**: Linear scenario program on $[-1, 1]^3$
   with uniform scenario measure on `Fin 3` and everywhere-unique subsample minimizers for which
   the two-sided bound at $(d, K, \beta) = (3, 4, 1/4)$ holds with probability at most
   $5/9 < 3/4 = 1 - \beta$ (`degenerateCubeLP`,
   `errata_prop1_without_nondegeneracy_counterexample`).
4. **Unconditional Degenerate-Safe Risk Upper Bounds**: Canonical minimal Helly support witness
   (`essentialSupportSet`, `essentialSupportCount`), the Calafiore--Campi prior tail bound
   (`calafiore_campi_risk_upper_bound`), and the posteriori essential-support risk upper bound
   (`degenerateUpperEps`, `degenerate_essentialSupport_risk_upper_bound`) without non-degeneracy.
5. **Quadratic Epigraph Regularization**: Strictly convex quadratic tie-breaking epigraph program
   in dimension `d + 1` (`strictConvexEpigraphProgram`) ensuring `HasUniqueSubsampleMinimizers`
   unconditionally on any compact feasible scenario convex program
   (`hasUniqueSubsampleMinimizers_strictConvexEpigraphProgram`).

## Source correspondence & errata

* `arxiv_Sep15_2021.tex`, Section 4.1, Proposition 1
  (`\label{prop:scenario-classic-theorem}`, lines 263--274, citing Garatti & Campi 2019,
  Theorem 1).
* In `arXiv:2109.08706v1`, `\label{prop:scenario-classic-theorem}` states the two-sided risk bound
  under uniqueness of $\pi^*$ without the standing non-degeneracy assumption of Garatti & Campi
  (2019, Assumption 1). Without non-degeneracy, duplicate active constraints on $[-1, 1]^3$ make
  $s^*(\omega) = 2$ and $V(\pi^*(\omega)) = 0 < \underline{\varepsilon}(2)$ with probability
  $4/9 > \beta = 1/4$ (`errata_prop1_without_nondegeneracy_counterexample`). Adding
  `IsNonDegenerate` yields `garatti_campi_risk_complexity`, while
  `calafiore_campi_risk_upper_bound` and `degenerate_essentialSupport_risk_upper_bound` hold
  unconditionally without non-degeneracy.
-/

public section

namespace Papers.arxiv_2109_08706

open MeasureTheory

/-! ### Section 1: Non-Degeneracy, Split-Sample Fubini, and the Garatti--Campi Theorem -/

/-- A scenario convex program `P` is **non-degenerate** under scenario measure `ℙ` if for every
sample size `m`, the unique minimizer over the active support constraints coincides almost surely
with the full-sample scenario minimizer. -/
def IsNonDegenerate {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) (ℙ : Measure Δ) :
    Prop :=
  ∀ m : ℕ, ∀ᵐ ω ∂Measure.pi (fun _ : Fin m ↦ ℙ),
    subsampleMinimizer P hU ω (supportConstraintSet P hU ω) = scenarioMinimizer P hU ω

/-- Explicit unfolding of `IsNonDegenerate`. -/
theorem isNonDegenerate_def {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) (ℙ : Measure Δ) :
    IsNonDegenerate P hU ℙ ↔ ∀ m : ℕ, ∀ᵐ ω ∂Measure.pi (fun _ : Fin m ↦ ℙ),
      subsampleMinimizer P hU ω (supportConstraintSet P hU ω) = scenarioMinimizer P hU ω := by
  rfl

private lemma scenarioMinimizer_eq_univ {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) : scenarioMinimizer P hU ω = subsampleMinimizer P hU ω Finset.univ := rfl

private lemma lintegral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ENNReal} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    rw [lintegral_add_left (hf i₀ (Finset.mem_insert_self i₀ s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measure_eq_sum_powersetCard_of_card_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {m d : ℕ} {A : Set Ω} (hA : MeasurableSet A)
    {S : Ω → Finset (Fin m)} (hS : Measurable S) (hcard : ∀ ω, (S ω).card ≤ d) :
    μ A = ∑ k ∈ Finset.range (d + 1),
      ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k, μ (A ∩ {ω | S ω = I}) := by
  let ValidI : Finset (Finset (Fin m)) := Finset.univ.filter (fun I : Finset (Fin m) ↦ I.card ≤ d)
  have hunion : A = ⋃ I ∈ ValidI, (A ∩ {ω | S ω = I}) := by
    ext ω; simp only [ValidI, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun hω ↦ ⟨S ω, hcard ω, hω, rfl⟩, fun ⟨_, _, hω, _⟩ ↦ hω⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun I : Finset (Fin m) ↦ A ∩ {ω | S ω = I}) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  conv_lhs => rw [hunion]
  rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ hdisj hne)
      (fun _ _ ↦ hA.inter (measurableSet_eq_fun hS measurable_const)),
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (d + 1))
      (fun I hI ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hI).2))]
  refine Finset.sum_congr rfl fun k hk_range ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
  congr 1; ext I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ]
  exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨hk ▸ hkd, hk⟩⟩

private noncomputable def splitSampleEquiv (Δ : Type*) [MeasurableSpace Δ] {m k : ℕ}
    (I : Finset (Fin m)) (hk : I.card = k) :
    (Fin m → Δ) ≃ᵐ (Fin k → Δ) × ({j : Fin m // j ∉ I} → Δ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ Δ) (· ∈ I)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : I ↦ Δ) (I.orderIsoOfFin hk).toEquiv).symm.prodCongr
      (MeasurableEquiv.refl _))

private lemma measurePreserving_splitSampleEquiv {Δ : Type*} [MeasurableSpace Δ]
    (ℙ : Measure Δ) [SigmaFinite ℙ] {m k : ℕ} (I : Finset (Fin m)) (hk : I.card = k) :
    MeasurePreserving (splitSampleEquiv Δ I hk) (Measure.pi (fun _ : Fin m ↦ ℙ))
      ((Measure.pi (fun _ : Fin k ↦ ℙ)).prod
        (Measure.pi (fun _ : {j : Fin m // j ∉ I} ↦ ℙ))) := by
  unfold splitSampleEquiv
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ ℙ) (· ∈ I)
  have h2 := ((measurePreserving_piCongrLeft (fun _ : I ↦ ℙ)
    (I.orderIsoOfFin hk).toEquiv).symm).prod
      (MeasurePreserving.id (Measure.pi (fun _ : {j : Fin m // j ∉ I} ↦ ℙ)))
  have hmu : @Measure.pi {i : Fin m // i ∈ I} (fun _ ↦ Δ) (Subtype.fintype (· ∈ I)) _
      (fun _ ↦ ℙ) = @Measure.pi I (fun _ ↦ Δ) (Finset.Subtype.fintype I) _ (fun _ ↦ ℙ) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hmu] at h1; exact h1.trans h2

private lemma splitSampleEquiv_fst_eq {Δ : Type*} [MeasurableSpace Δ] {m k : ℕ}
    (I : Finset (Fin m)) (hk : I.card = k) (ω : Fin m → Δ) :
    (splitSampleEquiv Δ I hk ω).1 = ω ∘ I.orderEmbOfFin hk := by
  ext r; exact congrArg ω (Finset.coe_orderIsoOfFin_apply I hk r)

section SplitMoments

variable {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
  (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P)
  (ℙ : Measure Δ) [IsProbabilityMeasure ℙ]

private lemma lintegral_split_finset_general {m k : ℕ} (I : Finset (Fin m)) (hk : I.card = k)
    {φ : (Fin k → Δ) → ENNReal} (hφ : Measurable φ) :
    ∫⁻ (ω : Fin m → Δ),
        (if ∀ j ∉ I, P.constraint (scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk)) (ω j) ≤ 0
          then φ (ω ∘ I.orderEmbOfFin hk) else 0)
        ∂Measure.pi (fun _ : Fin m ↦ ℙ) =
      ∫⁻ (ω₁ : Fin k → Δ),
        φ ω₁ * ENNReal.ofReal ((1 - scenarioRisk P ℙ (scenarioMinimizer P hU ω₁)) ^ (m - k))
        ∂Measure.pi (fun _ : Fin k ↦ ℙ) := by
  classical
  let e := splitSampleEquiv Δ I hk
  let F : (Fin k → Δ) × ({j : Fin m // j ∉ I} → Δ) → ENNReal := fun p ↦
    φ p.1 * Set.indicator {ω₂ | ∀ j, P.constraint (scenarioMinimizer P hU p.1) (ω₂ j) ≤ 0} 1 p.2
  have hF_comp : ∀ ω : Fin m → Δ,
      (if ∀ j ∉ I, P.constraint (scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk)) (ω j) ≤ 0
        then φ (ω ∘ I.orderEmbOfFin hk) else 0) = F (e ω) := fun ω ↦ by
    dsimp [F, e]; rw [splitSampleEquiv_fst_eq I hk ω, Set.indicator_apply]
    have hcond : (∀ j : {j : Fin m // j ∉ I},
        P.constraint (scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk))
          ((splitSampleEquiv Δ I hk ω).2 j) ≤ 0) ↔
        (∀ j ∉ I, P.constraint (scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk)) (ω j) ≤ 0) :=
      ⟨fun hall j hj ↦ hall ⟨j, hj⟩, fun hall ⟨j, hj⟩ ↦ hall j hj⟩
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (hcond.mpr h1) h2
    · exact absurd (hcond.mp h2) h1
    · simp
  have hF_meas : Measurable F := by
    refine (hφ.comp measurable_fst).mul ?_
    have hS_meas : MeasurableSet {p : (Fin k → Δ) × ({j : Fin m // j ∉ I} → Δ) |
        ∀ j, P.constraint (scenarioMinimizer P hU p.1) (p.2 j) ≤ 0} := by
      suffices {p : (Fin k → Δ) × ({j : Fin m // j ∉ I} → Δ) |
          ∀ j, P.constraint (scenarioMinimizer P hU p.1) (p.2 j) ≤ 0} =
          ⋂ j : {j : Fin m // j ∉ I},
            {p | P.constraint (scenarioMinimizer P hU p.1) (p.2 j) ≤ 0} by
        rw [this]; exact MeasurableSet.iInter fun j ↦ measurableSet_le
          ((measurable_uncurry_constraint P).comp
            (((measurable_scenarioMinimizer P hU k).comp measurable_fst).prodMk
              ((measurable_pi_apply j).comp measurable_snd))) measurable_const
      ext p; simp
    suffices (fun p : (Fin k → Δ) × ({j : Fin m // j ∉ I} → Δ) ↦
        Set.indicator {ω₂ | ∀ j, P.constraint (scenarioMinimizer P hU p.1) (ω₂ j) ≤ 0}
          (1 : ({j : Fin m // j ∉ I} → Δ) → ENNReal) p.2) =
        Set.indicator {p | ∀ j, P.constraint (scenarioMinimizer P hU p.1) (p.2 j) ≤ 0} 1 by
      rw [this]; exact measurable_one.indicator hS_meas
    ext p; simp [Set.indicator_apply]
  simp_rw [hF_comp]
  rw [(measurePreserving_splitSampleEquiv ℙ I hk).lintegral_comp_emb e.measurableEmbedding F,
    lintegral_prod F hF_meas.aemeasurable]
  refine lintegral_congr fun ω₁ ↦ ?_; dsimp [F]
  have hpi_set : {ω₂ : {j : Fin m // j ∉ I} → Δ |
      ∀ j, P.constraint (scenarioMinimizer P hU ω₁) (ω₂ j) ≤ 0} =
      Set.pi Set.univ (fun _ ↦ {δ : Δ | P.constraint (scenarioMinimizer P hU ω₁) δ ≤ 0}) := by
    ext ω₂; simp
  have hmeas_S : MeasurableSet {ω₂ : {j : Fin m // j ∉ I} → Δ |
      ∀ j, P.constraint (scenarioMinimizer P hU ω₁) (ω₂ j) ≤ 0} := by
    rw [hpi_set]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_feasible P _
  have hcard_compl : Fintype.card {j : Fin m // j ∉ I} = m - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hk]
  have hprob_eq : ℙ {δ : Δ | P.constraint (scenarioMinimizer P hU ω₁) δ ≤ 0} =
      ENNReal.ofReal (1 - scenarioRisk P ℙ (scenarioMinimizer P hU ω₁)) := by
    rw [one_sub_scenarioRisk_eq P ℙ (scenarioMinimizer P hU ω₁), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top ℙ _)]
  rw [lintegral_const_mul _ (measurable_one.indicator hmeas_S), lintegral_indicator_one hmeas_S,
    hpi_set, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_compl, hprob_eq,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr (scenarioRisk_le_one P ℙ _))]

private noncomputable def fullSupportMoment (k : ℕ) (g : ℝ → ENNReal) : ENNReal :=
  ∫⁻ (ω : Fin k → Δ),
    (if supportConstraintCount P hU ω = k
      then g (1 - scenarioRisk P ℙ (scenarioMinimizer P hU ω)) else 0)
    ∂Measure.pi (fun _ : Fin k ↦ ℙ)

private lemma measurable_fullSupportIntegrand (k : ℕ) {g : ℝ → ENNReal} (hg : Measurable g) :
    Measurable (fun ω : Fin k → Δ ↦
      if supportConstraintCount P hU ω = k
        then g (1 - scenarioRisk P ℙ (scenarioMinimizer P hU ω)) else 0) :=
  Measurable.ite
    (measurableSet_eq_fun (measurable_supportConstraintCount P hU k) measurable_const)
    (hg.comp (measurable_const.sub ((measurable_scenarioRisk P ℙ).comp
      (measurable_scenarioMinimizer P hU k)))) measurable_const

private lemma const_mul_fullSupportMoment (k : ℕ) (c : ENNReal) {g : ℝ → ENNReal}
    (hg : Measurable g) :
    c * fullSupportMoment P hU ℙ k g = fullSupportMoment P hU ℙ k (fun t ↦ c * g t) := by
  unfold fullSupportMoment
  rw [← lintegral_const_mul _ (measurable_fullSupportIntegrand P hU ℙ k hg)]
  exact lintegral_congr fun _ ↦ by split_ifs <;> simp

private lemma sum_fullSupportMoment (k : ℕ) (S : Finset ℕ) {g : ℕ → ℝ → ENNReal}
    (hg : ∀ i ∈ S, Measurable (g i)) :
    ∑ i ∈ S, fullSupportMoment P hU ℙ k (g i) =
      fullSupportMoment P hU ℙ k (fun t ↦ ∑ i ∈ S, g i t) := by
  unfold fullSupportMoment
  rw [← lintegral_sum_finset _ S (fun i hi ↦ measurable_fullSupportIntegrand P hU ℙ k (hg i hi))]
  exact lintegral_congr fun _ ↦ by split_ifs <;> simp

private lemma add_fullSupportMoment (k : ℕ) {g₁ g₂ : ℝ → ENNReal} (hg₁ : Measurable g₁) :
    fullSupportMoment P hU ℙ k g₁ + fullSupportMoment P hU ℙ k g₂ =
      fullSupportMoment P hU ℙ k (fun t ↦ g₁ t + g₂ t) := by
  unfold fullSupportMoment
  rw [← lintegral_add_left (measurable_fullSupportIntegrand P hU ℙ k hg₁)]
  exact lintegral_congr fun _ ↦ by dsimp; split_ifs <;> simp

private lemma subsampleMinimizer_comp_erase {m k : ℕ} (ω : Fin m → Δ) (I : Finset (Fin m))
    (hk : I.card = k) (r : Fin k) :
    subsampleMinimizer P hU (ω ∘ I.orderEmbOfFin hk) (Finset.univ.erase r) =
      subsampleMinimizer P hU ω (I.erase (I.orderEmbOfFin hk r)) := by
  let e := I.orderEmbOfFin hk
  rw [subsampleMinimizer_eq_iff, isUniqueSubsampleMinimizer_def]
  suffices subsampleFeasibleSet P (ω ∘ e) (Finset.univ.erase r) =
      subsampleFeasibleSet P ω (I.erase (e r)) by
    rw [this]; exact (isUniqueSubsampleMinimizer_def _ _ _ _).mp
      (subsampleMinimizer_spec P hU ω (I.erase (e r)))
  ext π; simp only [mem_subsampleFeasibleSet_iff, Finset.mem_erase, Finset.mem_univ, and_true,
    Function.comp_apply]
  refine and_congr_right fun _ ↦ ⟨fun h i ⟨hi_ne, hi_I⟩ ↦ ?_, fun h j hj_ne ↦ ?_⟩
  · have hi' : i ∈ Set.range e := by rw [I.range_orderEmbOfFin hk]; exact Finset.mem_coe.mpr hi_I
    rcases hi' with ⟨j, rfl⟩; exact h j fun hjeq ↦ hi_ne (congrArg e hjeq)
  · exact h (e j) ⟨fun heq ↦ hj_ne (e.injective heq), I.orderEmbOfFin_mem hk j⟩

private lemma supportConstraintSet_eq_iff_of_nondegenerate {m k : ℕ} (ω : Fin m → Δ)
    (I : Finset (Fin m)) (hk : I.card = k)
    (hnd_ω : subsampleMinimizer P hU ω (supportConstraintSet P hU ω) = scenarioMinimizer P hU ω) :
    supportConstraintSet P hU ω = I ↔
      supportConstraintCount P hU (ω ∘ I.orderEmbOfFin hk) = k ∧
        ∀ j ∉ I, P.constraint (scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk)) (ω j) ≤ 0 := by
  let e := I.orderEmbOfFin hk
  constructor
  · rintro rfl
    have hx_eq : scenarioMinimizer P hU (ω ∘ e) = scenarioMinimizer P hU ω := by
      rw [← subsampleMinimizer_eq_scenarioMinimizer_comp P hU ω (supportConstraintSet P hU ω) hk]
      exact hnd_ω
    refine ⟨?_, fun j _ ↦ ?_⟩
    · suffices supportConstraintSet P hU (ω ∘ e) = Finset.univ by
        rw [supportConstraintCount_def, this, Finset.card_fin]
      ext r; simp only [mem_supportConstraintSet_iff, Finset.mem_univ, iff_true,
        isSupportConstraint_def, hx_eq]
      rw [subsampleMinimizer_comp_erase P hU ω _ hk r]; intro h_er_eq
      have hr_mem := (supportConstraintSet P hU ω).orderEmbOfFin_mem hk r
      have hsub2 : Finset.univ.erase (e r) ⊆ (Finset.univ : Finset (Fin m)) :=
        Finset.erase_subset _ _
      have hle1 := dotProduct_subsampleMinimizer_mono P hU ω
        (Finset.erase_subset_erase (e r) (Finset.subset_univ (supportConstraintSet P hU ω)))
      rw [h_er_eq] at hle1
      exact ((isSupportConstraint_def P hU ω (e r)).mp
        ((mem_supportConstraintSet_iff P hU ω (e r)).mp hr_mem))
        ((dotProduct_subsampleMinimizer_eq_iff_of_subset P hU ω hsub2).mp
          (le_antisymm (dotProduct_subsampleMinimizer_mono P hU ω hsub2) hle1))
    · rw [hx_eq]; exact ((mem_subsampleFeasibleSet_iff P ω Finset.univ _).mp
        (subsampleMinimizer_mem P hU ω Finset.univ)).2 j (Finset.mem_univ j)
  · rintro ⟨hcount, hfeas_compl⟩
    have hx_I_eq : subsampleMinimizer P hU ω I = scenarioMinimizer P hU ω := by
      rw [subsampleMinimizer_eq_iff_mem_of_subset P hU ω (Finset.subset_univ I),
        mem_subsampleFeasibleSet_iff]
      have hmem_I := (mem_subsampleFeasibleSet_iff P ω I _).mp (subsampleMinimizer_mem P hU ω I)
      refine ⟨hmem_I.1, fun j _ ↦ ?_⟩
      by_cases hj : j ∈ I
      · exact hmem_I.2 j hj
      · rw [subsampleMinimizer_eq_scenarioMinimizer_comp P hU ω I hk]; exact hfeas_compl j hj
    have hsub_supp_I := supportConstraintSet_subset_of_minimizer_eq P hU ω hx_I_eq
    refine Finset.Subset.antisymm hsub_supp_I fun i hi ↦ ?_
    by_contra hi_not_supp
    have hle1 := dotProduct_subsampleMinimizer_mono P hU ω (S₂ := I.erase i) fun j hj ↦
      Finset.mem_erase.mpr ⟨fun hji ↦ hi_not_supp (hji ▸ hj), hsub_supp_I hj⟩
    rw [hnd_ω, ← hx_I_eq] at hle1
    have herase_eq_I : subsampleMinimizer P hU ω (I.erase i) = subsampleMinimizer P hU ω I :=
      (dotProduct_subsampleMinimizer_eq_iff_of_subset P hU ω (Finset.erase_subset i I)).mp
        (le_antisymm (dotProduct_subsampleMinimizer_mono P hU ω (Finset.erase_subset i I)) hle1)
    have hi' : i ∈ Set.range e := by rw [I.range_orderEmbOfFin hk]; exact Finset.mem_coe.mpr hi
    rcases hi' with ⟨r, rfl⟩
    have huniv : supportConstraintSet P hU (ω ∘ e) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [supportConstraintCount_def] using hcount)
    have hr_supp : IsSupportConstraint P hU (ω ∘ e) r :=
      (mem_supportConstraintSet_iff P hU (ω ∘ e) r).mp (huniv ▸ Finset.mem_univ r)
    rw [isSupportConstraint_def, subsampleMinimizer_comp_erase P hU ω I hk r,
      ← subsampleMinimizer_eq_scenarioMinimizer_comp P hU ω I hk] at hr_supp
    exact hr_supp herase_eq_I

private lemma nondegenerate_measure_eq_sum_fullSupportMoment (hND : IsNonDegenerate P hU ℙ)
    {m : ℕ} {A : Set (Fin m → Δ)} (hA : MeasurableSet A) (g : ℕ → ℝ → ENNReal)
    (hg : ∀ k, Measurable (g k))
    (hAg : ∀ ω, A.indicator (1 : (Fin m → Δ) → ENNReal) ω =
      g (supportConstraintCount P hU ω) (1 - scenarioRisk P ℙ (scenarioMinimizer P hU ω))) :
    (Measure.pi (fun _ : Fin m ↦ ℙ)) A = ∑ k ∈ Finset.range (d + 1),
      (m.choose k : ENNReal) *
        fullSupportMoment P hU ℙ k (fun t ↦ g k t * ENNReal.ofReal (t ^ (m - k))) := by
  classical
  let μ := Measure.pi (fun _ : Fin m ↦ ℙ)
  have hcard : ∀ ω : Fin m → Δ, (supportConstraintSet P hU ω).card ≤ d := fun ω ↦ by
    simpa only [supportConstraintCount_def] using supportConstraintCount_le_dim P hU ω
  rw [measure_eq_sum_powersetCard_of_card_le μ hA (measurable_supportConstraintSet P hU m) hcard]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      μ (A ∩ {ω : Fin m → Δ | supportConstraintSet P hU ω = I}) =
        fullSupportMoment P hU ℙ k (fun t ↦ g k t * ENNReal.ofReal (t ^ (m - k))) := by
    intro I hI
    have hk : I.card = k := (Finset.mem_powersetCard.mp hI).2
    let AI := A ∩ {ω : Fin m → Δ | supportConstraintSet P hU ω = I}
    let φ : (Fin k → Δ) → ENNReal := fun ω₁ ↦
      if supportConstraintCount P hU ω₁ = k
        then g k (1 - scenarioRisk P ℙ (scenarioMinimizer P hU ω₁)) else 0
    rw [← lintegral_indicator_one
      (hA.inter (measurableSet_eq_fun (measurable_supportConstraintSet P hU m) measurable_const))]
    have hae : AI.indicator (1 : (Fin m → Δ) → ENNReal) =ᵐ[μ] fun ω ↦
        if ∀ j ∉ I, P.constraint (scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk)) (ω j) ≤ 0
          then φ (ω ∘ I.orderEmbOfFin hk) else 0 := by
      filter_upwards [hND m] with ω hnd_ω
      have hiff := supportConstraintSet_eq_iff_of_nondegenerate P hU ω I hk hnd_ω
      by_cases hI_eq : supportConstraintSet P hU ω = I
      · have hcond := hiff.mp hI_eq
        have hx_eq :
            scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk) = scenarioMinimizer P hU ω := by
          rw [← subsampleMinimizer_eq_scenarioMinimizer_comp P hU ω I hk, ← hI_eq]; exact hnd_ω
        have hcnt : supportConstraintCount P hU ω = k := by
          rw [supportConstraintCount_def, hI_eq, hk]
        have hind : AI.indicator (1 : (Fin m → Δ) → ENNReal) ω = A.indicator 1 ω := by
          by_cases hωA : ω ∈ A
          · have hmAI : ω ∈ AI := ⟨hωA, hI_eq⟩
            rw [Set.indicator_of_mem hmAI, Set.indicator_of_mem hωA]
          · have hnmAI : ω ∉ AI := fun hm ↦ hωA hm.1
            rw [Set.indicator_of_notMem hnmAI, Set.indicator_of_notMem hωA]
        rw [hind, hAg ω, hcnt, ite_eq_left_iff.mpr fun h ↦ absurd hcond.2 h]
        dsimp [φ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond.1 h, hx_eq]
      · have hnmAI : ω ∉ AI := fun hm ↦ hI_eq hm.2
        rw [Set.indicator_of_notMem hnmAI]; dsimp [φ]
        by_cases h2 : ∀ j ∉ I,
            P.constraint (scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk)) (ω j) ≤ 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
            ite_eq_right_iff.mpr fun h1 ↦ absurd (hiff.mpr ⟨h1, h2⟩) hI_eq]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
    rw [lintegral_congr_ae hae, lintegral_split_finset_general P hU ℙ I hk
      (measurable_fullSupportIntegrand P hU ℙ k (hg k))]
    unfold fullSupportMoment; exact lintegral_congr fun _ ↦ by dsimp [φ]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    nsmul_eq_mul]

private lemma sum_choose_mul_fullSupportMoment_pow_eq_one (hND : IsNonDegenerate P hU ℙ)
    (m : ℕ) : ∑ k ∈ Finset.range (d + 1),
      (m.choose k : ENNReal) *
        fullSupportMoment P hU ℙ k (fun t ↦ ENNReal.ofReal (t ^ (m - k))) = 1 := by
  simpa only [measure_univ, one_mul] using
    (nondegenerate_measure_eq_sum_fullSupportMoment P hU ℙ hND (m := m) MeasurableSet.univ
      (fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ ↦ by simp)).symm

end SplitMoments

/-- **Garatti--Campi Risk-and-Complexity Theorem**: For a non-degenerate scenario convex program
`P` in dimension `d` with unique subsample minimizers, sample size `K > d`, and confidence
parameter `β ∈ (0, 1)`, the violation risk $V(\pi^*(\omega))$ of the optimal scenario solution
lies in $[\underline{\varepsilon}(s^*(\omega)), \bar{\varepsilon}(s^*(\omega))]$ with probability
at least $1 - \beta$. -/
theorem garatti_campi_risk_complexity {d K : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P)
    (ℙ : Measure Δ) [IsProbabilityMeasure ℙ] (hND : IsNonDegenerate P hU ℙ)
    (hK : d < K) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    1 - β ≤ (Measure.pi (fun _ : Fin K ↦ ℙ)).real
      {ω : Fin K → Δ |
        garattiCampiLowerEps K (supportConstraintCount P hU ω) β ≤
          scenarioRisk P ℙ (scenarioMinimizer P hU ω) ∧
        scenarioRisk P ℙ (scenarioMinimizer P hU ω) ≤
          garattiCampiUpperEps K (supportConstraintCount P hU ω) β} := by
  classical
  let μ := Measure.pi (fun _ : Fin K ↦ ℙ)
  let Good := {ω : Fin K → Δ |
    garattiCampiLowerEps K (supportConstraintCount P hU ω) β ≤
      scenarioRisk P ℙ (scenarioMinimizer P hU ω) ∧
    scenarioRisk P ℙ (scenarioMinimizer P hU ω) ≤
      garattiCampiUpperEps K (supportConstraintCount P hU ω) β}
  have hmr := (measurable_scenarioRisk P ℙ).comp (measurable_scenarioMinimizer P hU K)
  have hGood_meas : MeasurableSet Good :=
    (measurableSet_le ((measurable_of_countable (f := fun k ↦ garattiCampiLowerEps K k β)).comp
      (measurable_supportConstraintCount P hU K)) hmr).inter
    (measurableSet_le hmr
      ((measurable_of_countable (f := fun k ↦ garattiCampiUpperEps K k β)).comp
        (measurable_supportConstraintCount P hU K)))
  let gInd : ℕ → ℝ → ENNReal := fun k t ↦
    if t ∉ Set.Icc (garattiCampiLowerRoot K k β) (garattiCampiUpperRoot K k β) then 1 else 0
  have hbad_eq : μ Goodᶜ = ∑ k ∈ Finset.range (d + 1),
      (K.choose k : ENNReal) * fullSupportMoment P hU ℙ k (fun t ↦
        if t ∉ Set.Icc (garattiCampiLowerRoot K k β) (garattiCampiUpperRoot K k β)
          then ENNReal.ofReal (t ^ (K - k)) else 0) := by
    rw [nondegenerate_measure_eq_sum_fullSupportMoment P hU ℙ hND hGood_meas.compl gInd
      (fun _ ↦ Measurable.ite isClosed_Icc.measurableSet.compl measurable_const measurable_const)]
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (lintegral_congr fun _ ↦ ?_)
      dsimp [gInd]; split_ifs <;> simp
    · intro ω
      have hiff : ω ∈ Good ↔ (1 - scenarioRisk P ℙ (scenarioMinimizer P hU ω)) ∈
          Set.Icc (garattiCampiLowerRoot K (supportConstraintCount P hU ω) β)
            (garattiCampiUpperRoot K (supportConstraintCount P hU ω) β) :=
        mem_garattiCampiEps_Icc_iff (scenarioRisk_nonneg P ℙ _)
      by_cases hg : ω ∈ Good
      · have hnm : ω ∉ Goodᶜ := fun h ↦ h hg
        rw [Set.indicator_of_notMem hnm]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp hg) h).symm
      · have hm : ω ∈ Goodᶜ := hg
        rw [Set.indicator_of_mem hm, Pi.one_apply]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd (mt hiff.mpr hg) h).symm
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hK)
  have hc1_nonneg : 0 ≤ β / (2 * (K : ℝ)) := div_nonneg hβ.1.le (by positivity)
  have hc2_nonneg : 0 ≤ β / (6 * (K : ℝ)) := div_nonneg hβ.1.le (by positivity)
  have hterm_le : ∀ k ∈ Finset.range (d + 1),
      (K.choose k : ENNReal) * fullSupportMoment P hU ℙ k (fun t ↦
        if t ∉ Set.Icc (garattiCampiLowerRoot K k β) (garattiCampiUpperRoot K k β)
          then ENNReal.ofReal (t ^ (K - k)) else 0) ≤
      ENNReal.ofReal (β / (2 * K)) * ∑ i ∈ Finset.Ico 0 K,
        (i.choose k : ENNReal) * fullSupportMoment P hU ℙ k
          (fun t ↦ ENNReal.ofReal (t ^ (i - k))) +
      ENNReal.ofReal (β / (6 * K)) * ∑ i ∈ Finset.Icc (K + 1) (4 * K),
        (i.choose k : ENNReal) * fullSupportMoment P hU ℙ k
          (fun t ↦ ENNReal.ofReal (t ^ (i - k))) := by
    intro k hk_range
    have hk_lt_K : k < K := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)) hK
    have hm_pow : ∀ i : ℕ,
        Measurable (fun t : ℝ ↦ (i.choose k : ENNReal) * ENNReal.ofReal (t ^ (i - k))) := fun i ↦
      measurable_const.mul (measurable_id.pow_const (i - k)).ennreal_ofReal
    have hcm : ∀ i : ℕ,
        (i.choose k : ENNReal) *
          fullSupportMoment P hU ℙ k (fun t ↦ ENNReal.ofReal (t ^ (i - k))) =
        fullSupportMoment P hU ℙ k
          (fun t ↦ (i.choose k : ENNReal) * ENNReal.ofReal (t ^ (i - k))) := fun i ↦
      const_mul_fullSupportMoment P hU ℙ k _ (measurable_id.pow_const (i - k)).ennreal_ofReal
    simp_rw [hcm]
    have hIco : ∑ i ∈ Finset.Ico 0 K, fullSupportMoment P hU ℙ k
          (fun t ↦ (i.choose k : ENNReal) * ENNReal.ofReal (t ^ (i - k))) =
        ∑ i ∈ Finset.Ico k K, fullSupportMoment P hU ℙ k
          (fun t ↦ (i.choose k : ENNReal) * ENNReal.ofReal (t ^ (i - k))) := by
      symm
      refine Finset.sum_subset (Finset.Ico_subset_Ico (Nat.zero_le k) le_rfl) fun i hi hni ↦ ?_
      have hik : i < k := Nat.lt_of_not_ge fun hki ↦
        hni (Finset.mem_Ico.mpr ⟨hki, (Finset.mem_Ico.mp hi).2⟩)
      simp [fullSupportMoment, Nat.choose_eq_zero_of_lt hik]
    have hm_lhs : Measurable (fun t : ℝ ↦
        if t ∉ Set.Icc (garattiCampiLowerRoot K k β) (garattiCampiUpperRoot K k β)
          then ENNReal.ofReal (t ^ (K - k)) else 0) :=
      Measurable.ite isClosed_Icc.measurableSet.compl
        (measurable_id.pow_const (K - k)).ennreal_ofReal measurable_const
    rw [hIco, sum_fullSupportMoment P hU ℙ k _ (fun i _ ↦ hm_pow i),
      sum_fullSupportMoment P hU ℙ k _ (fun i _ ↦ hm_pow i),
      const_mul_fullSupportMoment P hU ℙ k _ (Finset.measurable_sum _ fun i _ ↦ hm_pow i),
      const_mul_fullSupportMoment P hU ℙ k _ (Finset.measurable_sum _ fun i _ ↦ hm_pow i),
      add_fullSupportMoment P hU ℙ k ((Finset.measurable_sum _ fun i _ ↦ hm_pow i).const_mul _),
      const_mul_fullSupportMoment P hU ℙ k _ hm_lhs]
    unfold fullSupportMoment; refine lintegral_mono fun ω ↦ ?_
    by_cases hsc : supportConstraintCount P hU ω = k
    · simp only [hsc, ↓reduceIte]
      set t := 1 - scenarioRisk P ℙ (scenarioMinimizer P hU ω)
      have ht0 : 0 ≤ t := sub_nonneg.mpr (scenarioRisk_le_one P ℙ _)
      by_cases hmem : t ∈ Set.Icc (garattiCampiLowerRoot K k β) (garattiCampiUpperRoot K k β)
      · simp [hmem]
      · simp only [hmem, not_false_eq_true, ↓reduceIte]
        have hcast_sum : ∀ S : Finset ℕ,
            (∑ i ∈ S, (i.choose k : ENNReal) * ENNReal.ofReal (t ^ (i - k))) =
              ENNReal.ofReal (∑ i ∈ S, (i.choose k : ℝ) * t ^ (i - k)) := fun S ↦ by
          rw [ENNReal.ofReal_sum_of_nonneg
            (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _))]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        rw [← ENNReal.ofReal_natCast (K.choose k), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          hcast_sum (Finset.Ico k K), hcast_sum (Finset.Icc (K + 1) (4 * K)),
          ← ENNReal.ofReal_mul hc1_nonneg, ← ENNReal.ofReal_mul hc2_nonneg,
          ← ENNReal.ofReal_add
            (mul_nonneg hc1_nonneg (Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _)))
            (mul_nonneg hc2_nonneg (Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _)))]
        exact ENNReal.ofReal_le_ofReal (choose_mul_pow_lt_of_not_mem_Icc hk_lt_K hβ ht0 hmem).le
    · simp [hsc]
  have hbad_le_β : μ Goodᶜ ≤ ENNReal.ofReal β := by
    rw [hbad_eq]; refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Ico 0 K),
      Finset.sum_comm (s := Finset.range (d + 1)) (t := Finset.Icc (K + 1) (4 * K))]
    have hmom1 := sum_choose_mul_fullSupportMoment_pow_eq_one P hU ℙ hND
    have hcard : 4 * K + 1 - (K + 1) = 3 * K := by omega
    rw [Finset.sum_congr rfl (fun i _ ↦ hmom1 i), Finset.sum_congr rfl (fun i _ ↦ hmom1 i),
      Finset.sum_const, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, Nat.card_Icc, hcard,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_natCast K,
      ← ENNReal.ofReal_natCast (3 * K), ← ENNReal.ofReal_mul hc1_nonneg,
      ← ENNReal.ofReal_mul hc2_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg hc1_nonneg (Nat.cast_nonneg _))
        (mul_nonneg hc2_nonneg (Nat.cast_nonneg _))]
    congr 1; push_cast; field_simp; ring
  have hbad_real : μ.real Goodᶜ ≤ β := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hβ.1.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_le_β
  linarith [probReal_add_probReal_compl (μ := μ) hGood_meas]

/-! ### Section 2: Concrete Non-Degenerate Witness in Every Dimension `d > 0` -/

private def clip01 (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma clip01_mem_Icc (x : ℝ) : clip01 x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

private lemma clip01_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clip01 x = x := by
  simp [clip01, min_eq_right hx.2, max_eq_right hx.1]

/-- Coordinate-clipped box scenario convex program on $[0, 1]^d$ for `0 < d`, minimizing
$-\sum_{j} \pi_j$ subject to $\max_{j} (\pi_j - \mathrm{clip}_{[0, 1]}(\delta_j)) \le 0$. -/
noncomputable def nondegenerateBoxProgram {d : ℕ} (hd : 0 < d) :
    ScenarioConvexProgram d (Fin d → ℝ) where
  domain := Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
  domain_closed := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  domain_convex := convex_pi fun _ _ ↦ convex_Icc 0 1
  cost := fun _ ↦ -1
  constraint π δ :=
    Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j ↦ π j - clip01 (δ j))
  constraint_continuous _ :=
    Continuous.finset_sup'_apply ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun j _ ↦
      (continuous_apply j).sub continuous_const
  constraint_convex δ := ⟨convex_pi fun _ _ ↦ convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦
    (Finset.sup'_le _ _) fun j hj ↦ by
      have hcomb : (a • x + b • y) j - clip01 (δ j) =
          a * (x j - clip01 (δ j)) + b * (y j - clip01 (δ j)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination clip01 (δ j) * hab
      rw [hcomb]; simpa only [smul_eq_mul] using add_le_add
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun r ↦ x r - clip01 (δ r)) hj) ha)
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun r ↦ y r - clip01 (δ r)) hj) hb)⟩
  constraint_measurable _ :=
    (Continuous.finset_sup'_apply ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun j _ ↦
      continuous_const.sub ((continuous_const.max (continuous_const.min continuous_id)).comp
        (continuous_apply j))).measurable

private def boxMinimizerVec {d m : ℕ} (ω : Fin m → (Fin d → ℝ)) (S : Finset (Fin m))
    (j : Fin d) : ℝ :=
  if hS : S.Nonempty then S.inf' hS (fun i ↦ clip01 (ω i j)) else 1

private lemma isUniqueSubsampleMinimizer_boxMinimizerVec {d : ℕ} (hd : 0 < d) {m : ℕ}
    (ω : Fin m → (Fin d → ℝ)) (S : Finset (Fin m)) :
    IsUniqueSubsampleMinimizer (nondegenerateBoxProgram hd) ω S (boxMinimizerVec ω S) := by
  rw [isUniqueSubsampleMinimizer_def]; refine ⟨?_, fun y hy hne ↦ ?_⟩
  · rw [mem_subsampleFeasibleSet_iff]; refine ⟨fun j _ ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp [boxMinimizerVec]; split_ifs with hS
      · exact ⟨(Finset.le_inf' hS _) fun _ _ ↦ (clip01_mem_Icc _).1,
          (Finset.inf'_le _ hS.choose_spec).trans (clip01_mem_Icc _).2⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · dsimp [nondegenerateBoxProgram]; refine (Finset.sup'_le _ _) fun j _ ↦ sub_nonpos.mpr ?_
      have hS : S.Nonempty := ⟨i, hi⟩
      simp only [boxMinimizerVec, hS, ↓reduceDIte]
      exact Finset.inf'_le (fun r ↦ clip01 (ω r j)) hi
  · rw [mem_subsampleFeasibleSet_iff] at hy
    have hy_le : ∀ j : Fin d, y j ≤ boxMinimizerVec ω S j := fun j ↦ by
      dsimp [boxMinimizerVec]; split_ifs with hS
      · refine (Finset.le_inf' hS _) fun i hi ↦ ?_
        have hcon := hy.2 i hi; dsimp [nondegenerateBoxProgram] at hcon
        exact sub_nonpos.mp ((Finset.sup'_le_iff _ _).mp hcon j (Finset.mem_univ j))
      · exact (hy.1 j (Set.mem_univ j)).2
    obtain ⟨j₀, hj₀_ne⟩ : ∃ j : Fin d, y j ≠ boxMinimizerVec ω S j := by
      simpa [funext_iff] using hne
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hy_le j)
      ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (hy_le j₀) hj₀_ne⟩
    have hdot : ∀ v : Fin d → ℝ,
        dotProduct (nondegenerateBoxProgram hd).cost v = -∑ j : Fin d, v j := fun v ↦ by
      simp [nondegenerateBoxProgram, dotProduct]
    rw [hdot, hdot]; linarith

/-- `nondegenerateBoxProgram hd` admits a unique optimal solution on every finite subsample. -/
theorem hasUniqueSubsampleMinimizers_nondegenerateBoxProgram {d : ℕ} (hd : 0 < d) :
    HasUniqueSubsampleMinimizers (nondegenerateBoxProgram hd) :=
  (hasUniqueSubsampleMinimizers_def _).mpr fun _ ω S ↦
    ⟨boxMinimizerVec ω S, isUniqueSubsampleMinimizer_boxMinimizerVec hd ω S⟩

private lemma subsampleMinimizer_nondegenerateBoxProgram_eq {d : ℕ} (hd : 0 < d) {m : ℕ}
    (ω : Fin m → (Fin d → ℝ)) (S : Finset (Fin m)) :
    subsampleMinimizer (nondegenerateBoxProgram hd)
      (hasUniqueSubsampleMinimizers_nondegenerateBoxProgram hd) ω S = boxMinimizerVec ω S :=
  (subsampleMinimizer_eq_iff _ _ ω S _).mpr (isUniqueSubsampleMinimizer_boxMinimizerVec hd ω S)

private noncomputable def unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_unitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := ⟨by
  rw [unitIntervalMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc]; norm_num⟩

/-- Uniform probability measure on $[0, 1]^d$ defined as the `d`-fold product of Lebesgue measure
restricted to $[0, 1]$. -/
noncomputable def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ unitIntervalMeasure)

/-- `unitCubeMeasure d` is a probability measure on `Fin d → ℝ`. -/
theorem isProbabilityMeasure_unitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) := by
  let _ : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  unfold unitCubeMeasure; infer_instance

private lemma ae_coord_mem_Ioo_and_pairwise_ne {d : ℕ} (m : ℕ) :
    ∀ᵐ ω ∂Measure.pi (fun _ : Fin m ↦ unitCubeMeasure d),
      (∀ (i : Fin m) (j : Fin d), ω i j ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ (i₁ i₂ : Fin m), i₁ ≠ i₂ → ∀ (j : Fin d), ω i₁ j ≠ ω i₂ j) := by
  let _ : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  let _ : IsProbabilityMeasure (unitCubeMeasure d) := isProbabilityMeasure_unitCubeMeasure d
  let μ := Measure.pi (fun _ : Fin m ↦ unitCubeMeasure d)
  have hae_Ioo : ∀ᵐ ω ∂μ, ∀ (i : Fin m) (j : Fin d), ω i j ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_iff]
    have hmp : MeasurePreserving (fun ω : Fin m → (Fin d → ℝ) ↦ ω i j) μ unitIntervalMeasure :=
      (measurePreserving_eval (fun _ : Fin d ↦ unitIntervalMeasure) j).comp
        (measurePreserving_eval (fun _ : Fin m ↦ unitCubeMeasure d) i)
    change μ ((fun ω : Fin m → (Fin d → ℝ) ↦ ω i j) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0
    rw [hmp.measure_preimage isOpen_Ioo.measurableSet.compl.nullMeasurableSet,
      prob_compl_eq_zero_iff isOpen_Ioo.measurableSet, unitIntervalMeasure,
      Measure.restrict_apply isOpen_Ioo.measurableSet,
      Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self, Real.volume_Ioo]; norm_num
  have hae_ne : ∀ᵐ ω ∂μ, ∀ (i₁ i₂ : Fin m), i₁ ≠ i₂ → ∀ (j : Fin d), ω i₁ j ≠ ω i₂ j := by
    rw [ae_all_iff]; intro i₁; rw [ae_all_iff]; intro i₂
    by_cases hne : i₁ = i₂
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hne h
    · simp_rw [imp_iff_right (Ne.intro hne)]; rw [ae_all_iff]; intro j
      let S₁ : Finset (Fin m) := {i₁}
      let hk1 : S₁.card = 1 := Finset.card_singleton i₁
      let R := {r : Fin m // r ∉ S₁}
      let idx₂ : R := ⟨i₂, Finset.notMem_singleton.mpr (Ne.symm hne)⟩
      let e := splitSampleEquiv (Fin d → ℝ) S₁ hk1
      let Dset : Set ((Fin 1 → (Fin d → ℝ)) × (R → (Fin d → ℝ))) := {p | p.1 0 j = p.2 idx₂ j}
      have hD_meas : MeasurableSet Dset := measurableSet_eq_fun
        ((measurable_pi_apply j).comp ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst))
        ((measurable_pi_apply j).comp ((measurable_pi_apply idx₂).comp measurable_snd))
      have hpre : {ω : Fin m → (Fin d → ℝ) | ω i₁ j = ω i₂ j} = e ⁻¹' Dset := by
        have hemb0 : S₁.orderEmbOfFin hk1 0 = i₁ :=
          Finset.mem_singleton.mp (S₁.orderEmbOfFin_mem hk1 0)
        ext ω; change ω i₁ j = ω i₂ j ↔ (e ω).1 0 j = (e ω).2 idx₂ j
        have h1 : (e ω).1 0 j = ω i₁ j := by
          simpa [e, Function.comp_apply, hemb0] using
            congrFun (congrFun (splitSampleEquiv_fst_eq S₁ hk1 ω) 0) j
        rw [h1]; rfl
      rw [ae_iff]; simp only [not_ne_iff]
      change μ {ω : Fin m → (Fin d → ℝ) | ω i₁ j = ω i₂ j} = 0
      rw [hpre, (measurePreserving_splitSampleEquiv (unitCubeMeasure d) S₁ hk1).measure_preimage
        hD_meas.nullMeasurableSet, Measure.prod_apply hD_meas]
      have hzero : ∀ ω₁ : Fin 1 → (Fin d → ℝ),
          (Measure.pi (fun _ : R ↦ unitCubeMeasure d)) (Prod.mk ω₁ ⁻¹' Dset) = 0 := fun ω₁ ↦ by
        have hmp_p : MeasurePreserving (fun ω₂ : R → (Fin d → ℝ) ↦ ω₂ idx₂ j)
            (Measure.pi (fun _ : R ↦ unitCubeMeasure d)) unitIntervalMeasure :=
          (measurePreserving_eval (fun _ : Fin d ↦ unitIntervalMeasure) j).comp
            (measurePreserving_eval (fun _ : R ↦ unitCubeMeasure d) idx₂)
        have hseq : Prod.mk ω₁ ⁻¹' Dset = (fun ω₂ : R → (Fin d → ℝ) ↦ ω₂ idx₂ j) ⁻¹' {ω₁ 0 j} :=
          by ext ω₂; simp [Dset, eq_comm]
        rw [hseq, hmp_p.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
        exact nonpos_iff_eq_zero.mp
          ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
      dsimp only [R] at hzero; simp_rw [hzero]; simp
  exact hae_Ioo.and hae_ne

/-- `nondegenerateBoxProgram hd` is non-degenerate under `unitCubeMeasure d`. -/
theorem isNonDegenerate_nondegenerateBoxProgram {d : ℕ} (hd : 0 < d) :
    IsNonDegenerate (nondegenerateBoxProgram hd)
      (hasUniqueSubsampleMinimizers_nondegenerateBoxProgram hd) (unitCubeMeasure d) := by
  rw [isNonDegenerate_def]; intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Filter.Eventually.of_forall fun ω ↦ by
      rw [scenarioMinimizer_eq_univ, Subsingleton.elim
        (supportConstraintSet (nondegenerateBoxProgram hd)
          (hasUniqueSubsampleMinimizers_nondegenerateBoxProgram hd) ω) Finset.univ]
  · filter_upwards [ae_coord_mem_Ioo_and_pairwise_ne (d := d) m] with ω ⟨hIoo, hne_pair⟩
    let supp := supportConstraintSet (nondegenerateBoxProgram hd)
      (hasUniqueSubsampleMinimizers_nondegenerateBoxProgram hd) ω
    have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hclip : ∀ (i : Fin m) (j : Fin d), clip01 (ω i j) = ω i j := fun i j ↦
      clip01_eq_of_mem_Icc (Set.Ioo_subset_Icc_self (hIoo i j))
    have hex_supp : ∀ j : Fin d, ∃ i_j ∈ supp,
        ω i_j j = Finset.univ.inf' huniv_ne (fun i ↦ ω i j) := fun j ↦ by
      obtain ⟨i_j, _, hi_min⟩ := Finset.exists_mem_eq_inf' huniv_ne (fun i ↦ ω i j)
      refine ⟨i_j, ?_, hi_min.symm⟩
      rw [mem_supportConstraintSet_iff, isSupportConstraint_def, scenarioMinimizer_eq_univ]
      intro heq; have hcoord := congrFun heq j
      rw [subsampleMinimizer_nondegenerateBoxProgram_eq hd ω (Finset.univ.erase i_j),
        subsampleMinimizer_nondegenerateBoxProgram_eq hd ω Finset.univ] at hcoord
      have hrhs : boxMinimizerVec ω Finset.univ j = ω i_j j := by
        simp only [boxMinimizerVec, huniv_ne, ↓reduceDIte]
        rw [Finset.inf'_congr huniv_ne rfl (fun i _ ↦ hclip i j), hi_min]
      rw [hrhs] at hcoord; dsimp [boxMinimizerVec] at hcoord; split_ifs at hcoord with hS'
      · have hlt : ω i_j j < (Finset.univ.erase i_j).inf' hS' (fun i ↦ clip01 (ω i j)) := by
          rw [Finset.lt_inf'_iff]; intro r hr; rw [hclip r j]
          exact lt_of_le_of_ne (hi_min ▸ Finset.inf'_le (fun i ↦ ω i j) (Finset.mem_univ r))
            (hne_pair i_j r (Finset.mem_erase.mp hr).1.symm j)
        linarith
      · linarith [(hIoo i_j j).2]
    obtain ⟨i₀, hi₀_supp, _⟩ := hex_supp ⟨0, hd⟩
    have hI_ne : supp.Nonempty := ⟨i₀, hi₀_supp⟩
    rw [scenarioMinimizer_eq_univ, subsampleMinimizer_nondegenerateBoxProgram_eq hd ω supp,
      subsampleMinimizer_nondegenerateBoxProgram_eq hd ω Finset.univ]
    ext j; simp only [boxMinimizerVec, hI_ne, huniv_ne, ↓reduceDIte]
    rw [Finset.inf'_congr hI_ne rfl (fun i _ ↦ hclip i j),
      Finset.inf'_congr huniv_ne rfl (fun i _ ↦ hclip i j)]
    obtain ⟨i_j, hi_j_supp, hi_j_eq⟩ := hex_supp j
    exact le_antisymm (hi_j_eq ▸ Finset.inf'_le (fun i ↦ ω i j) hi_j_supp)
      ((Finset.le_inf' hI_ne _) fun i _ ↦ Finset.inf'_le (fun r ↦ ω r j) (Finset.mem_univ i))

/-- **Non-Degenerate Witness Theorem**: In every positive dimension `0 < d`, there exists a
non-degenerate scenario convex program on $[0, 1]^d$ with compact domain of nonempty interior,
non-zero linear objective, unique subsample minimizers, and a probability measure `ℙ` satisfying
all hypotheses of `garatti_campi_risk_complexity`. -/
theorem exists_nondegenerate_scenarioProgram_witness {d : ℕ} (hd : 0 < d) :
    ∃ (P : ScenarioConvexProgram d (Fin d → ℝ)) (hU : HasUniqueSubsampleMinimizers P)
      (ℙ : Measure (Fin d → ℝ)),
      IsProbabilityMeasure ℙ ∧ (interior P.domain).Nonempty ∧ IsCompact P.domain ∧
        P.cost ≠ 0 ∧ IsNonDegenerate P hU ℙ :=
  ⟨nondegenerateBoxProgram hd, hasUniqueSubsampleMinimizers_nondegenerateBoxProgram hd,
    unitCubeMeasure d, isProbabilityMeasure_unitCubeMeasure d,
    ⟨fun _ ↦ 1 / 2, mem_interior.mpr ⟨Set.pi Set.univ (fun _ ↦ Set.Ioo (0 : ℝ) 1),
      fun _ hx j hj ↦ Set.Ioo_subset_Icc_self (hx j hj),
      isOpen_set_pi Set.finite_univ (fun _ _ ↦ isOpen_Ioo),
      fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩⟩,
    isCompact_univ_pi (fun _ ↦ isCompact_Icc),
    fun hc ↦ by have h0 := congrFun hc ⟨0, hd⟩; simp [nondegenerateBoxProgram] at h0,
    isNonDegenerate_nondegenerateBoxProgram hd⟩

/-! ### Section 3: Degenerate LP Counterexample Without Non-Degeneracy -/

/-- Pure linear scenario program on $[-1, 1]^3$ with scenario space `Fin 3`, minimizing
$-(\pi_0 + \pi_1 + \pi_2)$ subject to $\pi_\delta \le 0$. -/
def degenerateCubeLP : ScenarioConvexProgram 3 (Fin 3) where
  domain := Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1)
  domain_closed := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  domain_convex := convex_pi fun _ _ ↦ convex_Icc (-1) 1
  cost := fun _ ↦ -1
  constraint π δ := π δ
  constraint_continuous δ := continuous_apply δ
  constraint_convex _ := ⟨convex_pi fun _ _ ↦ convex_Icc (-1) 1, fun _ _ _ _ _ _ _ _ _ ↦ le_rfl⟩
  constraint_measurable _ := measurable_of_countable _

private def cubeMinimizerVec {m : ℕ} (ω : Fin m → Fin 3) (S : Finset (Fin m)) (j : Fin 3) : ℝ :=
  if ∃ i ∈ S, ω i = j then 0 else 1

private lemma isUniqueSubsampleMinimizer_cubeMinimizerVec {m : ℕ} (ω : Fin m → Fin 3)
    (S : Finset (Fin m)) :
    IsUniqueSubsampleMinimizer degenerateCubeLP ω S (cubeMinimizerVec ω S) := by
  rw [isUniqueSubsampleMinimizer_def]; refine ⟨?_, fun y hy hne ↦ ?_⟩
  · rw [mem_subsampleFeasibleSet_iff]; refine ⟨fun _ _ ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp [cubeMinimizerVec]; split_ifs <;> constructor <;> norm_num
    · dsimp [degenerateCubeLP, cubeMinimizerVec]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, hi, rfl⟩ h).le
  · rw [mem_subsampleFeasibleSet_iff] at hy
    have hy_le : ∀ j : Fin 3, y j ≤ cubeMinimizerVec ω S j := fun j ↦ by
      dsimp [cubeMinimizerVec]; split_ifs with hex
      · rcases hex with ⟨i, hi, rfl⟩; exact hy.2 i hi
      · exact (hy.1 j (Set.mem_univ j)).2
    obtain ⟨j₀, hj₀_ne⟩ : ∃ j : Fin 3, y j ≠ cubeMinimizerVec ω S j := by
      simpa [funext_iff] using hne
    have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hy_le j)
      ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (hy_le j₀) hj₀_ne⟩
    have hdot : ∀ v : Fin 3 → ℝ,
        dotProduct degenerateCubeLP.cost v = -∑ j : Fin 3, v j := fun v ↦ by
      simp [degenerateCubeLP, dotProduct]
    rw [hdot, hdot]; linarith

/-- `degenerateCubeLP` admits a unique optimal solution on every finite subsample. -/
theorem hasUniqueSubsampleMinimizers_degenerateCubeLP :
    HasUniqueSubsampleMinimizers degenerateCubeLP :=
  (hasUniqueSubsampleMinimizers_def _).mpr fun _ ω S ↦
    ⟨cubeMinimizerVec ω S, isUniqueSubsampleMinimizer_cubeMinimizerVec ω S⟩

private lemma subsampleMinimizer_degenerateCubeLP_eq {m : ℕ} (ω : Fin m → Fin 3)
    (S : Finset (Fin m)) :
    subsampleMinimizer degenerateCubeLP hasUniqueSubsampleMinimizers_degenerateCubeLP ω S =
      cubeMinimizerVec ω S :=
  (subsampleMinimizer_eq_iff _ _ ω S _).mpr (isUniqueSubsampleMinimizer_cubeMinimizerVec ω S)

private noncomputable def uniformFin3Measure : Measure (Fin 3) :=
  (1 / 3 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

private lemma uniformFin3Measure_singleton (x : Fin 3) : uniformFin3Measure {x} = 1 / 3 := by
  fin_cases x <;> simp [uniformFin3Measure, smul_apply]

private lemma isProbabilityMeasure_uniformFin3Measure :
    IsProbabilityMeasure uniformFin3Measure := ⟨by
  simp only [uniformFin3Measure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_div]
  have hsum : (1 : ENNReal) + 1 + 1 = 3 := by norm_num
  rw [hsum]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- **Counterexample Without Non-Degeneracy**: There exists a linear scenario program `P` on
$[-1, 1]^3$ with compact domain of nonempty interior, everywhere-unique subsample minimizers, and
a probability measure `ℙ` on `Fin 3` such that at $(d, K, \beta) = (3, 4, 1/4)$, the two-sided
Garatti--Campi event holds with probability at most $5/9 < 3/4 = 1 - \beta$. -/
theorem errata_prop1_without_nondegeneracy_counterexample :
    ∃ (P : ScenarioConvexProgram 3 (Fin 3)) (hU : HasUniqueSubsampleMinimizers P)
      (ℙ : Measure (Fin 3)),
      IsProbabilityMeasure ℙ ∧ (interior P.domain).Nonempty ∧ IsCompact P.domain ∧
        let Good := {ω : Fin 4 → Fin 3 |
          garattiCampiLowerEps 4 (supportConstraintCount P hU ω) (1 / 4) ≤
            scenarioRisk P ℙ (scenarioMinimizer P hU ω) ∧
          scenarioRisk P ℙ (scenarioMinimizer P hU ω) ≤
            garattiCampiUpperEps 4 (supportConstraintCount P hU ω) (1 / 4)}
        (Measure.pi (fun _ : Fin 4 ↦ ℙ)).real Good ≤ 5 / 9 ∧
          ¬ (1 - (1 / 4 : ℝ) ≤ (Measure.pi (fun _ : Fin 4 ↦ ℙ)).real Good) := by
  let P := degenerateCubeLP
  let hU := hasUniqueSubsampleMinimizers_degenerateCubeLP
  let ℙ := uniformFin3Measure
  let _ : IsProbabilityMeasure ℙ := isProbabilityMeasure_uniformFin3Measure
  let μ := Measure.pi (fun _ : Fin 4 ↦ ℙ)
  let Good := {ω : Fin 4 → Fin 3 |
    garattiCampiLowerEps 4 (supportConstraintCount P hU ω) (1 / 4) ≤
      scenarioRisk P ℙ (scenarioMinimizer P hU ω) ∧
    scenarioRisk P ℙ (scenarioMinimizer P hU ω) ≤
      garattiCampiUpperEps 4 (supportConstraintCount P hU ω) (1 / 4)}
  let SurjFin : Finset (Fin 4 → Fin 3) :=
    Finset.univ.filter (fun ω : Fin 4 → Fin 3 ↦ ∀ j : Fin 3, ∃ i : Fin 4, ω i = j)
  have hcard_surj : SurjFin.card = 36 := by decide
  have hcard_fib : ∀ ω : Fin 4 → Fin 3, (∀ j : Fin 3, ∃ i : Fin 4, ω i = j) →
      (Finset.univ.filter (fun i : Fin 4 ↦ ∀ r : Fin 4, r ≠ i → ω r ≠ ω i)).card = 2 := by decide
  have hsurj_bad : (SurjFin : Set (Fin 4 → Fin 3)) ⊆ Goodᶜ := by
    intro ω hω hgood
    have hsurj := (Finset.mem_filter.mp (Finset.mem_coe.mp hω)).2
    have hmin0 : scenarioMinimizer P hU ω = 0 := by
      rw [scenarioMinimizer_eq_univ]; dsimp only [P, hU]
      rw [subsampleMinimizer_degenerateCubeLP_eq]; ext j
      obtain ⟨i, hi⟩ := hsurj j; dsimp [cubeMinimizerVec]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, Finset.mem_univ i, hi⟩ h
    have hrisk0 : scenarioRisk P ℙ (scenarioMinimizer P hU ω) = 0 := by
      rw [hmin0, scenarioRisk_def]
      suffices {δ : Fin 3 | 0 < P.constraint 0 δ} = ∅ by rw [this, measureReal_empty]
      ext δ; simp [P, degenerateCubeLP]
    have hsupp_eq : supportConstraintSet P hU ω =
        Finset.univ.filter (fun i : Fin 4 ↦ ∀ r : Fin 4, r ≠ i → ω r ≠ ω i) := by
      ext i; simp only [mem_supportConstraintSet_iff, isSupportConstraint_def, Finset.mem_filter,
        Finset.mem_univ, true_and, hmin0]
      dsimp only [P, hU]; rw [subsampleMinimizer_degenerateCubeLP_eq]
      refine ⟨fun hne r hri heq_w ↦ hne ?_, fun huniq hzero ↦ ?_⟩
      · ext j; dsimp [cubeMinimizerVec]; obtain ⟨k, hk⟩ := hsurj j
        have hex : ∃ s ∈ Finset.univ.erase i, ω s = j := by
          rcases eq_or_ne k i with rfl | hki
          · exact ⟨r, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩, heq_w.trans hk⟩
          · exact ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, hk⟩
        exact ite_eq_left_iff.mpr fun h ↦ absurd hex h
      · have hi_coord := congrFun hzero (ω i); dsimp [cubeMinimizerVec] at hi_coord
        have hno : ¬ ∃ r ∈ Finset.univ.erase i, ω r = ω i :=
          fun ⟨r, hr, heq_w⟩ ↦ huniq r (Finset.mem_erase.mp hr).1 heq_w
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno] at hi_coord; norm_num at hi_coord
    have hle := hgood.1
    rw [supportConstraintCount_def, hsupp_eq, hcard_fib ω hsurj, hrisk0] at hle
    linarith [garattiCampiLowerEps_four_two_quarter_pos]
  have hsingleton_mu : ∀ ω₀ : Fin 4 → Fin 3, μ {ω₀} = (1 / 3 : ENNReal) ^ 4 := fun ω₀ ↦ by
    have hpi : ({ω₀} : Set (Fin 4 → Fin 3)) = Set.pi Set.univ (fun i : Fin 4 ↦ {ω₀ i}) := by
      ext ω; simp [funext_iff]
    dsimp only [μ, ℙ]; rw [hpi, Measure.pi_pi]; simp_rw [uniformFin3Measure_singleton]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmu_surj : μ (SurjFin : Set (Fin 4 → Fin 3)) = 36 * (1 / 3 : ENNReal) ^ 4 := by
    have hunion :
        (SurjFin : Set (Fin 4 → Fin 3)) = ⋃ ω₀ ∈ SurjFin, ({ω₀} : Set (Fin 4 → Fin 3)) := by
      ext ω; simp
    rw [hunion, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
    simp_rw [hsingleton_mu]
    rw [Finset.sum_const, hcard_surj, nsmul_eq_mul, Nat.cast_ofNat]
  have hreal_surj : μ.real (SurjFin : Set (Fin 4 → Fin 3)) = 4 / 9 := by
    rw [Measure.real, hmu_surj, ENNReal.toReal_mul, ENNReal.toReal_pow]; norm_num
  have hbad_ge : (4 / 9 : ℝ) ≤ μ.real Goodᶜ :=
    hreal_surj ▸ measureReal_mono hsurj_bad (measure_ne_top μ _)
  have hGood_le : μ.real Good ≤ 5 / 9 := by
    linarith [probReal_add_probReal_compl (μ := μ) (s := Good) MeasurableSet.of_discrete]
  exact ⟨P, hU, ℙ, inferInstance,
    ⟨0, mem_interior.mpr ⟨Set.pi Set.univ (fun _ ↦ Set.Ioo (-1 : ℝ) 1),
      fun _ hx j hj ↦ Set.Ioo_subset_Icc_self (hx j hj),
      isOpen_set_pi Set.finite_univ (fun _ _ ↦ isOpen_Ioo),
      fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩⟩,
    isCompact_univ_pi (fun _ ↦ isCompact_Icc), hGood_le, by linarith⟩

/-! ### Section 4: Canonical Essential Support Witness and Unconditional Risk Upper Bounds -/

private def allFinsets : (m : ℕ) → List (Finset (Fin m))
  | 0 => [∅]
  | m + 1 =>
    let prev := (allFinsets m).map (fun s ↦ s.map ⟨Fin.succ, Fin.succ_injective m⟩)
    prev ++ prev.map (insert 0)

private lemma mem_allFinsets : ∀ {m : ℕ} (J : Finset (Fin m)), J ∈ allFinsets m
  | 0, J => by rw [Finset.eq_empty_of_isEmpty J]; simp [allFinsets]
  | m + 1, J => by
    let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
    let J' : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.succ ∈ J)
    have hmap_mem : J'.map emb ∈ (allFinsets m).map (fun s ↦ s.map emb) :=
      List.mem_map.mpr ⟨J', mem_allFinsets J', rfl⟩
    dsimp [allFinsets]; rw [List.mem_append]
    by_cases h0 : (0 : Fin (m + 1)) ∈ J
    · right; refine List.mem_map.mpr ⟨J'.map emb, hmap_mem, ?_⟩
      ext x; exact Fin.cases (by simp [h0]) (fun i ↦ by simp [J', emb]) x
    · left; suffices J'.map emb = J by rwa [← this]
      ext x; exact Fin.cases (by simp [h0, emb]) (fun i ↦ by simp [J', emb]) x

private def orderedBoundedFinsets (d m : ℕ) : List (Finset (Fin m)) :=
  (List.range (d + 1)).flatMap fun k ↦ (allFinsets m).filter (fun J ↦ decide (J.card = k))

private lemma mem_orderedBoundedFinsets_iff {d m : ℕ} {J : Finset (Fin m)} :
    J ∈ orderedBoundedFinsets d m ↔ J.card ≤ d := by
  simp only [orderedBoundedFinsets, List.mem_flatMap, List.mem_range, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨fun ⟨k, hk, _, hcard⟩ ↦ Nat.lt_succ_iff.mp (hcard ▸ hk),
    fun hle ↦ ⟨J.card, Nat.lt_succ_of_le hle, mem_allFinsets J, rfl⟩⟩

section EssentialSupport

variable {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
  (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P)

private noncomputable def selectSubsample {m : ℕ} (ω : Fin m → Δ) :
    List (Finset (Fin m)) → Finset (Fin m)
  | [] => ∅
  | J :: tl =>
    let _ := Classical.propDecidable (subsampleMinimizer P hU ω J = scenarioMinimizer P hU ω)
    if subsampleMinimizer P hU ω J = scenarioMinimizer P hU ω then J
    else selectSubsample ω tl

private lemma selectSubsample_mem_and_eq {m : ℕ} (ω : Fin m → Δ) :
    ∀ {l : List (Finset (Fin m))},
      (∃ J ∈ l, subsampleMinimizer P hU ω J = scenarioMinimizer P hU ω) →
        selectSubsample P hU ω l ∈ l ∧
          subsampleMinimizer P hU ω (selectSubsample P hU ω l) = scenarioMinimizer P hU ω
  | [], ⟨_, hmem, _⟩ => nomatch hmem
  | J :: tl, hex => by
    dsimp [selectSubsample]; split_ifs with hJ
    · exact ⟨List.mem_cons_self, hJ⟩
    · obtain ⟨J₀, hJ₀_mem, hJ₀_eq⟩ := hex
      rcases List.mem_cons.mp hJ₀_mem with rfl | htl
      · exact absurd hJ₀_eq hJ
      · obtain ⟨hm, heq⟩ := selectSubsample_mem_and_eq ω ⟨J₀, htl, hJ₀_eq⟩
        exact ⟨List.mem_cons_of_mem J hm, heq⟩

private lemma selectSubsample_card_le_of_pairwise {m : ℕ} (ω : Fin m → Δ) {J₀ : Finset (Fin m)}
    (hJ₀ : subsampleMinimizer P hU ω J₀ = scenarioMinimizer P hU ω) :
    ∀ {l : List (Finset (Fin m))}, l.Pairwise (fun A B ↦ A.card ≤ B.card) → J₀ ∈ l →
      (selectSubsample P hU ω l).card ≤ J₀.card
  | [], _, hmem => nomatch hmem
  | J :: _, hpw, hmem => by
    dsimp [selectSubsample]; split_ifs with hJ
    · rcases List.mem_cons.mp hmem with rfl | htl
      · exact le_rfl
      · exact (List.pairwise_cons.mp hpw).1 J₀ htl
    · rcases List.mem_cons.mp hmem with rfl | htl
      · exact absurd hJ₀ hJ
      · exact selectSubsample_card_le_of_pairwise ω hJ₀ (List.pairwise_cons.mp hpw).2 htl

private lemma measurable_selectSubsample (m : ℕ) :
    ∀ l : List (Finset (Fin m)), Measurable (fun ω : Fin m → Δ ↦ selectSubsample P hU ω l)
  | [] => measurable_const
  | J :: tl => Measurable.ite
      (measurableSet_eq_fun (measurable_subsampleMinimizer P hU m J)
        (measurable_scenarioMinimizer P hU m))
      measurable_const (measurable_selectSubsample m tl)

/-- Canonical minimum-cardinality Helly subsample witness `essentialSupportSet P hU ω ⊆ Fin m` of
cardinality at most `d` whose unique subsample minimizer equals `scenarioMinimizer P hU ω`. -/
noncomputable def essentialSupportSet {m : ℕ} (ω : Fin m → Δ) : Finset (Fin m) :=
  selectSubsample P hU ω (orderedBoundedFinsets d m)

/-- Cardinality `essentialSupportCount P hU ω ≤ d` of `essentialSupportSet P hU ω`. -/
noncomputable def essentialSupportCount {m : ℕ} (ω : Fin m → Δ) : ℕ :=
  (essentialSupportSet P hU ω).card

/-- Explicit unfolding of `essentialSupportCount`. -/
theorem essentialSupportCount_def {m : ℕ} (ω : Fin m → Δ) :
    essentialSupportCount P hU ω = (essentialSupportSet P hU ω).card := by rfl

/-- The subsample minimizer on `essentialSupportSet P hU ω` equals `scenarioMinimizer P hU ω`. -/
@[simp]
theorem subsampleMinimizer_essentialSupportSet {m : ℕ} (ω : Fin m → Δ) :
    subsampleMinimizer P hU ω (essentialSupportSet P hU ω) = scenarioMinimizer P hU ω := by
  obtain ⟨J, _, hJ_card, hJ_eq⟩ := exists_subsample_card_le_minimizer_eq P hU ω Finset.univ
  exact (selectSubsample_mem_and_eq P hU ω
    ⟨J, mem_orderedBoundedFinsets_iff.mpr hJ_card, hJ_eq⟩).2

/-- The cardinality of `essentialSupportSet P hU ω` is at most the decision dimension `d`. -/
theorem essentialSupportSet_card_le_dim {m : ℕ} (ω : Fin m → Δ) :
    (essentialSupportSet P hU ω).card ≤ d := by
  obtain ⟨J, _, hJ_card, hJ_eq⟩ := exists_subsample_card_le_minimizer_eq P hU ω Finset.univ
  exact mem_orderedBoundedFinsets_iff.mp
    (selectSubsample_mem_and_eq P hU ω ⟨J, mem_orderedBoundedFinsets_iff.mpr hJ_card, hJ_eq⟩).1

/-- `essentialSupportCount P hU ω` never exceeds the decision dimension `d`. -/
theorem essentialSupportCount_le_dim {m : ℕ} (ω : Fin m → Δ) :
    essentialSupportCount P hU ω ≤ d := essentialSupportSet_card_le_dim P hU ω

/-- Every active support constraint belongs to `essentialSupportSet P hU ω`. -/
theorem supportConstraintSet_subset_essentialSupportSet {m : ℕ} (ω : Fin m → Δ) :
    supportConstraintSet P hU ω ⊆ essentialSupportSet P hU ω :=
  supportConstraintSet_subset_of_minimizer_eq P hU ω
    (subsampleMinimizer_essentialSupportSet P hU ω)

/-- `supportConstraintCount P hU ω ≤ essentialSupportCount P hU ω` for every sample `ω`. -/
theorem supportConstraintCount_le_essentialSupportCount {m : ℕ} (ω : Fin m → Δ) :
    supportConstraintCount P hU ω ≤ essentialSupportCount P hU ω := by
  rw [supportConstraintCount_def, essentialSupportCount_def]
  exact Finset.card_le_card (supportConstraintSet_subset_essentialSupportSet P hU ω)

/-- `essentialSupportSet P hU ω` achieves minimum cardinality among all constraint subsets `J`
reproducing `scenarioMinimizer P hU ω`. -/
theorem essentialSupportCount_le_card_of_minimizer_eq {m : ℕ} (ω : Fin m → Δ)
    {J : Finset (Fin m)} (hJ : subsampleMinimizer P hU ω J = scenarioMinimizer P hU ω) :
    essentialSupportCount P hU ω ≤ J.card := by
  rcases lt_or_ge d J.card with hgt | hle
  · exact (essentialSupportCount_le_dim P hU ω).trans hgt.le
  · have hpw : (orderedBoundedFinsets d m).Pairwise (fun A B ↦ A.card ≤ B.card) := by
      unfold orderedBoundedFinsets; rw [List.pairwise_flatMap]
      refine ⟨fun k _ ↦ List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ ?_,
        List.Pairwise.imp (fun hlt A hA B hB ↦ ?_) (List.pairwise_lt_range (n := d + 1))⟩
      · have h1 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hi)).2
        have h2 := decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hj)).2
        omega
      · have h1 := decide_eq_true_eq.mp (List.mem_filter.mp hA).2
        have h2 := decide_eq_true_eq.mp (List.mem_filter.mp hB).2
        omega
    exact selectSubsample_card_le_of_pairwise P hU ω hJ hpw
      (mem_orderedBoundedFinsets_iff.mpr hle)

/-- Whenever the active support constraints reproduce `scenarioMinimizer P hU ω`,
`essentialSupportSet P hU ω` coincides with `supportConstraintSet P hU ω`. -/
theorem essentialSupportSet_eq_supportConstraintSet_of_minimizer_eq {m : ℕ} (ω : Fin m → Δ)
    (hnd_ω : subsampleMinimizer P hU ω (supportConstraintSet P hU ω) = scenarioMinimizer P hU ω) :
    essentialSupportSet P hU ω = supportConstraintSet P hU ω :=
  (Finset.eq_of_subset_of_card_le (supportConstraintSet_subset_essentialSupportSet P hU ω)
    (essentialSupportCount_le_card_of_minimizer_eq P hU ω hnd_ω)).symm

/-- Measurability of `ω ↦ essentialSupportSet P hU ω`. -/
@[fun_prop]
theorem measurable_essentialSupportSet (m : ℕ) :
    Measurable (fun ω : Fin m → Δ ↦ essentialSupportSet P hU ω) :=
  measurable_selectSubsample P hU m (orderedBoundedFinsets d m)

/-- Measurability of `ω ↦ essentialSupportCount P hU ω`. -/
@[fun_prop]
theorem measurable_essentialSupportCount (m : ℕ) :
    Measurable (fun ω : Fin m → Δ ↦ essentialSupportCount P hU ω) :=
  (measurable_of_countable (f := Finset.card)).comp (measurable_essentialSupportSet P hU m)

private lemma measure_parameterized_violation_le_sum (ℙ : Measure Δ) [IsProbabilityMeasure ℙ]
    (K : ℕ) (εf : ℕ → ℝ) :
    (Measure.pi (fun _ : Fin K ↦ ℙ))
      {ω : Fin K → Δ | εf (essentialSupportCount P hU ω) <
        scenarioRisk P ℙ (scenarioMinimizer P hU ω)} ≤
      ∑ k ∈ Finset.range (d + 1),
        (K.choose k : ENNReal) * ENNReal.ofReal ((1 - εf k) ^ (K - k)) := by
  classical
  let μ := Measure.pi (fun _ : Fin K ↦ ℙ)
  have hBad_meas : MeasurableSet {ω : Fin K → Δ | εf (essentialSupportCount P hU ω) <
      scenarioRisk P ℙ (scenarioMinimizer P hU ω)} :=
    measurableSet_lt ((measurable_of_countable (f := εf)).comp
      (measurable_essentialSupportCount P hU K))
      ((measurable_scenarioRisk P ℙ).comp (measurable_scenarioMinimizer P hU K))
  rw [measure_eq_sum_powersetCard_of_card_le μ hBad_meas
    (measurable_essentialSupportSet P hU K) (essentialSupportSet_card_le_dim P hU)]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  refine (Finset.sum_le_sum fun I hI ↦
      show μ _ ≤ ENNReal.ofReal ((1 - εf k) ^ (K - k)) from ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul])
  have hk : I.card = k := (Finset.mem_powersetCard.mp hI).2
  let S := {ω : Fin K → Δ | εf (essentialSupportCount P hU ω) <
      scenarioRisk P ℙ (scenarioMinimizer P hU ω)} ∩
    {ω : Fin K → Δ | essentialSupportSet P hU ω = I}
  have hS_meas : MeasurableSet S := hBad_meas.inter
    (measurableSet_eq_fun (measurable_essentialSupportSet P hU K) measurable_const)
  let φ : (Fin k → Δ) → ENNReal :=
    fun ω₁ ↦ if εf k < scenarioRisk P ℙ (scenarioMinimizer P hU ω₁) then 1 else 0
  have hφ_meas : Measurable φ := Measurable.ite
    (measurableSet_lt measurable_const
      ((measurable_scenarioRisk P ℙ).comp (measurable_scenarioMinimizer P hU k)))
    measurable_const measurable_const
  rw [← lintegral_indicator_one hS_meas]
  have hdom : ∀ ω : Fin K → Δ, S.indicator (1 : (Fin K → Δ) → ENNReal) ω ≤
      if ∀ j ∉ I, P.constraint (scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk)) (ω j) ≤ 0
        then φ (ω ∘ I.orderEmbOfFin hk) else 0 := fun ω ↦ by
    by_cases hω : ω ∈ S
    · have hmS : ω ∈ S := hω
      rcases hω with ⟨hlt, hI⟩
      have hI_eq : essentialSupportSet P hU ω = I := hI
      have hlt_raw : εf (essentialSupportCount P hU ω) <
          scenarioRisk P ℙ (scenarioMinimizer P hU ω) := hlt
      rw [essentialSupportCount_def, hI_eq, hk] at hlt_raw
      have hx_eq :
          scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk) = scenarioMinimizer P hU ω := by
        rw [← subsampleMinimizer_eq_scenarioMinimizer_comp P hU ω I hk, ← hI_eq,
          subsampleMinimizer_essentialSupportSet]
      have hfeas : ∀ j ∉ I,
          P.constraint (scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk)) (ω j) ≤ 0 := fun j _ ↦ by
        rw [hx_eq]; exact ((mem_subsampleFeasibleSet_iff P ω Finset.univ _).mp
          (subsampleMinimizer_mem P hU ω Finset.univ)).2 j (Finset.mem_univ j)
      rw [Set.indicator_of_mem hmS, Pi.one_apply, ite_eq_left_iff.mpr fun h ↦ absurd hfeas h]
      dsimp [φ]; rw [hx_eq, ite_eq_left_iff.mpr fun h ↦ absurd hlt_raw h]
    · simp [Set.indicator_of_notMem hω]
  refine (lintegral_mono hdom).trans ?_
  rw [lintegral_split_finset_general P hU ℙ I hk hφ_meas]
  have hle_const : ∀ ω₁ : Fin k → Δ,
      φ ω₁ * ENNReal.ofReal ((1 - scenarioRisk P ℙ (scenarioMinimizer P hU ω₁)) ^ (K - k)) ≤
        ENNReal.ofReal ((1 - εf k) ^ (K - k)) := fun ω₁ ↦ by
    dsimp [φ]; split_ifs with hlt
    · rw [one_mul]; exact ENNReal.ofReal_le_ofReal <|
        pow_le_pow_left₀ (sub_nonneg.mpr (scenarioRisk_le_one P ℙ _)) (by linarith) _
    · simp
  exact (lintegral_mono hle_const).trans (by simp)

end EssentialSupport

/-- **Calafiore--Campi Unconditional Prior Risk Upper Bound**: Without any non-degeneracy
assumption, for every scenario convex program `P` in dimension `d` with unique subsample
minimizers, sample size `K`, and risk threshold `ε ∈ [0, 1]`, the upper tail probability
$\mathbb{P}^K\{V(\pi^*(\omega)) > \varepsilon\}$ is at most
$\sum_{k = 0}^d \binom{K}{k} (1 - \varepsilon)^{K - k}$. -/
theorem calafiore_campi_risk_upper_bound {d K : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P)
    (ℙ : Measure Δ) [IsProbabilityMeasure ℙ] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi (fun _ : Fin K ↦ ℙ)).real
      {ω : Fin K → Δ | ε < scenarioRisk P ℙ (scenarioMinimizer P hU ω)} ≤
      ∑ k ∈ Finset.range (d + 1), (K.choose k : ℝ) * (1 - ε) ^ (K - k) := by
  have h1e : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  have hbound := measure_parameterized_violation_le_sum P hU ℙ K (fun _ ↦ ε)
  have hrhs : (∑ k ∈ Finset.range (d + 1),
      (K.choose k : ENNReal) * ENNReal.ofReal ((1 - ε) ^ (K - k))) =
      ENNReal.ofReal (∑ k ∈ Finset.range (d + 1), (K.choose k : ℝ) * (1 - ε) ^ (K - k)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1e _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hrhs] at hbound
  rw [Measure.real, ← ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1e _))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- Complementary lower bound on the probability of achieving violation risk at most `ε` in the
Calafiore--Campi prior bound without non-degeneracy. -/
theorem calafiore_campi_feasible_lower_bound {d K : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P)
    (ℙ : Measure Δ) [IsProbabilityMeasure ℙ] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∑ k ∈ Finset.range (d + 1), (K.choose k : ℝ) * (1 - ε) ^ (K - k) ≤
      (Measure.pi (fun _ : Fin K ↦ ℙ)).real
        {ω : Fin K → Δ | scenarioRisk P ℙ (scenarioMinimizer P hU ω) ≤ ε} := by
  let μ := Measure.pi (fun _ : Fin K ↦ ℙ)
  have hmeas : MeasurableSet {ω : Fin K → Δ | scenarioRisk P ℙ (scenarioMinimizer P hU ω) ≤ ε} :=
    measurableSet_le ((measurable_scenarioRisk P ℙ).comp (measurable_scenarioMinimizer P hU K))
      measurable_const
  have hcompl : ({ω : Fin K → Δ | scenarioRisk P ℙ (scenarioMinimizer P hU ω) ≤ ε})ᶜ =
      {ω : Fin K → Δ | ε < scenarioRisk P ℙ (scenarioMinimizer P hU ω)} := by ext ω; simp
  have hprob := probReal_add_probReal_compl (μ := μ) hmeas
  rw [hcompl] at hprob; linarith [calafiore_campi_risk_upper_bound (K := K) P hU ℙ hε]

/-- Posteriori degenerate-safe risk upper bound
$1 - (\beta / ((d + 1) \binom{K}{k}))^{1 / (K - k)}$ at essential support cardinality `k`. -/
noncomputable def degenerateUpperEps (d K k : ℕ) (β : ℝ) : ℝ :=
  1 - (β / ((d + 1 : ℝ) * (K.choose k : ℝ))) ^ (1 / (K - k : ℝ))

/-- Explicit unfolding of `degenerateUpperEps`. -/
theorem degenerateUpperEps_def (d K k : ℕ) (β : ℝ) :
    degenerateUpperEps d K k β =
      1 - (β / ((d + 1 : ℝ) * (K.choose k : ℝ))) ^ (1 / (K - k : ℝ)) := by rfl

/-- For `k ≤ d < K` and `β ∈ (0, 1)`, `degenerateUpperEps d K k β` lies inside `(0, 1)`. -/
theorem degenerateUpperEps_mem_Ioo {d K k : ℕ} (hkd : k ≤ d) (hdK : d < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) : degenerateUpperEps d K k β ∈ Set.Ioo (0 : ℝ) 1 := by
  have hkK : k < K := lt_of_le_of_lt hkd hdK
  have hden_ge : (1 : ℝ) ≤ (d + 1 : ℝ) * (K.choose k : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d])
      (Nat.one_le_cast.mpr (Nat.choose_pos hkK.le))
  have hden_pos : 0 < (d + 1 : ℝ) * (K.choose k : ℝ) := lt_of_lt_of_le zero_lt_one hden_ge
  have hq_pos : 0 < β / ((d + 1 : ℝ) * (K.choose k : ℝ)) := div_pos hβ.1 hden_pos
  rw [degenerateUpperEps_def, Set.mem_Ioo]
  exact ⟨sub_pos.mpr (Real.rpow_lt_one hq_pos.le
      ((div_lt_one hden_pos).mpr (lt_of_lt_of_le hβ.2 hden_ge))
      (div_pos zero_lt_one (sub_pos.mpr (Nat.cast_lt.mpr hkK)))),
    sub_lt_self 1 (Real.rpow_pos_of_pos hq_pos _)⟩

/-- **Posteriori Essential-Support Risk Upper Bound**: Without `IsNonDegenerate`, for any scenario
convex program `P` in dimension `d` with unique subsample minimizers, sample size `K > d`, and
confidence parameter `β ∈ (0, 1)`, the violation risk $V(\pi^*(\omega))$ is bounded above by
`degenerateUpperEps d K (essentialSupportCount P hU ω) β` with probability at least `1 - β`. -/
theorem degenerate_essentialSupport_risk_upper_bound {d K : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P)
    (ℙ : Measure Δ) [IsProbabilityMeasure ℙ] (hK : d < K) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    1 - β ≤ (Measure.pi (fun _ : Fin K ↦ ℙ)).real
      {ω : Fin K → Δ | scenarioRisk P ℙ (scenarioMinimizer P hU ω) ≤
        degenerateUpperEps d K (essentialSupportCount P hU ω) β} := by
  let μ := Measure.pi (fun _ : Fin K ↦ ℙ)
  let Good := {ω : Fin K → Δ | scenarioRisk P ℙ (scenarioMinimizer P hU ω) ≤
    degenerateUpperEps d K (essentialSupportCount P hU ω) β}
  have hGood_meas : MeasurableSet Good :=
    measurableSet_le ((measurable_scenarioRisk P ℙ).comp (measurable_scenarioMinimizer P hU K))
      ((measurable_of_countable (f := fun k ↦ degenerateUpperEps d K k β)).comp
        (measurable_essentialSupportCount P hU K))
  have hcompl : Goodᶜ = {ω : Fin K → Δ |
      degenerateUpperEps d K (essentialSupportCount P hU ω) β <
        scenarioRisk P ℙ (scenarioMinimizer P hU ω)} := by ext ω; simp [Good]
  have hbad_le : μ Goodᶜ ≤ ENNReal.ofReal β := by
    rw [hcompl]
    refine (measure_parameterized_violation_le_sum P hU ℙ K
      (fun k ↦ degenerateUpperEps d K k β)).trans_eq ?_
    have hterm_eq : ∀ k ∈ Finset.range (d + 1),
        (K.choose k : ENNReal) * ENNReal.ofReal ((1 - degenerateUpperEps d K k β) ^ (K - k)) =
        ENNReal.ofReal (β / (d + 1 : ℝ)) := fun k hk_range ↦ by
      have hkK : k < K := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)) hK
      have hch_pos : (0 : ℝ) < (K.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkK.le)
      have hq_nonneg : 0 ≤ β / ((d + 1 : ℝ) * (K.choose k : ℝ)) :=
        div_nonneg hβ.1.le (mul_nonneg (by positivity) hch_pos.le)
      have hpow_eq : (1 - degenerateUpperEps d K k β) ^ (K - k) =
          β / ((d + 1 : ℝ) * (K.choose k : ℝ)) := by
        rw [degenerateUpperEps_def, sub_sub_cancel, (Nat.cast_sub hkK.le).symm, one_div,
          ← Real.rpow_natCast,
          Real.rpow_inv_rpow hq_nonneg (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hkK))]
      rw [hpow_eq, ← ENNReal.ofReal_natCast (K.choose k),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; field_simp
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast (d + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    push_cast at hd1_ne ⊢; field_simp
  have hbad_real : μ.real Goodᶜ ≤ β := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hβ.1.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_le
  linarith [probReal_add_probReal_compl (μ := μ) hGood_meas]

/-! ### Section 5: Strictly Convex Quadratic Epigraph Regularization -/

private def quadRegObjective {d : ℕ} (c : Fin d → ℝ) (η : ℝ) (π : Fin d → ℝ) : ℝ :=
  dotProduct c π + η * ∑ j : Fin d, (π j) ^ 2

private lemma continuous_quadRegObjective {d : ℕ} (c : Fin d → ℝ) (η : ℝ) :
    Continuous (quadRegObjective c η) := by unfold quadRegObjective dotProduct; fun_prop

private lemma quadRegObjective_midpoint_lt {d : ℕ} (c : Fin d → ℝ) {η : ℝ} (hη : 0 < η)
    {x y : Fin d → ℝ} (hne : x ≠ y) :
    quadRegObjective c η ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) <
      (1 / 2 : ℝ) * quadRegObjective c η x + (1 / 2 : ℝ) * quadRegObjective c η y := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d, x j ≠ y j := by simpa [funext_iff] using hne
  have hdiff_pos : 0 < ∑ j : Fin d, (x j - y j) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - y j)) (Finset.mem_univ j₀))
  have hsum_id : ∑ j : Fin d, ((1 / 2 : ℝ) * x j + (1 / 2 : ℝ) * y j) ^ 2 =
      (1 / 2 : ℝ) * ∑ j : Fin d, (x j) ^ 2 + (1 / 2 : ℝ) * ∑ j : Fin d, (y j) ^ 2 -
        (1 / 4 : ℝ) * ∑ j : Fin d, (x j - y j) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [quadRegObjective, dotProduct_add, dotProduct_smul, smul_eq_mul, Pi.add_apply,
    Pi.smul_apply, hsum_id]
  nlinarith

private lemma convex_epigraphDomain {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {η : ℝ} (hη : 0 ≤ η) :
    Convex ℝ {z : Fin (d + 1) → ℝ |
      Fin.init z ∈ P.domain ∧ quadRegObjective P.cost η (Fin.init z) ≤ z (Fin.last d)} := by
  intro x hx y hy a b ha hb hab
  have hinit : Fin.init (a • x + b • y) = a • Fin.init x + b • Fin.init y := by
    ext j; simp [Fin.init]
  refine ⟨hinit ▸ P.domain_convex hx.1 hy.1 ha hb hab, ?_⟩
  have hsum : ∑ j : Fin d, (a * Fin.init x j + b * Fin.init y j) ^ 2 ≤
      a * ∑ j : Fin d, (Fin.init x j) ^ 2 + b * ∑ j : Fin d, (Fin.init y j) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hid : a * (Fin.init x j) ^ 2 + b * (Fin.init y j) ^ 2 -
        (a * Fin.init x j + b * Fin.init y j) ^ 2 =
        a * b * (Fin.init x j - Fin.init y j) ^ 2 := by
      linear_combination -(a * (Fin.init x j) ^ 2 + b * (Fin.init y j) ^ 2) * hab
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Fin.init x j - Fin.init y j))]
  rw [hinit]
  have hx2 := hx.2; have hy2 := hy.2
  dsimp [quadRegObjective] at hx2 hy2
  simp only [quadRegObjective, dotProduct_add, dotProduct_smul, smul_eq_mul, Pi.add_apply,
    Pi.smul_apply]
  linarith [mul_le_mul_of_nonneg_left hsum hη, mul_le_mul_of_nonneg_left hx2 ha,
    mul_le_mul_of_nonneg_left hy2 hb]

/-- Quadratic epigraph regularization of a scenario convex program `P` in dimension `d + 1`:
decision variable `z = (π, t)` lies in the epigraph
$\{(\pi, t) \in P.\mathrm{domain} \times \mathbb{R} : c^T \pi + \eta \sum_j \pi_j^2 \le t\}$,
minimizes `t`, and enforces the scenario constraint `P.constraint π δ ≤ 0`. -/
def strictConvexEpigraphProgram {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {η : ℝ} (hη : 0 ≤ η) :
    ScenarioConvexProgram (d + 1) Δ where
  domain := {z : Fin (d + 1) → ℝ |
    Fin.init z ∈ P.domain ∧ quadRegObjective P.cost η (Fin.init z) ≤ z (Fin.last d)}
  domain_closed := by
    have hcont_init : Continuous (Fin.init : (Fin (d + 1) → ℝ) → (Fin d → ℝ)) :=
      continuous_pi fun j ↦ continuous_apply j.castSucc
    exact (P.domain_closed.preimage hcont_init).inter
      (isClosed_le ((continuous_quadRegObjective P.cost η).comp hcont_init)
        (continuous_apply (Fin.last d)))
  domain_convex := convex_epigraphDomain P hη
  cost := Pi.single (Fin.last d) 1
  constraint z δ := P.constraint (Fin.init z) δ
  constraint_continuous δ :=
    (P.constraint_continuous δ).comp (continuous_pi fun j ↦ continuous_apply j.castSucc)
  constraint_convex δ := ⟨convex_epigraphDomain P hη, fun x hx y hy a b ha hb hab ↦ by
    have hinit : Fin.init (a • x + b • y) = a • Fin.init x + b • Fin.init y := by
      ext j; simp [Fin.init]
    simpa [hinit] using (P.constraint_convex δ).2 hx.1 hy.1 ha hb hab⟩
  constraint_measurable z := P.constraint_measurable (Fin.init z)

/-- Explicit domain membership characterization for `strictConvexEpigraphProgram P hη`. -/
@[simp, grind =]
theorem mem_domain_strictConvexEpigraphProgram_iff {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {η : ℝ} (hη : 0 ≤ η) (z : Fin (d + 1) → ℝ) :
    z ∈ (strictConvexEpigraphProgram P hη).domain ↔
      Fin.init z ∈ P.domain ∧
        dotProduct P.cost (Fin.init z) + η * ∑ j : Fin d, (Fin.init z j) ^ 2 ≤
          z (Fin.last d) := by rfl

/-- Violation risk of `z = (π, t)` under `strictConvexEpigraphProgram P hη` equals the violation
risk of its projection `Fin.init z` under `P`. -/
@[simp]
theorem scenarioRisk_strictConvexEpigraphProgram {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {η : ℝ} (hη : 0 ≤ η) (ℙ : Measure Δ)
    (z : Fin (d + 1) → ℝ) :
    scenarioRisk (strictConvexEpigraphProgram P hη) ℙ z = scenarioRisk P ℙ (Fin.init z) := by
  rw [scenarioRisk_def, scenarioRisk_def]; rfl

/-- **Unconditional Subsample Uniqueness of Quadratic Epigraph Regularization**: For any scenario
convex program `P` with compact domain whose sample feasible sets are nonempty, and every strict
regularization weight `0 < η`, `strictConvexEpigraphProgram P hη.le` satisfies
`HasUniqueSubsampleMinimizers`. -/
theorem hasUniqueSubsampleMinimizers_strictConvexEpigraphProgram {d : ℕ} {Δ : Type*}
    [MeasurableSpace Δ] (P : ScenarioConvexProgram d Δ) (hK_dom : IsCompact P.domain)
    (hfeas : ∀ (m : ℕ) (ω : Fin m → Δ), (sampleFeasibleSet P ω).Nonempty)
    {η : ℝ} (hη : 0 < η) :
    HasUniqueSubsampleMinimizers (strictConvexEpigraphProgram P hη.le) := by
  rw [hasUniqueSubsampleMinimizers_def]; intro m ω S
  let F := subsampleFeasibleSet P ω S
  have hF_compact : IsCompact F :=
    hK_dom.of_isClosed_subset (isClosed_subsampleFeasibleSet P ω S) fun _ hx ↦
      ((mem_subsampleFeasibleSet_iff P ω S _).mp hx).1
  obtain ⟨x₀, hx₀⟩ := hfeas m ω
  obtain ⟨πStar, hπStar_F, hπStar_min⟩ := hF_compact.exists_isMinOn
    ⟨x₀, subsampleFeasibleSet_anti P ω (Finset.subset_univ S) hx₀⟩
    (continuous_quadRegObjective P.cost η).continuousOn
  have hstrict_π : ∀ π ∈ F, π ≠ πStar →
      quadRegObjective P.cost η πStar < quadRegObjective P.cost η π := fun π hπ_F hne ↦ by
    have hmid_F : (1 / 2 : ℝ) • πStar + (1 / 2 : ℝ) • π ∈ F :=
      convex_subsampleFeasibleSet P ω S hπStar_F hπ_F (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
    have hmin_mid : quadRegObjective P.cost η πStar ≤
        quadRegObjective P.cost η ((1 / 2 : ℝ) • πStar + (1 / 2 : ℝ) • π) := hπStar_min hmid_F
    linarith [quadRegObjective_midpoint_lt P.cost hη hne.symm]
  let zStar : Fin (d + 1) → ℝ := Fin.snoc πStar (quadRegObjective P.cost η πStar)
  refine ⟨zStar, (isUniqueSubsampleMinimizer_def _ _ _ _).mpr ⟨?_, fun z hz hne ↦ ?_⟩⟩
  · rw [mem_subsampleFeasibleSet_iff, mem_domain_strictConvexEpigraphProgram_iff]
    have hπ_pair := (mem_subsampleFeasibleSet_iff P ω S πStar).mp hπStar_F
    simp only [zStar, Fin.init_snoc, Fin.snoc_last]
    exact ⟨⟨hπ_pair.1, le_rfl⟩, fun i hi ↦ by
      simpa [strictConvexEpigraphProgram] using hπ_pair.2 i hi⟩
  · rw [mem_subsampleFeasibleSet_iff, mem_domain_strictConvexEpigraphProgram_iff] at hz
    have hπ_F : Fin.init z ∈ F := (mem_subsampleFeasibleSet_iff P ω S _).mpr ⟨hz.1.1, hz.2⟩
    have hcost_eq : ∀ w : Fin (d + 1) → ℝ,
        dotProduct (strictConvexEpigraphProgram P hη.le).cost w = w (Fin.last d) := fun w ↦ by
      simp [strictConvexEpigraphProgram]
    rw [hcost_eq, hcost_eq]; simp only [zStar, Fin.snoc_last]
    rcases eq_or_ne (Fin.init z) πStar with hinit_eq | hinit_ne
    · have ht_ne : z (Fin.last d) ≠ quadRegObjective P.cost η πStar := fun hteq ↦
        hne (by rw [← Fin.snoc_init_self z, hinit_eq, hteq])
      exact lt_of_le_of_ne (by simpa [quadRegObjective, hinit_eq] using hz.1.2) ht_ne.symm
    · exact (hstrict_π (Fin.init z) hπ_F hinit_ne).trans_le hz.1.2

/-- Projection Feasibility and Suboptimality Bound: For any subsample `S`, the `Fin.init`
projection of `subsampleMinimizer (strictConvexEpigraphProgram P hη.le) hUQ ω S` is feasible for
`P` on `S`, and its linear cost exceeds that of any feasible `π ∈ subsampleFeasibleSet P ω S` by
at most `η * ∑ j, (π j) ^ 2`. -/
theorem init_subsampleMinimizer_strictConvexEpigraphProgram_spec {d : ℕ} {Δ : Type*}
    [MeasurableSpace Δ] (P : ScenarioConvexProgram d Δ) {η : ℝ} (hη : 0 < η)
    (hUQ : HasUniqueSubsampleMinimizers (strictConvexEpigraphProgram P hη.le))
    {m : ℕ} (ω : Fin m → Δ) (S : Finset (Fin m)) :
    let π_η := Fin.init (subsampleMinimizer (strictConvexEpigraphProgram P hη.le) hUQ ω S)
    π_η ∈ subsampleFeasibleSet P ω S ∧
      ∀ π ∈ subsampleFeasibleSet P ω S,
        dotProduct P.cost π_η ≤ dotProduct P.cost π + η * ∑ j : Fin d, (π j) ^ 2 := by
  intro π_η
  let Q := strictConvexEpigraphProgram P hη.le
  let z_η := subsampleMinimizer Q hUQ ω S
  have hz_mem := subsampleMinimizer_mem Q hUQ ω S
  rw [mem_subsampleFeasibleSet_iff, mem_domain_strictConvexEpigraphProgram_iff] at hz_mem
  refine ⟨(mem_subsampleFeasibleSet_iff P ω S π_η).mpr ⟨hz_mem.1.1, hz_mem.2⟩, fun π hπ ↦ ?_⟩
  have hπ_pair := (mem_subsampleFeasibleSet_iff P ω S π).mp hπ
  let w : Fin (d + 1) → ℝ := Fin.snoc π (quadRegObjective P.cost η π)
  have hw_feas : w ∈ subsampleFeasibleSet Q ω S := by
    rw [mem_subsampleFeasibleSet_iff, mem_domain_strictConvexEpigraphProgram_iff]
    simp only [w, Fin.init_snoc, Fin.snoc_last]
    exact ⟨⟨hπ_pair.1, le_rfl⟩, fun i hi ↦ by
      simpa [Q, strictConvexEpigraphProgram] using hπ_pair.2 i hi⟩
  have hmin := ((isUniqueSubsampleMinimizer_iff Q ω S z_η).mp
    (subsampleMinimizer_spec Q hUQ ω S)).2.1 w hw_feas
  have hcost_z : dotProduct Q.cost z_η = z_η (Fin.last d) := by
    simp [Q, strictConvexEpigraphProgram]
  have hcost_w : dotProduct Q.cost w = quadRegObjective P.cost η π := by
    simp [Q, w, strictConvexEpigraphProgram]
  rw [hcost_z, hcost_w] at hmin
  have hsq_nonneg : 0 ≤ η * ∑ j : Fin d, (π_η j) ^ 2 :=
    mul_nonneg hη.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  dsimp [quadRegObjective] at hmin; linarith [hz_mem.1.2]

/-- **Tie-Breaking Epigraph Risk Guarantee**: On any compact feasible scenario convex program `P`
(with no uniqueness or non-degeneracy assumption on `P`), quadratic epigraph regularization at
weight `0 < η` yields a measurable feasible decision rule in `ℝ^d` whose `P`-violation risk on
`K > d + 1` samples satisfies the posteriori `(d + 1)`-dimensional essential-support bound with
probability at least `1 - β`. -/
theorem strictConvexEpigraphProgram_risk_upper_bound {d K : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hK_dom : IsCompact P.domain)
    (hfeas : ∀ (m : ℕ) (ω : Fin m → Δ), (sampleFeasibleSet P ω).Nonempty)
    (ℙ : Measure Δ) [IsProbabilityMeasure ℙ] {η : ℝ} (hη : 0 < η)
    (hK : d + 1 < K) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let hUQ := hasUniqueSubsampleMinimizers_strictConvexEpigraphProgram P hK_dom hfeas hη
    1 - β ≤ (Measure.pi (fun _ : Fin K ↦ ℙ)).real
      {ω : Fin K → Δ |
        scenarioRisk P ℙ
          (Fin.init (scenarioMinimizer (strictConvexEpigraphProgram P hη.le) hUQ ω)) ≤
          degenerateUpperEps (d + 1) K
            (essentialSupportCount (strictConvexEpigraphProgram P hη.le) hUQ ω) β} := by
  intro hUQ
  simpa only [scenarioRisk_strictConvexEpigraphProgram] using
    degenerate_essentialSupport_risk_upper_bound (strictConvexEpigraphProgram P hη.le) hUQ ℙ hK hβ

end Papers.arxiv_2109_08706
