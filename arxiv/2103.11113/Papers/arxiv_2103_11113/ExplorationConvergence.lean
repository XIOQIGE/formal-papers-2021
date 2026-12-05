module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kwok Pui Choi, Enzio Hai Hong Kam,
Tze Leung Lai, Xin T. Tong, and Weng Kee Wong, "Exploration Enhancement of Nature-Inspired
Swarm-based Optimization Algorithms", arXiv:2103.11113 (v1), https://arxiv.org/abs/2103.11113.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.CompactProjection
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2103_11113.EvaluationMetrics
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Sup

/-!
# Stochastic Exploration Enhancement and Almost-Sure Global Convergence

This module formalizes Section II of Choi, Kam, Lai, Tong, and Wong, *Exploration Enhancement of
Nature-Inspired Swarm-based Optimization Algorithms* (arXiv:2103.11113v1):

1. **Swarm minimum objective and filtered conditional probabilities**: `swarmMinVal` evaluates the
   best objective value `min_{i} f(x_i)` across a finite nonempty swarm, with subtype-restricted
   measurability on domains where `f` is continuous (`measurable_swarmMinVal`), and `condProb`
   models the step-`t` conditional probability `ℙ_t(A) = μ[𝟏_A | ℱ_t]` with `[0, 1]` bounds,
   monotonicity, complementation, and set-integral evaluation.
2. **Global convergence conditions `(C1)`, `(C2)`, and `(C3)`**: domain invariance
   (`IsDomainInvariantSwarm`), uniform conditional exploration of improvement balls
   (`IsExploratorySwarm`), and almost-sure monotonic objective improvement (`IsTimeImprovingSwarm`).
3. **Almost-sure global convergence**: `ae_tendsto_swarmMinVal_sInf` (and its `Fin n` specialization
   `ae_tendsto_swarmMinVal_fin_sInf`) proves that any adapted swarm algorithm satisfying `(C1)`,
   `(C2)`, and `(C3)` on a compact domain `D ⊆ ℝ^d` for a continuous objective `f` possessing at
   least one interior global minimizer converges almost surely to `sInf (f '' D)`.
4. **Perturbation-projection (PP) strategy, noise families, and innovation filtrations**:
   `ppUpdateWith` and `ppUpdate` formalize `x ↦ χ_D(χ_D(x') + w)`, `HasUniformLowerDensityOn`
   captures the pairwise displacement lower bound `p_t(y - x) > α` (`x, y ∈ D`), verified for both
   isotropic multivariate Gaussian noise `N(0, σ I_d)` and heavy-tailed scaled Student-$t$ noise,
   alongside reusable hypercube uniform laws (`uniformCubeMeasure`), Hadamard products (`hadamard`),
   and prefix/split innovation filtrations (`innovationFiltration`, `splitInnovationSigma`).
5. **Conditional PP exploration lower bounds**: `ae_le_condExp_ppUpdateWith_mem`,
   `isDomainInvariant_and_isExploratory_of_ppWith`, `isDomainInvariant_and_isExploratory_of_pp`, and
   `isDomainInvariant_and_isExploratory_of_random_pp` establish `(C1)` and `(C2)` whenever the PP
   modification is applied to a deterministic, `ℱ_t`-measurable, or `𝒢_t`-measurable random agent.

## Main declarations

- `Papers.arxiv_2103_11113.swarmMinVal`, `Papers.arxiv_2103_11113.measurable_swarmMinVal`,
  `Papers.arxiv_2103_11113.condProb`, `Papers.arxiv_2103_11113.setIntegral_condProb`: swarm
  minimum objective and
  filtered conditional probability calculus.
- `Papers.arxiv_2103_11113.IsDomainInvariantSwarm`,
  `Papers.arxiv_2103_11113.IsExploratorySwarm`,
  `Papers.arxiv_2103_11113.IsTimeImprovingSwarm`: conditions `(C1)`, `(C2)`, and `(C3)`.
- `Papers.arxiv_2103_11113.ae_tendsto_swarmMinVal_sInf`,
  `Papers.arxiv_2103_11113.ae_tendsto_swarmMinVal_fin_sInf`: almost-sure global convergence to
  `sInf (f '' D)`.
- `Papers.arxiv_2103_11113.ppUpdateWith`, `Papers.arxiv_2103_11113.ppUpdate`,
  `Papers.arxiv_2103_11113.HasUniformLowerDensityOn`,
  `Papers.arxiv_2103_11113.exists_hasUniformLowerDensityOn_multivariateGaussian`,
  `Papers.arxiv_2103_11113.exists_hasUniformLowerDensityOn_scaledStudentT`:
  perturbation-projection map and
  Gaussian / scaled Student-$t$ lower-density verification.
- `Papers.arxiv_2103_11113.uniformCubeMeasure`,
  `Papers.arxiv_2103_11113.uniformCubeMeasure_eq_cond_Icc`,
  `Papers.arxiv_2103_11113.hadamard`, `Papers.arxiv_2103_11113.innovationFiltration`,
  `Papers.arxiv_2103_11113.adapted_rec_innovationFiltration`,
  `Papers.arxiv_2103_11113.indep_innovationFiltration_eval`,
  `Papers.arxiv_2103_11113.splitInnovationSigma`,
  `Papers.arxiv_2103_11113.indep_splitInnovationSigma_snd`: shared stochastic innovation
  infrastructure.
- `Papers.arxiv_2103_11113.ae_le_condExp_ppUpdateWith_mem`,
  `Papers.arxiv_2103_11113.isDomainInvariant_and_isExploratory_of_ppWith`,
  `Papers.arxiv_2103_11113.isDomainInvariant_and_isExploratory_of_pp`,
  `Papers.arxiv_2103_11113.isDomainInvariant_and_isExploratory_of_random_pp`: conditional
  convolution lower
  bound and verification of `(C1)` and `(C2)` under PP modifications.

## Source correspondence

Anchored to `TCYB-mA-arxiv.tex` (arXiv:2103.11113v1):

- Section II, lines 608–623: conditions `(C1)` (`IsDomainInvariantSwarm`), `(C2)`
  (`IsExploratorySwarm`), and `(C3)` (`IsTimeImprovingSwarm`), together with `swarmMinVal` and
  `condProb`.
- Section II, `` (lines 626–656): `ae_tendsto_swarmMinVal_sInf` and
  `ae_tendsto_swarmMinVal_fin_sInf`.
- Section II-A, `` and `` (lines 665–688): `ppUpdateWith`,
  `ppUpdate`, `HasUniformLowerDensityOn`, `posDef_smul_one`,
  `multivariateGaussian_zero_smul_one_eq_withDensity`,
  `exists_hasUniformLowerDensityOn_multivariateGaussian`, and
  `exists_hasUniformLowerDensityOn_scaledStudentT`.
- Section II-A, `` (lines 689–709): `ae_le_condExp_ppUpdateWith_mem`,
  `isDomainInvariant_and_isExploratory_of_ppWith`,
  `isDomainInvariant_and_isExploratory_of_const_ppWith`,
  `isDomainInvariant_and_isExploratory_of_pp`,
  `isDomainInvariant_and_isExploratory_of_const_pp`, and
  `isDomainInvariant_and_isExploratory_of_random_pp`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace Papers.arxiv_2103_11113

/-! ### 1. Swarm Minimum Objective and Filtered Conditional Probability -/

section SwarmMinimum

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Best (minimum) objective value `min_{i} f(x_i)` achieved across a nonempty finite swarm
`x : ι → EuclideanSpace ℝ (Fin d)`. -/
def swarmMinVal (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f (x i))

/-- Definitional unfolding of `Papers.arxiv_2103_11113.swarmMinVal`. -/
theorem swarmMinVal_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    swarmMinVal f x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f (x i)) :=
  rfl

/-- `swarmMinVal f x` is bounded above by every individual agent's objective value `f (x i)`. -/
theorem swarmMinVal_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    (i : ι) : swarmMinVal f x ≤ f (x i) :=
  Finset.inf'_le (fun j ↦ f (x j)) (Finset.mem_univ i)

/-- A lower bound `c ≤ swarmMinVal f x` holds iff `c ≤ f (x i)` for every agent `i`. -/
@[simp, grind =]
theorem le_swarmMinVal_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {c : ℝ} : c ≤ swarmMinVal f x ↔ ∀ i, c ≤ f (x i) := by
  simp [swarmMinVal]

/-- An upper bound `swarmMinVal f x ≤ c` holds iff some agent `i` satisfies `f (x i) ≤ c`. -/
@[simp, grind =]
theorem swarmMinVal_le_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {c : ℝ} : swarmMinVal f x ≤ c ↔ ∃ i, f (x i) ≤ c := by
  simp [swarmMinVal]

/-- A strict lower bound `c < swarmMinVal f x` holds iff `c < f (x i)` for every agent `i`. -/
@[simp, grind =]
theorem lt_swarmMinVal_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {c : ℝ} : c < swarmMinVal f x ↔ ∀ i, c < f (x i) := by
  simp [swarmMinVal]

/-- A strict upper bound `swarmMinVal f x < c` holds iff some agent `i` satisfies `f (x i) < c`. -/
@[simp, grind =]
theorem swarmMinVal_lt_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ι → EuclideanSpace ℝ (Fin d)}
    {c : ℝ} : swarmMinVal f x < c ↔ ∃ i, f (x i) < c := by
  simp [swarmMinVal]

/-- There exists at least one agent `i` attaining `swarmMinVal f x`. -/
theorem exists_eq_swarmMinVal (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) : ∃ i : ι, f (x i) = swarmMinVal f x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ f (x j))
  exact ⟨i, hi.symm⟩

/-- When `D` is compact, `f` is continuous on `D`, and all agents lie in `D`, the global minimum
`sInf (f '' D)` bounds `swarmMinVal f x` from below. -/
theorem sInf_image_le_swarmMinVal {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ D) :
    sInf (f '' D) ≤ swarmMinVal f x := by
  have hbdd : BddBelow (f '' D) := (hD.image_of_continuousOn hf).bddBelow
  exact le_swarmMinVal_iff.mpr fun i ↦ csInf_le hbdd ⟨x i, hx i, rfl⟩

end SwarmMinimum

section MeasurableExtremaAndCondProb

private lemma measurable_finset_inf' {Ω ι : Type*} {m : MeasurableSpace Ω}
    {s : Finset ι} (hs : s.Nonempty) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Measurable[m] (g i)) :
    Measurable[m] (fun ω ↦ s.inf' hs (fun i ↦ g i ω)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd rfl hs.ne_empty
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hg a (Finset.mem_cons_self a ∅)
    · have hrew : (fun ω ↦ (Finset.cons a s has).inf' (Finset.cons_nonempty has) (fun i ↦ g i ω)) =
          fun ω ↦ min (g a ω) (s.inf' hne (fun i ↦ g i ω)) :=
        funext fun ω ↦ Finset.inf'_cons hne _
      rw [hrew]
      exact (hg a (Finset.mem_cons_self a s)).min
        (ih hne fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma measurable_finset_sup' {Ω ι : Type*} {m : MeasurableSpace Ω}
    {s : Finset ι} (hs : s.Nonempty) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Measurable[m] (g i)) :
    Measurable[m] (fun ω ↦ s.sup' hs (fun i ↦ g i ω)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd rfl hs.ne_empty
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hg a (Finset.mem_cons_self a ∅)
    · have hrew : (fun ω ↦ (Finset.cons a s has).sup' (Finset.cons_nonempty has) (fun i ↦ g i ω)) =
          fun ω ↦ max (g a ω) (s.sup' hne (fun i ↦ g i ω)) :=
        funext fun ω ↦ Finset.sup'_cons hne _
      rw [hrew]
      exact (hg a (Finset.mem_cons_self a s)).max
        (ih hne fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

/-- If `f` is continuous on `D`, a random swarm `X : Ω → ι → EuclideanSpace ℝ (Fin d)` stays in
`D`, and `X` is `m`-measurable, then `ω ↦ swarmMinVal f (X ω)` is `m`-measurable. -/
theorem measurable_swarmMinVal {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {Ω : Type*} {m : MeasurableSpace Ω}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f D) {X : Ω → ι → EuclideanSpace ℝ (Fin d)}
    (hX_mem : ∀ ω i, X ω i ∈ D) (hX : Measurable[m] X) :
    Measurable[m] (fun ω ↦ swarmMinVal f (X ω)) := by
  have hf_meas : Measurable (D.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  refine measurable_finset_inf' Finset.univ_nonempty fun i _ ↦ ?_
  exact hf_meas.comp (((measurable_pi_apply i).comp hX).subtype_mk (h := fun ω ↦ hX_mem ω i))

/-- Selecting coordinate `idx ω` from a countable family `Y : Ω → ι → E` of `m`-measurable random
variables along an index map with `m`-measurable fibers `{ω | idx ω = i}` is `m`-measurable. -/
theorem measurable_select_of_measurableSet_fiber {Ω ι E : Type*} {m : MeasurableSpace Ω}
    [Countable ι] [MeasurableSpace E] {Y : Ω → ι → E} {idx : Ω → ι}
    (hY : ∀ i, Measurable[m] (fun ω ↦ Y ω i))
    (hidx : ∀ i, MeasurableSet[m] {ω | idx ω = i}) :
    Measurable[m] (fun ω ↦ Y ω (idx ω)) := by
  intro U hU
  have hpre : (fun ω ↦ Y ω (idx ω)) ⁻¹' U =
      ⋃ i : ι, ({ω | idx ω = i} ∩ (fun ω ↦ Y ω i) ⁻¹' U) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx ω, rfl, h⟩, fun ⟨i, hi, hUi⟩ ↦ hi.symm ▸ hUi⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (hidx i).inter (hY i hU)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Conditional probability `ℙ_t(A)(ω) := μ[𝟏_A | ℱ t](ω)` of an event `A : Set Ω` given step `t`
of a filtration `ℱ`. -/
def condProb (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (t : ℕ) (A : Set Ω) : Ω → ℝ :=
  μ[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ t]

/-- Definitional unfolding of `Papers.arxiv_2103_11113.condProb`. -/
theorem condProb_def (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (t : ℕ) (A : Set Ω) :
    condProb μ ℱ t A = μ[A.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] :=
  rfl

/-- `condProb μ ℱ t A` is strongly measurable with respect to `ℱ t`. -/
theorem stronglyMeasurable_condProb (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (t : ℕ) (A : Set Ω) :
    StronglyMeasurable[ℱ t] (condProb μ ℱ t A) :=
  stronglyMeasurable_condExp

/-- `condProb μ ℱ t A` is measurable with respect to `ℱ t`. -/
theorem measurable_condProb (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (t : ℕ) (A : Set Ω) :
    Measurable[ℱ t] (condProb μ ℱ t A) :=
  stronglyMeasurable_condExp.measurable

/-- `condProb μ ℱ t A` is almost everywhere nonnegative. -/
theorem condProb_nonneg (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (t : ℕ) (A : Set Ω) :
    0 ≤ᵐ[μ] condProb μ ℱ t A :=
  condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

/-- `condProb μ ℱ t A` is almost everywhere bounded above by `1`. -/
theorem condProb_le_one (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (t : ℕ) (A : Set Ω) :
    condProb μ ℱ t A ≤ᵐ[μ] fun _ ↦ (1 : ℝ) :=
  condExp_le_nonneg_const zero_le_one <| Eventually.of_forall fun ω ↦ by
    by_cases h : ω ∈ A <;> simp [h]

/-- Monotonicity of `condProb` on measurable events `A ⊆ B` under a finite measure. -/
theorem condProb_mono (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (t : ℕ)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    condProb μ ℱ t A ≤ᵐ[μ] condProb μ ℱ t B :=
  condExp_mono ((integrable_const (1 : ℝ)).indicator hA) ((integrable_const (1 : ℝ)).indicator hB)
    (Eventually.of_forall fun ω ↦ Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) ω)

/-- Complementation law for `condProb`: for any measurable event `A`,
`condProb μ ℱ t Aᶜ =ᵐ[μ] 1 - condProb μ ℱ t A`. -/
theorem condProb_compl (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (t : ℕ)
    {A : Set Ω} (hA : MeasurableSet A) :
    condProb μ ℱ t Aᶜ =ᵐ[μ] (fun _ ↦ (1 : ℝ)) - condProb μ ℱ t A := by
  have hind : Aᶜ.indicator (fun _ : Ω ↦ (1 : ℝ)) =
      (fun _ ↦ (1 : ℝ)) - A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : ω ∈ A <;> simp [h]
  rw [condProb_def, hind]
  refine (condExp_sub (integrable_const (1 : ℝ))
    ((integrable_const (1 : ℝ)).indicator hA) (ℱ t)).trans ?_
  rw [condExp_const (ℱ.le t) (1 : ℝ)]
  rfl

/-- Integrating `condProb μ ℱ t A` over any `ℱ t`-measurable event `S` recovers `μ.real (S ∩ A)`. -/
theorem setIntegral_condProb (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (t : ℕ)
    {S A : Set Ω} (hS : MeasurableSet[ℱ t] S) (hA : MeasurableSet A) :
    ∫ ω in S, condProb μ ℱ t A ω ∂μ = μ.real (S ∩ A) := by
  rw [condProb_def, setIntegral_condExp (ℱ.le t) ((integrable_const (1 : ℝ)).indicator hA) hS,
    integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply hA, Set.inter_comm]

end MeasurableExtremaAndCondProb

/-! ### 2. Global Convergence Conditions `(C1)`, `(C2)`, and `(C3)` -/

section SwarmConditions

/-- **Condition `(C1)` (domain invariance)**: at every iteration `t`, every agent `i` stays inside
the search domain `D`. -/
def IsDomainInvariantSwarm {d : ℕ} {ι Ω : Type*} (D : Set (EuclideanSpace ℝ (Fin d)))
    (X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (t : ℕ) (ω : Ω) (i : ι), X t ω i ∈ D

/-- Definitional unfolding of `Papers.arxiv_2103_11113.IsDomainInvariantSwarm`. -/
theorem isDomainInvariantSwarm_def {d : ℕ} {ι Ω : Type*} (D : Set (EuclideanSpace ℝ (Fin d)))
    (X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)) :
    IsDomainInvariantSwarm D X = (∀ (t : ℕ) (ω : Ω) (i : ι), X t ω i ∈ D) := rfl

/-- Logical equivalence unfolding `Papers.arxiv_2103_11113.IsDomainInvariantSwarm`. -/
@[simp, grind =]
theorem isDomainInvariantSwarm_iff {d : ℕ} {ι Ω : Type*} {D : Set (EuclideanSpace ℝ (Fin d))}
    {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)} :
    IsDomainInvariantSwarm D X ↔ ∀ (t : ℕ) (ω : Ω) (i : ι), X t ω i ∈ D := Iff.rfl

/-- Pointwise membership projection from `IsDomainInvariantSwarm`. -/
theorem IsDomainInvariantSwarm.mem {d : ℕ} {ι Ω : Type*} {D : Set (EuclideanSpace ℝ (Fin d))}
    {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)} (h : IsDomainInvariantSwarm D X)
    (t : ℕ) (ω : Ω) (i : ι) : X t ω i ∈ D := h t ω i

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Condition `(C2)` (uniform conditional exploration)**: there exists `α > 0`, independent of
`t`, such that for every closed Euclidean ball `B = closedBall c r ⊆ D` (`0 < r`), almost surely
whenever `f y ≤ swarmMinVal f (X t ω)` for all `y ∈ B`, the maximum over agents `i` of the
conditional probability `ℙ_t(X_{t+1, i} ∈ B)` is at least `α * volume.real B`. -/
def IsExploratorySwarm {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ α > (0 : ℝ), ∀ (t : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
    0 < r → Metric.closedBall c r ⊆ D →
      ∀ᵐ ω ∂μ, (∀ y ∈ Metric.closedBall c r, f y ≤ swarmMinVal f (X t ω)) →
        α * Measure.real volume (Metric.closedBall c r) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦
            condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ Metric.closedBall c r} ω)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.IsExploratorySwarm`. -/
theorem isExploratorySwarm_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)) :
    IsExploratorySwarm μ ℱ D f X =
      (∃ α > (0 : ℝ), ∀ (t : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 < r → Metric.closedBall c r ⊆ D →
          ∀ᵐ ω ∂μ, (∀ y ∈ Metric.closedBall c r, f y ≤ swarmMinVal f (X t ω)) →
            α * Measure.real volume (Metric.closedBall c r) ≤
              Finset.univ.sup' Finset.univ_nonempty (fun i ↦
                condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ Metric.closedBall c r} ω)) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2103_11113.IsExploratorySwarm`. -/
@[simp, grind =]
theorem isExploratorySwarm_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)} :
    IsExploratorySwarm μ ℱ D f X ↔
      ∃ α > (0 : ℝ), ∀ (t : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        0 < r → Metric.closedBall c r ⊆ D →
          ∀ᵐ ω ∂μ, (∀ y ∈ Metric.closedBall c r, f y ≤ swarmMinVal f (X t ω)) →
            α * Measure.real volume (Metric.closedBall c r) ≤
              Finset.univ.sup' Finset.univ_nonempty (fun i ↦
                condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ Metric.closedBall c r} ω) :=
  Iff.rfl

/-- **Condition `(C3)` (almost-sure time improvement)**: at every iteration `t`, the best swarm
objective value `swarmMinVal f (X t ω)` is almost surely non-increasing. -/
def IsTimeImprovingSwarm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : ℕ, ∀ᵐ ω ∂μ, swarmMinVal f (X (t + 1) ω) ≤ swarmMinVal f (X t ω)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.IsTimeImprovingSwarm`. -/
theorem isTimeImprovingSwarm_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)) :
    IsTimeImprovingSwarm μ f X =
      (∀ t : ℕ, ∀ᵐ ω ∂μ, swarmMinVal f (X (t + 1) ω) ≤ swarmMinVal f (X t ω)) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2103_11113.IsTimeImprovingSwarm`. -/
@[simp, grind =]
theorem isTimeImprovingSwarm_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)} :
    IsTimeImprovingSwarm μ f X ↔
      ∀ t : ℕ, ∀ᵐ ω ∂μ, swarmMinVal f (X (t + 1) ω) ≤ swarmMinVal f (X t ω) :=
  Iff.rfl

/-- Under `IsTimeImprovingSwarm`, almost every trajectory `t ↦ swarmMinVal f (X t ω)` is
antitone. -/
theorem IsTimeImprovingSwarm.ae_antitone {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)}
    (h : IsTimeImprovingSwarm μ f X) :
    ∀ᵐ ω ∂μ, Antitone (fun t ↦ swarmMinVal f (X t ω)) := by
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact antitone_nat_of_succ_le hω

end SwarmConditions

/-! ### 3. Almost-Sure Global Convergence under `(C1)`–`(C3)` -/

section GlobalConvergenceTheorem

private lemma exists_measurableSet_fiber_eq_sup' {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Fintype ι] [Nonempty ι] {g : ι → Ω → ℝ} (hg : ∀ i, Measurable[m] (g i)) :
    ∃ idx : Ω → ι, (∀ i, MeasurableSet[m] {ω | idx ω = i}) ∧
      ∀ ω, g (idx ω) ω = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i ω) := by
  classical
  let supVal : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i ω)
  have hsup_meas : Measurable[m] supVal :=
    measurable_finset_sup' Finset.univ_nonempty fun i _ ↦ hg i
  let A : ι → Set Ω := fun i ↦ {ω | g i ω = supVal ω}
  have hA_meas : ∀ i, MeasurableSet[m] (A i) := fun i ↦ measurableSet_eq_fun (hg i) hsup_meas
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hex (ω : Ω) : ∃ k : ℕ, ∃ hk : k < Fintype.card ι, ω ∈ A (e ⟨k, hk⟩) := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ g j ω)
    exact ⟨(e.symm i).1, (e.symm i).2, by simpa [A, supVal, e.apply_symm_apply] using hi.symm⟩
  let idx : Ω → ι := fun ω ↦ e ⟨Nat.find (hex ω), (Nat.find_spec (hex ω)).1⟩
  refine ⟨idx, fun i ↦ ?_, fun ω ↦ (Nat.find_spec (hex ω)).2⟩
  set k := (e.symm i).1
  have hk : k < Fintype.card ι := (e.symm i).2
  have hfiber : {ω | idx ω = i} =
      A i \ ⋃ j : Fin k, A (e ⟨j.1, j.2.trans hk⟩) := by
    ext ω
    simp only [idx, mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, not_exists]
    constructor
    · intro h
      have hkeq : (⟨Nat.find (hex ω), (Nat.find_spec (hex ω)).1⟩ : Fin (Fintype.card ι)) =
          e.symm i := e.injective (by simpa using h)
      have hfind : Nat.find (hex ω) = k := congrArg Fin.val hkeq
      refine ⟨h ▸ (Nat.find_spec (hex ω)).2, fun j hj ↦ ?_⟩
      exact (Nat.find_min (hex ω) (hfind.symm ▸ j.2)) ⟨j.2.trans hk, hj⟩
    · rintro ⟨hiA, hmin⟩
      have hle : Nat.find (hex ω) ≤ k :=
        Nat.find_min' (hex ω) ⟨hk, by simpa [k] using hiA⟩
      have hge : k ≤ Nat.find (hex ω) := by
        by_contra hlt
        exact hmin ⟨Nat.find (hex ω), not_le.mp hlt⟩ (Nat.find_spec (hex ω)).2
      have hkeq : (⟨Nat.find (hex ω), (Nat.find_spec (hex ω)).1⟩ : Fin (Fintype.card ι)) =
          e.symm i := Fin.ext (le_antisymm hle hge)
      simp [hkeq]
  rw [hfiber]
  exact (hA_meas i).diff (MeasurableSet.iUnion fun j ↦ hA_meas _)

private lemma exists_closedBall_subset_and_le {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f D) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_int : x₀ ∈ interior D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Metric.closedBall x₀ δ ⊆ D ∧
      ∀ y ∈ Metric.closedBall x₀ δ, f y ≤ f x₀ + ε := by
  have hx₀_D : x₀ ∈ D := interior_subset hx₀_int
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
  obtain ⟨r₂, hr₂_pos, hr₂_cont⟩ := Metric.continuousWithinAt_iff.mp (hf x₀ hx₀_D) ε hε
  let δ := min (r₁ / 2) (r₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  have hsub : Metric.closedBall x₀ δ ⊆ D := fun y hy ↦ hr₁_sub <| Metric.mem_ball.mpr <|
    (Metric.mem_closedBall.mp hy).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁_pos))
  refine ⟨δ, hδ_pos, hsub, fun y hy ↦ ?_⟩
  have hdist : dist y x₀ < r₂ :=
    (Metric.mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂_pos))
  have hfdist : |f y - f x₀| < ε := by
    simpa [Real.dist_eq] using hr₂_cont (hsub hy) hdist
  linarith [(abs_lt.mp hfdist).2]

private lemma measureReal_closedBall_pos {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) : 0 < Measure.real volume (Metric.closedBall c r) := by
  have hpos : 0 < volume (Metric.closedBall c r) :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr))
      (measure_mono Metric.ball_subset_closedBall)
  have hfin : volume (Metric.closedBall c r) ≠ ⊤ :=
    (ProperSpace.isCompact_closedBall c r).measure_lt_top.ne
  exact ENNReal.toReal_pos hpos.ne' hfin

private lemma measureReal_superlevel_succ_le
    {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f D) {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)} (hX : Adapted ℱ X)
    (hC1 : IsDomainInvariantSwarm D X) {α : ℝ}
    (hα_step : ∀ (t : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      0 < r → Metric.closedBall c r ⊆ D →
        ∀ᵐ ω ∂μ, (∀ y ∈ Metric.closedBall c r, f y ≤ swarmMinVal f (X t ω)) →
          α * Measure.real volume (Metric.closedBall c r) ≤
            Finset.univ.sup' Finset.univ_nonempty (fun i ↦
              condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ Metric.closedBall c r} ω))
    (hC3 : IsTimeImprovingSwarm μ f X)
    {c₀ : EuclideanSpace ℝ (Fin d)} {δ b : ℝ} (hδ : 0 < δ)
    (hB_sub : Metric.closedBall c₀ δ ⊆ D)
    (hB_le : ∀ y ∈ Metric.closedBall c₀ δ, f y ≤ b) (t : ℕ) :
    μ.real {ω | b < swarmMinVal f (X (t + 1) ω)} ≤
      max 0 (1 - α * Measure.real volume (Metric.closedBall c₀ δ)) *
        μ.real {ω | b < swarmMinVal f (X t ω)} := by
  set B := Metric.closedBall c₀ δ
  set E₀ := {ω | b < swarmMinVal f (X t ω)}
  set E₁ := {ω | b < swarmMinVal f (X (t + 1) ω)}
  have hE₀_measF : MeasurableSet[ℱ t] E₀ :=
    measurableSet_lt measurable_const (measurable_swarmMinVal hf (hC1 t) (hX t))
  have hE₀_meas : MeasurableSet E₀ := ℱ.le t E₀ hE₀_measF
  have hE₁_meas : MeasurableSet E₁ := ℱ.le (t + 1) E₁ <|
    measurableSet_lt measurable_const (measurable_swarmMinVal hf (hC1 (t + 1)) (hX (t + 1)))
  let H : ι → Set Ω := fun i ↦ {ω | X (t + 1) ω i ∈ B}
  have hH_meas : ∀ i, MeasurableSet (H i) := fun i ↦
    ((measurable_pi_apply i).comp ((hX (t + 1)).mono (ℱ.le (t + 1)) le_rfl))
      Metric.isClosed_closedBall.measurableSet
  let g : ι → Ω → ℝ := fun i ↦ condProb μ ℱ t (H i)
  obtain ⟨idx, hidx_meas, hidx_eq⟩ :=
    exists_measurableSet_fiber_eq_sup' (m := ℱ t) (g := g)
      (fun i ↦ measurable_condProb μ ℱ t (H i))
  let S : ι → Set Ω := fun i ↦ E₀ ∩ {ω | idx ω = i}
  have hS_measF : ∀ i, MeasurableSet[ℱ t] (S i) := fun i ↦ hE₀_measF.inter (hidx_meas i)
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦ ℱ.le t _ (hS_measF i)
  have hS_disj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω hωi hωj ↦ hij (hωi.2.symm.trans hωj.2)
  have hS_union : (⋃ i : ι, S i) = E₀ := by
    ext ω
    simp only [S, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨_, hE, _⟩ ↦ hE, fun hE ↦ ⟨idx ω, hE, rfl⟩⟩
  set q := α * Measure.real volume B
  have hcell (i : ι) : q * μ.real (S i) ≤ μ.real (S i ∩ H i) := by
    have hae : ∀ᵐ ω ∂(μ.restrict (S i)), q ≤ g i ω := by
      rw [ae_restrict_iff' (hS_meas i)]
      filter_upwards [hα_step t c₀ δ hδ hB_sub] with ω hω ⟨hωE₀, hωi⟩
      have himp : ∀ y ∈ B, f y ≤ swarmMinVal f (X t ω) := fun y hy ↦ (hB_le y hy).trans hωE₀.le
      rw [← hωi, hidx_eq ω]
      exact hω himp
    have hint : IntegrableOn (g i) (S i) μ := integrable_condExp.integrableOn
    calc
      q * μ.real (S i) = ∫ _ in S i, q ∂μ := by simp [mul_comm]
      _ ≤ ∫ ω in S i, g i ω ∂μ := setIntegral_mono_ae_restrict integrableOn_const hint hae
      _ = μ.real (S i ∩ H i) := setIntegral_condProb μ ℱ t (hS_measF i) (hH_meas i)
  have hsum_S : ∑ i : ι, μ.real (S i) = μ.real E₀ := by
    rw [← hS_union, measureReal_iUnion_fintype hS_disj hS_meas]
  have hSH_disj : Pairwise (fun i j ↦ Disjoint (S i ∩ H i) (S j ∩ H j)) :=
    fun i j hij ↦ (hS_disj hij).mono inter_subset_left inter_subset_left
  have hSH_sub : (⋃ i : ι, (S i ∩ H i)) ⊆ E₀ \ E₁ := by
    rintro ω ⟨_, ⟨i, rfl⟩, ⟨hωE₀, -⟩, hωH⟩
    refine ⟨hωE₀, fun hωE₁ ↦ ?_⟩
    exact not_le_of_gt hωE₁ ((swarmMinVal_le f (X (t + 1) ω) i).trans (hB_le _ hωH))
  have hdiff_ge : q * μ.real E₀ ≤ μ.real (E₀ \ E₁) := by
    calc
      q * μ.real E₀ = ∑ i : ι, q * μ.real (S i) := by rw [← Finset.mul_sum, hsum_S]
      _ ≤ ∑ i : ι, μ.real (S i ∩ H i) := Finset.sum_le_sum fun i _ ↦ hcell i
      _ = μ.real (⋃ i : ι, (S i ∩ H i)) :=
          (measureReal_iUnion_fintype hSH_disj (fun i ↦ (hS_meas i).inter (hH_meas i))).symm
      _ ≤ μ.real (E₀ \ E₁) := measureReal_mono hSH_sub
  have hE₁_le_sub : μ.real E₁ ≤ μ.real E₀ - μ.real (E₀ \ E₁) := by
    have hnull : μ (E₁ \ E₀) = 0 := by
      refine measure_mono_null (fun ω ⟨h₁, h₀⟩ ↦ ?_) (ae_iff.mp (hC3 t))
      exact fun hle ↦ h₀ (lt_of_lt_of_le h₁ hle)
    have hsplit : μ.real (E₀ ∩ E₁) + μ.real (E₀ \ E₁) = μ.real E₀ := by
      have hunion : (E₀ ∩ E₁) ∪ (E₀ \ E₁) = E₀ := Set.inter_union_sdiff E₀ E₁
      rw [← measureReal_union disjoint_inf_sdiff (hE₀_meas.diff hE₁_meas), hunion]
    have hE₁_split : μ.real E₁ = μ.real (E₀ ∩ E₁) := by
      have hunion : (E₁ ∩ E₀) ∪ (E₁ \ E₀) = E₁ := Set.inter_union_sdiff E₁ E₀
      have hzero : μ.real (E₁ \ E₀) = 0 := (measureReal_eq_zero_iff).mpr hnull
      calc
        μ.real E₁ = μ.real ((E₁ ∩ E₀) ∪ (E₁ \ E₀)) := by rw [hunion]
        _ = μ.real (E₁ ∩ E₀) + μ.real (E₁ \ E₀) :=
            measureReal_union disjoint_inf_sdiff (hE₁_meas.diff hE₀_meas)
        _ = μ.real (E₀ ∩ E₁) := by rw [hzero, add_zero, inter_comm]
    linarith
  have hlin : μ.real E₁ ≤ (1 - q) * μ.real E₀ := by linarith
  exact hlin.trans (mul_le_mul_of_nonneg_right (le_max_right 0 (1 - q)) measureReal_nonneg)

/-- **Almost-sure global convergence of exploratory time-improving swarms**: if `D` is a compact
subset of `EuclideanSpace ℝ (Fin d)`, `f : EuclideanSpace ℝ (Fin d) → ℝ` is continuous on `D` and
attains its minimum on `D` at some interior point `x₀ ∈ interior D`, and `X` is an `ℱ`-adapted
swarm satisfying `(C1)` (`IsDomainInvariantSwarm`), `(C2)` (`IsExploratorySwarm`), and `(C3)`
(`IsTimeImprovingSwarm`), then `swarmMinVal f (X t ω)` converges almost surely to `sInf (f '' D)`
as `t → ∞`. -/
theorem ae_tendsto_swarmMinVal_sInf
    {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)} (hX : Adapted ℱ X)
    (hC1 : IsDomainInvariantSwarm D X)
    (hC2 : IsExploratorySwarm μ ℱ D f X)
    (hC3 : IsTimeImprovingSwarm μ f X) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun t ↦ swarmMinVal f (X t ω)) Filter.atTop
      (nhds (sInf (f '' D))) := by
  obtain ⟨x₀, hx₀_int, hx₀_min⟩ := hmin
  have hx₀_D : x₀ ∈ D := interior_subset hx₀_int
  have hfx₀_eq : f x₀ = sInf (f '' D) := by
    have hbdd : BddBelow (f '' D) := (hD.image_of_continuousOn hf).bddBelow
    refine le_antisymm ?_ (csInf_le hbdd ⟨x₀, hx₀_D, rfl⟩)
    exact le_csInf ⟨f x₀, x₀, hx₀_D, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hx₀_min hy)
  obtain ⟨α, hα_pos, hα_step⟩ := hC2
  have hhit (k : ℕ) : ∀ᵐ ω ∂μ, ∃ T : ℕ, swarmMinVal f (X T ω) ≤ f x₀ + 1 / ((k : ℝ) + 1) := by
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε_pos : 0 < ε := Nat.one_div_pos_of_nat
    obtain ⟨δ, hδ_pos, hB_sub, hB_le⟩ := exists_closedBall_subset_and_le hf hx₀_int hε_pos
    set q := α * Measure.real volume (Metric.closedBall x₀ δ)
    have hq_pos : 0 < q := mul_pos hα_pos (measureReal_closedBall_pos x₀ hδ_pos)
    set r := max (0 : ℝ) (1 - q)
    have hr_nonneg : 0 ≤ r := le_max_left 0 (1 - q)
    have hr_lt_one : r < 1 := max_lt zero_lt_one (by linarith)
    set E : ℕ → Set Ω := fun t ↦ {ω | f x₀ + ε < swarmMinVal f (X t ω)}
    have hpow (t : ℕ) : μ.real (E t) ≤ r ^ t := by
      induction t with
      | zero =>
        exact (measureReal_mono (subset_univ (E 0))).trans_eq (by simp)
      | succ t ih =>
        calc
          μ.real (E (t + 1)) ≤ r * μ.real (E t) :=
            measureReal_superlevel_succ_le hf hX hC1 hα_step hC3 hδ_pos hB_sub hB_le t
          _ ≤ r * r ^ t := mul_le_mul_of_nonneg_left ih hr_nonneg
          _ = r ^ (t + 1) := by rw [pow_succ']
    have hlim : Tendsto (fun t ↦ μ.real (E t)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ measureReal_nonneg) hpow
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one)
    have hinter_le (t : ℕ) : μ.real (⋂ n : ℕ, E n) ≤ μ.real (E t) :=
      measureReal_mono (iInter_subset E t)
    have hinter_zero : μ.real (⋂ n : ℕ, E n) = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hinter_le) measureReal_nonneg
    have hμ_zero : μ (⋂ n : ℕ, E n) = 0 := (measureReal_eq_zero_iff).mp hinter_zero
    rw [ae_iff]
    refine measure_mono_null (fun ω hnot ↦ ?_) hμ_zero
    push Not at hnot
    exact mem_iInter.mpr hnot
  filter_upwards [hC3.ae_antitone, ae_all_iff.mpr hhit] with ω hanti hω_hit
  rw [← hfx₀_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨T, hT⟩ := hω_hit k
  refine ⟨T, fun t ht ↦ ?_⟩
  have hlo : f x₀ ≤ swarmMinVal f (X t ω) :=
    hfx₀_eq ▸ sInf_image_le_swarmMinVal hD hf (hC1 t ω)
  have hhi : swarmMinVal f (X t ω) ≤ f x₀ + 1 / ((k : ℝ) + 1) := (hanti ht).trans hT
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- Specialization of `ae_tendsto_swarmMinVal_sInf` to a swarm indexed by `Fin n` (`n ≠ 0`). -/
theorem ae_tendsto_swarmMinVal_fin_sInf
    {d n : ℕ} [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    {X : ℕ → Ω → Fin n → EuclideanSpace ℝ (Fin d)} (hX : Adapted ℱ X)
    (hC1 : IsDomainInvariantSwarm D X)
    (hC2 : IsExploratorySwarm μ ℱ D f X)
    (hC3 : IsTimeImprovingSwarm μ f X) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun t ↦ swarmMinVal f (X t ω)) Filter.atTop
      (nhds (sInf (f '' D))) :=
  ae_tendsto_swarmMinVal_sInf hD hf hmin hX hC1 hC2 hC3

end GlobalConvergenceTheorem

/-! ### 4. Perturbation-Projection Strategy and Positive-Support Noise Families -/

section PerturbationProjectionAndDensities

/-- Perturbation-projection update `χ (χ x' + w)` associated with a projection operator
`χ : E → E`, candidate state `x'`, and additive perturbation `w`. -/
def ppUpdateWith {E : Type*} [Add E] (χ : E → E) (x' w : E) : E := χ (χ x' + w)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.ppUpdateWith`. -/
theorem ppUpdateWith_def {E : Type*} [Add E] (χ : E → E) (x' w : E) :
    ppUpdateWith χ x' w = χ (χ x' + w) := rfl

/-- Canonical perturbation-projection update on `D : Set (EuclideanSpace ℝ (Fin d))` using
`CompactProjection.metricProjection D`. -/
def ppUpdate {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (x' w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ppUpdateWith (CompactProjection.metricProjection D) x' w

/-- Definitional unfolding of `Papers.arxiv_2103_11113.ppUpdate`. -/
theorem ppUpdate_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (x' w : EuclideanSpace ℝ (Fin d)) :
    ppUpdate D x' w = ppUpdateWith (CompactProjection.metricProjection D) x' w := rfl

/-- Whenever `χ` is a nearest-point map onto `D`, `ppUpdateWith χ x' w` belongs to `D`. -/
theorem ppUpdateWith_mem {E : Type*} [PseudoMetricSpace E] [Add E] {D : Set E} {χ : E → E}
    (hχ : CompactProjection.IsNearestPointMap D χ) (x' w : E) :
    ppUpdateWith χ x' w ∈ D := hχ.mem (χ x' + w)

/-- For any nonempty compact domain `D ⊆ EuclideanSpace ℝ (Fin d)`, `ppUpdate D x' w ∈ D`. -/
theorem ppUpdate_mem {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (hne : D.Nonempty) (x' w : EuclideanSpace ℝ (Fin d)) :
    ppUpdate D x' w ∈ D := CompactProjection.metricProjection_mem hD hne _

/-- If `χ` is a nearest-point map onto `D` in a metric space and `B ⊆ D`, then whenever the
unprojected perturbed point `χ x' + w` already lands in `B`, `ppUpdateWith χ x' w` stays in `B`. -/
theorem mem_of_add_mem_ppUpdateWith {E : Type*} [MetricSpace E] [Add E] {D B : Set E}
    {χ : E → E} (hχ : CompactProjection.IsNearestPointMap D χ) (hBD : B ⊆ D) {x' w : E}
    (hmem : χ x' + w ∈ B) :
    ppUpdateWith χ x' w ∈ B := by
  rw [ppUpdateWith_def, hχ.apply_eq_self (hBD hmem)]
  exact hmem

/-- Specialization of `mem_of_add_mem_ppUpdateWith` to `ppUpdate D` on a compact subset `D`. -/
theorem mem_of_add_mem_ppUpdate {d : ℕ} {D B : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (hBD : B ⊆ D) {x' w : EuclideanSpace ℝ (Fin d)}
    (hmem : CompactProjection.metricProjection D x' + w ∈ B) :
    ppUpdate D x' w ∈ B :=
  mem_of_add_mem_ppUpdateWith
    (CompactProjection.isNearestPointMap_metricProjection hD ⟨_, hBD hmem⟩) hBD hmem

/-- Joint measurability of `Function.uncurry (ppUpdateWith χ)` when `χ` is measurable. -/
@[fun_prop]
theorem measurable_ppUpdateWith {E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {χ : E → E} (hχ : Measurable χ) :
    Measurable (Function.uncurry (ppUpdateWith χ)) :=
  hχ.comp ((hχ.comp measurable_fst).add measurable_snd)

/-- Composition measurability rule for `ppUpdateWith χ`. -/
@[fun_prop]
theorem Measurable.ppUpdateWith {α E : Type*} [MeasurableSpace α] [Add E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {χ : E → E} (hχ : Measurable χ) {g h : α → E}
    (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a ↦ Papers.arxiv_2103_11113.ppUpdateWith χ (g a) (h a)) :=
  hχ.comp ((hχ.comp hg).add hh)

/-- Unconditional joint measurability of `Function.uncurry (ppUpdate D)`. -/
@[fun_prop]
theorem measurable_ppUpdate {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (Function.uncurry (ppUpdate D)) :=
  measurable_ppUpdateWith (CompactProjection.measurable_metricProjection D)

/-- Unconditional composition measurability rule for `ppUpdate D`. -/
@[fun_prop]
theorem Measurable.ppUpdate {α : Type*} [MeasurableSpace α] {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) {g h : α → EuclideanSpace ℝ (Fin d)}
    (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a ↦ Papers.arxiv_2103_11113.ppUpdate D (g a) (h a)) :=
  Measurable.ppUpdateWith (CompactProjection.measurable_metricProjection D) hg hh

/-- Pairwise uniform lower-density condition on `D`: `p` is measurable, nonnegative everywhere, and
strictly exceeds `α` on every displacement `y - x` with `x, y ∈ D`. -/
def HasUniformLowerDensityOn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable p ∧ (∀ z, 0 ≤ p z) ∧ ∀ x ∈ D, ∀ y ∈ D, α < p (y - x)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.HasUniformLowerDensityOn`. -/
theorem hasUniformLowerDensityOn_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasUniformLowerDensityOn D α p =
      (Measurable p ∧ (∀ z, 0 ≤ p z) ∧ ∀ x ∈ D, ∀ y ∈ D, α < p (y - x)) := rfl

/-- Logical equivalence unfolding `Papers.arxiv_2103_11113.HasUniformLowerDensityOn`. -/
@[simp, grind =]
theorem hasUniformLowerDensityOn_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasUniformLowerDensityOn D α p ↔
      Measurable p ∧ (∀ z, 0 ≤ p z) ∧ ∀ x ∈ D, ∀ y ∈ D, α < p (y - x) := Iff.rfl

/-- Measurability projection from `HasUniformLowerDensityOn`. -/
theorem HasUniformLowerDensityOn.measurable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (h : HasUniformLowerDensityOn D α p) : Measurable p := h.1

/-- Nonnegativity projection from `HasUniformLowerDensityOn`. -/
theorem HasUniformLowerDensityOn.nonneg {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (h : HasUniformLowerDensityOn D α p)
    (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ p z := h.2.1 z

/-- Pairwise strict lower-bound projection from `HasUniformLowerDensityOn`. -/
theorem HasUniformLowerDensityOn.lt_sub {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (h : HasUniformLowerDensityOn D α p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    α < p (y - x) := h.2.2 x hx y hy

private lemma exists_hasUniformLowerDensityOn_of_continuous_pos {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : Continuous p) (hpos : ∀ z, 0 < p z) :
    ∃ α > 0, HasUniformLowerDensityOn D α p := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, hcont.measurable, fun z ↦ (hpos z).le,
      fun _ hx ↦ False.elim hx⟩
  · let subMap : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) := fun q ↦ q.2 - q.1
    have hsub_compact : IsCompact (subMap '' (D ×ˢ D)) :=
      (hD.prod hD).image (continuous_snd.sub continuous_fst)
    have hsub_ne : (subMap '' (D ×ˢ D)).Nonempty := (hne.prod hne).image subMap
    obtain ⟨z₀, -, hz₀_min⟩ := hsub_compact.exists_isMinOn hsub_ne hcont.continuousOn
    refine ⟨p z₀ / 2, half_pos (hpos z₀), hcont.measurable, fun z ↦ (hpos z).le,
      fun x hx y hy ↦ ?_⟩
    exact lt_of_lt_of_le (half_lt_self (hpos z₀))
      (hz₀_min (mem_image_of_mem subMap (mk_mem_prod hx hy)))

/-- For any positive variance scalar `0 < σ`, the isotropic covariance matrix `σ • 1` on `Fin d` is
positive definite. -/
theorem posDef_smul_one {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hσ

/-- For `0 < σ`, the centered isotropic multivariate Gaussian `N(0, σ I_d)` on
`EuclideanSpace ℝ (Fin d)` is Lebesgue `volume` weighted by `multivariateGaussianPDFReal`. -/
theorem multivariateGaussian_zero_smul_one_eq_withDensity {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal 0
          (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) z)) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one hσ) 0,
    TauCeti.Probability.multivariateGaussianPDF_def]

/-- On any compact search domain `D ⊆ EuclideanSpace ℝ (Fin d)` and `0 < σ`, the centered isotropic
Gaussian density `multivariateGaussianPDFReal 0 (σ • 1)` satisfies `HasUniformLowerDensityOn D α`
for some `α > 0`. -/
theorem exists_hasUniformLowerDensityOn_multivariateGaussian {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) {σ : ℝ} (hσ : 0 < σ) :
    ∃ α > 0, HasUniformLowerDensityOn D α
      (TauCeti.Probability.multivariateGaussianPDFReal 0
        (σ • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  let S : Matrix (Fin d) (Fin d) ℝ := σ • 1
  have hcont : Continuous (TauCeti.Probability.multivariateGaussianPDFReal 0 S) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    fun_prop
  exact exists_hasUniformLowerDensityOn_of_continuous_pos hD hcont
    (TauCeti.Probability.multivariateGaussianPDFReal_pos (posDef_smul_one hσ).det_pos 0)

/-- On any compact search domain `D ⊆ EuclideanSpace ℝ (Fin d)`, for `0 < σ` and `2 < df`, the
scaled Student-$t$ density `scaledStudentTPDFReal d σ df` satisfies `HasUniformLowerDensityOn D α`
for some `α > 0`. -/
theorem exists_hasUniformLowerDensityOn_scaledStudentT {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) {σ df : ℝ} (hσ : 0 < σ)
    (hdf : 2 < df) :
    ∃ α > 0, HasUniformLowerDensityOn D α (scaledStudentTPDFReal d σ df) := by
  obtain ⟨α, hα, hlt⟩ := exists_pos_lt_scaledStudentTPDFReal_sub hD hσ hdf
  exact ⟨α, hα, measurable_scaledStudentTPDFReal d σ df,
    scaledStudentTPDFReal_nonneg d hσ.le df, hlt⟩

end PerturbationProjectionAndDensities

/-! ### 5. Shared Stochastic Innovation Infrastructure -/

section InnovationInfrastructure

/-- Uniform probability distribution on the `d`-dimensional unit hypercube `[0, 1]^d` in
`EuclideanSpace ℝ (Fin d)`, obtained by pushing forward the `d`-fold product of
`TauCeti.Probability.uniformMeasure 0 1` along `MeasurableEquiv.toLp 2`. -/
def uniformCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1).map
    (MeasurableEquiv.toLp 2 (Fin d → ℝ))

/-- Definitional unfolding of `Papers.arxiv_2103_11113.uniformCubeMeasure`. -/
theorem uniformCubeMeasure_def (d : ℕ) :
    uniformCubeMeasure d =
      (Measure.pi fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)) :=
  rfl

/-- `uniformCubeMeasure d` is a probability measure on `EuclideanSpace ℝ (Fin d)` for every
dimension `d : ℕ`. -/
instance isProbabilityMeasure_uniformCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure d) :=
  (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable).mpr inferInstance

/-- `uniformCubeMeasure d` coincides with Lebesgue `volume` conditioned on the closed unit
hypercube `{u : EuclideanSpace ℝ (Fin d) | ∀ j, u j ∈ Set.Icc 0 1}`. -/
theorem uniformCubeMeasure_eq_cond_Icc (d : ℕ) :
    uniformCubeMeasure d =
      ProbabilityTheory.cond volume {u : EuclideanSpace ℝ (Fin d) | ∀ j, u j ∈ Set.Icc 0 1} := by
  have h1d : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    simpa using Measure.restrict_congr_set Ioc_ae_eq_Icc
  let C : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ j, u j ∈ Set.Icc 0 1}
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hvol_toLp : (volume : Measure (Fin d → ℝ)).map e = volume :=
    (PiLp.volume_preserving_toLp (Fin d)).map_eq
  have hpi : Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.uniformMeasure 0 1) =
      (volume : Measure (Fin d → ℝ)).restrict (Set.univ.pi fun _ : Fin d ↦ Set.Icc 0 1) := by
    simp only [h1d]
    rw [← Measure.restrict_pi_pi, volume_pi]
  have hC_meas : MeasurableSet C := by
    have hC_eq : C = ⋂ j : Fin d, (fun u : EuclideanSpace ℝ (Fin d) ↦ u j) ⁻¹' Set.Icc 0 1 := by
      ext u
      simp [C]
    rw [hC_eq]
    exact MeasurableSet.iInter fun j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable measurableSet_Icc
  have hpre : e ⁻¹' C = Set.univ.pi (fun _ : Fin d ↦ Set.Icc 0 1) := by
    ext x
    simp [C, e, Pi.le_def, forall_and]
  have hrestrict : uniformCubeMeasure d = volume.restrict C := by
    ext A hA
    rw [uniformCubeMeasure_def, hpi, Measure.map_apply e.measurable hA,
      Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      ← hpre, ← Set.preimage_inter, ← Measure.map_apply e.measurable (hA.inter hC_meas),
      hvol_toLp, Measure.restrict_apply' hC_meas]
  have hvolC : volume C = 1 := by
    calc
      volume C = (volume.restrict C) Set.univ := (Measure.restrict_apply_univ C).symm
      _ = uniformCubeMeasure d Set.univ := by rw [hrestrict]
      _ = 1 := measure_univ
  ext A hA
  rw [hrestrict, ProbabilityTheory.cond_apply hC_meas volume A, hvolC, inv_one, one_mul,
    Measure.restrict_apply hA, Set.inter_comm]

/-- Coordinatewise Hadamard product `(u ∘ v)_j = u_j * v_j` on `EuclideanSpace ℝ (Fin d)`. -/
def hadamard {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ u j * v j)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.hadamard`. -/
theorem hadamard_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamard u v = WithLp.toLp 2 (fun j ↦ u j * v j) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2103_11113.hadamard`. -/
@[simp, grind =]
theorem hadamard_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    hadamard u v j = u j * v j := rfl

/-- Joint continuity of `Function.uncurry hadamard` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_hadamard {d : ℕ} : Continuous (Function.uncurry (@hadamard d)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  exact ((PiLp.continuous_apply 2 _ j).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 _ j).comp continuous_snd)

/-- Composition continuity rule for `Papers.arxiv_2103_11113.hadamard`. -/
@[fun_prop]
theorem Continuous.hadamard {X : Type*} [TopologicalSpace X] {d : ℕ}
    {g h : X → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x ↦ Papers.arxiv_2103_11113.hadamard (g x) (h x)) :=
  continuous_hadamard.comp (hg.prodMk hh)

/-- Joint measurability of `Function.uncurry hadamard` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem measurable_hadamard {d : ℕ} : Measurable (Function.uncurry (@hadamard d)) :=
  continuous_hadamard.measurable

/-- Composition measurability rule for `Papers.arxiv_2103_11113.hadamard`. -/
@[fun_prop]
theorem Measurable.hadamard {α : Type*} [MeasurableSpace α] {d : ℕ}
    {g h : α → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a ↦ Papers.arxiv_2103_11113.hadamard (g a) (h a)) :=
  measurable_hadamard.comp (hg.prodMk hh)

/-- Prefix innovation filtration on the sample path space `ℕ → Ξ`, where step `t` is generated by
the finite prefix `ω ↦ (fun s : Fin t ↦ ω s.1)`. -/
def innovationFiltration (Ξ : Type*) [MeasurableSpace Ξ] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Ξ)) where
  seq t := MeasurableSpace.comap (fun (ω : ℕ → Ξ) (s : Fin t) ↦ ω s.1) inferInstance
  mono' s t hst := by
    dsimp only
    have hfactor : (fun (ω : ℕ → Ξ) (i : Fin s) ↦ ω i.1) =
        (fun (p : Fin t → Ξ) (i : Fin s) ↦ p ⟨i.1, i.2.trans_le hst⟩) ∘
          (fun (ω : ℕ → Ξ) (j : Fin t) ↦ ω j.1) := rfl
    rw [hfactor, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (by fun_prop : Measurable _).comap_le
  le' t := (by fun_prop : Measurable fun (ω : ℕ → Ξ) (s : Fin t) ↦ ω s.1).comap_le

/-- Definitional unfolding of step `t` of `Papers.arxiv_2103_11113.innovationFiltration`. -/
theorem innovationFiltration_apply (Ξ : Type*) [MeasurableSpace Ξ] (t : ℕ) :
    innovationFiltration Ξ t =
      MeasurableSpace.comap (fun (ω : ℕ → Ξ) (s : Fin t) ↦ ω s.1) inferInstance :=
  rfl

/-- Any innovation coordinate `ω ↦ ω s` with `s < t` is measurable with respect to
`innovationFiltration Ξ t`. -/
theorem measurable_eval_lt_innovationFiltration {Ξ : Type*} [MeasurableSpace Ξ] {s t : ℕ}
    (hst : s < t) :
    Measurable[innovationFiltration Ξ t] (fun ω : ℕ → Ξ ↦ ω s) := by
  change Measurable[MeasurableSpace.comap (fun (ω : ℕ → Ξ) (i : Fin t) ↦ ω i.1) inferInstance]
    ((fun p : Fin t → Ξ ↦ p ⟨s, hst⟩) ∘ fun (ω : ℕ → Ξ) (i : Fin t) ↦ ω i.1)
  exact (measurable_pi_apply (⟨s, hst⟩ : Fin t)).comp (comap_measurable _)

/-- Any state recursion `traj (t + 1) ω = step t (traj t ω) (ω t)` driven by measurable transition
maps `step t` from an `innovationFiltration Ξ 0`-measurable initial state `traj 0` is adapted to
`innovationFiltration Ξ`. -/
theorem adapted_of_step_innovationFiltration {Ξ S : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace S] {step : ℕ → S → Ξ → S}
    (hstep : ∀ t, Measurable (Function.uncurry (step t))) {traj : ℕ → (ℕ → Ξ) → S}
    (h0 : Measurable[innovationFiltration Ξ 0] (traj 0))
    (hsucc : ∀ t ω, traj (t + 1) ω = step t (traj t ω) (ω t)) :
    Adapted (innovationFiltration Ξ) traj := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    have heq : traj (t + 1) = fun ω ↦ step t (traj t ω) (ω t) := funext (hsucc t)
    rw [heq]
    have hprev : Measurable[innovationFiltration Ξ (t + 1)] (traj t) :=
      ih.mono ((innovationFiltration Ξ).mono (Nat.le_succ t)) le_rfl
    have hcur : Measurable[innovationFiltration Ξ (t + 1)] (fun ω : ℕ → Ξ ↦ ω t) :=
      measurable_eval_lt_innovationFiltration (Nat.lt_succ_self t)
    exact (hstep t).comp (hprev.prodMk hcur)

/-- Any state recursion `traj 0 ω = s₀`, `traj (t + 1) ω = step t (traj t ω) (ω t)` with
deterministic initial state `s₀ : S` and measurable step maps is adapted to
`innovationFiltration Ξ`. -/
theorem adapted_rec_innovationFiltration {Ξ S : Type*} [MeasurableSpace Ξ] [MeasurableSpace S]
    (s₀ : S) {step : ℕ → S → Ξ → S} (hstep : ∀ t, Measurable (Function.uncurry (step t)))
    {traj : ℕ → (ℕ → Ξ) → S} (h0 : ∀ ω, traj 0 ω = s₀)
    (hsucc : ∀ t ω, traj (t + 1) ω = step t (traj t ω) (ω t)) :
    Adapted (innovationFiltration Ξ) traj :=
  adapted_of_step_innovationFiltration hstep (by rw [funext h0]; exact measurable_const) hsucc

/-- Under a product probability measure `Measure.infinitePi ν`, step `t` of
`innovationFiltration Ξ` is independent of the current innovation `ω ↦ ω t`. -/
theorem indep_innovationFiltration_eval {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : ℕ → Measure Ξ) [∀ t, IsProbabilityMeasure (ν t)] (t : ℕ) :
    ProbabilityTheory.Indep (innovationFiltration Ξ t)
      (MeasurableSpace.comap (fun ω : ℕ → Ξ ↦ ω t) inferInstance)
      (Measure.infinitePi ν) :=
  (TauCeti.Probability.iIndepFun_eval_infinitePi ν).indepFun_prefix
    (fun s ↦ measurable_pi_apply s) t

/-- Intermediate σ-algebra at step `t` on `ℕ → Ξ₁ × Ξ₂` generated by the past prefix
`innovationFiltration (Ξ₁ × Ξ₂) t` together with the first component `(ω t).1` of the step-`t`
innovation. -/
@[implicit_reducible]
def splitInnovationSigma (Ξ₁ Ξ₂ : Type*) [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] (t : ℕ) :
    MeasurableSpace (ℕ → Ξ₁ × Ξ₂) :=
  innovationFiltration (Ξ₁ × Ξ₂) t ⊔
    MeasurableSpace.comap (fun ω : ℕ → Ξ₁ × Ξ₂ ↦ (ω t).1) inferInstance

/-- Definitional unfolding of `Papers.arxiv_2103_11113.splitInnovationSigma`. -/
theorem splitInnovationSigma_def (Ξ₁ Ξ₂ : Type*) [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂]
    (t : ℕ) :
    splitInnovationSigma Ξ₁ Ξ₂ t =
      innovationFiltration (Ξ₁ × Ξ₂) t ⊔
        MeasurableSpace.comap (fun ω : ℕ → Ξ₁ × Ξ₂ ↦ (ω t).1) inferInstance := rfl

/-- `innovationFiltration (Ξ₁ × Ξ₂) t` is contained in `splitInnovationSigma Ξ₁ Ξ₂ t`. -/
theorem le_splitInnovationSigma (Ξ₁ Ξ₂ : Type*) [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂]
    (t : ℕ) : innovationFiltration (Ξ₁ × Ξ₂) t ≤ splitInnovationSigma Ξ₁ Ξ₂ t := le_sup_left

/-- `splitInnovationSigma Ξ₁ Ξ₂ t` is a sub-σ-algebra of the product σ-algebra on
`ℕ → Ξ₁ × Ξ₂`. -/
theorem splitInnovationSigma_le (Ξ₁ Ξ₂ : Type*) [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂]
    (t : ℕ) :
    splitInnovationSigma Ξ₁ Ξ₂ t ≤ (inferInstance : MeasurableSpace (ℕ → Ξ₁ × Ξ₂)) := by
  have heval : Measurable (fun ω : ℕ → Ξ₁ × Ξ₂ ↦ ω t) := measurable_pi_apply t
  exact sup_le ((innovationFiltration (Ξ₁ × Ξ₂)).le t) (measurable_fst.comp heval).comap_le

/-- The first component `ω ↦ (ω t).1` of the step-`t` innovation is measurable with respect to
`splitInnovationSigma Ξ₁ Ξ₂ t`. -/
theorem measurable_fst_splitInnovationSigma {Ξ₁ Ξ₂ : Type*} [MeasurableSpace Ξ₁]
    [MeasurableSpace Ξ₂] (t : ℕ) :
    Measurable[splitInnovationSigma Ξ₁ Ξ₂ t] (fun ω : ℕ → Ξ₁ × Ξ₂ ↦ (ω t).1) :=
  (comap_measurable _).mono le_sup_right le_rfl

/-- Any `innovationFiltration (Ξ₁ × Ξ₂) t`-measurable map is measurable with respect to
`splitInnovationSigma Ξ₁ Ξ₂ t`. -/
theorem measurable_of_innovationFiltration_splitInnovationSigma {Ξ₁ Ξ₂ α : Type*}
    [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace α] {t : ℕ}
    {g : (ℕ → Ξ₁ × Ξ₂) → α} (hg : Measurable[innovationFiltration (Ξ₁ × Ξ₂) t] g) :
    Measurable[splitInnovationSigma Ξ₁ Ξ₂ t] g :=
  hg.mono (le_splitInnovationSigma Ξ₁ Ξ₂ t) le_rfl

/-- Marginal law of `ω ↦ (ω t).1` under `Measure.infinitePi (fun _ ↦ ν₁.prod ν₂)`. -/
theorem map_fst_infinitePi_prod {Ξ₁ Ξ₂ : Type*} [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂]
    (ν₁ : Measure Ξ₁) (ν₂ : Measure Ξ₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν₁.prod ν₂).map (fun ω ↦ (ω t).1) = ν₁ := by
  have hcomp : (fun ω : ℕ → Ξ₁ × Ξ₂ ↦ (ω t).1) = Prod.fst ∘ (fun ω ↦ ω t) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply t),
    Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul]

/-- Marginal law of `ω ↦ (ω t).2` under `Measure.infinitePi (fun _ ↦ ν₁.prod ν₂)`. -/
theorem map_snd_infinitePi_prod {Ξ₁ Ξ₂ : Type*} [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂]
    (ν₁ : Measure Ξ₁) (ν₂ : Measure Ξ₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν₁.prod ν₂).map (fun ω ↦ (ω t).2) = ν₂ := by
  have hcomp : (fun ω : ℕ → Ξ₁ × Ξ₂ ↦ (ω t).2) = Prod.snd ∘ (fun ω ↦ ω t) := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_pi_apply t),
    Measure.infinitePi_map_eval, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `Measure.infinitePi (fun _ ↦ ν₁.prod ν₂)`, the intermediate σ-algebra
`splitInnovationSigma Ξ₁ Ξ₂ t` (past innovations `< t` plus `(ω t).1`) is independent of the
second component `ω ↦ (ω t).2`. -/
theorem indep_splitInnovationSigma_snd {Ξ₁ Ξ₂ : Type*} [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂]
    (ν₁ : Measure Ξ₁) (ν₂ : Measure Ξ₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (t : ℕ) :
    ProbabilityTheory.Indep (splitInnovationSigma Ξ₁ Ξ₂ t)
      (MeasurableSpace.comap (fun ω : ℕ → Ξ₁ × Ξ₂ ↦ (ω t).2) inferInstance)
      (Measure.infinitePi fun _ : ℕ ↦ ν₁.prod ν₂) := by
  let μ := Measure.infinitePi fun _ : ℕ ↦ ν₁.prod ν₂
  have heval : Measurable (fun ω : ℕ → Ξ₁ × Ξ₂ ↦ ω t) := measurable_pi_apply t
  set m₁ := innovationFiltration (Ξ₁ × Ξ₂) t
  set m₂ := MeasurableSpace.comap (fun ω : ℕ → Ξ₁ × Ξ₂ ↦ (ω t).1) inferInstance
  set m := MeasurableSpace.comap (fun ω : ℕ → Ξ₁ × Ξ₂ ↦ (ω t).2) inferInstance
  let _ : MeasurableSpace (ℕ → Ξ₁ × Ξ₂) := MeasurableSpace.pi
  have hm₁ : m₁ ≤ MeasurableSpace.pi := (innovationFiltration (Ξ₁ × Ξ₂)).le t
  have hm₂ : m₂ ≤ MeasurableSpace.pi := (measurable_fst.comp heval).comap_le
  have hm : m ≤ MeasurableSpace.pi := (measurable_snd.comp heval).comap_le
  have hfst_snd : Indep m₂ m μ := by
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp heval).aemeasurable (measurable_snd.comp heval).aemeasurable).mpr ?_
    dsimp only [Function.comp_def, μ]
    rw [map_fst_infinitePi_prod, map_snd_infinitePi_prod]
    simpa only [Prod.mk.eta] using Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₁.prod ν₂) t
  have hpref : Indep m₁ (m₂ ⊔ m) μ :=
    indep_of_indep_of_le_right
      (indep_innovationFiltration_eval (fun _ : ℕ ↦ ν₁.prod ν₂) t)
      (sup_le (measurable_fst.comp (comap_measurable _)).comap_le
        (measurable_snd.comp (comap_measurable _)).comap_le)
  have hsup : Indep (m₂ ⊔ m₁) m μ :=
    ProbabilityTheory.Indep.sup_left hfst_snd (sup_comm m₂ m ▸ hpref) hm₂ hm₁ hm
  rwa [splitInnovationSigma_def, sup_comm]

end InnovationInfrastructure

/-! ### 6. Conditional PP Lower Bound and Verification of `(C1)` and `(C2)` -/

section PropositionModPP

private lemma isDomainInvariantSwarm_of_proj {d : ℕ} {ι Ω : Type*}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hχ : CompactProjection.IsNearestPointMap D χ)
    {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)}
    (h0 : ∀ ω i, X 0 ω i ∈ D) (hproj : ∀ t ω i, ∃ z, X (t + 1) ω i = χ z) :
    IsDomainInvariantSwarm D X := fun t ω i ↦ by
  cases t with
  | zero => exact h0 ω i
  | succ t =>
    obtain ⟨z, hz⟩ := hproj t ω i
    exact hz ▸ hχ.mem z

/-- **Conditional convolution lower bound for the PP update**: if `X'` is `mG`-measurable, `W` is
measurable and independent of `mG` with density `p` satisfying `HasUniformLowerDensityOn D α p`,
and `B ⊆ D` is measurable, then
`α * volume.real B ≤ᵐ[μ] μ[𝟏_{ppUpdateWith χ X' W ∈ B} | mG]`. -/
theorem ae_le_condExp_ppUpdateWith_mem
    {d : ℕ} {Ω : Type*} {mG : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hmG : mG ≤ mΩ)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hχ : CompactProjection.IsMeasurableProjectionOn D χ)
    {X' W : Ω → EuclideanSpace ℝ (Fin d)} (hX' : Measurable[mG] X') (hW : Measurable W)
    (hindep : ProbabilityTheory.Indep mG (MeasurableSpace.comap W inferInstance) μ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hlaw : μ.map W = volume.withDensity (fun z ↦ ENNReal.ofReal (p z)))
    (hp : HasUniformLowerDensityOn D α p)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_meas : MeasurableSet B) (hBD : B ⊆ D) :
    (fun _ : Ω ↦ α * Measure.real volume B) ≤ᵐ[μ]
      μ[{ω | ppUpdateWith χ (X' ω) (W ω) ∈ B}.indicator (fun _ ↦ (1 : ℝ)) | mG] := by
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ B.indicator (fun _ ↦ (1 : ℝ)) (ppUpdateWith χ q.1 q.2)
  have hg_meas : Measurable g :=
    (measurable_const.indicator hB_meas).comp (measurable_ppUpdateWith hχ.measurable)
  have hcomp_eq : {ω | ppUpdateWith χ (X' ω) (W ω) ∈ B}.indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ g (X' ω, W ω) := by
    ext ω
    by_cases h : ppUpdateWith χ (X' ω) (W ω) ∈ B <;> simp [g, h]
  have hint : Integrable (fun ω ↦ g (X' ω, W ω)) μ := by
    rw [← hcomp_eq]
    exact (integrable_const (1 : ℝ)).indicator
      ((Measurable.ppUpdateWith hχ.measurable (hX'.mono hmG le_rfl) hW) hB_meas)
  have hfreeze := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hmG hX' hW hindep.symm hg_meas.stronglyMeasurable hint
  have : IsProbabilityMeasure (μ.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  have hpt (x' : EuclideanSpace ℝ (Fin d)) :
      α * Measure.real volume B ≤ ∫ w, g (x', w) ∂(μ.map W) := by
    set y₀ := χ x'
    have hy₀ : y₀ ∈ D := hχ.isNearestPointMap.mem x'
    set S : Set (EuclideanSpace ℝ (Fin d)) := {w | y₀ + w ∈ B}
    have hS_meas : MeasurableSet S := (measurable_const_add y₀) hB_meas
    have hS_le_g : ∀ w, S.indicator (fun _ ↦ (1 : ℝ)) w ≤ g (x', w) := fun w ↦ by
      by_cases hw : w ∈ S
      · simp [S, g, hw, mem_of_add_mem_ppUpdateWith hχ.isNearestPointMap hBD hw]
      · exact (by simp [hw] : S.indicator (fun _ ↦ (1 : ℝ)) w = 0).trans_le
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hg_int_W : Integrable (fun w ↦ g (x', w)) (μ.map W) := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ ?_)
      by_cases h : ppUpdateWith χ x' w ∈ B <;> simp [g, h]
    have hint_ge : (μ.map W).real S ≤ ∫ w, g (x', w) ∂(μ.map W) := by
      calc
        (μ.map W).real S = ∫ w, S.indicator (fun _ ↦ (1 : ℝ)) w ∂(μ.map W) := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ w, g (x', w) ∂(μ.map W) :=
          integral_mono ((integrable_const (1 : ℝ)).indicator hS_meas) hg_int_W hS_le_g
    rcases le_or_gt α 0 with hα_nonpos | hα_pos
    · exact (mul_nonpos_of_nonpos_of_nonneg hα_nonpos measureReal_nonneg).trans
        (measureReal_nonneg.trans hint_ge)
    · have hpre_S : (MeasurableEquiv.subRight y₀) ⁻¹' S = B := by
        ext z
        change y₀ + (z - y₀) ∈ B ↔ z ∈ B
        simp
      have hmp : MeasurePreserving (MeasurableEquiv.subRight y₀) volume volume :=
        measurePreserving_sub_right volume y₀
      have hmeas_S : (μ.map W) S = ∫⁻ z in B, ENNReal.ofReal (p (z - y₀)) ∂volume := by
        rw [hlaw, withDensity_apply _ hS_meas, ← hpre_S,
          ← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subRight y₀).measurableEmbedding
            (fun w ↦ ENNReal.ofReal (p w)) S]
        rfl
      have hlint_ge : ENNReal.ofReal α * volume B ≤ (μ.map W) S := by
        rw [hmeas_S, ← setLIntegral_const B (ENNReal.ofReal α)]
        exact lintegral_mono_ae <| (ae_restrict_iff' hB_meas).mpr <| Eventually.of_forall
          fun z hz ↦ ENNReal.ofReal_le_ofReal (hp.lt_sub hy₀ (hBD hz)).le
      have hreal_ge : α * Measure.real volume B ≤ (μ.map W).real S := by
        have htoReal := ENNReal.toReal_mono (measure_ne_top (μ.map W) S) hlint_ge
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_pos.le] at htoReal
      exact hreal_ge.trans hint_ge
  rw [hcomp_eq]
  filter_upwards [hfreeze] with ω hω
  exact hω ▸ hpt (X' ω)

/-- Tower-property specialization of `ae_le_condExp_ppUpdateWith_mem` projecting from `mG` down to
`condProb μ ℱ t` whenever `ℱ t ≤ mG ≤ mΩ`. -/
theorem ae_le_condProb_ppUpdateWith_mem
    {d : ℕ} {Ω : Type*} {mG : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {t : ℕ}
    (hFG : ℱ t ≤ mG) (hmG : mG ≤ mΩ)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hχ : CompactProjection.IsMeasurableProjectionOn D χ)
    {X' W : Ω → EuclideanSpace ℝ (Fin d)} (hX' : Measurable[mG] X') (hW : Measurable W)
    (hindep : ProbabilityTheory.Indep mG (MeasurableSpace.comap W inferInstance) μ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hlaw : μ.map W = volume.withDensity (fun z ↦ ENNReal.ofReal (p z)))
    (hp : HasUniformLowerDensityOn D α p)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB_meas : MeasurableSet B) (hBD : B ⊆ D) :
    (fun _ : Ω ↦ α * Measure.real volume B) ≤ᵐ[μ]
      condProb μ ℱ t {ω | ppUpdateWith χ (X' ω) (W ω) ∈ B} := by
  have hG := ae_le_condExp_ppUpdateWith_mem hmG hχ hX' hW hindep hlaw hp hB_meas hBD
  have hmono := condExp_mono (integrable_const (α * Measure.real volume B)) integrable_condExp hG
    (m := ℱ t)
  rw [condExp_const (ℱ.le t)] at hmono
  exact hmono.trans_eq (condExp_condExp_of_le hFG hmG)

section SwarmPPTheorems

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ}

/-- **Domain invariance and uniform exploration under PP on an `ℱ_t`-measurable agent**: if every
initial agent lies in `D`, every subsequent step projects onto `D` via `χ`, and at each step `t`
an `ℱ_t`-measurable agent `idx t ω` receives `ppUpdateWith χ (X' t ω) (W t ω)` with `X' t`
measurable for `𝒢 t` (`ℱ t ≤ 𝒢 t ≤ mΩ`) and `W t` independent of `𝒢 t` with uniform lower density
`α > 0`, then `IsDomainInvariantSwarm D X ∧ IsExploratorySwarm μ ℱ D f X`. -/
theorem isDomainInvariant_and_isExploratory_of_ppWith
    {D : Set (EuclideanSpace ℝ (Fin d))} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hχ : CompactProjection.IsMeasurableProjectionOn D χ)
    {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)}
    (h0 : ∀ ω i, X 0 ω i ∈ D) (hproj : ∀ t ω i, ∃ z, X (t + 1) ω i = χ z)
    (hX_meas : ∀ t i, Measurable (fun ω ↦ X (t + 1) ω i))
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ t, ℱ t ≤ 𝒢 t) (hGm : ∀ t, 𝒢 t ≤ mΩ)
    {idx : ℕ → Ω → ι} (hidx : ∀ t i, MeasurableSet[ℱ t] {ω | idx t ω = i})
    {X' W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX' : ∀ t, Measurable[𝒢 t] (X' t)) (hW : ∀ t, Measurable (W t))
    (hindep : ∀ t, ProbabilityTheory.Indep (𝒢 t) (MeasurableSpace.comap (W t) inferInstance) μ)
    {p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (hα : 0 < α)
    (hlaw : ∀ t, μ.map (W t) = volume.withDensity (fun z ↦ ENNReal.ofReal (p t z)))
    (hp : ∀ t, HasUniformLowerDensityOn D α (p t))
    (hmod : ∀ t ω, X (t + 1) ω (idx t ω) = ppUpdateWith χ (X' t ω) (W t ω)) :
    IsDomainInvariantSwarm D X ∧ IsExploratorySwarm μ ℱ D f X := by
  refine ⟨isDomainInvariantSwarm_of_proj hχ.isNearestPointMap h0 hproj,
    α, hα, fun t c r hr hBD ↦ ?_⟩
  set B := Metric.closedBall c r
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hpp_ge := ae_le_condProb_ppUpdateWith_mem (hFG t) (hGm t) hχ (hX' t) (hW t) (hindep t)
    (hlaw t) (hp t) hB_meas hBD
  let Hpp : Set Ω := {ω | ppUpdateWith χ (X' t ω) (W t ω) ∈ B}
  have hHpp_int : Integrable (Hpp.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator
      ((Measurable.ppUpdateWith hχ.measurable ((hX' t).mono (hGm t) le_rfl) (hW t)) hB_meas)
  have hfiber (i : ι) :
      ∀ᵐ ω ∂μ, idx t ω = i →
        condProb μ ℱ t Hpp ω = condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ B} ω := by
    set Si : Set Ω := {ω | idx t ω = i}
    let Hi : Set Ω := {ω' | X (t + 1) ω' i ∈ B}
    have hHi_int : Integrable (Hi.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (hX_meas t i hB_meas)
    have hind_eq : Si.indicator (Hpp.indicator (fun _ ↦ (1 : ℝ))) =
        Si.indicator (Hi.indicator (fun _ ↦ (1 : ℝ))) := by
      ext ω
      by_cases hSi : ω ∈ Si
      · classical
        have hiff : ω ∈ Hpp ↔ ω ∈ Hi := by
          change ppUpdateWith χ (X' t ω) (W t ω) ∈ B ↔ X (t + 1) ω i ∈ B
          rw [show X (t + 1) ω i = ppUpdateWith χ (X' t ω) (W t ω) from hSi ▸ hmod t ω]
        rw [Set.indicator_of_mem hSi, Set.indicator_of_mem hSi, Set.indicator_apply,
          Set.indicator_apply, if_congr hiff rfl rfl]
      · simp [hSi]
    have h1 := (condExp_indicator hHpp_int (hidx t i)).symm
    have h2 := condExp_indicator hHi_int (hidx t i)
    rw [hind_eq] at h1
    filter_upwards [h1.trans h2] with ω hω hωi
    have hmem : ω ∈ Si := hωi
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at hω
    exact hω
  filter_upwards [hpp_ge, ae_all_iff.mpr hfiber] with ω hω_ge hω_eq _
  exact hω_ge.trans <| (hω_eq (idx t ω) rfl).trans_le <|
    Finset.le_sup' (fun i ↦ condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ B} ω)
      (Finset.mem_univ (idx t ω))

/-- Deterministic-agent specialization of `isDomainInvariant_and_isExploratory_of_ppWith` when the
modified agent `idx t : ι` does not depend on `ω`. -/
theorem isDomainInvariant_and_isExploratory_of_const_ppWith
    {D : Set (EuclideanSpace ℝ (Fin d))} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hχ : CompactProjection.IsMeasurableProjectionOn D χ)
    {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)}
    (h0 : ∀ ω i, X 0 ω i ∈ D) (hproj : ∀ t ω i, ∃ z, X (t + 1) ω i = χ z)
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ t, ℱ t ≤ 𝒢 t) (hGm : ∀ t, 𝒢 t ≤ mΩ)
    (idx : ℕ → ι) {X' W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX' : ∀ t, Measurable[𝒢 t] (X' t)) (hW : ∀ t, Measurable (W t))
    (hindep : ∀ t, ProbabilityTheory.Indep (𝒢 t) (MeasurableSpace.comap (W t) inferInstance) μ)
    {p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (hα : 0 < α)
    (hlaw : ∀ t, μ.map (W t) = volume.withDensity (fun z ↦ ENNReal.ofReal (p t z)))
    (hp : ∀ t, HasUniformLowerDensityOn D α (p t))
    (hmod : ∀ t ω, X (t + 1) ω (idx t) = ppUpdateWith χ (X' t ω) (W t ω)) :
    IsDomainInvariantSwarm D X ∧ IsExploratorySwarm μ ℱ D f X := by
  refine ⟨isDomainInvariantSwarm_of_proj hχ.isNearestPointMap h0 hproj,
    α, hα, fun t c r hr hBD ↦ ?_⟩
  set B := Metric.closedBall c r
  have hpp_ge := ae_le_condProb_ppUpdateWith_mem (hFG t) (hGm t) hχ (hX' t) (hW t) (hindep t)
    (hlaw t) (hp t) Metric.isClosed_closedBall.measurableSet hBD
  have hset : {ω | ppUpdateWith χ (X' t ω) (W t ω) ∈ B} = {ω | X (t + 1) ω (idx t) ∈ B} := by
    ext ω
    simp [hmod t ω]
  rw [hset] at hpp_ge
  filter_upwards [hpp_ge] with ω hω _
  exact hω.trans <| Finset.le_sup' (fun i ↦ condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ B} ω)
    (Finset.mem_univ (idx t))

/-- Specialization of `isDomainInvariant_and_isExploratory_of_ppWith` to the canonical Borel
projection `CompactProjection.metricProjection D` onto a nonempty compact domain `D`. -/
theorem isDomainInvariant_and_isExploratory_of_pp
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hne : D.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)}
    (h0 : ∀ ω i, X 0 ω i ∈ D)
    (hproj : ∀ t ω i, ∃ z, X (t + 1) ω i = CompactProjection.metricProjection D z)
    (hX_meas : ∀ t i, Measurable (fun ω ↦ X (t + 1) ω i))
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ t, ℱ t ≤ 𝒢 t) (hGm : ∀ t, 𝒢 t ≤ mΩ)
    {idx : ℕ → Ω → ι} (hidx : ∀ t i, MeasurableSet[ℱ t] {ω | idx t ω = i})
    {X' W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX' : ∀ t, Measurable[𝒢 t] (X' t)) (hW : ∀ t, Measurable (W t))
    (hindep : ∀ t, ProbabilityTheory.Indep (𝒢 t) (MeasurableSpace.comap (W t) inferInstance) μ)
    {p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (hα : 0 < α)
    (hlaw : ∀ t, μ.map (W t) = volume.withDensity (fun z ↦ ENNReal.ofReal (p t z)))
    (hp : ∀ t, HasUniformLowerDensityOn D α (p t))
    (hmod : ∀ t ω, X (t + 1) ω (idx t ω) = ppUpdate D (X' t ω) (W t ω)) :
    IsDomainInvariantSwarm D X ∧ IsExploratorySwarm μ ℱ D f X :=
  isDomainInvariant_and_isExploratory_of_ppWith f
    (CompactProjection.isMeasurableProjectionOn_metricProjection hD hne) h0 hproj hX_meas hFG hGm
    hidx hX' hW hindep hα hlaw hp hmod

/-- Deterministic-agent specialization of `isDomainInvariant_and_isExploratory_of_pp` for
`CompactProjection.metricProjection D` onto a nonempty compact domain `D`. -/
theorem isDomainInvariant_and_isExploratory_of_const_pp
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hne : D.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)}
    (h0 : ∀ ω i, X 0 ω i ∈ D)
    (hproj : ∀ t ω i, ∃ z, X (t + 1) ω i = CompactProjection.metricProjection D z)
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ t, ℱ t ≤ 𝒢 t) (hGm : ∀ t, 𝒢 t ≤ mΩ)
    (idx : ℕ → ι) {X' W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX' : ∀ t, Measurable[𝒢 t] (X' t)) (hW : ∀ t, Measurable (W t))
    (hindep : ∀ t, ProbabilityTheory.Indep (𝒢 t) (MeasurableSpace.comap (W t) inferInstance) μ)
    {p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (hα : 0 < α)
    (hlaw : ∀ t, μ.map (W t) = volume.withDensity (fun z ↦ ENNReal.ofReal (p t z)))
    (hp : ∀ t, HasUniformLowerDensityOn D α (p t))
    (hmod : ∀ t ω, X (t + 1) ω (idx t) = ppUpdate D (X' t ω) (W t ω)) :
    IsDomainInvariantSwarm D X ∧ IsExploratorySwarm μ ℱ D f X :=
  isDomainInvariant_and_isExploratory_of_const_ppWith f
    (CompactProjection.isMeasurableProjectionOn_metricProjection hD hne) h0 hproj hFG hGm idx hX'
    hW hindep hα hlaw hp hmod

/-- **Domain invariance and uniform exploration under PP on a `𝒢_t`-measurable random agent**: when
at each step `t` the modified agent `idx t : Ω → ι` has `𝒢_t`-measurable fibers (for instance, a
loser selected via a random tournament pairing in `mCSO` / `hmCSO`) and `W t : Ω → ι →
EuclideanSpace ℝ (Fin d)` is independent of `𝒢 t` with each marginal `W t · i` having uniform lower
density `α > 0` on `D`, then `IsDomainInvariantSwarm D X ∧ IsExploratorySwarm μ ℱ D f X` with
exploration constant `α / Fintype.card ι > 0`. -/
theorem isDomainInvariant_and_isExploratory_of_random_pp
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) (hne : D.Nonempty)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {X : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)}
    (h0 : ∀ ω i, X 0 ω i ∈ D)
    (hproj : ∀ t ω i, ∃ z, X (t + 1) ω i = CompactProjection.metricProjection D z)
    (hX_meas : ∀ t i, Measurable (fun ω ↦ X (t + 1) ω i))
    {𝒢 : ℕ → MeasurableSpace Ω} (hFG : ∀ t, ℱ t ≤ 𝒢 t) (hGm : ∀ t, 𝒢 t ≤ mΩ)
    {idx : ℕ → Ω → ι} (hidx : ∀ t i, MeasurableSet[𝒢 t] {ω | idx t ω = i})
    {X' : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX' : ∀ t, Measurable[𝒢 t] (X' t))
    {W : ℕ → Ω → ι → EuclideanSpace ℝ (Fin d)} (hW : ∀ t, Measurable (W t))
    (hindep : ∀ t, ProbabilityTheory.Indep (𝒢 t) (MeasurableSpace.comap (W t) inferInstance) μ)
    {p : ℕ → ι → EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} (hα : 0 < α)
    (hlaw : ∀ t i, μ.map (fun ω ↦ W t ω i) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (p t i z)))
    (hp : ∀ t i, HasUniformLowerDensityOn D α (p t i))
    (hmod : ∀ t ω, X (t + 1) ω (idx t ω) = ppUpdate D (X' t ω) (W t ω (idx t ω))) :
    IsDomainInvariantSwarm D X ∧ IsExploratorySwarm μ ℱ D f X := by
  have hχ := CompactProjection.isMeasurableProjectionOn_metricProjection hD hne
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨isDomainInvariantSwarm_of_proj hχ.isNearestPointMap h0 hproj,
    α / (Fintype.card ι : ℝ), div_pos hα hcard_pos, fun t c r hr hBD ↦ ?_⟩
  set B := Metric.closedBall c r
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set q := α * Measure.real volume B
  let S : ι → Set Ω := fun i ↦ {ω | idx t ω = i}
  have hS_int (i : ι) : Integrable ((S i).indicator (fun _ ↦ q)) μ :=
    (integrable_const q).indicator (hGm t _ (hidx t i))
  have hcoord (i : ι) :
      μ[(S i).indicator (fun _ ↦ q) | ℱ t] ≤ᵐ[μ]
        condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ B} := by
    have hWi : Measurable (fun ω ↦ W t ω i) := (measurable_pi_apply i).comp (hW t)
    have hindep_i : ProbabilityTheory.Indep (𝒢 t)
        (MeasurableSpace.comap (fun ω ↦ W t ω i) inferInstance) μ := by
      refine indep_of_indep_of_le_right (hindep t) ?_
      have hcomp : (fun ω ↦ W t ω i) = (fun w : ι → EuclideanSpace ℝ (Fin d) ↦ w i) ∘ W t := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le
    have hG_ge := ae_le_condExp_ppUpdateWith_mem (hGm t) hχ (hX' t) hWi hindep_i
      (hlaw t i) (hp t i) hB_meas hBD
    let Hpp : Set Ω := {ω | ppUpdate D (X' t ω) (W t ω i) ∈ B}
    have hHpp_int : Integrable (Hpp.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator
        ((Measurable.ppUpdate D ((hX' t).mono (hGm t) le_rfl) hWi) hB_meas)
    let Hi : Set Ω := {ω' | X (t + 1) ω' i ∈ B}
    have hHi_int : Integrable (Hi.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (hX_meas t i hB_meas)
    have hpt_le : ∀ ω, (S i).indicator (Hpp.indicator (fun _ ↦ (1 : ℝ))) ω ≤
        Hi.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      by_cases hSi : ω ∈ S i
      · classical
        have hiff : ω ∈ Hpp ↔ ω ∈ Hi := by
          change ppUpdate D (X' t ω) (W t ω i) ∈ B ↔ X (t + 1) ω i ∈ B
          rw [show X (t + 1) ω i = ppUpdate D (X' t ω) (W t ω i) from hSi ▸ hmod t ω]
        rw [Set.indicator_of_mem hSi, Set.indicator_apply, Set.indicator_apply,
          if_congr hiff rfl rfl]
      · exact (by simp [hSi] : (S i).indicator (Hpp.indicator (fun _ ↦ (1 : ℝ))) ω = 0).trans_le
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have hG_ind : (S i).indicator (fun _ ↦ q) ≤ᵐ[μ] μ[Hi.indicator (fun _ ↦ (1 : ℝ)) | 𝒢 t] := by
      have h1 : (S i).indicator (fun _ ↦ q) ≤ᵐ[μ]
          (S i).indicator (μ[Hpp.indicator (fun _ ↦ (1 : ℝ)) | 𝒢 t]) := by
        filter_upwards [hG_ge] with ω hω
        by_cases hSi : ω ∈ S i
        · rw [Set.indicator_of_mem hSi, Set.indicator_of_mem hSi]
          exact hω
        · simp [hSi]
      have h2 := (condExp_indicator hHpp_int (hidx t i)).symm
      have h3 := condExp_mono (hHpp_int.indicator (hGm t _ (hidx t i))) hHi_int
        (Eventually.of_forall hpt_le) (m := 𝒢 t)
      exact h1.trans (h2.trans_le h3)
    have hF_mono := condExp_mono (hS_int i) integrable_condExp hG_ind (m := ℱ t)
    exact hF_mono.trans_eq (condExp_condExp_of_le (hFG t) (hGm t))
  have hsum_ind : (∑ i : ι, (S i).indicator (fun _ ↦ q)) = fun _ : Ω ↦ q := by
    ext ω
    classical
    rw [Finset.sum_apply, Finset.sum_eq_single (idx t ω)]
    · simp [S]
    · intro j _ hj
      have hnot : ω ∉ S j := fun h ↦ hj h.symm
      simp [hnot]
    · exact fun hmem ↦ absurd (Finset.mem_univ (idx t ω)) hmem
  have hsum_cond := condExp_finsetSum (s := Finset.univ) (fun i _ ↦ hS_int i) (ℱ t)
  rw [hsum_ind, condExp_const (ℱ.le t) q] at hsum_cond
  filter_upwards [hsum_cond, ae_all_iff.mpr hcoord] with ω hω_sum hω_le _
  have hsum_ge : q ≤ ∑ i : ι, condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ B} ω := by
    calc
      q = (∑ i : ι, μ[(S i).indicator (fun _ ↦ q) | ℱ t]) ω := hω_sum
      _ = ∑ i : ι, μ[(S i).indicator (fun _ ↦ q) | ℱ t] ω := Finset.sum_apply ω _ _
      _ ≤ ∑ i : ι, condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ B} ω :=
          Finset.sum_le_sum fun i _ ↦ hω_le i
  have hsup_sum : ∑ i : ι, condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ B} ω ≤
      (Fintype.card ι : ℝ) * Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ B} ω) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
      (fun i ↦ condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ B} ω) _
      (fun i hi ↦ Finset.le_sup' (fun j ↦ condProb μ ℱ t {ω' | X (t + 1) ω' j ∈ B} ω) hi)
  have hdiv : q / (Fintype.card ι : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ condProb μ ℱ t {ω' | X (t + 1) ω' i ∈ B} ω) :=
    (div_le_iff₀' hcard_pos).mpr (hsum_ge.trans hsup_sum)
  simpa only [q, div_mul_eq_mul_div] using hdiv

end SwarmPPTheorems

end PropositionModPP

end Papers.arxiv_2103_11113
