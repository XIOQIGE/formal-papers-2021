module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Dario Paccagnan, Maximilian
   Schiffer, Marco Pavone, "Online Traffic Routing: Deterministic Limits and Data-driven
   Enhancements", arXiv:2109.08706 (v1), https://arxiv.org/abs/2109.08706. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Scenario Convex Optimization Programs, Support Constraints, Helly Bound, and Measurability

This module formalizes under standard Lean axioms the classical scenario convex optimization
carriers, violation risk, support constraints, Calafiore--Campi's Helly support-cardinality bound,
and Campi--Garatti's measurability theory for subsample minimizers and support counts from
`arXiv:2109.08706v1`.

## Main declarations

* `Papers.arxiv_2109_08706.ScenarioConvexProgram`: a convex scenario program with closed convex
  domain `Π ⊆ ℝ^d`, linear objective `c^T π`, and Carathéodory convex constraint `f(π, δ)`.
* `Papers.arxiv_2109_08706.subsampleFeasibleSet`,
  `Papers.arxiv_2109_08706.sampleFeasibleSet`,
  `Papers.arxiv_2109_08706.IsUniqueSubsampleMinimizer`,
  `Papers.arxiv_2109_08706.HasUniqueSubsampleMinimizers`,
  `Papers.arxiv_2109_08706.subsampleMinimizer`,
  `Papers.arxiv_2109_08706.scenarioMinimizer`: subsample and full-sample feasible sets and unique
  optimal solutions.
* `Papers.arxiv_2109_08706.scenarioRisk`: violation probability
  $V(\pi) = \mathbb{P}\{\delta \in \Delta : f(\pi, \delta) > 0\}$.
* `Papers.arxiv_2109_08706.IsSupportConstraint`,
  `Papers.arxiv_2109_08706.supportConstraintSet`,
  `Papers.arxiv_2109_08706.supportConstraintCount`: support constraints and their count $s^*$.
* `Papers.arxiv_2109_08706.exists_subsample_card_le_minimizer_eq`,
  `Papers.arxiv_2109_08706.supportConstraintCount_le_dim`: Helly's theorem bound $s^* \le d$.
* `Papers.arxiv_2109_08706.measurable_scenarioRisk`,
  `Papers.arxiv_2109_08706.measurable_subsampleMinimizer`,
  `Papers.arxiv_2109_08706.measurable_scenarioMinimizer`,
  `Papers.arxiv_2109_08706.measurable_supportConstraintSet`,
  `Papers.arxiv_2109_08706.measurable_supportConstraintCount`: measurability of the violation
  risk, subsample minimizers, and support constraint sets and counts.

## Source correspondence

* Section 4.1 (`\label{classical-scenario-framework}`, lines 234--254):
  * `\label{eq:classic-scenario}`: `ScenarioConvexProgram`, `sampleFeasibleSet`,
    `scenarioMinimizer`.
  * `\label{def:prob-violation-classical}`: `scenarioRisk`.
  * `\label{def:support-constraint}`: `IsSupportConstraint`, `supportConstraintSet`,
    `supportConstraintCount`, `supportConstraintCount_le_dim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_08706
open MeasureTheory

/-! ### Section 1: Scenario Convex Programs, Subsample Minimizers, and Monotonicity -/

/-- A scenario convex optimization program $\min_{\pi \in \Pi} c^T \pi$ subject to
$f(\pi, \delta_k) \le 0$ on a closed convex domain $\Pi \subseteq \mathbb{R}^d$ with a
Carathéodory constraint function $f : \mathbb{R}^d \times \Delta \to \mathbb{R}$ that is
continuous and convex on $\Pi$ in $\pi$ and measurable in $\delta$. -/
structure ScenarioConvexProgram (d : ℕ) (Δ : Type*) [MeasurableSpace Δ] where
  /-- Closed convex decision domain $\Pi \subseteq \mathbb{R}^d$. -/
  domain : Set (Fin d → ℝ)
  /-- Closedness of the decision domain. -/
  domain_closed : IsClosed domain
  /-- Convexity of the decision domain. -/
  domain_convex : Convex ℝ domain
  /-- Linear objective vector $c \in \mathbb{R}^d$. -/
  cost : Fin d → ℝ
  /-- Scalar scenario constraint function $f(\pi, \delta)$. -/
  constraint : (Fin d → ℝ) → Δ → ℝ
  /-- Continuity of $\pi \mapsto f(\pi, \delta)$ for each fixed scenario $\delta$. -/
  constraint_continuous : ∀ δ, Continuous (fun π ↦ constraint π δ)
  /-- Convexity of $\pi \mapsto f(\pi, \delta)$ on `domain` for each fixed scenario $\delta$. -/
  constraint_convex : ∀ δ, ConvexOn ℝ domain (fun π ↦ constraint π δ)
  /-- Measurability of $\delta \mapsto f(\pi, \delta)$ for each fixed parameter $\pi$. -/
  constraint_measurable : ∀ π, Measurable (fun δ ↦ constraint π δ)

/-- The feasible set of `P` restricted to the subsample indexed by `S ⊆ Fin m`. -/
def subsampleFeasibleSet {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {m : ℕ} (ω : Fin m → Δ) (S : Finset (Fin m)) :
    Set (Fin d → ℝ) :=
  {π ∈ P.domain | ∀ i ∈ S, P.constraint π (ω i) ≤ 0}

/-- Explicit unfolding of `subsampleFeasibleSet`. -/
theorem subsampleFeasibleSet_def {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {m : ℕ} (ω : Fin m → Δ) (S : Finset (Fin m)) :
    subsampleFeasibleSet P ω S = {π ∈ P.domain | ∀ i ∈ S, P.constraint π (ω i) ≤ 0} := by rfl

/-- Membership characterization for `subsampleFeasibleSet`. -/
@[simp, grind =]
theorem mem_subsampleFeasibleSet_iff {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {m : ℕ} (ω : Fin m → Δ) (S : Finset (Fin m))
    (π : Fin d → ℝ) :
    π ∈ subsampleFeasibleSet P ω S ↔ π ∈ P.domain ∧ ∀ i ∈ S, P.constraint π (ω i) ≤ 0 := by rfl

/-- The full-sample feasible set for scenarios `ω : Fin m → Δ`. -/
abbrev sampleFeasibleSet {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {m : ℕ} (ω : Fin m → Δ) : Set (Fin d → ℝ) :=
  subsampleFeasibleSet P ω Finset.univ

/-- Antitonicity of `subsampleFeasibleSet` with respect to the constraint index set. -/
theorem subsampleFeasibleSet_anti {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {m : ℕ} (ω : Fin m → Δ) {S₁ S₂ : Finset (Fin m)}
    (hS : S₁ ⊆ S₂) : subsampleFeasibleSet P ω S₂ ⊆ subsampleFeasibleSet P ω S₁ :=
  fun _ hπ ↦ ⟨hπ.1, fun i hi ↦ hπ.2 i (hS hi)⟩

/-- Closedness of `subsampleFeasibleSet P ω S`. -/
theorem isClosed_subsampleFeasibleSet {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {m : ℕ} (ω : Fin m → Δ) (S : Finset (Fin m)) :
    IsClosed (subsampleFeasibleSet P ω S) := by
  have heq : subsampleFeasibleSet P ω S =
      P.domain ∩ ⋂ i ∈ S, {π : Fin d → ℝ | P.constraint π (ω i) ≤ 0} := by
    ext π; simp [subsampleFeasibleSet]
  rw [heq]
  exact P.domain_closed.inter <| isClosed_biInter fun i _ ↦
    isClosed_le (P.constraint_continuous (ω i)) continuous_const

/-- Convexity of `subsampleFeasibleSet P ω S`. -/
theorem convex_subsampleFeasibleSet {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {m : ℕ} (ω : Fin m → Δ) (S : Finset (Fin m)) :
    Convex ℝ (subsampleFeasibleSet P ω S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨P.domain_convex hx.1 hy.1 ha hb hab, fun i hi ↦ ?_⟩
  have hle : a * P.constraint x (ω i) + b * P.constraint y (ω i) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.2 i hi))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy.2 i hi))
  simpa [smul_eq_mul] using ((P.constraint_convex (ω i)).2 hx.1 hy.1 ha hb hab).trans hle

/-- `xStar` is the unique minimizer of `dotProduct P.cost` over `subsampleFeasibleSet P ω S`. -/
def IsUniqueSubsampleMinimizer {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {m : ℕ} (ω : Fin m → Δ) (S : Finset (Fin m))
    (xStar : Fin d → ℝ) : Prop :=
  xStar ∈ subsampleFeasibleSet P ω S ∧
    ∀ y ∈ subsampleFeasibleSet P ω S, y ≠ xStar → dotProduct P.cost xStar < dotProduct P.cost y

/-- Explicit unfolding of `IsUniqueSubsampleMinimizer`. -/
theorem isUniqueSubsampleMinimizer_def {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {m : ℕ} (ω : Fin m → Δ) (S : Finset (Fin m))
    (xStar : Fin d → ℝ) :
    IsUniqueSubsampleMinimizer P ω S xStar ↔
      xStar ∈ subsampleFeasibleSet P ω S ∧
        ∀ y ∈ subsampleFeasibleSet P ω S, y ≠ xStar →
          dotProduct P.cost xStar < dotProduct P.cost y := by rfl

/-- Equivalent non-strict optimality plus uniqueness characterization of
`IsUniqueSubsampleMinimizer`. -/
@[simp]
theorem isUniqueSubsampleMinimizer_iff {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {m : ℕ} (ω : Fin m → Δ) (S : Finset (Fin m))
    (xStar : Fin d → ℝ) :
    IsUniqueSubsampleMinimizer P ω S xStar ↔
      xStar ∈ subsampleFeasibleSet P ω S ∧
        (∀ y ∈ subsampleFeasibleSet P ω S, dotProduct P.cost xStar ≤ dotProduct P.cost y) ∧
        (∀ y ∈ subsampleFeasibleSet P ω S, dotProduct P.cost y ≤ dotProduct P.cost xStar →
          y = xStar) := by
  refine ⟨fun ⟨hx, hstrict⟩ ↦ ⟨hx, fun y hy ↦ ?_, fun y hy hle ↦ ?_⟩,
    fun ⟨hx, hmin, huniq⟩ ↦ ⟨hx, fun y hy hne ↦
      lt_of_le_of_ne (hmin y hy) fun heq ↦ hne (huniq y hy heq.ge)⟩⟩
  · rcases eq_or_ne y xStar with rfl | hne
    · exact le_rfl
    · exact (hstrict y hy hne).le
  · by_contra hne
    exact (hstrict y hy hne).not_ge hle

/-- Uniqueness of any two points satisfying `IsUniqueSubsampleMinimizer P ω S`. -/
theorem IsUniqueSubsampleMinimizer.unique {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    {P : ScenarioConvexProgram d Δ} {m : ℕ} {ω : Fin m → Δ} {S : Finset (Fin m)}
    {x₁ x₂ : Fin d → ℝ} (hx₁ : IsUniqueSubsampleMinimizer P ω S x₁)
    (hx₂ : IsUniqueSubsampleMinimizer P ω S x₂) : x₁ = x₂ := by
  by_contra hne
  exact lt_asymm (hx₁.2 x₂ hx₂.1 (Ne.symm hne)) (hx₂.2 x₁ hx₁.1 hne)

/-- Every finite subsample problem of `P` admits a unique optimal solution. -/
def HasUniqueSubsampleMinimizers {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) : Prop :=
  ∀ (m : ℕ) (ω : Fin m → Δ) (S : Finset (Fin m)), ∃ xStar, IsUniqueSubsampleMinimizer P ω S xStar

/-- Explicit unfolding of `HasUniqueSubsampleMinimizers`. -/
theorem hasUniqueSubsampleMinimizers_def {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) :
    HasUniqueSubsampleMinimizers P ↔
      ∀ (m : ℕ) (ω : Fin m → Δ) (S : Finset (Fin m)),
        ∃ xStar, IsUniqueSubsampleMinimizer P ω S xStar := by rfl

/-- The unique optimal solution of `P` on the subsample indexed by `S`. -/
noncomputable def subsampleMinimizer {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) (S : Finset (Fin m)) : Fin d → ℝ :=
  (hU m ω S).choose

/-- Defining optimality and uniqueness property of `subsampleMinimizer`. -/
theorem subsampleMinimizer_spec {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) (S : Finset (Fin m)) :
    IsUniqueSubsampleMinimizer P ω S (subsampleMinimizer P hU ω S) :=
  (hU m ω S).choose_spec

/-- `subsampleMinimizer P hU ω S` belongs to `subsampleFeasibleSet P ω S`. -/
theorem subsampleMinimizer_mem {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) (S : Finset (Fin m)) :
    subsampleMinimizer P hU ω S ∈ subsampleFeasibleSet P ω S :=
  (subsampleMinimizer_spec P hU ω S).1

/-- Unique characterization of `subsampleMinimizer P hU ω S`. -/
theorem subsampleMinimizer_eq_iff {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) (S : Finset (Fin m)) (x : Fin d → ℝ) :
    subsampleMinimizer P hU ω S = x ↔ IsUniqueSubsampleMinimizer P ω S x :=
  ⟨fun h ↦ h ▸ subsampleMinimizer_spec P hU ω S,
    fun hx ↦ (subsampleMinimizer_spec P hU ω S).unique hx⟩

/-- The unique optimal solution $\pi^*(\omega)$ of `P` on the full sample `ω : Fin m → Δ`. -/
noncomputable abbrev scenarioMinimizer {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) : Fin d → ℝ :=
  subsampleMinimizer P hU ω Finset.univ

/-- Monotonicity of the optimal objective value with respect to subsample inclusion. -/
theorem dotProduct_subsampleMinimizer_mono {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) {S₁ S₂ : Finset (Fin m)} (hS : S₁ ⊆ S₂) :
    dotProduct P.cost (subsampleMinimizer P hU ω S₁) ≤
      dotProduct P.cost (subsampleMinimizer P hU ω S₂) :=
  ((isUniqueSubsampleMinimizer_iff P ω S₁ _).mp (subsampleMinimizer_spec P hU ω S₁)).2.1 _
    (subsampleFeasibleSet_anti P ω hS (subsampleMinimizer_mem P hU ω S₂))

/-- For `S₁ ⊆ S₂`, the subsample minimizers on `S₁` and `S₂` coincide if and only if the `S₁`
minimizer is already feasible for `S₂`. -/
theorem subsampleMinimizer_eq_iff_mem_of_subset {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) {S₁ S₂ : Finset (Fin m)} (hS : S₁ ⊆ S₂) :
    subsampleMinimizer P hU ω S₁ = subsampleMinimizer P hU ω S₂ ↔
      subsampleMinimizer P hU ω S₁ ∈ subsampleFeasibleSet P ω S₂ :=
  ⟨fun heq ↦ heq ▸ subsampleMinimizer_mem P hU ω S₂, fun hfeas ↦
    ((isUniqueSubsampleMinimizer_iff P ω S₂ _).mp (subsampleMinimizer_spec P hU ω S₂)).2.2 _
      hfeas (dotProduct_subsampleMinimizer_mono P hU ω hS)⟩

/-- For `S₁ ⊆ S₂`, the optimal objective values on `S₁` and `S₂` are equal if and only if the
minimizers on `S₁` and `S₂` coincide. -/
theorem dotProduct_subsampleMinimizer_eq_iff_of_subset {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) {S₁ S₂ : Finset (Fin m)} (hS : S₁ ⊆ S₂) :
    dotProduct P.cost (subsampleMinimizer P hU ω S₁) =
        dotProduct P.cost (subsampleMinimizer P hU ω S₂) ↔
      subsampleMinimizer P hU ω S₁ = subsampleMinimizer P hU ω S₂ :=
  ⟨fun heq ↦ (((isUniqueSubsampleMinimizer_iff P ω S₁ _).mp
      (subsampleMinimizer_spec P hU ω S₁)).2.2 _
        (subsampleFeasibleSet_anti P ω hS (subsampleMinimizer_mem P hU ω S₂)) heq.symm.le).symm,
    fun heq ↦ by rw [heq]⟩

/-- Reindexing invariance of `subsampleFeasibleSet` along `I.orderEmbOfFin hk`. -/
theorem subsampleFeasibleSet_eq_sampleFeasibleSet_comp {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {m k : ℕ} (ω : Fin m → Δ) (I : Finset (Fin m))
    (hk : I.card = k) :
    subsampleFeasibleSet P ω I = sampleFeasibleSet P (ω ∘ I.orderEmbOfFin hk) := by
  ext π
  simp only [sampleFeasibleSet, mem_subsampleFeasibleSet_iff, Finset.mem_univ, Function.comp_apply,
    forall_true_left]
  refine and_congr_right fun _ ↦ ⟨fun h j ↦ h _ (I.orderEmbOfFin_mem hk j), fun h i hi ↦ ?_⟩
  have hi' : i ∈ Set.range (I.orderEmbOfFin hk) := by
    rw [I.range_orderEmbOfFin hk]
    exact Finset.mem_coe.mpr hi
  rcases hi' with ⟨j, rfl⟩
  exact h j

/-- Reindexing invariance of `subsampleMinimizer`: minimizing over `I` of cardinality `k` equals
the full-sample minimizer on `ω ∘ I.orderEmbOfFin hk`. -/
theorem subsampleMinimizer_eq_scenarioMinimizer_comp {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m k : ℕ}
    (ω : Fin m → Δ) (I : Finset (Fin m)) (hk : I.card = k) :
    subsampleMinimizer P hU ω I = scenarioMinimizer P hU (ω ∘ I.orderEmbOfFin hk) := by
  rw [subsampleMinimizer_eq_iff, isUniqueSubsampleMinimizer_def,
    subsampleFeasibleSet_eq_sampleFeasibleSet_comp P ω I hk]
  exact subsampleMinimizer_spec P hU (ω ∘ I.orderEmbOfFin hk) Finset.univ

/-! ### Section 2: Violation Risk and Support Constraints -/

/-- The violation risk $V(\pi) = \mathbb{P}\{\delta \in \Delta : f(\pi, \delta) > 0\}$ of a
decision vector `π` under scenario measure `ℙ`. -/
noncomputable def scenarioRisk {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (ℙ : Measure Δ) (π : Fin d → ℝ) : ℝ :=
  ℙ.real {δ : Δ | 0 < P.constraint π δ}

/-- Explicit unfolding of `scenarioRisk`. -/
theorem scenarioRisk_def {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (ℙ : Measure Δ) (π : Fin d → ℝ) :
    scenarioRisk P ℙ π = ℙ.real {δ : Δ | 0 < P.constraint π δ} := by rfl

/-- Measurability of the violation event `{δ | 0 < P.constraint π δ}` for fixed `π`. -/
theorem measurableSet_violation {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (π : Fin d → ℝ) :
    MeasurableSet {δ : Δ | 0 < P.constraint π δ} :=
  measurableSet_lt measurable_const (P.constraint_measurable π)

/-- Measurability of the feasibility event `{δ | P.constraint π δ ≤ 0}` for fixed `π`. -/
theorem measurableSet_feasible {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (π : Fin d → ℝ) :
    MeasurableSet {δ : Δ | P.constraint π δ ≤ 0} :=
  measurableSet_le (P.constraint_measurable π) measurable_const

/-- Nonnegativity of `scenarioRisk P ℙ π`. -/
@[simp]
theorem scenarioRisk_nonneg {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (ℙ : Measure Δ) (π : Fin d → ℝ) :
    0 ≤ scenarioRisk P ℙ π :=
  measureReal_nonneg

/-- Under a probability measure, `scenarioRisk P ℙ π ≤ 1`. -/
theorem scenarioRisk_le_one {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (ℙ : Measure Δ) [IsProbabilityMeasure ℙ] (π : Fin d → ℝ) :
    scenarioRisk P ℙ π ≤ 1 := by
  simp [scenarioRisk_def]

/-- Under a probability measure, `1 - scenarioRisk P ℙ π` equals the real probability of the
complementary feasibility event `{δ | P.constraint π δ ≤ 0}`. -/
theorem one_sub_scenarioRisk_eq {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (ℙ : Measure Δ) [IsProbabilityMeasure ℙ] (π : Fin d → ℝ) :
    1 - scenarioRisk P ℙ π = ℙ.real {δ : Δ | P.constraint π δ ≤ 0} := by
  have hcompl : ({δ : Δ | 0 < P.constraint π δ})ᶜ = {δ : Δ | P.constraint π δ ≤ 0} := by
    ext δ; simp
  have hsum := probReal_add_probReal_compl (μ := ℙ) (measurableSet_violation P π)
  rw [hcompl] at hsum
  rw [scenarioRisk_def]; linarith

/-- Scenario index `i` is a support constraint of `ω : Fin m → Δ` if removing `i` changes the
unique optimal solution. -/
def IsSupportConstraint {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) (i : Fin m) : Prop :=
  subsampleMinimizer P hU ω (Finset.univ.erase i) ≠ scenarioMinimizer P hU ω

/-- Explicit unfolding of `IsSupportConstraint`. -/
theorem isSupportConstraint_def {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) (i : Fin m) :
    IsSupportConstraint P hU ω i ↔
      subsampleMinimizer P hU ω (Finset.univ.erase i) ≠ scenarioMinimizer P hU ω := by rfl

/-- Constraint `i` is a support constraint if and only if the `(univ \ {i})`-minimizer strictly
violates constraint `i`. -/
theorem isSupportConstraint_iff_pos {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) (i : Fin m) :
    IsSupportConstraint P hU ω i ↔
      0 < P.constraint (subsampleMinimizer P hU ω (Finset.univ.erase i)) (ω i) := by
  rw [isSupportConstraint_def, ← not_iff_not, not_ne_iff, not_lt,
    subsampleMinimizer_eq_iff_mem_of_subset P hU ω (Finset.erase_subset i Finset.univ)]
  have hmem := subsampleMinimizer_mem P hU ω (Finset.univ.erase i)
  refine ⟨fun h ↦ h.2 i (Finset.mem_univ i), fun hi ↦ ⟨hmem.1, fun j _ ↦ ?_⟩⟩
  rcases eq_or_ne j i with rfl | hji
  · exact hi
  · exact hmem.2 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

/-- The finite set of support constraint indices of sample `ω : Fin m → Δ`. -/
noncomputable def supportConstraintSet {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) : Finset (Fin m) :=
  let _ := Classical.decPred (IsSupportConstraint P hU ω)
  Finset.univ.filter (IsSupportConstraint P hU ω)

/-- Membership in `supportConstraintSet P hU ω` is equivalent to `IsSupportConstraint P hU ω i`. -/
@[simp, grind =]
theorem mem_supportConstraintSet_iff {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) (i : Fin m) :
    i ∈ supportConstraintSet P hU ω ↔ IsSupportConstraint P hU ω i := by
  simp [supportConstraintSet]

/-- The number of support constraints $s^*(\omega)$ of sample `ω : Fin m → Δ`. -/
noncomputable def supportConstraintCount {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) : ℕ :=
  (supportConstraintSet P hU ω).card

/-- Explicit unfolding of `supportConstraintCount`. -/
theorem supportConstraintCount_def {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) :
    supportConstraintCount P hU ω = (supportConstraintSet P hU ω).card := by rfl

/-! ### Section 3: Calafiore--Campi Helly Bound on Support Constraints -/

private noncomputable def costLinearMap {d : ℕ} (c : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun v := dotProduct c v
  map_add' u v := dotProduct_add c u v
  map_smul' r v := by simp [dotProduct_smul, smul_eq_mul]

private lemma finrank_ker_costLinearMap {d : ℕ} {c : Fin d → ℝ} (hc : c ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (costLinearMap c)) = d - 1 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d, c j ≠ 0 := by simpa [Function.ne_iff] using hc
  have hsurj : Function.Surjective (costLinearMap c) := fun r ↦
    ⟨Pi.single j₀ (r / c j₀), by
      simp only [costLinearMap, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single,
        mul_div_cancel₀ _ hj₀]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker (costLinearMap c)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hrank
  omega

/-- **Calafiore--Campi Helly Subsample Theorem**: For every finite constraint index set
`S ⊆ Fin m`, there exists a subset `J ⊆ S` of cardinality at most `d` whose unique subsample
minimizer coincides with that of `S`. -/
theorem exists_subsample_card_le_minimizer_eq {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) (S : Finset (Fin m)) :
    ∃ J ⊆ S, J.card ≤ d ∧ subsampleMinimizer P hU ω J = subsampleMinimizer P hU ω S := by
  classical
  let xStar := subsampleMinimizer P hU ω S
  let Bad : Finset (Finset (Fin m)) :=
    S.powerset.filter fun J ↦ subsampleMinimizer P hU ω J ≠ xStar
  by_cases hBad : Bad.Nonempty
  · have hlt : ∀ J ∈ Bad, dotProduct P.cost (subsampleMinimizer P hU ω J) <
        dotProduct P.cost xStar := fun J hJ ↦ by
      have hJ_mem := Finset.mem_filter.mp hJ
      have hJ_sub : J ⊆ S := Finset.mem_powerset.mp hJ_mem.1
      exact lt_of_le_of_ne (dotProduct_subsampleMinimizer_mono P hU ω hJ_sub) fun heq ↦
        hJ_mem.2 ((dotProduct_subsampleMinimizer_eq_iff_of_subset P hU ω hJ_sub).mp heq)
    rcases hBad with ⟨J₀, hJ₀⟩
    have hBad_ne : Bad.Nonempty := ⟨J₀, hJ₀⟩
    have hlt₀ := hlt J₀ hJ₀
    have hcost_ne : P.cost ≠ 0 := fun hc ↦ by simp [hc] at hlt₀
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d, P.cost j ≠ 0 := by simpa [Function.ne_iff] using hcost_ne
    have hd_pos : 1 ≤ d := Nat.succ_le_of_lt j₀.pos
    let gap : ℝ := Bad.inf' hBad_ne
      (fun J ↦ dotProduct P.cost xStar - dotProduct P.cost (subsampleMinimizer P hU ω J))
    have hgap_pos : 0 < gap := (Finset.lt_inf'_iff _).mpr fun J hJ ↦ by linarith [hlt J hJ]
    let ε : ℝ := gap / 2
    have hε_pos : 0 < ε := half_pos hgap_pos
    let target : ℝ := dotProduct P.cost xStar - ε
    let z₀ : Fin d → ℝ := Pi.single j₀ (target / P.cost j₀)
    have hz₀ : dotProduct P.cost z₀ = target := by
      simp only [z₀, dotProduct_single, mul_div_cancel₀ _ hj₀]
    let L := costLinearMap P.cost
    let F : Fin m → Set (LinearMap.ker L) :=
      fun i ↦ {v | z₀ + v.1 ∈ P.domain ∧ P.constraint (z₀ + v.1) (ω i) ≤ 0}
    have hF_conv : ∀ i ∈ S, Convex ℝ (F i) := by
      intro i _ u hu v hv a b ha hb hab
      have hcomb : z₀ + (a • u + b • v).1 = a • (z₀ + u.1) + b • (z₀ + v.1) := by
        ext j
        simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        linear_combination -(z₀ j) * hab
      refine ⟨hcomb ▸ P.domain_convex hu.1 hv.1 ha hb hab, ?_⟩
      rw [hcomb]
      have hle : a * P.constraint (z₀ + u.1) (ω i) + b * P.constraint (z₀ + v.1) (ω i) ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu.2)
          (mul_nonpos_of_nonneg_of_nonpos hb hv.2)
      simpa [smul_eq_mul] using ((P.constraint_convex (ω i)).2 hu.1 hv.1 ha hb hab).trans hle
    have hinter_empty : ¬ (⋂ i ∈ S, F i).Nonempty := by
      rintro ⟨v, hv⟩
      have hcost_zv : dotProduct P.cost (z₀ + v.1) = target := by
        rw [dotProduct_add, hz₀, show dotProduct P.cost v.1 = 0 from v.2, add_zero]
      by_cases hS_empty : S = ∅
      · subst hS_empty
        have hBad_empty : Bad = ∅ := by
          ext J; simp only [Bad, Finset.powerset_empty, Finset.mem_filter, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]; rintro rfl hne; exact hne rfl
        rw [hBad_empty] at hJ₀; exact Finset.notMem_empty _ hJ₀
      · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
        have hv_feas : z₀ + v.1 ∈ subsampleFeasibleSet P ω S :=
          ⟨(Set.mem_iInter₂.mp hv i₀ hi₀).1, fun i hi ↦ (Set.mem_iInter₂.mp hv i hi).2⟩
        linarith [((isUniqueSubsampleMinimizer_iff P ω S xStar).mp
          (subsampleMinimizer_spec P hU ω S)).2.1 (z₀ + v.1) hv_feas, hcost_zv]
    have hnot_all : ¬ ∀ J ⊆ S,
        J.card ≤ Module.finrank ℝ (LinearMap.ker L) + 1 → (⋂ i ∈ J, F i).Nonempty :=
      fun hall ↦ hinter_empty (Convex.helly_theorem' hF_conv hall)
    push Not at hnot_all
    obtain ⟨J, hJ_sub, hJ_card, hJ_empty⟩ := hnot_all
    have hfinrank : Module.finrank ℝ (LinearMap.ker L) + 1 = d := by
      rw [finrank_ker_costLinearMap hcost_ne]; omega
    rw [hfinrank] at hJ_card
    refine ⟨J, hJ_sub, hJ_card, ?_⟩
    by_contra hJ_ne
    have hJ_bad : J ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ_sub, hJ_ne⟩
    let xJ := subsampleMinimizer P hU ω J
    have hgap_le : gap ≤ dotProduct P.cost xStar - dotProduct P.cost xJ := Finset.inf'_le _ hJ_bad
    have hdenom_pos : 0 < dotProduct P.cost xStar - dotProduct P.cost xJ :=
      lt_of_lt_of_le hgap_pos hgap_le
    let α : ℝ := ε / (dotProduct P.cost xStar - dotProduct P.cost xJ)
    have hα_pos : 0 < α := div_pos hε_pos hdenom_pos
    have hα_lt_one : α < 1 := (div_lt_one hdenom_pos).mpr (by dsimp [ε]; linarith)
    let y : Fin d → ℝ := α • xJ + (1 - α) • xStar
    have hy_feas : y ∈ subsampleFeasibleSet P ω J :=
      convex_subsampleFeasibleSet P ω J (subsampleMinimizer_mem P hU ω J)
        (subsampleFeasibleSet_anti P ω hJ_sub (subsampleMinimizer_mem P hU ω S))
        hα_pos.le (by linarith) (by ring)
    have hy_cost : dotProduct P.cost y = target := by
      dsimp [y, target]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      linarith [div_mul_cancel₀ ε hdenom_pos.ne']
    have hyz_ker : y - z₀ ∈ LinearMap.ker L := by
      change dotProduct P.cost (y - z₀) = 0; rw [dotProduct_sub, hy_cost, hz₀, sub_self]
    have hmem_inter : (⟨y - z₀, hyz_ker⟩ : LinearMap.ker L) ∈ ⋂ i ∈ J, F i := by
      refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      have hsum_eq : z₀ + (y - z₀) = y := add_sub_cancel z₀ y
      exact ⟨by simpa [hsum_eq] using hy_feas.1, by simpa [hsum_eq] using hy_feas.2 i hi⟩
    rw [hJ_empty] at hmem_inter; exact Set.notMem_empty _ hmem_inter
  · refine ⟨∅, Finset.empty_subset S, Nat.zero_le d, ?_⟩
    by_contra hne
    exact hBad ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), hne⟩⟩

/-- If `subsampleMinimizer P hU ω J = scenarioMinimizer P hU ω`, then every support constraint
index must belong to `J`. -/
theorem supportConstraintSet_subset_of_minimizer_eq {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) {J : Finset (Fin m)}
    (hJ : subsampleMinimizer P hU ω J = scenarioMinimizer P hU ω) :
    supportConstraintSet P hU ω ⊆ J := by
  intro i hi
  rw [mem_supportConstraintSet_iff, isSupportConstraint_def] at hi
  by_contra hiJ
  have hsub1 : J ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hiJ, Finset.mem_univ j⟩
  have hsub2 : Finset.univ.erase i ⊆ (Finset.univ : Finset (Fin m)) := Finset.erase_subset _ _
  have hle1 := dotProduct_subsampleMinimizer_mono P hU ω hsub1
  rw [hJ] at hle1
  exact hi ((dotProduct_subsampleMinimizer_eq_iff_of_subset P hU ω hsub2).mp
    (le_antisymm (dotProduct_subsampleMinimizer_mono P hU ω hsub2) hle1))

/-- **Calafiore--Campi Support Bound**: For every scenario sample `ω : Fin m → Δ`, the number of
support constraints is at most the decision dimension `d`. -/
theorem supportConstraintCount_le_dim {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) : supportConstraintCount P hU ω ≤ d := by
  obtain ⟨J, _, hJ_card, hJ_eq⟩ := exists_subsample_card_le_minimizer_eq P hU ω Finset.univ
  exact (Finset.card_le_card (supportConstraintSet_subset_of_minimizer_eq P hU ω hJ_eq)).trans
    hJ_card

/-! ### Section 4: Measurability of Violation Risk, Minimizer, and Support Count -/

/-- Joint measurability of `Function.uncurry P.constraint` on `(Fin d → ℝ) × Δ` via the
Carathéodory theorem (`measurable_uncurry_of_continuous_of_measurable`). -/
theorem measurable_uncurry_constraint {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) : Measurable (Function.uncurry P.constraint) :=
  measurable_uncurry_of_continuous_of_measurable P.constraint_continuous P.constraint_measurable

/-- Measurability of the violation risk `scenarioRisk P ℙ` under any s-finite measure `ℙ`. -/
@[fun_prop]
theorem measurable_scenarioRisk {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (ℙ : Measure Δ) [SFinite ℙ] :
    Measurable (scenarioRisk P ℙ) := by
  have hset : MeasurableSet {p : (Fin d → ℝ) × Δ | 0 < P.constraint p.1 p.2} :=
    measurableSet_lt measurable_const (measurable_uncurry_constraint P)
  have hm : Measurable (fun π : Fin d → ℝ ↦ ℙ {δ : Δ | 0 < P.constraint π δ}) := by
    simpa [Set.preimage] using measurable_measure_prodMk_left (ν := ℙ) hset
  exact hm.ennreal_toReal

private noncomputable def approxBallInf {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (q : ℕ → P.domain) {m : ℕ} (S : Finset (Fin m))
    (z₀ : Fin d → ℝ) (r : ℝ) (ω : Fin m → Δ) : EReal :=
  ⨆ k : ℕ, ⨅ n : ℕ,
    ⨅ (_ : ((q n : Fin d → ℝ) ∈ Metric.closedBall z₀ (r + 1 / (k + 1 : ℝ)))),
      ⨅ (_ : ∀ i ∈ S, P.constraint (q n) (ω i) < 1 / (k + 1 : ℝ)),
        ((dotProduct P.cost (q n) : ℝ) : EReal)

private lemma measurable_approxBallInf {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (q : ℕ → P.domain) {m : ℕ} (S : Finset (Fin m))
    (z₀ : Fin d → ℝ) (r : ℝ) : Measurable (approxBallInf P q S z₀ r) := by
  classical
  refine .iSup fun k ↦ .iInf fun n ↦ .iInf_Prop _ ?_
  have hmeas_set : MeasurableSet
      {ω : Fin m → Δ | ∀ i ∈ S, P.constraint (q n) (ω i) < 1 / (k + 1 : ℝ)} := by
    have heq : {ω : Fin m → Δ | ∀ i ∈ S, P.constraint (q n) (ω i) < 1 / (k + 1 : ℝ)} =
        ⋂ i ∈ S, {ω : Fin m → Δ | P.constraint (q n) (ω i) < 1 / (k + 1 : ℝ)} := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.biInter S.countable_toSet fun i _ ↦
      measurableSet_lt ((P.constraint_measurable (q n)).comp (measurable_pi_apply i))
        measurable_const
  simp_rw [ciInf_eq_ite]
  exact Measurable.ite hmeas_set measurable_const measurable_const

private lemma approxBallInf_eq_sInf {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) {q : ℕ → P.domain} (hq : DenseRange q) {m : ℕ}
    (S : Finset (Fin m)) (z₀ : Fin d → ℝ) (r : ℝ) (ω : Fin m → Δ) :
    approxBallInf P q S z₀ r ω =
      sInf ((fun π : Fin d → ℝ ↦ ((dotProduct P.cost π : ℝ) : EReal)) ''
        (subsampleFeasibleSet P ω S ∩ Metric.closedBall z₀ r)) := by
  let valE : (Fin d → ℝ) → EReal := fun π ↦ ((dotProduct P.cost π : ℝ) : EReal)
  let term : ℕ → EReal := fun k ↦
    ⨅ n : ℕ, ⨅ (_ : ((q n : Fin d → ℝ) ∈ Metric.closedBall z₀ (r + 1 / (k + 1 : ℝ)))),
      ⨅ (_ : ∀ i ∈ S, P.constraint (q n) (ω i) < 1 / (k + 1 : ℝ)), valE (q n)
  have hcont_cost : Continuous (fun y : Fin d → ℝ ↦ dotProduct P.cost y) := by
    unfold dotProduct; fun_prop
  apply le_antisymm
  · refine iSup_le fun k ↦ le_sInf ?_
    rintro _ ⟨π, ⟨hπ_feas, hπ_ball⟩, rfl⟩
    have hε_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    refine le_of_forall_gt fun c hc ↦ ?_
    cases c with
    | bot => exact absurd hc not_lt_bot
    | top =>
      have hopen : IsOpen (Subtype.val ⁻¹' (Metric.ball π (1 / (k + 1 : ℝ)) ∩
          ⋂ i ∈ S, {y : Fin d → ℝ | P.constraint y (ω i) < 1 / (k + 1 : ℝ)}) : Set P.domain) :=
        (Metric.isOpen_ball.inter (isOpen_biInter_finset fun i _ ↦
          isOpen_lt (P.constraint_continuous (ω i)) continuous_const)).preimage
            continuous_subtype_val
      obtain ⟨n, hn⟩ := hq.exists_mem_open hopen ⟨⟨π, hπ_feas.1⟩, Metric.mem_ball_self hε_pos,
        Set.mem_iInter₂.mpr fun i hi ↦ (hπ_feas.2 i hi).trans_lt hε_pos⟩
      have hqn_ball : (q n : Fin d → ℝ) ∈ Metric.closedBall z₀ (r + 1 / (k + 1 : ℝ)) := by
        rw [Metric.mem_closedBall] at hπ_ball ⊢
        have hd : dist (q n : Fin d → ℝ) π < 1 / (k + 1 : ℝ) := hn.1
        linarith [dist_triangle (q n : Fin d → ℝ) π z₀]
      have hle_term : term k ≤ valE (q n) :=
        (iInf_le _ n).trans <| (iInf_le _ hqn_ball).trans
          (iInf_le _ fun i hi ↦ Set.mem_iInter₂.mp hn.2 i hi)
      exact lt_of_le_of_lt hle_term (EReal.coe_lt_top _)
    | coe c₀ =>
      have hc₀ : dotProduct P.cost π < c₀ := EReal.coe_lt_coe_iff.mp hc
      have hopen : IsOpen (Subtype.val ⁻¹' (Metric.ball π (1 / (k + 1 : ℝ)) ∩
          ({y : Fin d → ℝ | dotProduct P.cost y < c₀} ∩
            ⋂ i ∈ S, {y : Fin d → ℝ | P.constraint y (ω i) < 1 / (k + 1 : ℝ)})) :
          Set P.domain) :=
        (Metric.isOpen_ball.inter ((isOpen_lt hcont_cost continuous_const).inter
          (isOpen_biInter_finset fun i _ ↦
            isOpen_lt (P.constraint_continuous (ω i)) continuous_const))).preimage
              continuous_subtype_val
      obtain ⟨n, hn⟩ := hq.exists_mem_open hopen ⟨⟨π, hπ_feas.1⟩, Metric.mem_ball_self hε_pos,
        hc₀, Set.mem_iInter₂.mpr fun i hi ↦ (hπ_feas.2 i hi).trans_lt hε_pos⟩
      have hqn_ball : (q n : Fin d → ℝ) ∈ Metric.closedBall z₀ (r + 1 / (k + 1 : ℝ)) := by
        rw [Metric.mem_closedBall] at hπ_ball ⊢
        have hd : dist (q n : Fin d → ℝ) π < 1 / (k + 1 : ℝ) := hn.1
        linarith [dist_triangle (q n : Fin d → ℝ) π z₀]
      have hle_term : term k ≤ valE (q n) :=
        (iInf_le _ n).trans <| (iInf_le _ hqn_ball).trans
          (iInf_le _ fun i hi ↦ Set.mem_iInter₂.mp hn.2.2 i hi)
      exact lt_of_le_of_lt hle_term (EReal.coe_lt_coe_iff.mpr hn.2.1)
  · by_contra! hlt
    set rhs := sInf (valE '' (subsampleFeasibleSet P ω S ∩ Metric.closedBall z₀ r))
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y ∈ Metric.closedBall z₀ (r + 1), M ≤ dotProduct P.cost y := by
      by_cases hne : (Metric.closedBall z₀ (r + 1)).Nonempty
      · obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall z₀ (r + 1)).exists_isMinOn hne
          hcont_cost.continuousOn
        exact ⟨dotProduct P.cost y₀, fun y hy ↦ hy₀ hy⟩
      · exact ⟨0, fun y hy ↦ False.elim (hne ⟨y, hy⟩)⟩
    have hlhs_ge : ((M - 1 : ℝ) : EReal) < approxBallInf P q S z₀ r ω := by
      have h0_ge : ((M : ℝ) : EReal) ≤ term 0 :=
        le_iInf fun n ↦ le_iInf fun hball ↦ le_iInf fun _ ↦
          EReal.coe_le_coe_iff.mpr (hM (q n) (by simpa using hball))
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith))
        (h0_ge.trans (le_iSup term 0))
    obtain ⟨c, hlhs_lt_c, hc_lt_rhs⟩ :
        ∃ c : ℝ, approxBallInf P q S z₀ r ω < (c : EReal) ∧ (c : EReal) < rhs := by
      cases hrhs : rhs with
      | bot => rw [hrhs] at hlt; exact absurd hlt not_lt_bot
      | top =>
        cases hlhs : approxBallInf P q S z₀ r ω with
        | bot => rw [hlhs] at hlhs_ge; exact absurd hlhs_ge not_lt_bot
        | top => rw [hlhs, hrhs] at hlt; exact absurd hlt (lt_irrefl _)
        | coe a => exact ⟨a + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
      | coe b =>
        cases hlhs : approxBallInf P q S z₀ r ω with
        | bot => rw [hlhs] at hlhs_ge; exact absurd hlhs_ge not_lt_bot
        | top => rw [hlhs, hrhs] at hlt; exact absurd hlt not_top_lt
        | coe a =>
          rw [hlhs, hrhs, EReal.coe_lt_coe_iff] at hlt
          exact ⟨(a + b) / 2, EReal.coe_lt_coe_iff.mpr (by linarith),
            EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    have hex_n : ∀ k : ℕ, ∃ n : ℕ,
        (q n : Fin d → ℝ) ∈ Metric.closedBall z₀ (r + 1 / (k + 1 : ℝ)) ∧
          (∀ i ∈ S, P.constraint (q n) (ω i) < 1 / (k + 1 : ℝ)) ∧
          dotProduct P.cost (q n) < c := fun k ↦ by
      have hk : term k < (c : EReal) := lt_of_le_of_lt (le_iSup term k) hlhs_lt_c
      by_contra! hall
      exact (not_le_of_gt hk) <| le_iInf fun n ↦ le_iInf fun hball ↦ le_iInf fun hcon ↦
        EReal.coe_le_coe_iff.mpr (hall n hball hcon)
    choose idx hidx_ball hidx_con hidx_cost using hex_n
    have hseq_in_big : ∀ k : ℕ, (q (idx k) : Fin d → ℝ) ∈ Metric.closedBall z₀ (r + 1) := fun k ↦ by
      have hb := Metric.mem_closedBall.mp (hidx_ball k)
      have hle : 1 / (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact Metric.mem_closedBall.mpr (by linarith)
    obtain ⟨xLim, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall z₀ (r + 1)).isSeqCompact hseq_in_big
    have hxLim_dom : xLim ∈ P.domain :=
      P.domain_closed.mem_of_tendsto hφ_lim (Filter.Eventually.of_forall fun k ↦ (q (idx (φ k))).2)
    have htend_inv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hxLim_ball : xLim ∈ Metric.closedBall z₀ r := by
      rw [Metric.mem_closedBall]
      have hlim_r : Filter.Tendsto (fun k : ℕ ↦ r + 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds r) := by
        simpa using tendsto_const_nhds.add htend_inv
      exact le_of_tendsto_of_tendsto (Filter.Tendsto.dist hφ_lim tendsto_const_nhds) hlim_r
        (Filter.Eventually.of_forall fun k ↦ Metric.mem_closedBall.mp (hidx_ball (φ k)))
    have hxLim_feas : xLim ∈ subsampleFeasibleSet P ω S :=
      ⟨hxLim_dom, fun i hi ↦ le_of_tendsto_of_tendsto
        ((P.constraint_continuous (ω i)).tendsto xLim |>.comp hφ_lim)
        htend_inv (Filter.Eventually.of_forall fun k ↦ (hidx_con (φ k) i hi).le)⟩
    have hxLim_cost : dotProduct P.cost xLim ≤ c :=
      le_of_tendsto (hcont_cost.tendsto xLim |>.comp hφ_lim)
        (Filter.Eventually.of_forall fun k ↦ (hidx_cost (φ k)).le)
    have hrhs_le_xLim : rhs ≤ valE xLim := sInf_le ⟨xLim, ⟨hxLim_feas, hxLim_ball⟩, rfl⟩
    exact (not_le_of_gt hc_lt_rhs) (hrhs_le_xLim.trans (EReal.coe_le_coe_iff.mpr hxLim_cost))

/-- **Campi--Garatti Measurability Theorem**: For every finite constraint index set `S ⊆ Fin m`,
the unique subsample minimizer `ω ↦ subsampleMinimizer P hU ω S` is measurable. -/
@[fun_prop]
theorem measurable_subsampleMinimizer {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) (m : ℕ)
    (S : Finset (Fin m)) :
    Measurable (fun ω : Fin m → Δ ↦ subsampleMinimizer P hU ω S) := by
  have hdom_ne : Nonempty P.domain := ⟨⟨subsampleMinimizer P hU Fin.elim0 ∅,
    (subsampleMinimizer_mem P hU Fin.elim0 ∅).1⟩⟩
  let q : ℕ → P.domain := TopologicalSpace.denseSeq P.domain
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq P.domain
  have hclosedBall_meas : ∀ (z₀ : Fin d → ℝ) (r : ℝ),
      MeasurableSet {ω : Fin m → Δ | subsampleMinimizer P hU ω S ∈ Metric.closedBall z₀ r} := by
    intro z₀ r
    let φBall : (Fin m → Δ) → EReal := approxBallInf P q S z₀ r
    let φGlobal : (Fin m → Δ) → EReal := fun ω ↦ ⨅ R : ℕ, approxBallInf P q S 0 R ω
    have hset_eq : {ω : Fin m → Δ | subsampleMinimizer P hU ω S ∈ Metric.closedBall z₀ r} =
        {ω : Fin m → Δ | φBall ω ≤ φGlobal ω} := by
      ext ω
      let xStar := subsampleMinimizer P hU ω S
      have hxStar_feas : xStar ∈ subsampleFeasibleSet P ω S := subsampleMinimizer_mem P hU ω S
      have hglob_eq : φGlobal ω = ((dotProduct P.cost xStar : ℝ) : EReal) := by
        apply le_antisymm
        · obtain ⟨R, hR⟩ := exists_nat_ge ‖xStar‖
          have hx_R : xStar ∈ Metric.closedBall (0 : Fin d → ℝ) R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR
          exact (iInf_le _ R).trans <| by
            rw [approxBallInf_eq_sInf P hq S 0 R ω]
            exact sInf_le ⟨xStar, ⟨hxStar_feas, hx_R⟩, rfl⟩
        · refine le_iInf fun R ↦ ?_
          rw [approxBallInf_eq_sInf P hq S 0 R ω]
          refine le_sInf ?_
          rintro _ ⟨π, ⟨hπ_feas, _⟩, rfl⟩
          exact EReal.coe_le_coe_iff.mpr <|
            ((isUniqueSubsampleMinimizer_iff P ω S xStar).mp
              (subsampleMinimizer_spec P hU ω S)).2.1 π hπ_feas
      simp only [Set.mem_ofPred_eq, φBall, hglob_eq, approxBallInf_eq_sInf P hq S z₀ r ω]
      refine ⟨fun hx_ball ↦ sInf_le ⟨xStar, ⟨hxStar_feas, hx_ball⟩, rfl⟩, fun hle ↦ ?_⟩
      by_contra hx_not_ball
      set Kset := subsampleFeasibleSet P ω S ∩ Metric.closedBall z₀ r
      rcases Kset.eq_empty_or_nonempty with hK_empty | hK_ne
      · rw [hK_empty, Set.image_empty, sInf_empty] at hle
        exact (not_le_of_gt (EReal.coe_lt_top _)) hle
      · have hK_compact : IsCompact Kset :=
          (isCompact_closedBall z₀ r).inter_left (isClosed_subsampleFeasibleSet P ω S)
        have hcont_cost : Continuous (fun y : Fin d → ℝ ↦ dotProduct P.cost y) := by
          unfold dotProduct; fun_prop
        obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont_cost.continuousOn
        have hy₀_ne : y₀ ≠ xStar := fun heq ↦
          hx_not_ball (by simpa [xStar, ← heq] using hy₀_mem.2)
        have hstrict := (subsampleMinimizer_spec P hU ω S).2 y₀ hy₀_mem.1 hy₀_ne
        have hsInf_ge : ((dotProduct P.cost y₀ : ℝ) : EReal) ≤
            sInf ((fun π : Fin d → ℝ ↦ ((dotProduct P.cost π : ℝ) : EReal)) '' Kset) := by
          refine le_sInf ?_; rintro _ ⟨π, hπ_mem, rfl⟩
          exact EReal.coe_le_coe_iff.mpr (hy₀_min hπ_mem)
        exact (not_le_of_gt hstrict) (EReal.coe_le_coe_iff.mp (hsInf_ge.trans hle))
    rw [hset_eq]
    exact measurableSet_le (measurable_approxBallInf P q S z₀ r)
      (.iInf fun R ↦ measurable_approxBallInf P q S 0 R)
  have hopenBall_meas : ∀ (z₀ : Fin d → ℝ) (r : ℝ),
      MeasurableSet {ω : Fin m → Δ | subsampleMinimizer P hU ω S ∈ Metric.ball z₀ r} := by
    intro z₀ r
    have hball_eq : Metric.ball z₀ r =
        ⋃ k : ℕ, Metric.closedBall z₀ (r - 1 / (k + 1 : ℝ)) := by
      ext y
      simp only [Metric.mem_ball, Set.mem_iUnion, Metric.mem_closedBall]
      refine ⟨fun hy ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r - dist y z₀))
        have hpos : 0 < r - dist y z₀ := sub_pos.mpr hy
        have hk' : 1 / (k + 1 : ℝ) < r - dist y z₀ :=
          (div_lt_iff₀ (by positivity)).mpr <| by
            linarith [(div_lt_iff₀ hpos).mp (show 1 / (r - dist y z₀) < (k + 1 : ℝ) by linarith)]
        exact ⟨k, by linarith⟩
      · linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]
    have hpre : {ω : Fin m → Δ | subsampleMinimizer P hU ω S ∈ Metric.ball z₀ r} =
        ⋃ k : ℕ, {ω : Fin m → Δ |
          subsampleMinimizer P hU ω S ∈ Metric.closedBall z₀ (r - 1 / (k + 1 : ℝ))} := by
      ext ω; simp [hball_eq]
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦ hclosedBall_meas z₀ (r - 1 / (k + 1 : ℝ))
  intro U hU_meas
  rw [BorelSpace.measurable_eq (α := Fin d → ℝ)] at hU_meas
  refine MeasurableSpace.induction_on_inter (C := fun s _ ↦
      MeasurableSet ((fun ω : Fin m → Δ ↦ subsampleMinimizer P hU ω S) ⁻¹' s))
    rfl isPiSystem_isOpen MeasurableSet.empty (fun V hV_open ↦ ?_)
    (fun V _ hV ↦ hV.compl)
    (fun f _ _ hf ↦ by rw [Set.preimage_iUnion]; exact MeasurableSet.iUnion hf) U hU_meas
  let D : Set (Fin d → ℝ) := Set.range (TopologicalSpace.denseSeq (Fin d → ℝ))
  let Qpos : Set ℚ := {q : ℚ | 0 < q}
  have hV_eq : V = ⋃ z ∈ D, ⋃ q ∈ Qpos,
      ⋃ (_ : Metric.ball z (q : ℝ) ⊆ V), Metric.ball z (q : ℝ) := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hy ↦ ?_, fun ⟨z, _, q, _, hsub, hy⟩ ↦ hsub hy⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hV_open y hy
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (half_pos hε_pos)
    obtain ⟨n, hz_ball⟩ := (TopologicalSpace.denseRange_denseSeq (Fin d → ℝ)).exists_mem_open
      Metric.isOpen_ball ⟨y, Metric.mem_ball_self hq_pos⟩
    refine ⟨_, ⟨n, rfl⟩, q, Rat.cast_pos.mp hq_pos, fun w hw ↦ hε_sub ?_, ?_⟩
    · rw [Metric.mem_ball] at hw hz_ball ⊢
      linarith [dist_triangle w (TopologicalSpace.denseSeq (Fin d → ℝ) n) y]
    · rwa [Metric.mem_ball, dist_comm]
  rw [hV_eq]
  simp only [Set.preimage_iUnion]
  exact MeasurableSet.biUnion (Set.countable_range _) fun z _ ↦
    MeasurableSet.biUnion (Set.to_countable _) fun q _ ↦
      MeasurableSet.iUnion fun _ ↦ hopenBall_meas z (q : ℝ)

/-- Measurability of the full-sample scenario minimizer `ω ↦ scenarioMinimizer P hU ω`. -/
@[fun_prop]
theorem measurable_scenarioMinimizer {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) (m : ℕ) :
    Measurable (fun ω : Fin m → Δ ↦ scenarioMinimizer P hU ω) :=
  measurable_subsampleMinimizer P hU m Finset.univ

/-- Measurability of the support constraint event `{ω | IsSupportConstraint P hU ω i}`. -/
theorem measurableSet_isSupportConstraint {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) (m : ℕ)
    (i : Fin m) :
    MeasurableSet {ω : Fin m → Δ | IsSupportConstraint P hU ω i} := by
  have heq : {ω : Fin m → Δ | IsSupportConstraint P hU ω i} =
      {ω : Fin m → Δ |
        0 < P.constraint (subsampleMinimizer P hU ω (Finset.univ.erase i)) (ω i)} := by
    ext ω; exact isSupportConstraint_iff_pos P hU ω i
  rw [heq]
  exact measurableSet_lt measurable_const <| (measurable_uncurry_constraint P).comp
    ((measurable_subsampleMinimizer P hU m (Finset.univ.erase i)).prodMk (measurable_pi_apply i))

/-- Measurability of the support constraint set `ω ↦ supportConstraintSet P hU ω`. -/
@[fun_prop]
theorem measurable_supportConstraintSet {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) (m : ℕ) :
    Measurable (fun ω : Fin m → Δ ↦ supportConstraintSet P hU ω) := by
  refine measurable_to_countable' fun I ↦ ?_
  have heq : ((fun ω : Fin m → Δ ↦ supportConstraintSet P hU ω) ⁻¹' {I}) =
      (⋂ i ∈ I, {ω : Fin m → Δ | IsSupportConstraint P hU ω i}) ∩
        (⋂ i ∈ Iᶜ, ({ω : Fin m → Δ | IsSupportConstraint P hU ω i})ᶜ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff,
      mem_supportConstraintSet_iff, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi ↦ mt (h i).mp hi⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨fun hi ↦ by_contra fun hn ↦ h2 i hn hi, fun hi ↦ h1 i hi⟩⟩
  rw [heq]
  exact (MeasurableSet.biInter I.countable_toSet fun i _ ↦
    measurableSet_isSupportConstraint P hU m i).inter
    (MeasurableSet.biInter Iᶜ.countable_toSet fun i _ ↦
      (measurableSet_isSupportConstraint P hU m i).compl)

/-- Measurability of the support constraint count `ω ↦ supportConstraintCount P hU ω`. -/
@[fun_prop]
theorem measurable_supportConstraintCount {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) (m : ℕ) :
    Measurable (fun ω : Fin m → Δ ↦ supportConstraintCount P hU ω) :=
  (measurable_of_countable (f := Finset.card)).comp (measurable_supportConstraintSet P hU m)


end Papers.arxiv_2109_08706
