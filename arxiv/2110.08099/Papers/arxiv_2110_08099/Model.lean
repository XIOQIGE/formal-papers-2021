module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v2, 2021-11-30), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Topological Cucker–Smale Model and Weak Formulation

This module formalizes the foundational objects and weak formulation of the topological
Cucker–Smale kinetic model and its $N$-agent particle system from Benedetto–Caglioti–Rossi
(arXiv:2110.08099v2, Section 1):

1. **Spatial marginal (`spatialMarginal`)**: the pushforward $S f := (\mathrm{fst})_* f$ of a
   phase-space measure on $E \times F$ onto the spatial factor $E$.
2. **Normalized rank counter (`rankMass`)**: $M[\rho](x, r) := \rho(\overline{B}_r(x))$,
   together with range bounds in $[0, 1]$, monotonicity in $r$, and exact evaluation on empirical
   measures.
3. **Topological communication weights and interaction field (`topCommWeight`,
   `topCuckerSmaleField`)**: the rank-based weight $p(x, y) = K(M[\rho](x, \mathrm{dist}(x, y)))$
   and interaction velocity field $W[\rho, f](x, v)$, matching the discrete agent system on
   empirical measures and satisfying the compact velocity support bound.
4. **Characteristic flow and weak formulation (`IsTopFlowSolution`, `IsTopFlowSolutionAE`,
   `IsWeakTopCuckerSmaleSol`)**: the Lagrangian pushforward weak formulation, equivalence with
   measure pushforward on Borel Polish spaces, and verification that pairwise-distinct empirical
   agent trajectories form a weak solution.
5. **Bounded-density predicate (`HasBoundedDensity`)**: absolute continuity with $L^\infty$
   Radon–Nikodym bound, monotonicity in the bound, and marginal density estimate
   $\|S f\|_\infty \le |B_{R_v}| \|f\|_\infty$.
6. **Standing kernel assumptions (`StandingKernelAssumptions`)**: positivity, monotonicity,
   Lipschitz continuity, and normalization $\int_0^1 K(z)\,dz = \gamma$ of the communication
   weight $K$ on $[0, 1]$.

## Main declarations

* Spatial marginal (`spatialMarginal`): `spatialMarginal_def`,
  `isProbabilityMeasure_spatialMarginal`, `spatialMarginal_apply`,
  `spatialMarginal_empiricalMeasureOfFintype`, `spatialMarginal_compl_closedBall_eq_zero`,
  `spatialMarginal_compl_closedBall_univ_eq_zero`.
* Normalized rank counter (`rankMass`): `rankMass_def`, `rankMass_nonneg`, `rankMass_le_one`,
  `rankMass_mono`, `rankMass_mem_Icc`, `rankMass_empiricalMeasureOfFintype`.
* Communication weights & interaction field (`topCommWeight`, `topCuckerSmaleField`):
  `topCommWeight_def`, `topCuckerSmaleField_def`, `topCuckerSmaleField_empirical_apply`,
  `topCuckerSmaleField_empirical`, `norm_topCuckerSmaleField_le`.
* Characteristic flow & weak formulation (`IsTopFlowSolution`, `IsTopFlowSolutionAE`,
  `IsWeakTopCuckerSmaleSol`): `isTopFlowSolution_iff`, `isTopFlowSolutionAE_iff`,
  `isWeakTopCuckerSmaleSol_iff`, `isWeakTopCuckerSmaleSol_of_isTopFlowSolution`,
  `isWeakTopCuckerSmaleSol_iff_map`, `empirical_isWeakTopCuckerSmaleSol_of_hasDerivAt`.
* Bounded density (`HasBoundedDensity`): `hasBoundedDensity_def`, `hasBoundedDensity_iff`,
  `hasBoundedDensity_mono`, `HasBoundedDensity.measure_le`,
  `hasBoundedDensity_spatialMarginal_of_ne_top`, `hasBoundedDensity_spatialMarginal`.
* Standing kernel assumptions (`StandingKernelAssumptions`):
  `standingKernelAssumptions_iff`, `StandingKernelAssumptions.pos`,
  `StandingKernelAssumptions.nonneg`, `StandingKernelAssumptions.le_zero`,
  `StandingKernelAssumptions.gamma_pos`.

## Source correspondence

* Section 1 (``, ``, ``, ``,
  ``, ``, ``, ``):
  `Papers.arxiv_2110_08099.spatialMarginal`, `Papers.arxiv_2110_08099.rankMass`,
  `Papers.arxiv_2110_08099.topCommWeight`, `Papers.arxiv_2110_08099.topCuckerSmaleField`,
  `Papers.arxiv_2110_08099.topCuckerSmaleField_empirical`,
  `Papers.arxiv_2110_08099.IsTopFlowSolution`, `Papers.arxiv_2110_08099.IsTopFlowSolutionAE`,
  `Papers.arxiv_2110_08099.IsWeakTopCuckerSmaleSol`,
  `Papers.arxiv_2110_08099.empirical_isWeakTopCuckerSmaleSol_of_hasDerivAt`,
  `Papers.arxiv_2110_08099.StandingKernelAssumptions`.
* Section 4 (Lemma 4.2 compact bound): `Papers.arxiv_2110_08099.norm_topCuckerSmaleField_le`.
* Section 5 (spatial marginal $L^\infty$ estimate):
  `Papers.arxiv_2110_08099.hasBoundedDensity_spatialMarginal`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal BoundedContinuousFunction NNReal

namespace Papers.arxiv_2110_08099

section SpatialMarginal

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- The spatial marginal $S f := (\mathrm{fst})_* f$ of a phase-space measure `f` on `E × F`. -/
@[expose]
def spatialMarginal (f : Measure (E × F)) : Measure E :=
  f.map Prod.fst

/-- Defining equation for `spatialMarginal`. -/
theorem spatialMarginal_def (f : Measure (E × F)) : spatialMarginal f = f.map Prod.fst := rfl

/-- The spatial marginal of a probability measure is a probability measure. -/
scoped instance isProbabilityMeasure_spatialMarginal (f : Measure (E × F))
    [IsProbabilityMeasure f] :
    IsProbabilityMeasure (spatialMarginal f) := by
  rw [spatialMarginal_def]
  infer_instance

@[simp]
theorem spatialMarginal_apply (f : Measure (E × F)) {s : Set E} (hs : MeasurableSet s) :
    spatialMarginal f s = f (Prod.fst ⁻¹' s) :=
  Measure.map_apply measurable_fst hs

/-- The spatial marginal of an empirical measure of pairs `z k` is the empirical measure of
their spatial projections `(z k).1`. -/
theorem spatialMarginal_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ]
    (z : κ → E × F) :
    spatialMarginal (TauCeti.Probability.empiricalMeasureOfFintype z : Measure (E × F)) =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun k ↦ (z k).1) : Measure E) := by
  rw [spatialMarginal_def, ← ProbabilityMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalMeasureOfFintype measurable_fst]
  rfl

/-- If `f` gives zero measure to `(s ×ˢ t)ᶜ` for a measurable set `s`, then `spatialMarginal f`
gives zero measure to `sᶜ`. -/
theorem spatialMarginal_compl_eq_zero_of_prod {f : Measure (E × F)} {s : Set E} {t : Set F}
    (hs : MeasurableSet s) (hf : f (s ×ˢ t)ᶜ = 0) : spatialMarginal f sᶜ = 0 := by
  rw [spatialMarginal_apply f hs.compl]
  refine measure_mono_null (fun p hp ↦ ?_) hf
  simp only [mem_compl_iff, mem_prod, mem_preimage] at hp ⊢
  exact fun h ↦ hp h.1

/-- If `f` gives zero measure to `(closedBall 0 Rx ×ˢ closedBall 0 Rv)ᶜ`, then
`spatialMarginal f` gives zero measure to `(closedBall 0 Rx)ᶜ`. -/
theorem spatialMarginal_compl_closedBall_eq_zero [PseudoMetricSpace E] [Zero E]
    [OpensMeasurableSpace E] [PseudoMetricSpace F] [Zero F] {f : Measure (E × F)} {Rx Rv : ℝ}
    (hf : f (Metric.closedBall (0 : E) Rx ×ˢ Metric.closedBall (0 : F) Rv)ᶜ = 0) :
    spatialMarginal f (Metric.closedBall (0 : E) Rx)ᶜ = 0 :=
  spatialMarginal_compl_eq_zero_of_prod Metric.isClosed_closedBall.measurableSet hf

/-- If `f` gives zero measure to `(closedBall 0 Rx ×ˢ Set.univ)ᶜ`, then `spatialMarginal f`
gives zero measure to `(closedBall 0 Rx)ᶜ`. -/
theorem spatialMarginal_compl_closedBall_univ_eq_zero [PseudoMetricSpace E] [Zero E]
    [OpensMeasurableSpace E] {f : Measure (E × F)} {Rx : ℝ}
    (hf : f (Metric.closedBall (0 : E) Rx ×ˢ (univ : Set F))ᶜ = 0) :
    spatialMarginal f (Metric.closedBall (0 : E) Rx)ᶜ = 0 :=
  spatialMarginal_compl_eq_zero_of_prod Metric.isClosed_closedBall.measurableSet hf

end SpatialMarginal

section RankMass

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The normalized rank mass $M[\rho](x, r) := \rho(\overline{B}_r(x))$ of the closed ball of
radius `r` around `x`. -/
@[expose]
def rankMass (ρ : Measure E) (x : E) (r : ℝ) : ℝ := (ρ (Metric.closedBall x r)).toReal

/-- Defining equation for `rankMass`. -/
theorem rankMass_def (ρ : Measure E) (x : E) (r : ℝ) :
    rankMass ρ x r = (ρ (Metric.closedBall x r)).toReal := rfl

/-- `rankMass` is always nonnegative. -/
theorem rankMass_nonneg (ρ : Measure E) (x : E) (r : ℝ) : 0 ≤ rankMass ρ x r :=
  ENNReal.toReal_nonneg

/-- For a probability measure, `rankMass` is at most `1`. -/
theorem rankMass_le_one (ρ : Measure E) [IsProbabilityMeasure ρ] (x : E) (r : ℝ) :
    rankMass ρ x r ≤ 1 := by
  simp [rankMass, ← Measure.real_def]

/-- For a finite measure, `rankMass ρ x r` is monotone in the radius `r`. -/
theorem rankMass_mono (ρ : Measure E) [IsFiniteMeasure ρ] (x : E) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) :
    rankMass ρ x r₁ ≤ rankMass ρ x r₂ :=
  ENNReal.toReal_mono (measure_ne_top ρ _) (measure_mono (Metric.closedBall_subset_closedBall hr))

/-- For a probability measure, `rankMass` takes values in `[0, 1]`. -/
theorem rankMass_mem_Icc (ρ : Measure E) [IsProbabilityMeasure ρ] (x : E) (r : ℝ) :
    rankMass ρ x r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨rankMass_nonneg ρ x r, rankMass_le_one ρ x r⟩

/-- On an empirical measure of `N` particles, `rankMass` counts the normalized number of particles
at distance at most `r` from `x`. -/
theorem rankMass_empiricalMeasureOfFintype [OpensMeasurableSpace E] {N : ℕ} [NeZero N]
    (X : Fin N → E) (x : E) (r : ℝ) :
    rankMass (TauCeti.Probability.empiricalMeasureOfFintype X : Measure E) x r =
      ((Finset.univ.filter fun k : Fin N ↦ dist (X k) x ≤ r).card : ℝ) / N := by
  classical
  rw [rankMass_def, TauCeti.Probability.empiricalMeasureOfFintype_apply
    Metric.isClosed_closedBall.measurableSet]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      (Metric.closedBall x r).indicator (1 : E → ℝ≥0∞) (X i) ≠ ∞ := by
    intro i _
    by_cases h : X i ∈ Metric.closedBall x r <;> simp [h]
  rw [ENNReal.toReal_sum hfin, inv_mul_eq_div]
  congr 1
  have hind : ∀ i : Fin N,
      ((Metric.closedBall x r).indicator (1 : E → ℝ≥0∞) (X i)).toReal =
        if dist (X i) x ≤ r then (1 : ℝ) else 0 := fun i ↦ by
    by_cases h : dist (X i) x ≤ r <;> simp [Metric.mem_closedBall, h]
  simp_rw [hind, Finset.sum_boole]

end RankMass

section InteractionField

/-- The topological communication weight $p(x, y) := K(M[\rho](x, \mathrm{dist}(x, y)))$. -/
@[expose]
def topCommWeight {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (K : ℝ → ℝ) (ρ : Measure E) (x y : E) : ℝ :=
  K (rankMass ρ x (dist x y))

/-- Defining equation for `topCommWeight`. -/
theorem topCommWeight_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (K : ℝ → ℝ) (ρ : Measure E) (x y : E) :
    topCommWeight K ρ x y = K (rankMass ρ x (dist x y)) := rfl

/-- The topological Cucker–Smale alignment field
$W[\rho, f](x, v) := \int K(M[\rho](x, \mathrm{dist}(x, y))) (w - v)\, df(y, w)$. -/
@[expose]
def topCuckerSmaleField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (K : ℝ → ℝ) (ρ : Measure E) (f : Measure (E × E)) (x v : E) : E :=
  ∫ p : E × E, K (rankMass ρ x (dist x p.1)) • (p.2 - v) ∂f

/-- Defining equation for `topCuckerSmaleField`. -/
theorem topCuckerSmaleField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (K : ℝ → ℝ) (ρ : Measure E) (f : Measure (E × E)) (x v : E) :
    topCuckerSmaleField K ρ f x v =
      ∫ p : E × E, K (rankMass ρ x (dist x p.1)) • (p.2 - v) ∂f := rfl

/-- Evaluation of `topCuckerSmaleField` on an empirical measure of `N` particles at an arbitrary
phase-space point `(x, v)`. -/
theorem topCuckerSmaleField_empirical_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {N : ℕ} [NeZero N]
    (K : ℝ → ℝ) (X V : Fin N → E) (x v : E) :
    let μ := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (X j, V j) : Measure (E × E))
    let ρ := spatialMarginal μ
    topCuckerSmaleField K ρ μ x v =
      (N : ℝ)⁻¹ • ∑ j : Fin N, topCommWeight K ρ x (X j) • (V j - v) := by
  intro μ ρ
  dsimp only [μ]
  rw [topCuckerSmaleField_def, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp [Fintype.card_fin, topCommWeight_def, μ, ρ]

/-- On an empirical measure of `N` particles, `topCuckerSmaleField` at `(X i, V i)` reduces to
the finite sum from the microscopic Cucker–Smale dynamics. -/
theorem topCuckerSmaleField_empirical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {N : ℕ} [NeZero N]
    (K : ℝ → ℝ) (X V : Fin N → E) (i : Fin N) :
    let μ := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (X j, V j) : Measure (E × E))
    let ρ := spatialMarginal μ
    topCuckerSmaleField K ρ μ (X i) (V i) =
      (N : ℝ)⁻¹ • ∑ j : Fin N, topCommWeight K ρ (X i) (X j) • (V j - V i) :=
  topCuckerSmaleField_empirical_apply K X V (X i) (V i)

/-- Compact velocity-support bound for the topological Cucker–Smale interaction field. -/
theorem norm_topCuckerSmaleField_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (K : ℝ → ℝ) {ρ : Measure E} [IsProbabilityMeasure ρ]
    {f : Measure (E × E)} [IsProbabilityMeasure f] {Rv C_K : ℝ}
    (hf : f (Set.univ ×ˢ Metric.closedBall (0 : E) Rv)ᶜ = 0)
    (hK : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ K z ∧ K z ≤ C_K) (x v : E) :
    ‖topCuckerSmaleField K ρ f x v‖ ≤ C_K * (Rv + ‖v‖) := by
  rw [topCuckerSmaleField_def]
  have hae : ∀ᵐ p : E × E ∂f,
      ‖K (rankMass ρ x (dist x p.1)) • (p.2 - v)‖ ≤ C_K * (Rv + ‖v‖) := by
    filter_upwards [ae_iff.mpr hf] with p hp
    simp only [Set.mem_prod, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, true_and] at hp
    have hrank := hK (rankMass ρ x (dist x p.1)) (rankMass_mem_Icc ρ x (dist x p.1))
    calc ‖K (rankMass ρ x (dist x p.1)) • (p.2 - v)‖
        = |K (rankMass ρ x (dist x p.1))| * ‖p.2 - v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = K (rankMass ρ x (dist x p.1)) * ‖p.2 - v‖ := by rw [abs_of_nonneg hrank.1]
      _ ≤ C_K * (Rv + ‖v‖) :=
        mul_le_mul hrank.2 ((norm_sub_le p.2 v).trans (add_le_add hp le_rfl))
          (norm_nonneg _) (hrank.1.trans hrank.2)
  simpa using norm_integral_le_of_norm_le_const hae

end InteractionField

section WeakFormulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- A global characteristic flow solving the topological Cucker–Smale ODE for every initial
phase-space point `z ∈ E × E`. -/
@[expose]
def IsTopFlowSolution (K : ℝ → ℝ) (f : ℝ → ProbabilityMeasure (E × E)) (T : ℝ)
    (Φ : ℝ → E × E → E × E) : Prop :=
  (∀ z, Φ 0 z = z) ∧ (∀ z, ContinuousOn (fun t ↦ Φ t z) (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, Measurable (Φ t)) ∧
    (∀ z, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ (Φ s z).1) (Φ t z).2 t ∧
      HasDerivAt (fun s ↦ (Φ s z).2) (topCuckerSmaleField K
        (spatialMarginal (f t : Measure (E × E))) (f t : Measure (E × E)) (Φ t z).1 (Φ t z).2) t)

/-- Unfolding characterization of `IsTopFlowSolution`. -/
theorem isTopFlowSolution_iff (K : ℝ → ℝ) (f : ℝ → ProbabilityMeasure (E × E)) (T : ℝ)
    (Φ : ℝ → E × E → E × E) :
    IsTopFlowSolution K f T Φ ↔
      (∀ z, Φ 0 z = z) ∧ (∀ z, ContinuousOn (fun t ↦ Φ t z) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, Measurable (Φ t)) ∧
      (∀ z, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ (Φ s z).1) (Φ t z).2 t ∧
        HasDerivAt (fun s ↦ (Φ s z).2) (topCuckerSmaleField K
          (spatialMarginal (f t : Measure (E × E)))
          (f t : Measure (E × E)) (Φ t z).1 (Φ t z).2) t) := Iff.rfl

/-- An `f₀`-almost-everywhere characteristic flow solving the topological Cucker–Smale ODE. -/
@[expose]
def IsTopFlowSolutionAE (K : ℝ → ℝ) (f₀ : ProbabilityMeasure (E × E))
    (f : ℝ → ProbabilityMeasure (E × E)) (T : ℝ) (Φ : ℝ → E × E → E × E) : Prop :=
  (∀ t ∈ Icc 0 T, Measurable (Φ t)) ∧
    ∀ᵐ z ∂(f₀ : Measure (E × E)), Φ 0 z = z ∧ ContinuousOn (fun t ↦ Φ t z) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ (Φ s z).1) (Φ t z).2 t ∧
        HasDerivAt (fun s ↦ (Φ s z).2) (topCuckerSmaleField K
          (spatialMarginal (f t : Measure (E × E)))
          (f t : Measure (E × E)) (Φ t z).1 (Φ t z).2) t

/-- Unfolding characterization of `IsTopFlowSolutionAE`. -/
theorem isTopFlowSolutionAE_iff (K : ℝ → ℝ) (f₀ : ProbabilityMeasure (E × E))
    (f : ℝ → ProbabilityMeasure (E × E)) (T : ℝ) (Φ : ℝ → E × E → E × E) :
    IsTopFlowSolutionAE K f₀ f T Φ ↔
      (∀ t ∈ Icc 0 T, Measurable (Φ t)) ∧
      ∀ᵐ z ∂(f₀ : Measure (E × E)), Φ 0 z = z ∧ ContinuousOn (fun t ↦ Φ t z) (Icc 0 T) ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ (Φ s z).1) (Φ t z).2 t ∧
          HasDerivAt (fun s ↦ (Φ s z).2) (topCuckerSmaleField K
            (spatialMarginal (f t : Measure (E × E)))
            (f t : Measure (E × E)) (Φ t z).1 (Φ t z).2) t := Iff.rfl

/-- Every global characteristic flow solution is also an `f₀`-almost-everywhere flow solution. -/
theorem IsTopFlowSolution.isTopFlowSolutionAE {K : ℝ → ℝ} {f₀ : ProbabilityMeasure (E × E)}
    {f : ℝ → ProbabilityMeasure (E × E)} {T : ℝ} {Φ : ℝ → E × E → E × E}
    (hΦ : IsTopFlowSolution K f T Φ) :
    IsTopFlowSolutionAE K f₀ f T Φ :=
  ⟨hΦ.2.2.1, ae_of_all _ fun z ↦ ⟨hΦ.1 z, hΦ.2.1 z, hΦ.2.2.2 z⟩⟩

/-- Weak Lagrangian pushforward formulation of the topological Cucker–Smale equation on `[0, T]`. -/
@[expose]
def IsWeakTopCuckerSmaleSol (K : ℝ → ℝ) (f₀ : ProbabilityMeasure (E × E))
    (f : ℝ → ProbabilityMeasure (E × E)) (T : ℝ) : Prop :=
  f 0 = f₀ ∧ ∃ Φ, IsTopFlowSolutionAE K f₀ f T Φ ∧
    ∀ t ∈ Icc 0 T, ∀ α : (E × E) →ᵇ ℝ,
      ∫ p, α p ∂(f t : Measure (E × E)) = ∫ p, α (Φ t p) ∂(f₀ : Measure (E × E))

/-- Unfolding characterization of `IsWeakTopCuckerSmaleSol`. -/
theorem isWeakTopCuckerSmaleSol_iff (K : ℝ → ℝ) (f₀ : ProbabilityMeasure (E × E))
    (f : ℝ → ProbabilityMeasure (E × E)) (T : ℝ) :
    IsWeakTopCuckerSmaleSol K f₀ f T ↔
      f 0 = f₀ ∧ ∃ Φ, IsTopFlowSolutionAE K f₀ f T Φ ∧
        ∀ t ∈ Icc 0 T, ∀ α : (E × E) →ᵇ ℝ,
          ∫ p, α p ∂(f t : Measure (E × E)) = ∫ p, α (Φ t p) ∂(f₀ : Measure (E × E)) := Iff.rfl

/-- Any probability-measure curve pushed forward along a global characteristic flow is a weak
solution. -/
theorem isWeakTopCuckerSmaleSol_of_isTopFlowSolution {K : ℝ → ℝ}
    {f₀ : ProbabilityMeasure (E × E)} {f : ℝ → ProbabilityMeasure (E × E)} {T : ℝ}
    {Φ : ℝ → E × E → E × E} (hf0 : f 0 = f₀) (hΦ : IsTopFlowSolution K f T Φ)
    (hpush : ∀ t ∈ Icc 0 T, ∀ α : (E × E) →ᵇ ℝ,
      ∫ p, α p ∂(f t : Measure (E × E)) = ∫ p, α (Φ t p) ∂(f₀ : Measure (E × E))) :
    IsWeakTopCuckerSmaleSol K f₀ f T :=
  ⟨hf0, Φ, hΦ.isTopFlowSolutionAE, hpush⟩

/-- On a Borel Polish space, the bounded-continuous test condition in `IsWeakTopCuckerSmaleSol`
is equivalent to `(f t : Measure (E × E)) = (f₀ : Measure (E × E)).map (Φ t)`. -/
theorem isWeakTopCuckerSmaleSol_iff_map [PolishSpace E] [BorelSpace E]
    (K : ℝ → ℝ) (f₀ : ProbabilityMeasure (E × E))
    (f : ℝ → ProbabilityMeasure (E × E)) (T : ℝ) :
    IsWeakTopCuckerSmaleSol K f₀ f T ↔
      f 0 = f₀ ∧ ∃ Φ, IsTopFlowSolutionAE K f₀ f T Φ ∧
        ∀ t ∈ Set.Icc 0 T, (f t : Measure (E × E)) = (f₀ : Measure (E × E)).map (Φ t) := by
  refine and_congr_right fun _ ↦ exists_congr fun Φ ↦ and_congr_right fun hΦ ↦ ?_
  refine forall₂_congr fun t ht ↦ ?_
  have hmeas : Measurable (Φ t) := hΦ.1 t ht
  constructor
  · intro hα
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun α ↦ ?_
    rw [hα α, ← integral_map hmeas.aemeasurable α.continuous.aestronglyMeasurable]
  · intro hmap α
    rw [hmap, integral_map hmeas.aemeasurable α.continuous.aestronglyMeasurable]

/-- Any empirical particle trajectory solving the topological Cucker–Smale ODE with pairwise
distinct initial phase-space points defines a weak solution via an interpolating flow. -/
theorem empirical_isWeakTopCuckerSmaleSol_of_hasDerivAt [PolishSpace E] [BorelSpace E]
    {N : ℕ} [NeZero N] (K : ℝ → ℝ) (X V : ℝ → Fin N → E) {T : ℝ}
    (hX_cont : ∀ i, ContinuousOn (fun t ↦ X t i) (Set.Icc 0 T))
    (hV_cont : ∀ i, ContinuousOn (fun t ↦ V t i) (Set.Icc 0 T))
    (hX_deriv : ∀ i, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ X s i) (V t i) t)
    (hV_deriv : ∀ i, ∀ t ∈ Set.Ioo 0 T,
      let μt := (TauCeti.Probability.empiricalMeasureOfFintype fun j ↦ (X t j, V t j) :
        Measure (E × E))
      HasDerivAt (fun s ↦ V s i)
        (topCuckerSmaleField K (spatialMarginal μt) μt (X t i) (V t i)) t)
    (hinj : Function.Injective fun i ↦ (X 0 i, V 0 i)) :
    let μ : ℝ → ProbabilityMeasure (E × E) :=
      fun t ↦ TauCeti.Probability.empiricalMeasureOfFintype fun i ↦ (X t i, V t i)
    IsWeakTopCuckerSmaleSol K (μ 0) μ T := by
  intro μ
  classical
  let Φ : ℝ → E × E → E × E := fun t z ↦
    if h : ∃ i : Fin N, z = (X 0 i, V 0 i) then (X t h.choose, V t h.choose) else z
  have hΦ_at (t : ℝ) (i : Fin N) : Φ t (X 0 i, V 0 i) = (X t i, V t i) := by
    have hex : ∃ j : Fin N, (X 0 i, V 0 i) = (X 0 j, V 0 j) := ⟨i, rfl⟩
    simp only [Φ, dite_eq_left_of_eq_true (eq_true hex)]
    rw [hinj hex.choose_spec.symm]
  have hΦ_meas (t : ℝ) : Measurable (Φ t) := by
    let S : Finset (E × E) := Finset.univ.image fun i : Fin N ↦ (X 0 i, V 0 i)
    intro u hu
    have hpre : Φ t ⁻¹' u =
        (u \ (S : Set (E × E))) ∪ ((S.filter fun z ↦ Φ t z ∈ u) : Set (E × E)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_sdiff, Finset.mem_coe,
        Finset.mem_filter, S, Finset.mem_image, Finset.mem_univ, true_and]
      by_cases hz : ∃ i : Fin N, (X 0 i, V 0 i) = z
      · rcases hz with ⟨i, hi⟩; simp only [← hi]; tauto
      · have hnot : ¬ ∃ i : Fin N, z = (X 0 i, V 0 i) := fun ⟨i, hi⟩ ↦ hz ⟨i, hi.symm⟩
        have hΦz : Φ t z = z := by simp [Φ, hnot]
        simp only [hΦz]
        exact ⟨fun hzu ↦ Or.inl ⟨hzu, hz⟩, by rintro (⟨hzu, _⟩ | ⟨_, hzu⟩) <;> exact hzu⟩
    rw [hpre]
    exact (hu.diff S.finite_toSet.measurableSet).union
      (S.filter fun z ↦ Φ t z ∈ u).finite_toSet.measurableSet
  rw [isWeakTopCuckerSmaleSol_iff_map]
  refine ⟨rfl, Φ, ⟨fun t _ ↦ hΦ_meas t, ?_⟩, fun t _ ↦ ?_⟩
  · have hae : ∀ᵐ z ∂((μ 0 : ProbabilityMeasure (E × E)) : Measure (E × E)),
        ∃ i : Fin N, z = (X 0 i, V 0 i) := by
      dsimp only [μ]
      rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ae_finsetSum_measure_iff]
      intro i _
      refine Measure.ae_smul_measure ?_ _
      rw [ae_dirac_eq, Filter.eventually_pure]
      exact ⟨i, rfl⟩
    filter_upwards [hae] with z hz
    rcases hz with ⟨i, rfl⟩
    have hfun : (fun s ↦ Φ s (X 0 i, V 0 i)) = fun s ↦ (X s i, V s i) :=
      funext fun s ↦ hΦ_at s i
    refine ⟨hΦ_at 0 i, (hfun ▸ (hX_cont i).prodMk (hV_cont i)), fun t ht ↦ ?_⟩
    exact ⟨by simpa only [hΦ_at _ i] using hX_deriv i t ht,
      by simpa only [hΦ_at _ i] using hV_deriv i t ht⟩
  · dsimp only [μ]
    rw [← ProbabilityMeasure.toMeasure_map,
      TauCeti.Probability.map_empiricalMeasureOfFintype (hΦ_meas t)]
    have hfun : (fun i : Fin N ↦ (X t i, V t i)) = Φ t ∘ fun i ↦ (X 0 i, V 0 i) :=
      funext fun i ↦ (hΦ_at t i).symm
    rw [hfun]

end WeakFormulation

section BoundedDensity

/-- A measure `μ` has density bounded by `M` with respect to `volume` if `μ ≪ volume` and its
Radon–Nikodym derivative is bounded `volume`-almost everywhere by `ENNReal.ofReal M`. -/
@[expose]
def HasBoundedDensity {E : Type*} [MeasureSpace E] (μ : Measure E) (M : ℝ) : Prop :=
  μ ≪ volume ∧ ∀ᵐ x ∂volume, μ.rnDeriv volume x ≤ ENNReal.ofReal M

/-- Defining equation for `HasBoundedDensity`. -/
theorem hasBoundedDensity_def {E : Type*} [MeasureSpace E] (μ : Measure E) (M : ℝ) :
    HasBoundedDensity μ M =
      (μ ≪ volume ∧ ∀ᵐ x ∂volume, μ.rnDeriv volume x ≤ ENNReal.ofReal M) := rfl

/-- Characterization of `HasBoundedDensity`. -/
theorem hasBoundedDensity_iff {E : Type*} [MeasureSpace E] (μ : Measure E) (M : ℝ) :
    HasBoundedDensity μ M ↔
      μ ≪ volume ∧ ∀ᵐ x ∂volume, μ.rnDeriv volume x ≤ ENNReal.ofReal M := Iff.rfl

/-- `HasBoundedDensity` is monotone in the density bound `M`. -/
theorem hasBoundedDensity_mono {E : Type*} [MeasureSpace E] {μ : Measure E} {M₁ M₂ : ℝ}
    (hM : M₁ ≤ M₂) (h : HasBoundedDensity μ M₁) : HasBoundedDensity μ M₂ :=
  ⟨h.1, h.2.mono fun _ hx ↦ hx.trans (ENNReal.ofReal_le_ofReal hM)⟩

/-- If `μ` has density bounded by `M` with respect to a $\sigma$-finite `volume`, then
`μ s ≤ ENNReal.ofReal M * volume s` for every set `s`. -/
theorem HasBoundedDensity.measure_le {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {μ : Measure E} [Measure.HaveLebesgueDecomposition μ volume]
    {M : ℝ} (h : HasBoundedDensity μ M) (s : Set E) :
    μ s ≤ ENNReal.ofReal M * volume s := by
  calc μ s = ∫⁻ x in s, μ.rnDeriv volume x ∂volume := (Measure.setLIntegral_rnDeriv h.1 s).symm
    _ ≤ ∫⁻ _ in s, ENNReal.ofReal M ∂volume := lintegral_mono_ae (ae_restrict_of_ae h.2)
    _ = ENNReal.ofReal M * volume s := setLIntegral_const s (ENNReal.ofReal M)

/-- If a probability measure `f` on `E × E` is supported in `univ ×ˢ closedBall 0 Rv` and has
density bounded by `M`, then its spatial marginal `spatialMarginal f` has density bounded by
`M * volume.real (closedBall (0 : E) Rv)`, assuming the closed ball has finite `volume`. -/
theorem hasBoundedDensity_spatialMarginal_of_ne_top {E : Type*} [PseudoMetricSpace E] [Zero E]
    [MeasureSpace E] [SigmaFinite (volume : Measure E)] {f : Measure (E × E)}
    [IsProbabilityMeasure f] {Rv M : ℝ}
    (hvol : (volume : Measure E) (Metric.closedBall (0 : E) Rv) ≠ ⊤)
    (hsupp : f (Set.univ ×ˢ Metric.closedBall (0 : E) Rv)ᶜ = 0)
    (hf : HasBoundedDensity f M) :
    HasBoundedDensity (spatialMarginal f)
      (M * (volume : Measure E).real (Metric.closedBall (0 : E) Rv)) := by
  let B : Set E := Metric.closedBall (0 : E) Rv
  have hM_nonneg : 0 ≤ M := by
    by_contra hlt
    have hM0 : ENNReal.ofReal M = 0 := ENNReal.ofReal_eq_zero.mpr (not_le.mp hlt).le
    have hzero : f.rnDeriv (volume : Measure (E × E)) =ᵐ[volume] 0 := by
      filter_upwards [hf.2] with p hp
      rw [hM0] at hp
      exact le_antisymm hp bot_le
    have hfuniv : f Set.univ = 0 := by
      rw [← Measure.setLIntegral_rnDeriv hf.1 Set.univ]
      exact (lintegral_congr_ae (ae_restrict_of_ae hzero)).trans (by simp)
    exact one_ne_zero (measure_univ (μ := f) ▸ hfuniv)
  have hset_le : ∀ s : Set E, MeasurableSet s →
      spatialMarginal f s ≤ ENNReal.ofReal M * (volume : Measure E) B * (volume : Measure E) s := by
    intro s hs
    rw [spatialMarginal_apply f hs]
    have hsub : Prod.fst ⁻¹' s ⊆ (s ×ˢ B) ∪ (Set.univ ×ˢ B)ᶜ := fun ⟨x, v⟩ hxv ↦
      by_cases (fun hv : v ∈ B ↦ Or.inl ⟨hxv, hv⟩) (fun hv ↦ Or.inr (by simp [hv]))
    calc f (Prod.fst ⁻¹' s)
        ≤ f ((s ×ˢ B) ∪ (Set.univ ×ˢ B)ᶜ) := measure_mono hsub
      _ ≤ f (s ×ˢ B) + f (Set.univ ×ˢ B)ᶜ := measure_union_le _ _
      _ = f (s ×ˢ B) := by rw [hsupp, add_zero]
      _ ≤ ENNReal.ofReal M * (volume : Measure (E × E)) (s ×ˢ B) := hf.measure_le (s ×ˢ B)
      _ = ENNReal.ofReal M * ((volume : Measure E) s * (volume : Measure E) B) := by
            rw [Measure.volume_eq_prod, Measure.prod_prod]
      _ = ENNReal.ofReal M * (volume : Measure E) B * (volume : Measure E) s := by ring
  have hac : spatialMarginal f ≪ (volume : Measure E) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hvol0 ↦ ?_
    have hle := hset_le s hs
    rw [hvol0, mul_zero] at hle
    exact le_antisymm hle bot_le
  refine ⟨hac, ?_⟩
  have hC_eq : ENNReal.ofReal M * (volume : Measure E) B =
      ENNReal.ofReal (M * (volume : Measure E).real B) := by
    rw [ENNReal.ofReal_mul hM_nonneg, Measure.real_def, ENNReal.ofReal_toReal hvol]
  rw [← hC_eq]
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (Measure.measurable_rnDeriv (spatialMarginal f) volume) fun s hs _ ↦ ?_
  rw [Measure.setLIntegral_rnDeriv hac s, setLIntegral_const]
  exact hset_le s hs

/-- If a probability measure `f` on `E × E` is supported in `univ ×ˢ closedBall 0 Rv` and has
density bounded by `M`, then on a proper space with locally finite `volume`, its spatial marginal
`spatialMarginal f` has density bounded by `M * volume.real (closedBall (0 : E) Rv)`. -/
theorem hasBoundedDensity_spatialMarginal {E : Type*} [PseudoMetricSpace E] [Zero E]
    [ProperSpace E] [MeasureSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {f : Measure (E × E)} [IsProbabilityMeasure f] {Rv M : ℝ}
    (hsupp : f (Set.univ ×ˢ Metric.closedBall (0 : E) Rv)ᶜ = 0)
    (hf : HasBoundedDensity f M) :
    HasBoundedDensity (spatialMarginal f)
      (M * (volume : Measure E).real (Metric.closedBall (0 : E) Rv)) :=
  hasBoundedDensity_spatialMarginal_of_ne_top
    (isCompact_closedBall (0 : E) Rv).measure_lt_top.ne hsupp hf

end BoundedDensity

section StandingKernel

/-- Standing assumptions on the topological communication kernel $K : [0, 1] \to \mathbb{R}_{>0}$
in Benedetto–Caglioti–Rossi (arXiv:2110.08099v2, Section 1): $K$ is strictly positive,
monotone nonincreasing (`AntitoneOn`), `L_K`-Lipschitz on `[0, 1]`, and satisfies
$\int_0^1 K(z)\,dz = \gamma$. -/
@[expose]
def StandingKernelAssumptions (K : ℝ → ℝ) (L_K : ℝ≥0) (γ : ℝ) : Prop :=
  (∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < K z) ∧
  AntitoneOn K (Set.Icc (0 : ℝ) 1) ∧
  LipschitzOnWith L_K K (Set.Icc (0 : ℝ) 1) ∧
  (∫ z in (0 : ℝ)..1, K z) = γ

/-- Unfolding characterization of `StandingKernelAssumptions`. -/
theorem standingKernelAssumptions_iff (K : ℝ → ℝ) (L_K : ℝ≥0) (γ : ℝ) :
    StandingKernelAssumptions K L_K γ ↔
      (∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < K z) ∧
      AntitoneOn K (Set.Icc (0 : ℝ) 1) ∧
      LipschitzOnWith L_K K (Set.Icc (0 : ℝ) 1) ∧
      (∫ z in (0 : ℝ)..1, K z) = γ := Iff.rfl

/-- Strict positivity of `K` on `[0, 1]` under `StandingKernelAssumptions`. -/
theorem StandingKernelAssumptions.pos {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ}
    (hK : StandingKernelAssumptions K L_K γ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < K z :=
  hK.1 z hz

/-- Nonnegativity of `K` on `[0, 1]` under `StandingKernelAssumptions`. -/
theorem StandingKernelAssumptions.nonneg {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ}
    (hK : StandingKernelAssumptions K L_K γ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ K z :=
  (hK.pos hz).le

/-- Upper bound `K z ≤ K 0` on `[0, 1]` under `StandingKernelAssumptions`. -/
theorem StandingKernelAssumptions.le_zero {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ}
    (hK : StandingKernelAssumptions K L_K γ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    K z ≤ K 0 :=
  hK.2.1 ⟨le_rfl, zero_le_one⟩ hz hz.1

/-- Strict positivity of the integrated communication strength $\gamma = \int_0^1 K(z)\,dz > 0$. -/
theorem StandingKernelAssumptions.gamma_pos {K : ℝ → ℝ} {L_K : ℝ≥0} {γ : ℝ}
    (hK : StandingKernelAssumptions K L_K γ) : 0 < γ := by
  have hcont : ContinuousOn K (Set.Icc 0 1) := hK.2.2.1.continuousOn
  rw [← hK.2.2.2]
  exact intervalIntegral.integral_pos zero_lt_one hcont
    (fun z hz ↦ (hK.pos ⟨hz.1.le, hz.2⟩).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hK.pos ⟨le_rfl, zero_le_one⟩⟩

end StandingKernel

end Papers.arxiv_2110_08099
