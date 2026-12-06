module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin M. Smith and Margaret P. Chapman,
   "On Exponential Utility and Conditional Value-at-Risk as Risk-Averse Performance Criteria",
   arXiv:2108.01771 (v2, 2023), https://arxiv.org/abs/2108.01771.
   Original paper copyright (c) 2021 Kevin M. Smith and Margaret P. Chapman, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2108_01771.CVaRVerification
public import Papers.arxiv_2108_01771.SystemModels

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Compact-Action Benchmark Instantiations and EU Mean-Variance Counterexample

This module completes the analysis of the physical benchmark models from Section IV and formalizes
the theoretical Exponential Utility (EU) mean-variance non-monotonicity phenomenon highlighted in
Section V and Conclusions of Smith and Chapman (`arXiv:2108.01771`):

1. **Section IV-A & IV-B Compact-Action Benchmark Instantiations**:
   * `thermostaticCompactModel`: compact-control (`A = [0, 1]`) instantiation of the thermostatic
     regulator from Section IV-A and Table II (`main.tex` lines 428–469), verifying `Assumption2`,
     continuity of costs, Algorithm 1 EU-optimal Markov policy existence, and Algorithm 2 /
     Remark 4 CVaR-optimal augmented policy existence (`thermostaticUnclampedModel` and
     `not_hasUpperCostBound_thermostaticUnclampedModel` witness why clamping outside
     `[xMin, xMax]` is required on `S = ℝ`).
   * `stormwaterBoxCompactModel` and `stormwaterCompactModel`: compact-control (`A = [-1, 1]`)
     instantiations of the two-tank stormwater system from Section IV-B and Table III (`main.tex`
     lines 471–562), both on the exact physical state box `S = [0, \overline{k}_1] × [0,
     \overline{k}_2]` with unclamped `stormwaterCost` (`stormwaterBoxCompactModel`) and on `ℝ × ℝ`
     (`stormwaterCompactModel`), verifying `Assumption2` with `dBar = P.maxStormwaterCost`,
     EU-optimal policy existence, and CVaR-optimal policy existence with a.s. `S_t \in \mathcal{Z}`
     invariance.
2. **Section V & Conclusions: EU Mean-Variance Non-Monotonicity on Non-Negative Costs**
   (`main.tex` lines 639–650, 710–741):
   constructs a finite-horizon control model `euCounterexampleModel` satisfying `Assumption2` with
   continuous, non-negative, bounded costs (`0 \le c, c_N \le 4`, `costLowerBound = 0`), where
   making the risk-aversion parameter strictly more negative from `\theta_1 = -1/4` to
   `\theta_2 = -4 < \theta_1` causes the unique EU-optimal policy to switch from `(E = 1/4, var =
   15/16)` to `(E = 1, var = 1)` — strictly increasing **both** expectation and variance.

## Main declarations

* `Papers.arxiv_2108_01771.thermostaticCompactModel`,
  `Papers.arxiv_2108_01771.thermostaticCompactModel_assumption2`,
  `Papers.arxiv_2108_01771.thermostaticCompactModel_optimal_policies`,
  `Papers.arxiv_2108_01771.thermostaticUnclampedModel`,
  `Papers.arxiv_2108_01771.not_hasUpperCostBound_thermostaticUnclampedModel`: Section IV-A
  compact-control thermostatic regulator and unboundedness witness for unclamped cost on `ℝ`.
* `Papers.arxiv_2108_01771.stormwaterBoxCompactModel`,
  `Papers.arxiv_2108_01771.stormwaterBoxCompactModel_assumption2`,
  `Papers.arxiv_2108_01771.stormwaterBoxCompactModel_optimal_policies`,
  `Papers.arxiv_2108_01771.stormwaterCompactModel`,
  `Papers.arxiv_2108_01771.stormwaterCompactModel_assumption2`,
  `Papers.arxiv_2108_01771.stormwaterCompactModel_optimal_policies`: Section IV-B compact-control
  two-tank stormwater models (unclamped on `[0, \overline{k}_1] × [0, \overline{k}_2]` and clamped
  on `ℝ²`) satisfying Assumption 2, Algorithm 1 EU optimality, and Algorithm 2 / Remark 4 CVaR
  optimality.
* `Papers.arxiv_2108_01771.euCounterexampleModel`,
  `Papers.arxiv_2108_01771.euCounterexampleModel_assumption2`,
  `Papers.arxiv_2108_01771.euCounterexampleModel_mean_and_var_strictly_increase`: concrete
  `Assumption2` non-negative-cost model where more negative `\theta` strictly increases both
  optimal expected cost and optimal cost variance.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2108_01771

/-! ## Section IV-A & IV-B: Compact-Action Benchmark Models and Theorem Instantiations -/

section CompactBenchmarkModels

local instance instNonemptyIccNegOneOne : Nonempty (Set.Icc (-1 : ℝ) 1) :=
  ⟨⟨0, by norm_num⟩⟩

/-- Compact-control (`A = [0, 1]`) `ControlSystemModel` instantiation for the thermostatic
regulator with i.i.d. disturbance distribution `\mu_W` and cost clamped outside `[xMin, xMax]`
(Section IV-A, Table II, `main.tex` lines 428–469). -/
noncomputable def thermostaticCompactModel (P : ThermostaticParams) (xMin xMax : ℝ)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    ControlSystemModel ℝ (Set.Icc (0 : ℝ) 1) ℝ where
  horizon := P.N
  dynamics := fun x u w ↦ thermostaticDynamics P x u.1 w
  measurable_dynamics := (measurable_thermostaticDynamics P).comp
    (measurable_fst.prodMk ((continuous_subtype_val.measurable.comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  disturbanceKernel := Kernel.const (ℝ × Set.Icc (0 : ℝ) 1) μ_W
  isMarkovKernel := inferInstance
  stageCost := fun x _u ↦ thermostaticClampedCost xMin xMax x
  measurable_stageCost := (measurable_thermostaticClampedCost xMin xMax).comp measurable_fst
  terminalCost := thermostaticClampedCost xMin xMax
  measurable_terminalCost := measurable_thermostaticClampedCost xMin xMax
  costLowerBound := -1 / 2
  le_stageCost := fun x _u ↦ neg_half_le_thermostaticClampedCost xMin xMax x
  le_terminalCost := neg_half_le_thermostaticClampedCost xMin xMax

@[simp, grind =]
theorem thermostaticCompactModel_horizon (P : ThermostaticParams) (xMin xMax : ℝ)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (thermostaticCompactModel P xMin xMax μ_W).horizon = P.N := by rfl

@[simp, grind =]
theorem thermostaticCompactModel_stageCost (P : ThermostaticParams) (xMin xMax : ℝ)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] (x : ℝ) (u : Set.Icc (0 : ℝ) 1) :
    (thermostaticCompactModel P xMin xMax μ_W).stageCost x u =
      thermostaticClampedCost xMin xMax x := by rfl

@[simp, grind =]
theorem thermostaticCompactModel_terminalCost (P : ThermostaticParams) (xMin xMax : ℝ)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] (x : ℝ) :
    (thermostaticCompactModel P xMin xMax μ_W).terminalCost x =
      thermostaticClampedCost xMin xMax x := by rfl

@[simp, grind =]
theorem thermostaticCompactModel_costLowerBound (P : ThermostaticParams) (xMin xMax : ℝ)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (thermostaticCompactModel P xMin xMax μ_W).costLowerBound = -1 / 2 := by rfl

/-- Whenever `xMin \le xMax`, `thermostaticCompactModel` satisfies `HasUpperCostBound` with
`\bar{d} = \max\{c(xMin), c(xMax)\}`. -/
theorem thermostaticCompactModel_hasUpperCostBound (P : ThermostaticParams)
    {xMin xMax : ℝ} (h : xMin ≤ xMax) (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (thermostaticCompactModel P xMin xMax μ_W).HasUpperCostBound
      (max (thermostaticCost xMin) (thermostaticCost xMax)) :=
  (ControlSystemModel.hasUpperCostBound_iff _ _).mpr
    ⟨fun x _u ↦ thermostaticClampedCost_le_max_endpoints h x,
      fun x ↦ thermostaticClampedCost_le_max_endpoints h x⟩

/-- Whenever `xMin \le xMax`, `thermostaticCompactModel` satisfies `Assumption2` with continuous
stage and terminal costs (`main.tex` Section III-A & III-B2, lines 312–383). -/
theorem thermostaticCompactModel_assumption2 (P : ThermostaticParams)
    {xMin xMax : ℝ} (h : xMin ≤ xMax) (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (thermostaticCompactModel P xMin xMax μ_W).Assumption2
        (max (thermostaticCost xMin) (thermostaticCost xMax)) ∧
      Continuous (Function.uncurry (thermostaticCompactModel P xMin xMax μ_W).stageCost) ∧
      Continuous (thermostaticCompactModel P xMin xMax μ_W).terminalCost := by
  let _ : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have h_dyn : Continuous (fun p : ℝ × Set.Icc (0 : ℝ) 1 × ℝ ↦
      (thermostaticCompactModel P xMin xMax μ_W).dynamics p.1 p.2.1 p.2.2) :=
    (continuous_thermostaticDynamics P).comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))
  have hc_cont : Continuous
      (Function.uncurry (thermostaticCompactModel P xMin xMax μ_W).stageCost) :=
    (continuous_thermostaticClampedCost xMin xMax).comp continuous_fst
  have hcN_cont : Continuous (thermostaticCompactModel P xMin xMax μ_W).terminalCost :=
    continuous_thermostaticClampedCost xMin xMax
  exact ⟨ControlSystemModel.Assumption2.of_continuous (thermostaticCompactModel P xMin xMax μ_W)
      (isContinuousKernel_const μ_W) h_dyn hc_cont hcN_cont
      (thermostaticCompactModel_hasUpperCostBound P h μ_W),
    hc_cont, hcN_cont⟩

/-- Existence of EU-optimal Markov policies (Algorithm 1) and CVaR-optimal augmented policies
with attained threshold minimizers and a.s. `S_t \in \mathcal{Z}` invariance (Theorem 1 and
Remark 4) for `thermostaticCompactModel`. -/
theorem thermostaticCompactModel_optimal_policies (P : ThermostaticParams)
    {xMin xMax : ℝ} (h : xMin ≤ xMax) (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (∀ {θ : ℝ}, θ < 0 →
      ∃ (μ : MarkovPolicy ℝ (Set.Icc (0 : ℝ) 1)),
        (thermostaticCompactModel P xMin xMax μ_W).IsOptimalForEU θ μ) ∧
    (∃ (κ : ℕ → ℝ × ℝ → Set.Icc (0 : ℝ) 1) (hκ : ∀ t : ℕ, Measurable (κ t)),
      let M := thermostaticCompactModel P xMin xMax μ_W
      let πStar := augMarkovPolicy M κ (fun t _ ↦ hκ t)
      let hπStar := isMeasurableAugPolicy_augMarkovPolicy M κ (fun t _ ↦ hκ t)
      ∀ {α : ℝ}, α ∈ Set.Ioc 0 1 → ∀ x : ℝ,
        ∃ sStar ∈ Set.Icc 0 (M.cumCostSpan (max (thermostaticCost xMin) (thermostaticCost xMax))),
          M.optimalCVaRValue α x = M.policyCVaRAt α πStar hπStar x sStar ∧
          M.optimalCVaRValue α x = M.policyCVaR α (shiftAugPolicy (-sStar) πStar)
            (isMeasurableAugPolicy_shiftAugPolicy (-sStar) hπStar) x ∧
          (∀ᵐ ω ∂(augTrajMeasure M πStar hπStar x sStar),
            (∀ t : Fin M.horizon,
              (ω.1 t).2.1 ∈ M.cvarStateSet
                (max (thermostaticCost xMin) (thermostaticCost xMax))) ∧
              ω.2.2 ∈ M.cvarStateSet (max (thermostaticCost xMin) (thermostaticCost xMax)))) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨hAssump, hc_cont, hcN_cont⟩ := thermostaticCompactModel_assumption2 P h μ_W
  refine ⟨fun {θ} hθ ↦ ?_, ?_⟩
  · obtain ⟨μ, _, _, hOpt, _, _⟩ :=
      exists_euOptimalPolicy_of_assumption2 (thermostaticCompactModel P xMin xMax μ_W) hθ hAssump
    exact ⟨μ, hOpt⟩
  · obtain ⟨κ, hκ, hRem⟩ :=
      exists_cvarThresholdMinimizer_and_remark4_optimal
        (thermostaticCompactModel P xMin xMax μ_W) hAssump hc_cont hcN_cont
    refine ⟨κ, hκ, fun {α} hα x ↦ ?_⟩
    obtain ⟨sStar, hsStar, _, _, h_at, _, h_shift, h_inv⟩ := hRem hα x
    exact ⟨sStar, hsStar, h_at, h_shift, h_inv⟩

/-- Unclamped thermostatic model on `S = ℝ`, `A = [0, 1]` using the literal cost formula
`c(x, u) = c_N(x) = max (x - 21) (20 - x)` (`main.tex` lines 439–441). -/
noncomputable def thermostaticUnclampedModel (P : ThermostaticParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    ControlSystemModel ℝ (Set.Icc (0 : ℝ) 1) ℝ where
  horizon := P.N
  dynamics := fun x u w ↦ thermostaticDynamics P x u.1 w
  measurable_dynamics := (measurable_thermostaticDynamics P).comp
    (measurable_fst.prodMk ((continuous_subtype_val.measurable.comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  disturbanceKernel := Kernel.const (ℝ × Set.Icc (0 : ℝ) 1) μ_W
  isMarkovKernel := inferInstance
  stageCost := fun x _u ↦ thermostaticCost x
  measurable_stageCost := measurable_thermostaticCost.comp measurable_fst
  terminalCost := thermostaticCost
  measurable_terminalCost := measurable_thermostaticCost
  costLowerBound := -1 / 2
  le_stageCost := fun x _u ↦ neg_half_le_thermostaticCost x
  le_terminalCost := neg_half_le_thermostaticCost

/-- The unclamped thermostatic model on `S = ℝ` violates `HasUpperCostBound` (and therefore
`Assumption2`) for every `dBar : ℝ`, witnessing why clamping on a bounded domain `[xMin, xMax]`
is mathematically required (`main.tex` lines 439–441 & Table II). -/
theorem not_hasUpperCostBound_thermostaticUnclampedModel (P : ThermostaticParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] (dBar : ℝ) :
    ¬ (thermostaticUnclampedModel P μ_W).HasUpperCostBound dBar := by
  intro h
  exact not_bddAbove_thermostaticCost ⟨dBar, by rintro _ ⟨x, rfl⟩; exact h.2 x⟩

/-- Compact-control (`A = [-1, 1]`) `ControlSystemModel` instantiation for the two-tank
stormwater system with i.i.d. runoff disturbance `\mu_W` on `ℝ × ℝ` (Section IV-B, Table III,
`main.tex` lines 471–562). -/
noncomputable def stormwaterCompactModel (P : StormwaterParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    ControlSystemModel (ℝ × ℝ) (Set.Icc (-1 : ℝ) 1) ℝ where
  horizon := P.N
  dynamics := fun x u w ↦ P.stormwaterDynamics x u.1 w
  measurable_dynamics := P.measurable_stormwaterDynamics.comp
    (measurable_fst.prodMk ((continuous_subtype_val.measurable.comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  disturbanceKernel := Kernel.const ((ℝ × ℝ) × Set.Icc (-1 : ℝ) 1) μ_W
  isMarkovKernel := inferInstance
  stageCost := fun x _u ↦ P.stormwaterClampedCost x
  measurable_stageCost := P.measurable_stormwaterClampedCost.comp measurable_fst
  terminalCost := P.stormwaterClampedCost
  measurable_terminalCost := P.measurable_stormwaterClampedCost
  costLowerBound := 0
  le_stageCost := fun x _u ↦ P.stormwaterClampedCost_nonneg x
  le_terminalCost := P.stormwaterClampedCost_nonneg

@[simp, grind =]
theorem stormwaterCompactModel_horizon (P : StormwaterParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (stormwaterCompactModel P μ_W).horizon = P.N := by rfl

@[simp, grind =]
theorem stormwaterCompactModel_stageCost (P : StormwaterParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] (x : ℝ × ℝ) (u : Set.Icc (-1 : ℝ) 1) :
    (stormwaterCompactModel P μ_W).stageCost x u = P.stormwaterClampedCost x := by rfl

@[simp, grind =]
theorem stormwaterCompactModel_terminalCost (P : StormwaterParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] (x : ℝ × ℝ) :
    (stormwaterCompactModel P μ_W).terminalCost x = P.stormwaterClampedCost x := by rfl

@[simp, grind =]
theorem stormwaterCompactModel_costLowerBound (P : StormwaterParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (stormwaterCompactModel P μ_W).costLowerBound = 0 := by rfl

/-- `stormwaterCompactModel` satisfies `HasUpperCostBound P.maxStormwaterCost`. -/
theorem stormwaterCompactModel_hasUpperCostBound (P : StormwaterParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (stormwaterCompactModel P μ_W).HasUpperCostBound P.maxStormwaterCost :=
  (ControlSystemModel.hasUpperCostBound_iff _ _).mpr
    ⟨fun x _u ↦ P.stormwaterClampedCost_le_max x, fun x ↦ P.stormwaterClampedCost_le_max x⟩

/-- `stormwaterCompactModel` satisfies `Assumption2 P.maxStormwaterCost` with continuous stage
and terminal CSO volume costs. -/
theorem stormwaterCompactModel_assumption2 (P : StormwaterParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (stormwaterCompactModel P μ_W).Assumption2 P.maxStormwaterCost ∧
      Continuous (Function.uncurry (stormwaterCompactModel P μ_W).stageCost) ∧
      Continuous (stormwaterCompactModel P μ_W).terminalCost := by
  let _ : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have h_dyn : Continuous (fun p : (ℝ × ℝ) × Set.Icc (-1 : ℝ) 1 × ℝ ↦
      (stormwaterCompactModel P μ_W).dynamics p.1 p.2.1 p.2.2) :=
    P.continuous_stormwaterDynamics.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)))
  have hc_cont : Continuous (Function.uncurry (stormwaterCompactModel P μ_W).stageCost) :=
    P.continuous_stormwaterClampedCost.comp continuous_fst
  have hcN_cont : Continuous (stormwaterCompactModel P μ_W).terminalCost :=
    P.continuous_stormwaterClampedCost
  exact ⟨ControlSystemModel.Assumption2.of_continuous (stormwaterCompactModel P μ_W)
      (isContinuousKernel_const μ_W) h_dyn hc_cont hcN_cont
      (stormwaterCompactModel_hasUpperCostBound P μ_W),
    hc_cont, hcN_cont⟩

/-- Existence of EU-optimal Markov policies (Algorithm 1) and CVaR-optimal augmented policies
with attained threshold minimizers and a.s. `S_t \in \mathcal{Z}` invariance (Theorem 1 and
Remark 4) for `stormwaterCompactModel`. -/
theorem stormwaterCompactModel_optimal_policies (P : StormwaterParams)
    (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (∀ {θ : ℝ}, θ < 0 →
      ∃ (μ : MarkovPolicy (ℝ × ℝ) (Set.Icc (-1 : ℝ) 1)),
        (stormwaterCompactModel P μ_W).IsOptimalForEU θ μ) ∧
    (∃ (κ : ℕ → (ℝ × ℝ) × ℝ → Set.Icc (-1 : ℝ) 1) (hκ : ∀ t : ℕ, Measurable (κ t)),
      let M := stormwaterCompactModel P μ_W
      let πStar := augMarkovPolicy M κ (fun t _ ↦ hκ t)
      let hπStar := isMeasurableAugPolicy_augMarkovPolicy M κ (fun t _ ↦ hκ t)
      ∀ {α : ℝ}, α ∈ Set.Ioc 0 1 → ∀ x : ℝ × ℝ,
        ∃ sStar ∈ Set.Icc 0 (M.cumCostSpan P.maxStormwaterCost),
          M.optimalCVaRValue α x = M.policyCVaRAt α πStar hπStar x sStar ∧
          M.optimalCVaRValue α x = M.policyCVaR α (shiftAugPolicy (-sStar) πStar)
            (isMeasurableAugPolicy_shiftAugPolicy (-sStar) hπStar) x ∧
          (∀ᵐ ω ∂(augTrajMeasure M πStar hπStar x sStar),
            (∀ t : Fin M.horizon, (ω.1 t).2.1 ∈ M.cvarStateSet P.maxStormwaterCost) ∧
              ω.2.2 ∈ M.cvarStateSet P.maxStormwaterCost)) := by
  let _ : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨hAssump, hc_cont, hcN_cont⟩ := stormwaterCompactModel_assumption2 P μ_W
  refine ⟨fun {θ} hθ ↦ ?_, ?_⟩
  · obtain ⟨μ, _, _, hOpt, _, _⟩ :=
      exists_euOptimalPolicy_of_assumption2 (stormwaterCompactModel P μ_W) hθ hAssump
    exact ⟨μ, hOpt⟩
  · obtain ⟨κ, hκ, hRem⟩ :=
      exists_cvarThresholdMinimizer_and_remark4_optimal (stormwaterCompactModel P μ_W)
        hAssump hc_cont hcN_cont
    refine ⟨κ, hκ, fun {α} hα x ↦ ?_⟩
    obtain ⟨sStar, hsStar, _, _, h_at, _, h_shift, h_inv⟩ := hRem hα x
    exact ⟨sStar, hsStar, h_at, h_shift, h_inv⟩

/-- Physical state space `S = [0, \overline{k}_1] × [0, \overline{k}_2]` for the two-tank
stormwater system (`main.tex` line 476). -/
abbrev StormwaterBoxState (P : StormwaterParams) : Type :=
  Set.Icc (0 : ℝ) P.kBar₁ × Set.Icc (0 : ℝ) P.kBar₂

/-- State transition dynamics of the stormwater system restricted to its physical capacity box
`[0, \overline{k}_1] × [0, \overline{k}_2]` (`main.tex` lines 475–476). -/
noncomputable def stormwaterBoxDynamics (P : StormwaterParams) (hk₁ : 0 ≤ P.kBar₁)
    (hk₂ : 0 ≤ P.kBar₂) (x : StormwaterBoxState P) (u : Set.Icc (-1 : ℝ) 1) (w : ℝ) :
    StormwaterBoxState P :=
  let y := P.stormwaterDynamics (x.1.1, x.2.1) u.1 w
  let hy := P.stormwaterDynamics_mem_box hk₁ hk₂ (x.1.1, x.2.1) u.1 w
  (⟨y.1, hy.1⟩, ⟨y.2, hy.2⟩)

/-- Joint continuity of `stormwaterBoxDynamics` on `(StormwaterBoxState P) × [-1, 1] × ℝ`. -/
theorem continuous_stormwaterBoxDynamics (P : StormwaterParams) (hk₁ : 0 ≤ P.kBar₁)
    (hk₂ : 0 ≤ P.kBar₂) :
    Continuous (fun p : StormwaterBoxState P × Set.Icc (-1 : ℝ) 1 × ℝ ↦
      stormwaterBoxDynamics P hk₁ hk₂ p.1 p.2.1 p.2.2) := by
  have h_raw : Continuous (fun p : StormwaterBoxState P × Set.Icc (-1 : ℝ) 1 × ℝ ↦
      P.stormwaterDynamics (p.1.1.1, p.1.2.1) p.2.1.1 p.2.2) :=
    P.continuous_stormwaterDynamics.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)))
  exact ((continuous_fst.comp h_raw).subtype_mk _).prodMk ((continuous_snd.comp h_raw).subtype_mk _)

/-- Exact two-tank stormwater `ControlSystemModel` on the physical state box
`S = [0, \overline{k}_1] × [0, \overline{k}_2]` and compact action space `A = [-1, 1]` using the
**unclamped** CSO volume cost `P.stormwaterCost` directly (`main.tex` lines 475–476, 558). -/
noncomputable def stormwaterBoxCompactModel (P : StormwaterParams) (hk₁ : 0 ≤ P.kBar₁)
    (hk₂ : 0 ≤ P.kBar₂) (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    ControlSystemModel (StormwaterBoxState P) (Set.Icc (-1 : ℝ) 1) ℝ where
  horizon := P.N
  dynamics := stormwaterBoxDynamics P hk₁ hk₂
  measurable_dynamics := (continuous_stormwaterBoxDynamics P hk₁ hk₂).measurable
  disturbanceKernel := Kernel.const (StormwaterBoxState P × Set.Icc (-1 : ℝ) 1) μ_W
  isMarkovKernel := inferInstance
  stageCost := fun x _u ↦ P.stormwaterCost (x.1.1, x.2.1)
  measurable_stageCost := P.measurable_stormwaterCost.comp
    ((continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst)))
  terminalCost := fun x ↦ P.stormwaterCost (x.1.1, x.2.1)
  measurable_terminalCost := P.measurable_stormwaterCost.comp
    ((continuous_subtype_val.measurable.comp measurable_fst).prodMk
      (continuous_subtype_val.measurable.comp measurable_snd))
  costLowerBound := 0
  le_stageCost := fun x _u ↦ P.stormwaterCost_nonneg (x.1.1, x.2.1)
  le_terminalCost := fun x ↦ P.stormwaterCost_nonneg (x.1.1, x.2.1)

/-- The unclamped `stormwaterBoxCompactModel` satisfies `HasUpperCostBound P.maxStormwaterCost`
directly on `[0, \overline{k}_1] × [0, \overline{k}_2]`. -/
theorem stormwaterBoxCompactModel_hasUpperCostBound (P : StormwaterParams) (hk₁ : 0 ≤ P.kBar₁)
    (hk₂ : 0 ≤ P.kBar₂) (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (stormwaterBoxCompactModel P hk₁ hk₂ μ_W).HasUpperCostBound P.maxStormwaterCost :=
  (ControlSystemModel.hasUpperCostBound_iff _ _).mpr
    ⟨fun x _u ↦ by
      rw [P.maxStormwaterCost_def]
      exact P.stormwaterCost_le_max x.1.2.2 x.2.2.2,
     fun x ↦ by
      rw [P.maxStormwaterCost_def]
      exact P.stormwaterCost_le_max x.1.2.2 x.2.2.2⟩

/-- The unclamped `stormwaterBoxCompactModel` satisfies `Assumption2 P.maxStormwaterCost` with
continuous stage and terminal CSO volume costs. -/
theorem stormwaterBoxCompactModel_assumption2 (P : StormwaterParams) (hk₁ : 0 ≤ P.kBar₁)
    (hk₂ : 0 ≤ P.kBar₂) (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (stormwaterBoxCompactModel P hk₁ hk₂ μ_W).Assumption2 P.maxStormwaterCost ∧
      Continuous (Function.uncurry (stormwaterBoxCompactModel P hk₁ hk₂ μ_W).stageCost) ∧
      Continuous (stormwaterBoxCompactModel P hk₁ hk₂ μ_W).terminalCost := by
  let _ : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have h_dyn : Continuous (fun p : StormwaterBoxState P × Set.Icc (-1 : ℝ) 1 × ℝ ↦
      (stormwaterBoxCompactModel P hk₁ hk₂ μ_W).dynamics p.1 p.2.1 p.2.2) :=
    continuous_stormwaterBoxDynamics P hk₁ hk₂
  have hcN_cont : Continuous (stormwaterBoxCompactModel P hk₁ hk₂ μ_W).terminalCost :=
    P.continuous_stormwaterCost.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hc_cont : Continuous
      (Function.uncurry (stormwaterBoxCompactModel P hk₁ hk₂ μ_W).stageCost) :=
    hcN_cont.comp continuous_fst
  exact ⟨ControlSystemModel.Assumption2.of_continuous (stormwaterBoxCompactModel P hk₁ hk₂ μ_W)
      (isContinuousKernel_const μ_W) h_dyn hc_cont hcN_cont
      (stormwaterBoxCompactModel_hasUpperCostBound P hk₁ hk₂ μ_W),
    hc_cont, hcN_cont⟩

/-- Existence of EU-optimal Markov policies (Algorithm 1) and CVaR-optimal augmented policies
with attained threshold minimizers and a.s. `S_t \in \mathcal{Z}` invariance (Theorem 1 and
Remark 4) for the unclamped `stormwaterBoxCompactModel`. -/
theorem stormwaterBoxCompactModel_optimal_policies (P : StormwaterParams) (hk₁ : 0 ≤ P.kBar₁)
    (hk₂ : 0 ≤ P.kBar₂) (μ_W : Measure ℝ) [IsProbabilityMeasure μ_W] :
    (∀ {θ : ℝ}, θ < 0 →
      ∃ (μ : MarkovPolicy (StormwaterBoxState P) (Set.Icc (-1 : ℝ) 1)),
        (stormwaterBoxCompactModel P hk₁ hk₂ μ_W).IsOptimalForEU θ μ) ∧
    (∃ (κ : ℕ → StormwaterBoxState P × ℝ → Set.Icc (-1 : ℝ) 1) (hκ : ∀ t : ℕ, Measurable (κ t)),
      let M := stormwaterBoxCompactModel P hk₁ hk₂ μ_W
      let πStar := augMarkovPolicy M κ (fun t _ ↦ hκ t)
      let hπStar := isMeasurableAugPolicy_augMarkovPolicy M κ (fun t _ ↦ hκ t)
      ∀ {α : ℝ}, α ∈ Set.Ioc 0 1 → ∀ x : StormwaterBoxState P,
        ∃ sStar ∈ Set.Icc 0 (M.cumCostSpan P.maxStormwaterCost),
          M.optimalCVaRValue α x = M.policyCVaRAt α πStar hπStar x sStar ∧
          M.optimalCVaRValue α x = M.policyCVaR α (shiftAugPolicy (-sStar) πStar)
            (isMeasurableAugPolicy_shiftAugPolicy (-sStar) hπStar) x ∧
          (∀ᵐ ω ∂(augTrajMeasure M πStar hπStar x sStar),
            (∀ t : Fin M.horizon, (ω.1 t).2.1 ∈ M.cvarStateSet P.maxStormwaterCost) ∧
              ω.2.2 ∈ M.cvarStateSet P.maxStormwaterCost)) := by
  let _ : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  obtain ⟨hAssump, hc_cont, hcN_cont⟩ := stormwaterBoxCompactModel_assumption2 P hk₁ hk₂ μ_W
  refine ⟨fun {θ} hθ ↦ ?_, ?_⟩
  · obtain ⟨μ, _, _, hOpt, _, _⟩ :=
      exists_euOptimalPolicy_of_assumption2 (stormwaterBoxCompactModel P hk₁ hk₂ μ_W) hθ hAssump
    exact ⟨μ, hOpt⟩
  · obtain ⟨κ, hκ, hRem⟩ :=
      exists_cvarThresholdMinimizer_and_remark4_optimal
        (stormwaterBoxCompactModel P hk₁ hk₂ μ_W) hAssump hc_cont hcN_cont
    refine ⟨κ, hκ, fun {α} hα x ↦ ?_⟩
    obtain ⟨sStar, hsStar, _, _, h_at, _, h_shift, h_inv⟩ := hRem hα x
    exact ⟨sStar, hsStar, h_at, h_shift, h_inv⟩

end CompactBenchmarkModels

/-! ## Section V & Conclusions: EU Mean-Variance Non-Monotonicity Counterexample -/

section EUMeanVarianceCounterexample

/-- Uniform probability measure on `Fin 16` used as the i.i.d. disturbance distribution in
`euCounterexampleModel`. -/
noncomputable def euCounterexampleDist : Measure (Fin 16) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 16))

instance isProbabilityMeasure_euCounterexampleDist :
    IsProbabilityMeasure euCounterexampleDist := by
  refine ⟨?_⟩
  rw [euCounterexampleDist, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (by simp) (by simp)

private lemma integral_euCounterexampleDist (g : Fin 16 → ℝ) :
    ∫ w : Fin 16, g w ∂euCounterexampleDist =
      (1 / 16 : ℝ) * ∑ w : Fin 16, g w := by
  have hint : Integrable g euCounterexampleDist :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (∑ w : Fin 16, |g w|)
      (Eventually.of_forall fun w ↦ by
        simpa only [Real.norm_eq_abs] using
          Finset.single_le_sum (fun i _ ↦ abs_nonneg (g i)) (Finset.mem_univ w))
  rw [integral_fintype hint]
  simp only [euCounterexampleDist, Measure.real_def, Measure.uniformOfFinset_apply_singleton,
    Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    ENNReal.toReal_inv, smul_eq_mul, ← Finset.mul_sum]
  norm_num

/-- Concrete one-step (`N = 1`) `ControlSystemModel` on `S = ℝ`, compact control `A = Bool`, and
`D = Fin 16` with continuous, non-negative, bounded costs (`0 \le c, c_N \le 4`,
`costLowerBound = 0`):
- control `false` yields cost `4` with probability `1/16` and `0` with probability `15/16`
  (mean `1/4`, variance `15/16`);
- control `true` yields cost `2` with probability `1/2` and `0` with probability `1/2`
  (mean `1`, variance `1`).

This witnesses the phenomenon analyzed in Section V and Conclusions (`main.tex` lines 607–630,
657–672, 711): making `\theta` more negative does not guarantee variance reduction, and
can strictly increase **both** mean and variance of the EU-optimal cumulative cost distribution. -/
noncomputable def euCounterexampleModel : ControlSystemModel ℝ Bool (Fin 16) where
  horizon := 1
  dynamics := fun _x u w ↦
    if u then (if (w : ℕ) < 8 then 2 else 0) else (if (w : ℕ) = 0 then 4 else 0)
  measurable_dynamics :=
    (Measurable.of_discrete (f := fun p : Bool × Fin 16 ↦
      if p.1 then (if (p.2 : ℕ) < 8 then 2 else 0)
      else (if (p.2 : ℕ) = 0 then 4 else 0))).comp measurable_snd
  disturbanceKernel := Kernel.const (ℝ × Bool) euCounterexampleDist
  isMarkovKernel := inferInstance
  stageCost := fun _x _u ↦ 0
  measurable_stageCost := measurable_const
  terminalCost := fun x ↦ min (max x 0) 4
  measurable_terminalCost :=
    ((continuous_id.max continuous_const).min continuous_const).measurable
  costLowerBound := 0
  le_stageCost := fun _ _ ↦ le_rfl
  le_terminalCost := fun x ↦ le_min (le_max_right x 0) (by norm_num)

@[simp, grind =]
theorem euCounterexampleModel_horizon : euCounterexampleModel.horizon = 1 := by rfl

@[simp, grind =]
theorem euCounterexampleModel_costLowerBound : euCounterexampleModel.costLowerBound = 0 := by rfl

/-- `euCounterexampleModel` satisfies `HasUpperCostBound 4` (`0 \le c, c_N \le 4`). -/
theorem euCounterexampleModel_hasUpperCostBound :
    euCounterexampleModel.HasUpperCostBound 4 :=
  (ControlSystemModel.hasUpperCostBound_iff _ _).mpr
    ⟨fun _ _ ↦ by dsimp only [euCounterexampleModel]; norm_num,
      fun x ↦ min_le_right _ _⟩

/-- `euCounterexampleModel` satisfies `Assumption2 4` with continuous non-negative stage and
terminal costs. -/
theorem euCounterexampleModel_assumption2 :
    euCounterexampleModel.Assumption2 4 ∧
      Continuous (Function.uncurry euCounterexampleModel.stageCost) ∧
      Continuous euCounterexampleModel.terminalCost := by
  have h_dyn : Continuous (fun p : ℝ × Bool × Fin 16 ↦
      euCounterexampleModel.dynamics p.1 p.2.1 p.2.2) :=
    (continuous_of_discreteTopology (f := fun p : Bool × Fin 16 ↦
      euCounterexampleModel.dynamics 0 p.1 p.2)).comp
      (continuous_snd : Continuous (fun p : ℝ × Bool × Fin 16 ↦ p.2))
  have hc_cont : Continuous (Function.uncurry euCounterexampleModel.stageCost) := continuous_const
  have hcN_cont : Continuous euCounterexampleModel.terminalCost :=
    (continuous_id.max continuous_const).min continuous_const
  exact ⟨ControlSystemModel.Assumption2.of_continuous euCounterexampleModel
      (isContinuousKernel_const euCounterexampleDist) h_dyn hc_cont hcN_cont
      euCounterexampleModel_hasUpperCostBound,
    hc_cont, hcN_cont⟩

private def euCounterexampleOutcome (u : Bool) (w : Fin 16) : ℝ :=
  if u then (if (w : ℕ) < 8 then 2 else 0) else (if (w : ℕ) = 0 then 4 else 0)

private lemma euCounterexampleModel_disturbanceKernel (p : ℝ × Bool) :
    euCounterexampleModel.disturbanceKernel p = euCounterexampleDist := by rfl

private lemma euCounterexampleModel_stageCost_zero (x : ℝ) (u : Bool) :
    euCounterexampleModel.stageCost x u = 0 := by rfl

private lemma euCounterexampleModel_terminal_dynamics (x : ℝ) (u : Bool) (w : Fin 16) :
    euCounterexampleModel.terminalCost (euCounterexampleModel.dynamics x u w) =
      euCounterexampleOutcome u w := by
  dsimp only [euCounterexampleModel, euCounterexampleOutcome]
  cases u <;> fin_cases w <;> simp [min_def] <;> norm_num

private lemma euCounterexampleModel_cumulativeCost_mem
    (ω : Trajectory ℝ Bool euCounterexampleModel.horizon) :
    euCounterexampleModel.cumulativeCost ω ∈ Set.Icc (0 : ℝ) 4 := by
  rw [ControlSystemModel.cumulativeCost_def]
  have hzero : (∑ t : Fin euCounterexampleModel.horizon,
      euCounterexampleModel.stageCost (ω.1 t).1 (ω.1 t).2) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  rw [hzero, add_zero]
  dsimp only [euCounterexampleModel]
  exact ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩

private lemma euCounterexampleModel_integral_comp
    (μ : MarkovPolicy ℝ Bool)
    (hμ : IsMeasurableMarkovPolicy euCounterexampleModel.horizon μ) (x : ℝ)
    {h : ℝ → ℝ} (hh : Measurable h)
    (hbdd : ∃ C : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) 4, |h y| ≤ C) :
    ∫ ω, h (euCounterexampleModel.cumulativeCost ω)
        ∂(markovTrajMeasure euCounterexampleModel μ hμ x) =
      ∫ w : Fin 16, h (euCounterexampleOutcome (μ 0 x) w) ∂euCounterexampleDist := by
  rcases hbdd with ⟨C, hC⟩
  have hm : Measurable (fun ω : Trajectory ℝ Bool (0 + 1) ↦
      h (euCounterexampleModel.cumulativeCost ω)) :=
    hh.comp euCounterexampleModel.measurable_cumulativeCost
  have h_step := integral_markovTrajFromEndKernel_succ euCounterexampleModel μ hμ
    (k := 0) (hk := by rw [euCounterexampleModel_horizon]) hm
    ⟨C, fun ω ↦ hC _ (euCounterexampleModel_cumulativeCost_mem ω)⟩ x
  have h_lhs :
      ∫ ω, h (euCounterexampleModel.cumulativeCost ω)
          ∂(markovTrajMeasure euCounterexampleModel μ hμ x) =
        ∫ ω : Trajectory ℝ Bool (0 + 1), h (euCounterexampleModel.cumulativeCost ω)
          ∂(markovTrajFromEndKernel euCounterexampleModel μ hμ (0 + 1)
            (by rw [euCounterexampleModel_horizon]) x) := by rfl
  rw [h_lhs, h_step]
  simp only [euCounterexampleModel_horizon, Nat.sub_self,
    euCounterexampleModel_disturbanceKernel]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  have hm0 : Measurable (fun ω' : Trajectory ℝ Bool 0 ↦
      h (euCounterexampleModel.cumulativeCost
        ((trajSuccEquiv ℝ Bool 0).symm ((x, μ 0 x), ω')))) :=
    hm.comp ((trajSuccEquiv ℝ Bool 0).symm.measurable.comp (measurable_const.prodMk measurable_id))
  rw [integral_markovTrajFromEndKernel_zero euCounterexampleModel μ hμ hm0]
  have h1 : ∀ {k : ℕ} (hk : k = euCounterexampleModel.horizon) (η : Trajectory ℝ Bool k),
      euCounterexampleModel.cumulativeCost (hk ▸ η) = euCounterexampleModel.tailCost k η := by
    rintro k rfl η
    exact (euCounterexampleModel.tailCost_horizon η).symm
  have hcost : euCounterexampleModel.cumulativeCost
      ((trajSuccEquiv ℝ Bool 0).symm ((x, μ 0 x), (Fin.elim0,
        euCounterexampleModel.dynamics x (μ 0 x) w))) =
      euCounterexampleOutcome (μ 0 x) w := by
    rw [h1 euCounterexampleModel_horizon.symm ((trajSuccEquiv ℝ Bool 0).symm ((x, μ 0 x),
      (Fin.elim0, euCounterexampleModel.dynamics x (μ 0 x) w))),
      ControlSystemModel.tailCost_succ, ControlSystemModel.tailCost_def,
      Fin.sum_univ_zero, add_zero, euCounterexampleModel_stageCost_zero, zero_add]
    exact euCounterexampleModel_terminal_dynamics x (μ 0 x) w
  rw [hcost]

/-- Exact mean and variance of cumulative cost `Z` under any measurable policy `\mu` on
`euCounterexampleModel`:
- if `\mu 0 x = false`, `E_x^\mu(Z) = 1/4` and `\mathrm{var}_x^\mu(Z) = 15/16`;
- if `\mu 0 x = true`, `E_x^\mu(Z) = 1` and `\mathrm{var}_x^\mu(Z) = 1`. -/
theorem euCounterexampleModel_mean_and_var
    (μ : MarkovPolicy ℝ Bool)
    (hμ : IsMeasurableMarkovPolicy euCounterexampleModel.horizon μ) (x : ℝ) :
    (μ 0 x = false →
      (∫ ω, euCounterexampleModel.cumulativeCost ω
          ∂(markovTrajMeasure euCounterexampleModel μ hμ x) = 1 / 4) ∧
        ProbabilityTheory.variance euCounterexampleModel.cumulativeCost
          (markovTrajMeasure euCounterexampleModel μ hμ x) = 15 / 16) ∧
    (μ 0 x = true →
      (∫ ω, euCounterexampleModel.cumulativeCost ω
          ∂(markovTrajMeasure euCounterexampleModel μ hμ x) = 1) ∧
        ProbabilityTheory.variance euCounterexampleModel.cumulativeCost
          (markovTrajMeasure euCounterexampleModel μ hμ x) = 1) := by
  have hint1 : ∫ ω, euCounterexampleModel.cumulativeCost ω
      ∂(markovTrajMeasure euCounterexampleModel μ hμ x) =
      (1 / 16 : ℝ) * ∑ w : Fin 16, euCounterexampleOutcome (μ 0 x) w := by
    have h1 := euCounterexampleModel_integral_comp μ hμ x measurable_id
      ⟨4, fun y hy ↦ by change |y| ≤ 4; rw [abs_of_nonneg hy.1]; exact hy.2⟩
    simpa [integral_euCounterexampleDist] using h1
  have hint2 : ∫ ω, (euCounterexampleModel.cumulativeCost ω) ^ 2
      ∂(markovTrajMeasure euCounterexampleModel μ hμ x) =
      (1 / 16 : ℝ) * ∑ w : Fin 16, (euCounterexampleOutcome (μ 0 x) w) ^ 2 := by
    have h2 := euCounterexampleModel_integral_comp μ hμ x (measurable_id.pow_const 2)
      ⟨16, fun y hy ↦ by
        change |y ^ 2| ≤ 16
        rw [abs_of_nonneg (sq_nonneg y)]
        nlinarith [hy.1, hy.2]⟩
    simpa [integral_euCounterexampleDist] using h2
  have hmemLp : MemLp euCounterexampleModel.cumulativeCost 2
      (markovTrajMeasure euCounterexampleModel μ hμ x) :=
    MemLp.of_bound euCounterexampleModel.measurable_cumulativeCost.aestronglyMeasurable 4
      (Eventually.of_forall fun ω ↦ by
        have hmem := euCounterexampleModel_cumulativeCost_mem ω
        rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
        exact hmem.2)
  have hvar : ProbabilityTheory.variance euCounterexampleModel.cumulativeCost
      (markovTrajMeasure euCounterexampleModel μ hμ x) =
      (∫ ω, (euCounterexampleModel.cumulativeCost ω) ^ 2
          ∂(markovTrajMeasure euCounterexampleModel μ hμ x)) -
        (∫ ω, euCounterexampleModel.cumulativeCost ω
          ∂(markovTrajMeasure euCounterexampleModel μ hμ x)) ^ 2 := by
    have hv := ProbabilityTheory.variance_eq_sub hmemLp
    simp only [Pi.pow_apply] at hv
    exact hv
  refine ⟨fun hfalse ↦ ?_, fun htrue ↦ ?_⟩
  · have h_e : ∫ ω, euCounterexampleModel.cumulativeCost ω
        ∂(markovTrajMeasure euCounterexampleModel μ hμ x) = 1 / 4 := by
      rw [hint1, hfalse]
      simp [euCounterexampleOutcome]
      norm_num
    have h_e2 : ∫ ω, (euCounterexampleModel.cumulativeCost ω) ^ 2
        ∂(markovTrajMeasure euCounterexampleModel μ hμ x) = 1 := by
      rw [hint2, hfalse]
      simp [euCounterexampleOutcome]
      norm_num
    refine ⟨h_e, ?_⟩
    rw [hvar, h_e2, h_e]
    norm_num
  · have h_e : ∫ ω, euCounterexampleModel.cumulativeCost ω
        ∂(markovTrajMeasure euCounterexampleModel μ hμ x) = 1 := by
      rw [hint1, htrue]
      simp [euCounterexampleOutcome, Fin.sum_univ_succ]
      norm_num
    have h_e2 : ∫ ω, (euCounterexampleModel.cumulativeCost ω) ^ 2
        ∂(markovTrajMeasure euCounterexampleModel μ hμ x) = 2 := by
      rw [hint2, htrue]
      simp [euCounterexampleOutcome, Fin.sum_univ_succ]
      norm_num
    refine ⟨h_e, ?_⟩
    rw [hvar, h_e2, h_e]
    norm_num

private lemma euCounterexampleModel_policyEU_eq
    {θ : ℝ} (hθ : θ < 0) (μ : MarkovPolicy ℝ Bool)
    (hμ : IsMeasurableMarkovPolicy euCounterexampleModel.horizon μ) (x : ℝ) :
    euCounterexampleModel.policyEU θ μ x =
      if μ 0 x then (-2 / θ) * Real.log ((8 + 8 * Real.exp (-θ)) / 16)
      else (-2 / θ) * Real.log ((15 + Real.exp (-2 * θ)) / 16) := by
  rw [← expUtility_markovTrajMeasure_eq_policyEU euCounterexampleModel hθ
      euCounterexampleModel_hasUpperCostBound hμ x, expUtility_apply]
  have hmeas : Measurable (fun y : ℝ ↦ Real.exp ((-θ / 2) * y)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have hbdd : ∃ C : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) 4, |Real.exp ((-θ / 2) * y)| ≤ C := by
    refine ⟨Real.exp ((-θ / 2) * 4), fun y hy ↦ ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 (by linarith))
  rw [euCounterexampleModel_integral_comp μ hμ x hmeas hbdd, integral_euCounterexampleDist]
  cases h : μ 0 x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsum : ∑ w : Fin 16, Real.exp ((-θ / 2) * euCounterexampleOutcome false w) =
        15 + Real.exp (-2 * θ) := by
      simp [euCounterexampleOutcome, Fin.sum_univ_succ]
      ring_nf
    rw [hsum]
    congr 2
    ring
  · simp only [↓reduceIte]
    have hsum : ∑ w : Fin 16, Real.exp ((-θ / 2) * euCounterexampleOutcome true w) =
        8 + 8 * Real.exp (-θ) := by
      simp [euCounterexampleOutcome, Fin.sum_univ_succ]
      ring_nf
    rw [hsum]
    congr 2
    ring

/-- At `\theta_1 = -1/4`, constant control `false` strictly outperforms `true` in Exponential
Utility on `euCounterexampleModel`; consequently, `fun _ _ ↦ false` is EU-optimal and every
EU-optimal policy at `\theta_1 = -1/4` selects `false` at every initial state. -/
theorem euCounterexampleModel_optimal_at_neg_quarter :
    euCounterexampleModel.IsOptimalForEU (-1 / 4) (fun _ _ ↦ false) ∧
      ∀ (μ : MarkovPolicy ℝ Bool), euCounterexampleModel.IsOptimalForEU (-1 / 4) μ →
        ∀ x : ℝ, μ 0 x = false := by
  let μFalse : MarkovPolicy ℝ Bool := fun _ _ ↦ false
  have hμFalse : IsMeasurableMarkovPolicy euCounterexampleModel.horizon μFalse :=
    fun _ _ ↦ measurable_const
  have hstrict : Real.exp (1 / 2 : ℝ) < 8 * Real.exp (1 / 4 : ℝ) - 7 := by
    have h1 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
      have h_lin := Real.add_one_le_exp (1 / 4 : ℝ)
      linarith
    have h2 : Real.exp (1 / 2 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hgap :
      (15 + Real.exp (-2 * (-1 / 4 : ℝ))) / 16 < (8 + 8 * Real.exp (-(-1 / 4 : ℝ))) / 16 := by
    have ha : -2 * (-1 / 4 : ℝ) = 1 / 2 := by norm_num
    have hb : -(-1 / 4 : ℝ) = 1 / 4 := by norm_num
    rw [ha, hb]
    linarith
  have hpos_mom : 0 < (15 + Real.exp (-2 * (-1 / 4 : ℝ))) / 16 := by positivity
  have hlt_val : (-2 / (-1 / 4 : ℝ)) * Real.log ((15 + Real.exp (-2 * (-1 / 4 : ℝ))) / 16) <
      (-2 / (-1 / 4 : ℝ)) * Real.log ((8 + 8 * Real.exp (-(-1 / 4 : ℝ))) / 16) := by
    have hlog := Real.log_lt_log hpos_mom hgap
    nlinarith
  have hle_all :
      ∀ (p : {π : MarkovPolicy ℝ Bool //
          IsMeasurableMarkovPolicy euCounterexampleModel.horizon π}) (x : ℝ),
        euCounterexampleModel.policyEU (-1 / 4) μFalse x ≤
          euCounterexampleModel.policyEU (-1 / 4) p.1 x := by
    intro p x
    rw [euCounterexampleModel_policyEU_eq (by norm_num) μFalse hμFalse x,
      euCounterexampleModel_policyEU_eq (by norm_num) p.1 p.2 x]
    dsimp only [μFalse]
    cases p.1 0 x
    · exact le_rfl
    · exact hlt_val.le
  have hopt : euCounterexampleModel.IsOptimalForEU (-1 / 4) μFalse := by
    refine ⟨hμFalse, fun x ↦ le_antisymm ?_ ?_⟩
    · exact euCounterexampleModel.optimalEUValue_le_policyEU (by norm_num)
        euCounterexampleModel_hasUpperCostBound hμFalse x
    · rw [ControlSystemModel.optimalEUValue_def]
      exact le_ciInf fun p ↦ hle_all p x
  refine ⟨hopt, fun μ hμ x ↦ ?_⟩
  by_contra hnot
  have htrue : μ 0 x = true := Bool.eq_true_of_not_eq_false hnot
  have heq : euCounterexampleModel.policyEU (-1 / 4) μFalse x =
      euCounterexampleModel.policyEU (-1 / 4) μ x :=
    (hopt.2 x).symm.trans (hμ.2 x)
  rw [euCounterexampleModel_policyEU_eq (by norm_num) μFalse hμFalse x,
    euCounterexampleModel_policyEU_eq (by norm_num) μ hμ.1 x] at heq
  dsimp only [μFalse] at heq
  simp only [htrue, Bool.false_eq_true, ↓reduceIte] at heq
  linarith

/-- At `\theta_2 = -4 < -1/4`, constant control `true` strictly outperforms `false` in Exponential
Utility on `euCounterexampleModel`; consequently, `fun _ _ ↦ true` is EU-optimal and every
EU-optimal policy at `\theta_2 = -4` selects `true` at every initial state. -/
theorem euCounterexampleModel_optimal_at_neg_four :
    euCounterexampleModel.IsOptimalForEU (-4) (fun _ _ ↦ true) ∧
      ∀ (μ : MarkovPolicy ℝ Bool), euCounterexampleModel.IsOptimalForEU (-4) μ →
        ∀ x : ℝ, μ 0 x = true := by
  let μTrue : MarkovPolicy ℝ Bool := fun _ _ ↦ true
  have hμTrue : IsMeasurableMarkovPolicy euCounterexampleModel.horizon μTrue :=
    fun _ _ ↦ measurable_const
  have hexp4_lt : Real.exp 4 < 55 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (Real.exp 1) ^ 4 < (272 / 100 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
    rw [h4]
    linarith [show (272 / 100 : ℝ) ^ 4 < 55 by norm_num]
  have hexp8_gt : (2500 : ℝ) < Real.exp 8 := by
    have hsum : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
      have hval : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (i.factorial : ℝ) = 8 / 3 := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      linarith
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have hpow : (8 / 3 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) hsum 8
    rw [h8]
    linarith [show (2500 : ℝ) < (8 / 3 : ℝ) ^ 8 by norm_num]
  have hgap :
      (8 + 8 * Real.exp (-(-4 : ℝ))) / 16 < (15 + Real.exp (-2 * (-4 : ℝ))) / 16 := by
    have ha : -(-4 : ℝ) = 4 := by norm_num
    have hb : -2 * (-4 : ℝ) = 8 := by norm_num
    rw [ha, hb]
    linarith
  have hpos_mom : 0 < (8 + 8 * Real.exp (-(-4 : ℝ))) / 16 := by positivity
  have hlt_val : (-2 / (-4 : ℝ)) * Real.log ((8 + 8 * Real.exp (-(-4 : ℝ))) / 16) <
      (-2 / (-4 : ℝ)) * Real.log ((15 + Real.exp (-2 * (-4 : ℝ))) / 16) := by
    have hlog := Real.log_lt_log hpos_mom hgap
    nlinarith
  have hle_all :
      ∀ (p : {π : MarkovPolicy ℝ Bool //
          IsMeasurableMarkovPolicy euCounterexampleModel.horizon π}) (x : ℝ),
        euCounterexampleModel.policyEU (-4) μTrue x ≤
          euCounterexampleModel.policyEU (-4) p.1 x := by
    intro p x
    rw [euCounterexampleModel_policyEU_eq (by norm_num) μTrue hμTrue x,
      euCounterexampleModel_policyEU_eq (by norm_num) p.1 p.2 x]
    dsimp only [μTrue]
    cases p.1 0 x
    · exact hlt_val.le
    · exact le_rfl
  have hopt : euCounterexampleModel.IsOptimalForEU (-4) μTrue := by
    refine ⟨hμTrue, fun x ↦ le_antisymm ?_ ?_⟩
    · exact euCounterexampleModel.optimalEUValue_le_policyEU (by norm_num)
        euCounterexampleModel_hasUpperCostBound hμTrue x
    · rw [ControlSystemModel.optimalEUValue_def]
      exact le_ciInf fun p ↦ hle_all p x
  refine ⟨hopt, fun μ hμ x ↦ ?_⟩
  by_contra hnot
  have hfalse : μ 0 x = false := Bool.eq_false_of_not_eq_true hnot
  have heq : euCounterexampleModel.policyEU (-4) μTrue x =
      euCounterexampleModel.policyEU (-4) μ x :=
    (hopt.2 x).symm.trans (hμ.2 x)
  rw [euCounterexampleModel_policyEU_eq (by norm_num) μTrue hμTrue x,
    euCounterexampleModel_policyEU_eq (by norm_num) μ hμ.1 x] at heq
  dsimp only [μTrue] at heq
  simp only [hfalse, ↓reduceIte, Bool.false_eq_true] at heq
  linarith

/-- **Section V & Conclusions EU Mean-Variance Non-Monotonicity Theorem** (`main.tex` lines
607–630, 657–672, 711): on an `Assumption2` control system with continuous, bounded,
non-negative costs (`0 \le c, c_N \le 4`), lowering the risk-sensitivity parameter from
`\theta_1 = -1/4` to `\theta_2 = -4 < \theta_1` causes **every** EU-optimal policy pair
`\mu_1^*` (optimal for `V_{\theta_1}^*`) and `\mu_2^*` (optimal for `V_{\theta_2}^*`) to satisfy
both `E_x^{\mu_1^*}(Z) < E_x^{\mu_2^*}(Z)` and `\mathrm{var}_x^{\mu_1^*}(Z) <
\mathrm{var}_x^{\mu_2^*}(Z)` at every initial state `x`. -/
theorem euCounterexampleModel_mean_and_var_strictly_increase :
    ∃ (θ₁ θ₂ : ℝ), θ₂ < θ₁ ∧ θ₁ < 0 ∧
      ∃ (μ₁ μ₂ : MarkovPolicy ℝ Bool),
        euCounterexampleModel.IsOptimalForEU θ₁ μ₁ ∧
        euCounterexampleModel.IsOptimalForEU θ₂ μ₂ ∧
      ∀ (π₁ π₂ : MarkovPolicy ℝ Bool)
        (hπ₁ : euCounterexampleModel.IsOptimalForEU θ₁ π₁)
        (hπ₂ : euCounterexampleModel.IsOptimalForEU θ₂ π₂) (x : ℝ),
        (∫ ω, euCounterexampleModel.cumulativeCost ω
            ∂(markovTrajMeasure euCounterexampleModel π₁ hπ₁.1 x)) <
          (∫ ω, euCounterexampleModel.cumulativeCost ω
            ∂(markovTrajMeasure euCounterexampleModel π₂ hπ₂.1 x)) ∧
        ProbabilityTheory.variance euCounterexampleModel.cumulativeCost
            (markovTrajMeasure euCounterexampleModel π₁ hπ₁.1 x) <
          ProbabilityTheory.variance euCounterexampleModel.cumulativeCost
            (markovTrajMeasure euCounterexampleModel π₂ hπ₂.1 x) := by
  refine ⟨-1 / 4, -4, by norm_num, by norm_num, fun _ _ ↦ false, fun _ _ ↦ true,
    euCounterexampleModel_optimal_at_neg_quarter.1,
    euCounterexampleModel_optimal_at_neg_four.1, ?_⟩
  intro π₁ π₂ hπ₁ hπ₂ x
  have h1 := (euCounterexampleModel_mean_and_var π₁ hπ₁.1 x).1
    (euCounterexampleModel_optimal_at_neg_quarter.2 π₁ hπ₁ x)
  have h2 := (euCounterexampleModel_mean_and_var π₂ hπ₂.1 x).2
    (euCounterexampleModel_optimal_at_neg_four.2 π₂ hπ₂ x)
  rw [h1.1, h1.2, h2.1, h2.2]
  exact ⟨by norm_num, by norm_num⟩

end EUMeanVarianceCounterexample

end Papers.arxiv_2108_01771
