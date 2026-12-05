module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07356.DistanceEpochSchedule
public import Papers.arxiv_2108_07356.ValueEpochSchedule

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unconditional Schedules and Decision-Independent Expectation Guarantees (`arxiv-2108.07356`)

Decision-independent (`γ = 0`) equilibrium and gradient-drift bridges, unconditional-regime
expected time-to-track guarantees across both low and high drift-to-noise regimes, and online
stochastic optimization specializations for Joshua Cutler, Dmitriy Drusvyatskiy, and Zaid
Harchaoui, *Stochastic Optimization under Distributional Drift*
(`arXiv:2108.07356`, JMLR 24(147):1–56, 2023), proved under standard Lean axioms.

## Main declarations

* `eqPoint_const_eq_compMinimizer`, `staticGradDrift`, `IsStaticGradDriftBdd`,
  `isGradDriftBdd_const_iff`, `gradDrift_const_eq_staticGradDrift`, `gradDrift_const_bridge`,
  `HasStaticFuncGapSecondMoments`, `HasStaticFuncGapSubgaussian`: decision-independent (`γ = 0`)
  bridges from the equilibrium framework to composite minimizers and online gradient drift.
* `expected_func_gap_dec`, `dist_schedule_exp_dec`, `restartedEpochStart`,
  `IsRestartedAvgPSGRun`, `gap_schedule_exp_dec`: explicit `(1 - μHat * η / 2) ^ t` expected
  equilibrium-gap rate and unconditional-regime expected time-to-track theorems for
  decision-dependent proximal stochastic gradient and restarted averaged proximal stochastic
  gradient.
* `expected_distance_static`, `expected_distance_static_det`, `time_to_track_exp_static`,
  `dist_schedule_exp_static`, `expected_func_gap_static`, `time_to_track_gap_exp_static`,
  `gap_schedule_exp_static`: decision-independent (`γ = 0`) expected distance and function-gap
  tracking guarantees.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Section 3.1 (`thm:exp_dist` / Theorem 3, `thm:dist_schedul` / Theorem 4):
  `expected_distance_static`, `expected_distance_static_det`, `time_to_track_exp_static`,
  `dist_schedule_exp_static`.
* Section 4.1 (`assmp:funcgap0` / Assumption 4, `thm:exp_gap` / Theorem 8,
  `thm:gap_schedul` / Theorem 9): `staticGradDrift`, `IsStaticGradDriftBdd`,
  `HasStaticFuncGapSecondMoments`, `expected_func_gap_static`, `time_to_track_gap_exp_static`,
  `gap_schedule_exp_static`.
* Section 4.2 (`assmp:funcgap2` / Assumption 5): `HasStaticFuncGapSubgaussian`,
  `HasStaticFuncGapSubgaussian.toHasFuncGapSubgaussian`.
* Section 5.2 (`thm:dist_schedul_dist` / Theorem 16): `dist_schedule_exp_dec`.
* Section 5.3 (`thm:exp_gap_dec` / Theorem 19, `thm:gap_schedul_dec` / Theorem 20):
  `expected_func_gap_dec`, `IsRestartedAvgPSGRun`, `gap_schedule_exp_dec`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### Decision-Independent (`γ = 0`) Equilibrium and Gradient-Drift Bridges -/

section StaticBridges

/-- For a decision-independent objective family `fun _ ↦ f₀`, the equilibrium point `eqPoint`
coincides with the composite minimizer `compMinimizer f₀ r`. -/
theorem eqPoint_const_eq_compMinimizer {H : Type*} [Zero H] (f₀ : H → ℝ) (r : H → EReal) :
    eqPoint (fun _ : H ↦ f₀) r = compMinimizer f₀ r := by
  classical
  have hex : ∃ xBar : H, eqMap (fun _ : H ↦ f₀) r xBar = xBar :=
    ⟨compMinimizer f₀ r, eqMap_def _ _ _⟩
  simp only [eqPoint_def, hex, ↓reduceDIte]
  exact hex.choose_spec.symm.trans (eqMap_def _ _ _)

section StaticGradDrift

variable {H : Type*} [NormedAddCommGroup H]

/-- Decision-independent temporal gradient drift
`G_{i,t} = ⨆ u : H, ‖gradf₀ i u - gradf₀ t u‖`. -/
def staticGradDrift (gradf₀ : ℕ → H → H) (i t : ℕ) : ℝ := ⨆ u : H, ‖gradf₀ i u - gradf₀ t u‖

/-- Unfolding identity for `staticGradDrift`. -/
theorem staticGradDrift_def (gradf₀ : ℕ → H → H) (i t : ℕ) :
    staticGradDrift gradf₀ i t = ⨆ u : H, ‖gradf₀ i u - gradf₀ t u‖ := by rfl

/-- Boundedness condition ensuring the supremum defining `staticGradDrift` is finite. -/
def IsStaticGradDriftBdd (gradf₀ : ℕ → H → H) (i t : ℕ) : Prop :=
  BddAbove (Set.range fun u : H ↦ ‖gradf₀ i u - gradf₀ t u‖)

/-- Unfolding identity for `IsStaticGradDriftBdd`. -/
theorem isStaticGradDriftBdd_def (gradf₀ : ℕ → H → H) (i t : ℕ) :
    IsStaticGradDriftBdd gradf₀ i t =
      BddAbove (Set.range fun u : H ↦ ‖gradf₀ i u - gradf₀ t u‖) := by rfl

/-- Logical characterization of `IsStaticGradDriftBdd`. -/
@[simp, grind =]
theorem isStaticGradDriftBdd_iff {gradf₀ : ℕ → H → H} {i t : ℕ} :
    IsStaticGradDriftBdd gradf₀ i t ↔
      BddAbove (Set.range fun u : H ↦ ‖gradf₀ i u - gradf₀ t u‖) := by rfl

private lemma range_prod_const_eq_range (gradf₀ : ℕ → H → H) (i t : ℕ) :
    (Set.range fun p : H × H ↦ ‖gradf₀ i p.2 - gradf₀ t p.2‖) =
      Set.range fun u : H ↦ ‖gradf₀ i u - gradf₀ t u‖ := by
  ext y; exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨u, hu⟩ ↦ ⟨(0, u), hu⟩⟩

/-- Equivalence between `IsGradDriftBdd` on a decision-independent gradient family and
`IsStaticGradDriftBdd`. -/
theorem isGradDriftBdd_const_iff (gradf₀ : ℕ → H → H) (i t : ℕ) :
    IsGradDriftBdd (fun k (_ : H) u ↦ gradf₀ k u) i t ↔ IsStaticGradDriftBdd gradf₀ i t := by
  change BddAbove (Set.range fun p : H × H ↦ ‖gradf₀ i p.2 - gradf₀ t p.2‖) ↔ _
  rw [range_prod_const_eq_range, isStaticGradDriftBdd_iff]

/-- Decision-dependent `gradDrift` on `fun k _ u ↦ gradf₀ k u` equals `staticGradDrift`. -/
theorem gradDrift_const_eq_staticGradDrift (gradf₀ : ℕ → H → H) (i t : ℕ) :
    gradDrift (fun k (_ : H) u ↦ gradf₀ k u) i t = staticGradDrift gradf₀ i t := by
  rw [gradDrift_def, staticGradDrift_def, iSup, iSup, range_prod_const_eq_range]

/-- Combined boundedness and value bridge from `gradDrift` on a decision-independent gradient
family to `staticGradDrift`. -/
theorem gradDrift_const_bridge (gradf₀ : ℕ → H → H) (i t : ℕ) :
    (IsGradDriftBdd (fun k (_ : H) u ↦ gradf₀ k u) i t ↔ IsStaticGradDriftBdd gradf₀ i t) ∧
      gradDrift (fun k (_ : H) u ↦ gradf₀ k u) i t = staticGradDrift gradf₀ i t :=
  ⟨isGradDriftBdd_const_iff gradf₀ i t, gradDrift_const_eq_staticGradDrift gradf₀ i t⟩

end StaticGradDrift

section StaticAssumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Decision-independent function-gap bounded second-moment condition for a shared regularizer:
`0 < μ, Δ, σ`, finite gradient drift `staticGradDrift`, `𝔼[G_{i,t}^2] ≤ (μ * Δ * (t - i))^2`,
`𝔼[‖z_t‖^2] ≤ σ^2`, and `𝔼[⟪z_i, xStar_t⟫] = 0` for all `i < t`. -/
def HasStaticFuncGapSecondMoments (P : Measure Ω) (gradf₀ : Ω → ℕ → H → H)
    (z xStar : ℕ → Ω → H) (μ Δ σ : ℝ) : Prop :=
  0 < μ ∧ 0 < Δ ∧ 0 < σ ∧
    (∀ (ω : Ω) (i t : ℕ), i < t → IsStaticGradDriftBdd (gradf₀ ω) i t) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P ∧ ∫ ω, ‖z t ω‖ ^ 2 ∂P ≤ σ ^ 2) ∧
    (∀ (i t : ℕ), i < t →
      Integrable (fun ω ↦ staticGradDrift (gradf₀ ω) i t ^ 2) P ∧
      ∫ ω, staticGradDrift (gradf₀ ω) i t ^ 2 ∂P ≤ (μ * Δ * ((t : ℝ) - (i : ℝ))) ^ 2 ∧
      Integrable (fun ω ↦ ⟪z i ω, xStar t ω⟫_ℝ) P ∧ ∫ ω, ⟪z i ω, xStar t ω⟫_ℝ ∂P = 0)

/-- Unfolding identity for `HasStaticFuncGapSecondMoments`. -/
theorem hasStaticFuncGapSecondMoments_def (P : Measure Ω) (gradf₀ : Ω → ℕ → H → H)
    (z xStar : ℕ → Ω → H) (μ Δ σ : ℝ) :
    HasStaticFuncGapSecondMoments P gradf₀ z xStar μ Δ σ =
      (0 < μ ∧ 0 < Δ ∧ 0 < σ ∧
        (∀ (ω : Ω) (i t : ℕ), i < t → IsStaticGradDriftBdd (gradf₀ ω) i t) ∧
        (∀ t : ℕ, Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P ∧ ∫ ω, ‖z t ω‖ ^ 2 ∂P ≤ σ ^ 2) ∧
        (∀ (i t : ℕ), i < t →
          Integrable (fun ω ↦ staticGradDrift (gradf₀ ω) i t ^ 2) P ∧
          ∫ ω, staticGradDrift (gradf₀ ω) i t ^ 2 ∂P ≤ (μ * Δ * ((t : ℝ) - (i : ℝ))) ^ 2 ∧
          Integrable (fun ω ↦ ⟪z i ω, xStar t ω⟫_ℝ) P ∧
          ∫ ω, ⟪z i ω, xStar t ω⟫_ℝ ∂P = 0)) := by rfl

/-- Logical characterization of `HasStaticFuncGapSecondMoments`. -/
@[simp, grind =]
theorem hasStaticFuncGapSecondMoments_iff {P : Measure Ω} {gradf₀ : Ω → ℕ → H → H}
    {z xStar : ℕ → Ω → H} {μ Δ σ : ℝ} :
    HasStaticFuncGapSecondMoments P gradf₀ z xStar μ Δ σ ↔
      0 < μ ∧ 0 < Δ ∧ 0 < σ ∧
        (∀ (ω : Ω) (i t : ℕ), i < t → IsStaticGradDriftBdd (gradf₀ ω) i t) ∧
        (∀ t : ℕ, Integrable (fun ω ↦ ‖z t ω‖ ^ 2) P ∧ ∫ ω, ‖z t ω‖ ^ 2 ∂P ≤ σ ^ 2) ∧
        (∀ (i t : ℕ), i < t →
          Integrable (fun ω ↦ staticGradDrift (gradf₀ ω) i t ^ 2) P ∧
          ∫ ω, staticGradDrift (gradf₀ ω) i t ^ 2 ∂P ≤ (μ * Δ * ((t : ℝ) - (i : ℝ))) ^ 2 ∧
          Integrable (fun ω ↦ ⟪z i ω, xStar t ω⟫_ℝ) P ∧
          ∫ ω, ⟪z i ω, xStar t ω⟫_ℝ ∂P = 0) := by rfl

/-- Equivalence between `HasFuncGapSecondMoments` on a decision-independent gradient family and
`HasStaticFuncGapSecondMoments`. -/
theorem hasFuncGapSecondMoments_const_iff {P : Measure Ω} {gradf₀ : Ω → ℕ → H → H}
    {z xStar : ℕ → Ω → H} {μ Δ σ : ℝ} :
    HasFuncGapSecondMoments P (fun ω k (_ : H) u ↦ gradf₀ ω k u) z xStar μ Δ σ ↔
      HasStaticFuncGapSecondMoments P gradf₀ z xStar μ Δ σ := by
  simp only [hasFuncGapSecondMoments_iff, hasStaticFuncGapSecondMoments_iff,
    isGradDriftBdd_const_iff, gradDrift_const_eq_staticGradDrift]

/-- Bridge lifting `HasStaticFuncGapSecondMoments` to `HasFuncGapSecondMoments` on the constant
decision-dependent extension `fun ω k _ u ↦ gradf₀ ω k u`. -/
theorem HasStaticFuncGapSecondMoments.toHasFuncGapSecondMoments {P : Measure Ω}
    {gradf₀ : Ω → ℕ → H → H} {z xStar : ℕ → Ω → H} {μ Δ σ : ℝ}
    (h : HasStaticFuncGapSecondMoments P gradf₀ z xStar μ Δ σ) :
    HasFuncGapSecondMoments P (fun ω k (_ : H) u ↦ gradf₀ ω k u) z xStar μ Δ σ :=
  hasFuncGapSecondMoments_const_iff.2 h

/-- Under a shared regularizer `r₀`, `HasStaticFuncGapSecondMoments` implies
`HasBoundedSecondMoments` with the same drift and noise parameters `(Δ, σ)`. -/
theorem HasStaticFuncGapSecondMoments.hasBoundedSecondMoments [CompleteSpace H] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {μ L Δ σ : ℝ} {f : Ω → ℕ → H → ℝ} {gradf₀ : Ω → ℕ → H → H}
    {r₀ : H → EReal} {x xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf₀ ω t)) (hr : InGamma0 r₀)
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) r₀)
    (hsf : IsStochasticFramework P ℱ x xStar z)
    (h : HasStaticFuncGapSecondMoments P gradf₀ z xStar μ Δ σ) :
    HasBoundedSecondMoments P xStar z Δ σ :=
  h.toHasFuncGapSecondMoments.hasBoundedSecondMoments (f := fun ω t _ ↦ f ω t) (γ := 0)
    (fun ω t _ ↦ hf ω t) hr le_rfl (hasStaticFuncGapSecondMoments_iff.1 h).1
    (fun _ _ _ _ _ ↦ by simp) (by linarith)
    (fun t ω ↦ by rw [hxStar t ω, eqPoint_const_eq_compMinimizer]) hsf

/-- Decision-independent sub-Gaussian gradient-drift and conditional norm-sub-Gaussian noise
assumption: `staticGradDrift_{i,t}^2` is sub-exponential with parameter `(μ * Δ * (t - i))^2`
and `z_i` is mean-zero norm sub-Gaussian conditioned on `futSigma mΩ ℱ xStar i t` with
parameter `σ / 2`. -/
def HasStaticFuncGapSubgaussian (P : Measure Ω) [MeasurableSpace H] (ℱ : Filtration ℕ mΩ)
    (gradf₀ : Ω → ℕ → H → H) (z xStar : ℕ → Ω → H) (μ Δ σ : ℝ) : Prop :=
  0 < μ ∧ 0 < Δ ∧ 0 < σ ∧
    (∀ (ω : Ω) (i t : ℕ), i < t → IsStaticGradDriftBdd (gradf₀ ω) i t) ∧
    (∀ (i t : ℕ), i < t → ∀ s : ℝ, 0 ≤ s → s ≤ ((μ * Δ * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * staticGradDrift (gradf₀ ω) i t ^ 2)) P ∧
      ∫ ω, Real.exp (s * staticGradDrift (gradf₀ ω) i t ^ 2) ∂P ≤
        Real.exp (s * (μ * Δ * ((t : ℝ) - (i : ℝ))) ^ 2)) ∧
    (∀ (i t : ℕ), i < t → Integrable (z i) P ∧ P[z i | futSigma mΩ ℱ xStar i t] =ᵐ[P] 0 ∧
      ∀ τ : ℝ, 0 < τ →
        P[{ω | τ ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xStar i t] ≤ᵐ[P]
          fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2))

/-- Unfolding identity for `HasStaticFuncGapSubgaussian`. -/
theorem hasStaticFuncGapSubgaussian_def (P : Measure Ω) [MeasurableSpace H] (ℱ : Filtration ℕ mΩ)
    (gradf₀ : Ω → ℕ → H → H) (z xStar : ℕ → Ω → H) (μ Δ σ : ℝ) :
    HasStaticFuncGapSubgaussian P ℱ gradf₀ z xStar μ Δ σ =
      (0 < μ ∧ 0 < Δ ∧ 0 < σ ∧
        (∀ (ω : Ω) (i t : ℕ), i < t → IsStaticGradDriftBdd (gradf₀ ω) i t) ∧
        (∀ (i t : ℕ), i < t → ∀ s : ℝ, 0 ≤ s → s ≤ ((μ * Δ * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
          Integrable (fun ω ↦ Real.exp (s * staticGradDrift (gradf₀ ω) i t ^ 2)) P ∧
          ∫ ω, Real.exp (s * staticGradDrift (gradf₀ ω) i t ^ 2) ∂P ≤
            Real.exp (s * (μ * Δ * ((t : ℝ) - (i : ℝ))) ^ 2)) ∧
        (∀ (i t : ℕ), i < t → Integrable (z i) P ∧ P[z i | futSigma mΩ ℱ xStar i t] =ᵐ[P] 0 ∧
          ∀ τ : ℝ, 0 < τ →
            P[{ω | τ ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xStar i t] ≤ᵐ[P]
              fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2))) := by rfl

/-- Logical characterization of `HasStaticFuncGapSubgaussian`. -/
@[simp, grind =]
theorem hasStaticFuncGapSubgaussian_iff {P : Measure Ω} [MeasurableSpace H] {ℱ : Filtration ℕ mΩ}
    {gradf₀ : Ω → ℕ → H → H} {z xStar : ℕ → Ω → H} {μ Δ σ : ℝ} :
    HasStaticFuncGapSubgaussian P ℱ gradf₀ z xStar μ Δ σ ↔
      0 < μ ∧ 0 < Δ ∧ 0 < σ ∧
        (∀ (ω : Ω) (i t : ℕ), i < t → IsStaticGradDriftBdd (gradf₀ ω) i t) ∧
        (∀ (i t : ℕ), i < t → ∀ s : ℝ, 0 ≤ s → s ≤ ((μ * Δ * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
          Integrable (fun ω ↦ Real.exp (s * staticGradDrift (gradf₀ ω) i t ^ 2)) P ∧
          ∫ ω, Real.exp (s * staticGradDrift (gradf₀ ω) i t ^ 2) ∂P ≤
            Real.exp (s * (μ * Δ * ((t : ℝ) - (i : ℝ))) ^ 2)) ∧
        (∀ (i t : ℕ), i < t → Integrable (z i) P ∧ P[z i | futSigma mΩ ℱ xStar i t] =ᵐ[P] 0 ∧
          ∀ τ : ℝ, 0 < τ →
            P[{ω | τ ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xStar i t] ≤ᵐ[P]
              fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2)) := by rfl

/-- Equivalence between `HasFuncGapSubgaussian` on a decision-independent gradient family and
`HasStaticFuncGapSubgaussian`. -/
theorem hasFuncGapSubgaussian_const_iff {P : Measure Ω} [MeasurableSpace H] {ℱ : Filtration ℕ mΩ}
    {gradf₀ : Ω → ℕ → H → H} {z xStar : ℕ → Ω → H} {μ Δ σ : ℝ} :
    HasFuncGapSubgaussian P ℱ (fun ω k (_ : H) u ↦ gradf₀ ω k u) z xStar μ Δ σ ↔
      HasStaticFuncGapSubgaussian P ℱ gradf₀ z xStar μ Δ σ := by
  simp only [hasFuncGapSubgaussian_iff, hasStaticFuncGapSubgaussian_iff,
    isGradDriftBdd_const_iff, gradDrift_const_eq_staticGradDrift]

/-- Bridge lifting `HasStaticFuncGapSubgaussian` to `HasFuncGapSubgaussian` on the constant
decision-dependent extension `fun ω k _ u ↦ gradf₀ ω k u`. -/
theorem HasStaticFuncGapSubgaussian.toHasFuncGapSubgaussian {P : Measure Ω} [MeasurableSpace H]
    {ℱ : Filtration ℕ mΩ} {gradf₀ : Ω → ℕ → H → H} {z xStar : ℕ → Ω → H} {μ Δ σ : ℝ}
    (h : HasStaticFuncGapSubgaussian P ℱ gradf₀ z xStar μ Δ σ) :
    HasFuncGapSubgaussian P ℱ (fun ω k (_ : H) u ↦ gradf₀ ω k u) z xStar μ Δ σ :=
  hasFuncGapSubgaussian_const_iff.2 h

end StaticAssumptions

end StaticBridges

/-! ### Unconditional-Regime Expected Time-to-Track Guarantees -/

section UnconditionalSchedules

private lemma rpow_one_third_cube {a : ℝ} (ha : 0 ≤ a) : (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  simpa only [Nat.cast_ofNat, one_div] using Real.rpow_inv_natCast_pow ha (by norm_num : 3 ≠ 0)

private lemma asympDistError_pos {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    0 < asympDistError μBar L ΔBar σ := by
  rw [asympDistError_def, asympDistObj_def]
  have hη := optStepSizeDist_pos hμBar hL hΔ hσ; positivity

private lemma asympGapError_pos {μHat L ΔBar σ : ℝ}
    (hμHat : 0 < μHat) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    0 < asympGapError μHat L ΔBar σ := by
  rw [asympGapError_eq_mul_asympDistError hμHat.ne']
  exact mul_pos hμHat (asympDistError_pos hμHat hL hΔ hσ)

private lemma mul_mul_asympDistError_lt_sigma_sq {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    μBar * L * asympDistError μBar L ΔBar σ < σ ^ 2 := by
  rw [asympDistError_of_isLowDriftToNoiseDist hμBar hL hΔ hσ hlow]
  set EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
  have hE_cube : EBar ^ 3 = (ΔBar * σ ^ 2 / μBar ^ 2) ^ 2 := by
    simp only [EBar]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  have hlt3 : 2 * ΔBar ^ 2 / (μBar * σ ^ 2) < 1 / (8 * L ^ 3) := by
    have hp := pow_lt_pow_left₀ ((isLowDriftToNoiseDist_iff_rpow_lt hμBar hL hΔ hσ).1 hlow)
      (by positivity) (by norm_num : 3 ≠ 0)
    rw [rpow_one_third_cube (by positivity)] at hp; exact hp.trans_eq (by ring)
  have h16 : 16 * L ^ 3 * ΔBar ^ 2 < μBar * σ ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt3; linarith
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1
  rw [mul_pow, mul_pow, mul_pow, rpow_one_third_cube (by norm_num), hE_cube]
  rw [show μBar ^ 3 * L ^ 3 * (27 / 4 * (ΔBar * σ ^ 2 / μBar ^ 2) ^ 2) =
    ((27 / 4 : ℝ) * L ^ 3 * ΔBar ^ 2 * σ ^ 4) / μBar by field_simp [hμBar.ne'], div_lt_iff₀ hμBar]
  have h27 : (27 / 4 : ℝ) * L ^ 3 * ΔBar ^ 2 ≤ 16 * L ^ 3 * ΔBar ^ 2 := by
    have hnn : 0 ≤ L ^ 3 * ΔBar ^ 2 := by positivity
    linarith
  linarith [mul_lt_mul_of_pos_right (h27.trans_lt h16) (by positivity : 0 < σ ^ 4),
    show μBar * σ ^ 2 * σ ^ 4 = (σ ^ 2) ^ 3 * μBar by ring]

private lemma three_le_two_mul_one_add_rpow_54 :
    (3 : ℝ) ≤ 2 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) := by
  have h3 : (3 : ℝ) ≤ (54 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 3 ≠ 0),
      rpow_one_third_cube (by norm_num)]; norm_num
  linarith

private lemma epochStepDist_mem_Ioc {μBar L ΔBar σ : ℝ} (hμBar : 0 < μBar) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) (k : ℕ) :
    0 < epochStepDist μBar L ΔBar σ k ∧ epochStepDist μBar L ΔBar σ k ≤ 1 / (2 * L) := by
  set ηStar := (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)
  have hη_pos : 0 < ηStar := Real.rpow_pos_of_pos (by positivity) _
  have hη_lt : ηStar < 1 / (2 * L) := (isLowDriftToNoiseDist_iff_rpow_lt hμBar hL hΔ hσ).1 hlow
  induction k with
  | zero => rw [epochStepDist_zero]; exact ⟨by positivity, le_rfl⟩
  | succ k ih =>
      rw [epochStepDist_succ]
      change 0 < (epochStepDist μBar L ΔBar σ k + ηStar) / 2 ∧
        (epochStepDist μBar L ΔBar σ k + ηStar) / 2 ≤ 1 / (2 * L)
      exact ⟨by linarith [ih.1], by linarith [ih.2, hη_lt]⟩

private lemma exists_epochStartDist_interval {μBar L ΔBar σ D : ℝ} :
    ∀ {K t : ℕ}, t < epochStartDist μBar L ΔBar σ D K →
      ∃ k < K, epochStartDist μBar L ΔBar σ D k ≤ t ∧ t < epochStartDist μBar L ΔBar σ D (k + 1)
  | 0, _, ht => by simp [epochStartDist_zero] at ht
  | K + 1, t, ht => by
      by_cases hlt : t < epochStartDist μBar L ΔBar σ D K
      · obtain ⟨k, hk, hlo, hhi⟩ := exists_epochStartDist_interval hlt
        exact ⟨k, Nat.lt_succ_of_lt hk, hlo, hhi⟩
      · exact ⟨K, Nat.lt_succ_self K, Nat.le_of_not_lt hlt, ht⟩

private lemma one_sub_pow_le_exp_neg {u : ℝ} (hu1 : u ≤ 1) (n : ℕ) :
    (1 - u) ^ n ≤ Real.exp (-u * (n : ℝ)) := by
  simpa only [← Real.exp_nat_mul, mul_comm (n : ℝ) (-u)] using pow_le_pow_left₀
    (by linarith : 0 ≤ 1 - u) (by linarith [Real.add_one_le_exp (-u)] : 1 - u ≤ Real.exp (-u)) n

/-- **Expected equilibrium function gap with explicit `(1 - μHat * η / 2) ^ t` rate**:
under `IsStochasticFramework`, `HasFuncGapSecondMoments`, static regularizer `r₀`,
`0 ≤ γ < μ / 2`, and `0 < η ≤ 1 / (2 * L)`, the expected equilibrium function gap decays at
linear rate `(1 - μHat * η / 2) ^ t` up to the noise-plus-drift floor. -/
theorem expected_func_gap_dec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ L γ ΔBar σ η : ℝ} {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r₀ : H → EReal} {x g xhat xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : InGamma0 r₀) (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) r₀)
    (hrun : ∀ ω, IsAvgPSGRun (μ - 2 * γ) μ (fun _ ↦ r₀) (fun _ ↦ η)
      (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hgap : HasFuncGapSecondMoments P gradf z xBar (μ - 2 * γ) ΔBar σ)
    (hη_pos : 0 < η) (hη : η ≤ 1 / (2 * L))
    (hInt0 : Integrable (fun ω ↦
      TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) - compMinVal (f ω 0 (xBar 0 ω)) r₀) P)
    (hMeas_x0 : ∀ t, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (x 0 ω) - compMinVal (f ω t (xBar t ω)) r₀) P)
    (hMeas_xhat : ∀ t, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀) P) (t : ℕ) :
    let μHat := μ - 2 * γ
    ∫ ω, (TauCeti.compositeObj (f ω t (xBar t ω)) r₀ (xhat t ω) -
        compMinVal (f ω t (xBar t ω)) r₀) ∂P ≤
      3 * (1 - μHat * η / 2) ^ t * ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P + η * σ ^ 2 + 88 * ΔBar ^ 2 / (μHat * η ^ 2) := by
  intro μHat; by_cases hΩ : IsEmpty Ω
  · simp only [integral_of_isEmpty, mul_zero, zero_add]
    have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
    have hΔ := (hasFuncGapSecondMoments_iff.1 hgap).2.1
    have hσ := (hasFuncGapSecondMoments_iff.1 hgap).2.2.1; positivity
  · obtain ⟨ω₀⟩ := not_isEmpty_iff.1 hΩ
    have hres := (expected_func_gap hf hr hγ0 hγ hγlip hxBar hrun hx0_dom hsf hz_eq hgap
      hη_pos hη hInt0 hMeas_x0 hMeas_xhat).2.2.1 t
    have hμHat_pos : 0 < μHat := by dsimp only [μHat]; linarith
    have hμHat_le : μHat ≤ μ := by dsimp only [μHat]; linarith
    obtain ⟨_, _, _, h1ρ_nn, hρ_ge⟩ := rhoHat_props (hf ω₀ 0 0).pos_mu (hf ω₀ 0 0).pos_L
      (hf ω₀ 0 0).mu_le_L hμHat_pos hμHat_le hη_pos hη
    have hpow : (1 - μHat * η / (2 - μ * η)) ^ t ≤ (1 - μHat * η / 2) ^ t :=
      pow_le_pow_left₀ h1ρ_nn (by linarith) t
    have hint_nn : 0 ≤ ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (x 0 ω) -
        compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P :=
      integral_nonneg fun ω ↦ sub_nonneg.2 (compMinVal_le_compositeObj (hf ω 0 _) hr (hx0_dom ω))
    linarith [hres, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 3)) hint_nn]

private lemma dist_low_horizon_le {μBar L ΔBar σ D₀ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hμL : μBar ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hD₀ : 0 < D₀) (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    let E_asymp := asympDistError μBar L ΔBar σ
    (totalHorizonDist μBar L ΔBar σ D₀ : ℝ) ≤
      66 * ((L / μBar) * max (Real.log (D₀ / E_asymp)) 0 + σ ^ 2 / (μBar ^ 2 * E_asymp)) := by
  intro E_asymp; have hE_pos : 0 < E_asymp := asympDistError_pos hμBar hL hΔ hσ
  obtain ⟨hT1, _⟩ := totalHorizonDist_le hμBar hL hμL hΔ hσ hD₀ hlow
  set EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
  have hEBar_pos : 0 < EBar := Real.rpow_pos_of_pos (by positivity) _
  have hbds := asympDistError_bounds_of_isLowDriftToNoiseDist hμBar hL hΔ hσ hlow
  have hinv : μBar * L / σ ^ 2 ≤ 1 / E_asymp := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hσ) hE_pos, one_mul]
    exact (mul_mul_asympDistError_lt_sigma_sq hμBar hL hΔ hσ hlow).le
  have hratio : μBar * L * D₀ / σ ^ 2 ≤ D₀ / E_asymp := by
    simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right hinv hD₀.le
  have hlm := mul_le_mul_of_nonneg_left
    (max_le_max (Real.log_le_log (by positivity) hratio) (le_refl (0 : ℝ)))
    (by positivity : 0 ≤ L / μBar)
  have hdiv : 1 / EBar ≤ 2 / E_asymp :=
    (div_le_div_iff₀ hEBar_pos hE_pos).2 (by linarith [hbds.2])
  have hsig_le : σ ^ 2 / (μBar ^ 2 * EBar) ≤ 2 * (σ ^ 2 / (μBar ^ 2 * E_asymp)) := by
    linarith [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ σ ^ 2 / μBar ^ 2),
      show σ ^ 2 / μBar ^ 2 * (1 / EBar) = σ ^ 2 / (μBar ^ 2 * EBar) by ring,
      show σ ^ 2 / μBar ^ 2 * (2 / E_asymp) = 2 * (σ ^ 2 / (μBar ^ 2 * E_asymp)) by ring]
  have hlog_nn : 0 ≤ (L / μBar) * max (Real.log (D₀ / E_asymp)) 0 :=
    mul_nonneg (by positivity) (le_max_right _ _)
  linarith [hT1, hlm, hsig_le]

/-- **Unconditional expected time-to-track for decision-dependent PSG**: without any low or high
drift-to-noise restriction, given `0 ≤ γ < μ`, `0 < L`, `μ - γ ≤ L`, `0 < ΔBar, σ`, and any
threshold `D₀ : ℝ`, there exist a deterministic step-size schedule `η : ℕ → ℝ`
(`0 < η t ≤ 1 / (2 * L)`) and a deterministic horizon `T : ℕ` depending only on
`(μ - γ, L, ΔBar, σ, D₀)` such that
`T ≤ 66 * ((L / μBar) * max(log(D₀ / E_asymp), 0) + σ^2 / (μBar^2 * E_asymp))` and every
decision-dependent PSG run with initial squared error `≤ D₀` achieves
`𝔼[‖x_T - xBar_T‖^2] ≤ 2 * (1 + 54^(1/3)) * E_asymp`. -/
theorem dist_schedule_exp_dec {μ L γ ΔBar σ : ℝ}
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ) (hL : 0 < L) (hμL : μ - γ ≤ L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (D₀ : ℝ) :
    let μBar := μ - γ; let E_asymp := asympDistError μBar L ΔBar σ
    ∃ (η : ℕ → ℝ) (T : ℕ),
      (∀ t, 0 < η t ∧ η t ≤ 1 / (2 * L)) ∧
      (T : ℝ) ≤ 66 * ((L / μBar) * max (Real.log (D₀ / E_asymp)) 0 +
        σ ^ 2 / (μBar ^ 2 * E_asymp)) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [Nontrivial H] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
        [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
        {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
        {r : ℕ → H → EReal} {x g xBar z : ℕ → Ω → H},
        (∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) →
        (∀ t, InGamma0 (r t)) →
        (∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖) →
        (∀ t ω, xBar t ω = eqPoint (f ω t) (r t)) →
        IsStochasticFramework P ℱ x xBar z →
        (∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω) →
        HasBoundedSecondMoments P xBar z ΔBar σ →
        (∀ ω, IsPSGRun r η (fun t ↦ g t ω) (fun t ↦ x t ω)) →
        (∀ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ≤ D₀) →
        ∫ ω, ‖x T ω - xBar T ω‖ ^ 2 ∂P ≤ 2 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * E_asymp := by
  intro μBar E_asymp; have hμBar : 0 < μBar := sub_pos.2 hγμ
  have hE_pos : 0 < E_asymp := asympDistError_pos hμBar hL hΔ hσ
  have h3_le := three_le_two_mul_one_add_rpow_54
  by_cases hcase1 : D₀ ≤ Real.exp 1 * E_asymp
  · refine ⟨fun _ ↦ 1 / (2 * L), 0, fun _ ↦ ⟨by positivity, le_rfl⟩, ?_, ?_⟩
    · rw [Nat.cast_zero]; have := mul_nonneg (by positivity : 0 ≤ L / μBar)
        (le_max_right (Real.log (D₀ / E_asymp)) 0); positivity
    · intro H _ _ _ _ Ω mΩ P _ ℱ f gradf r x g xBar z _ _ _ _ hsf _ _ _ hD0_pt
      have hmono := integral_mono (hsf.memLp_two_sub_zero.integrable_norm_pow two_ne_zero)
        (integrable_const D₀) hD0_pt
      rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hmono
      exact hmono.trans (hcase1.trans ((mul_le_mul_of_nonneg_right
        (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) hE_pos.le).trans
        (mul_le_mul_of_nonneg_right h3_le hE_pos.le)))
  · have hD₀_gt : Real.exp 1 * E_asymp < D₀ := not_le.1 hcase1
    have hD₀_pos : 0 < D₀ := (mul_pos (Real.exp_pos 1) hE_pos).trans hD₀_gt
    by_cases hlow : IsLowDriftToNoiseDist μBar L ΔBar σ
    · let T := totalHorizonDist μBar L ΔBar σ D₀
      let η : ℕ → ℝ := fun t ↦ if t < T then epochScheduleDist μBar L ΔBar σ D₀ t else 1 / (2 * L)
      refine ⟨η, T, fun t ↦ ?_, dist_low_horizon_le hμBar hL hμL hΔ hσ hD₀_pos hlow, ?_⟩
      · dsimp only [η]; split_ifs with ht
        · dsimp only [T] at ht; rw [totalHorizonDist_def] at ht
          obtain ⟨k, hk, hlo, hhi⟩ := exists_epochStartDist_interval ht
          rw [epochScheduleDist_eq μBar L ΔBar σ D₀ hk hlo hhi]
          exact epochStepDist_mem_Ioc hμBar hL hΔ hσ hlow k
        · exact ⟨by positivity, le_rfl⟩
      · intro H _ _ _ _ Ω mΩ P _ ℱ f gradf r x g xBar z hf hr hγ hxBar hsf hz_eq hmom hrun hD0_pt
        have hepoch : ∀ ω, IsEpochPSGRunDist μBar L ΔBar σ D₀ r η (fun t ↦ g t ω)
            (fun t ↦ x t ω) := fun ω ↦ isEpochPSGRunDist_iff.2 ⟨hrun ω, fun k hk t hlo hhi ↦ by
          have htT : t < T := hhi.trans_le (by
            dsimp only [T]; rw [totalHorizonDist_def]
            exact epochStartDist_mono μBar L ΔBar σ D₀ (Nat.succ_le_of_lt hk))
          dsimp only [η]; rw [ite_eq_left_iff.mpr fun h ↦ (h htT).elim]
          exact epochScheduleDist_eq μBar L ΔBar σ D₀ hk hlo hhi⟩
        exact ((time_to_track_exp hf hr hγ0 hγμ hγ hxBar hsf hz_eq hmom hlow hD₀_pos hD0_pt
          hepoch).2.2).trans (mul_le_mul_of_nonneg_left
            (asympDistError_bounds_of_isLowDriftToNoiseDist hμBar hL hΔ hσ hlow).1
            (by positivity))
    · let T := Nat.ceil ((2 * L / μBar) * Real.log (D₀ / E_asymp))
      refine ⟨fun _ ↦ 1 / (2 * L), T, fun _ ↦ ⟨by positivity, le_rfl⟩, ?_, ?_⟩
      · have hlog_gt1 : 1 < Real.log (D₀ / E_asymp) := by
          simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
            ((lt_div_iff₀ hE_pos).2 hD₀_gt)
        have h1_lt : 1 < (L / μBar) * Real.log (D₀ / E_asymp) := by
          nlinarith [(one_le_div hμBar).2 hμL]
        have hceil := Nat.ceil_lt_add_one
          (by positivity : 0 ≤ (2 * L / μBar) * Real.log (D₀ / E_asymp))
        rw [max_eq_left (by linarith)]; have hsig_nn : 0 ≤ σ ^ 2 / (μBar ^ 2 * E_asymp) := by
          positivity
        linarith [hceil, h1_lt, show (2 * L / μBar) * Real.log (D₀ / E_asymp) =
          2 * ((L / μBar) * Real.log (D₀ / E_asymp)) by ring]
      · intro H _ _ _ _ Ω mΩ P _ ℱ f gradf r x g xBar z hf hr hγ hxBar hsf hz_eq hmom hrun hD0_pt
        have hexp_dist := expected_distance hf hr hγ0 hγμ hγ hxBar hrun hsf hz_eq hmom
          (by positivity : 0 < 1 / (2 * L)) le_rfl T
        have hfloor : 2 * ((1 / (2 * L)) * σ ^ 2 / μBar +
            (ΔBar / (μBar * (1 / (2 * L)))) ^ 2) = 2 * E_asymp := by
          dsimp only [E_asymp]; rw [asympDistError_def,
            optStepSizeDist_of_not_isLowDriftToNoiseDist hμBar hL hΔ hσ hlow, asympDistObj_def]
        have hmono0 : ∫ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ∂P ≤ D₀ := by
          have hm := integral_mono (hsf.memLp_two_sub_zero.integrable_norm_pow two_ne_zero)
            (integrable_const D₀) hD0_pt
          rwa [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hm
        have hμη_le1 : μBar * (1 / (2 * L)) ≤ 1 := by
          have hm := mul_le_mul_of_nonneg_right hμL (by positivity : 0 ≤ 1 / (2 * L))
          rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at hm; linarith
        have hm_ceil := mul_le_mul_of_nonneg_left (Nat.le_ceil _ :
          (2 * L / μBar) * Real.log (D₀ / E_asymp) ≤ (T : ℝ))
          (by positivity : 0 ≤ μBar * (1 / (2 * L)))
        rw [show μBar * (1 / (2 * L)) * ((2 * L / μBar) * Real.log (D₀ / E_asymp)) =
          Real.log (D₀ / E_asymp) by field_simp [hμBar.ne', hL.ne']] at hm_ceil
        have hneg : -(μBar * (1 / (2 * L))) * (T : ℝ) ≤ -Real.log (D₀ / E_asymp) := by
          dsimp only [T] at *; linarith
        have hexp_le : (1 - μBar * (1 / (2 * L))) ^ T ≤ E_asymp / D₀ :=
          (one_sub_pow_le_exp_neg hμη_le1 T).trans ((Real.exp_le_exp.2 hneg).trans_eq
            (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]))
        have hopt_term : (1 - μBar * (1 / (2 * L))) ^ T *
            ∫ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ∂P ≤ E_asymp :=
          ((mul_le_mul_of_nonneg_left hmono0 (pow_nonneg (by linarith) T)).trans
            (mul_le_mul_of_nonneg_right hexp_le hD₀_pos.le)).trans_eq
            (div_mul_cancel₀ _ hD₀_pos.ne')
        linarith [hexp_dist, hfloor, hopt_term, mul_le_mul_of_nonneg_right h3_le hE_pos.le]

/-- Starting global step `t_k = ∑ j ∈ Finset.range k, TEp j` of epoch `k` for an epoch length
sequence `TEp : ℕ → ℕ`. -/
def restartedEpochStart (TEp : ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, TEp j

/-- Unfolding identity for `restartedEpochStart`. -/
theorem restartedEpochStart_def (TEp : ℕ → ℕ) (k : ℕ) :
    restartedEpochStart TEp k = ∑ j ∈ Finset.range k, TEp j := by rfl

/-- At `k = 0`, `restartedEpochStart TEp 0 = 0`. -/
@[simp, grind =]
theorem restartedEpochStart_zero (TEp : ℕ → ℕ) :
    restartedEpochStart TEp 0 = 0 := by simp [restartedEpochStart_def]

/-- Recurrence `restartedEpochStart TEp (k + 1) = restartedEpochStart TEp k + TEp k`. -/
theorem restartedEpochStart_succ (TEp : ℕ → ℕ) (k : ℕ) :
    restartedEpochStart TEp (k + 1) = restartedEpochStart TEp k + TEp k := by
  simp [restartedEpochStart_def, Finset.sum_range_succ]

/-- Restarted multi-epoch averaged PSG run over `K` epochs with per-epoch constant step sizes
`ηEp : ℕ → ℝ` and epoch lengths `TEp : ℕ → ℕ`. -/
def IsRestartedAvgPSGRun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μHat μ : ℝ) (K : ℕ) (ηEp : ℕ → ℝ) (TEp : ℕ → ℕ) (r₀ : H → EReal)
    (gEpoch xEpoch xhatEpoch : ℕ → ℕ → H) (X : ℕ → H) : Prop :=
  ∀ k < K,
    IsAvgPSGRun μHat μ (fun _ ↦ r₀) (fun _ ↦ ηEp k) (gEpoch k) (xEpoch k) (xhatEpoch k) ∧
    xEpoch k 0 = X k ∧ X (k + 1) = xhatEpoch k (TEp k)

/-- Unfolding identity for `IsRestartedAvgPSGRun`. -/
theorem isRestartedAvgPSGRun_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μHat μ : ℝ) (K : ℕ) (ηEp : ℕ → ℝ) (TEp : ℕ → ℕ) (r₀ : H → EReal)
    (gEpoch xEpoch xhatEpoch : ℕ → ℕ → H) (X : ℕ → H) :
    IsRestartedAvgPSGRun μHat μ K ηEp TEp r₀ gEpoch xEpoch xhatEpoch X =
      (∀ k < K,
        IsAvgPSGRun μHat μ (fun _ ↦ r₀) (fun _ ↦ ηEp k) (gEpoch k) (xEpoch k) (xhatEpoch k) ∧
        xEpoch k 0 = X k ∧ X (k + 1) = xhatEpoch k (TEp k)) := by rfl

/-- Logical characterization of `IsRestartedAvgPSGRun`. -/
@[simp, grind =]
theorem isRestartedAvgPSGRun_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μHat μ : ℝ} {K : ℕ} {ηEp : ℕ → ℝ} {TEp : ℕ → ℕ} {r₀ : H → EReal}
    {gEpoch xEpoch xhatEpoch : ℕ → ℕ → H} {X : ℕ → H} :
    IsRestartedAvgPSGRun μHat μ K ηEp TEp r₀ gEpoch xEpoch xhatEpoch X ↔
      ∀ k < K,
        IsAvgPSGRun μHat μ (fun _ ↦ r₀) (fun _ ↦ ηEp k) (gEpoch k) (xEpoch k) (xhatEpoch k) ∧
        xEpoch k 0 = X k ∧ X (k + 1) = xhatEpoch k (TEp k) := by rfl

private lemma epochStepGap_mem_Ioc {μHat L ΔBar σ : ℝ} (hμHat : 0 < μHat) (hL : 0 < L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) (k : ℕ) :
    0 < epochStepGap μHat L ΔBar σ k ∧ epochStepGap μHat L ΔBar σ k ≤ 1 / (2 * L) := by
  set ηStar := (2 * ΔBar ^ 2 / (μHat * σ ^ 2)) ^ ((1 : ℝ) / 3)
  have hη_pos : 0 < ηStar := Real.rpow_pos_of_pos (by positivity) _
  have hη_lt : ηStar < 1 / (2 * L) := (isLowDriftToNoiseGap_iff_rpow_lt hμHat hL hΔ hσ).1 hlow
  induction k with
  | zero => rw [epochStepGap_zero]; exact ⟨by positivity, le_rfl⟩
  | succ k ih =>
      rw [epochStepGap_succ]
      change 0 < (epochStepGap μHat L ΔBar σ k + ηStar) / 2 ∧
        (epochStepGap μHat L ΔBar σ k + ηStar) / 2 ≤ 1 / (2 * L)
      exact ⟨by linarith [ih.1], by linarith [ih.2, hη_lt]⟩

private lemma eleven_mul_last_gap_le_ninety_one :
    11 * (1 / 2 + (250 : ℝ) ^ ((1 : ℝ) / 3)) ≤ 91 := by
  have h250 : (250 : ℝ) ^ ((1 : ℝ) / 3) ≤ 7 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0),
      rpow_one_third_cube (by norm_num)]; norm_num
  linarith

private lemma integrable_bounded_nonneg_gap {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℝ} {D₀ : ℝ}
    (hmeas : AEMeasurable g P) (hnn : ∀ ω, 0 ≤ g ω) (hle : ∀ ω, g ω ≤ D₀) :
    Integrable g P :=
  (integrable_const D₀).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hnn ω)]; exact hle ω)

private lemma gap_low_horizon_le {μHat L ΔBar σ D₀ : ℝ}
    (hμHat : 0 < μHat) (hL : 0 < L) (hμL : μHat ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hD₀ : 0 < D₀) (hlow : IsLowDriftToNoiseGap μHat L ΔBar σ) :
    let G_asymp := asympGapError μHat L ΔBar σ
    (totalHorizonGap μHat L ΔBar σ D₀ : ℝ) ≤
      98 * ((L / μHat) * max (Real.log (D₀ / G_asymp)) 0 + σ ^ 2 / (μHat * G_asymp)) := by
  intro G_asymp; have hG_pos : 0 < G_asymp := asympGapError_pos hμHat hL hΔ hσ
  obtain ⟨hT1, _⟩ := totalHorizonGap_le hμHat hL hμL hΔ hσ hD₀ hlow
  set GHat := μHat * (ΔBar * σ ^ 2 / μHat ^ 2) ^ ((2 : ℝ) / 3)
  have hGHat_pos : 0 < GHat := mul_pos hμHat (Real.rpow_pos_of_pos (by positivity) _)
  have hbds := asympGapError_bounds_of_isLowDriftToNoiseGap hμHat hL hΔ hσ hlow
  have hlow_dist : IsLowDriftToNoiseDist μHat L ΔBar σ := by
    rwa [isLowDriftToNoiseDist_iff, ← isLowDriftToNoiseGap_iff]
  have hlt_sig : L * G_asymp < σ ^ 2 := by
    have hm := mul_mul_asympDistError_lt_sigma_sq hμHat hL hΔ hσ hlow_dist
    have hG_eq := asympGapError_eq_mul_asympDistError hμHat.ne' L ΔBar σ
    linarith [hm, show L * G_asymp = μHat * L * asympDistError μHat L ΔBar σ by
      dsimp only [G_asymp]; rw [hG_eq]; ring]
  have hinv : L / σ ^ 2 ≤ 1 / G_asymp :=
    (div_le_div_iff₀ (sq_pos_of_pos hσ) hG_pos).2 (by linarith [hlt_sig])
  have hratio : L * D₀ / σ ^ 2 ≤ D₀ / G_asymp := by
    simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right hinv hD₀.le
  have hlm := mul_le_mul_of_nonneg_left
    (max_le_max (Real.log_le_log (by positivity) hratio) (le_refl (0 : ℝ)))
    (by positivity : 0 ≤ L / μHat)
  have hdiv : 1 / GHat ≤ 2 / G_asymp :=
    (div_le_div_iff₀ hGHat_pos hG_pos).2 (by linarith [hbds.2])
  have hsig_le : σ ^ 2 / (μHat * GHat) ≤ 2 * (σ ^ 2 / (μHat * G_asymp)) := by
    linarith [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ σ ^ 2 / μHat),
      show σ ^ 2 / μHat * (1 / GHat) = σ ^ 2 / (μHat * GHat) by ring,
      show σ ^ 2 / μHat * (2 / G_asymp) = 2 * (σ ^ 2 / (μHat * G_asymp)) by ring]
  have hlog_nn : 0 ≤ (L / μHat) * max (Real.log (D₀ / G_asymp)) 0 :=
    mul_nonneg (by positivity) (le_max_right _ _)
  linarith [hT1, hlm, hsig_le]

/-- **Unconditional expected time-to-track for averaged decision-dependent PSG**: without any low
or high drift-to-noise restriction, given `0 ≤ γ < μ / 2`, `0 < L`, `μ - 2 * γ ≤ L`,
`0 < ΔBar, σ`, and any threshold `D₀ : ℝ`, setting `μHat := μ - 2 * γ` and
`G_asymp := asympGapError μHat L ΔBar σ`, there exist a deterministic epoch count `K ≥ 1`,
epoch step sizes `ηEp : ℕ → ℝ` (`0 < ηEp k ≤ 1 / (2 * L)`), and epoch lengths `TEp : ℕ → ℕ`
with total horizon `T = restartedEpochStart TEp K` bounded by
`98 * ((L / μHat) * max(log(D₀ / G_asymp), 0) + σ^2 / (μHat * G_asymp))` such that every
restarted averaged PSG trajectory under `HasFuncGapSecondMoments` and initial gap `≤ D₀`
satisfies `𝔼[ψ_T(X_K) - ψ_T⋆] ≤ 91 * G_asymp`. -/
theorem gap_schedule_exp_dec {μ L γ ΔBar σ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2) (hL : 0 < L) (hμL : μ - 2 * γ ≤ L)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (D₀ : ℝ) :
    let μHat := μ - 2 * γ; let G_asymp := asympGapError μHat L ΔBar σ
    ∃ (K : ℕ) (ηEp : ℕ → ℝ) (TEp : ℕ → ℕ),
      1 ≤ K ∧ (∀ k, 0 < ηEp k ∧ ηEp k ≤ 1 / (2 * L)) ∧
      ((restartedEpochStart TEp K : ℝ) ≤
        98 * ((L / μHat) * max (Real.log (D₀ / G_asymp)) 0 + σ ^ 2 / (μHat * G_asymp))) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [Nontrivial H] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
        [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
        {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
        {gEpoch xEpoch xhatEpoch : ℕ → ℕ → Ω → H} {X xBar z : ℕ → Ω → H},
        (∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) →
        InGamma0 r₀ →
        (∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖) →
        (∀ t ω, xBar t ω = eqPoint (f ω t) r₀) →
        (∀ ω, r₀ (X 0 ω) ≠ ⊤) →
        (∀ ω, TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 0 ω) -
          compMinVal (f ω 0 (xBar 0 ω)) r₀ ≤ D₀) →
        (∀ ω, IsRestartedAvgPSGRun μHat μ K ηEp TEp r₀
          (fun k s ↦ gEpoch k s ω) (fun k s ↦ xEpoch k s ω)
          (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω)) →
        ℱ 0 = ⊥ →
        (∀ k < K, ∀ s ≤ TEp k,
          StronglyMeasurable[ℱ (restartedEpochStart TEp k + s)] (xEpoch k s)) →
        (∀ t, StronglyMeasurable[ℱ t] (xBar t)) →
        IsMartingaleDifference z ℱ P →
        (∀ k < K, ∀ s < TEp k, ∀ ω,
          z (restartedEpochStart TEp k + s) ω =
            gradf ω (restartedEpochStart TEp k + s) (xEpoch k s ω) (xEpoch k s ω) -
              gEpoch k s ω) →
        HasFuncGapSecondMoments P gradf z xBar μHat ΔBar σ →
        (∀ k ≤ K, AEMeasurable (fun ω ↦
          TauCeti.compositeObj (f ω (restartedEpochStart TEp k)
            (xBar (restartedEpochStart TEp k) ω)) r₀ (X k ω) -
          compMinVal (f ω (restartedEpochStart TEp k)
            (xBar (restartedEpochStart TEp k) ω)) r₀) P) →
        (∀ k < K, AEMeasurable (fun ω ↦
          TauCeti.compositeObj (f ω (restartedEpochStart TEp (k + 1))
            (xBar (restartedEpochStart TEp (k + 1)) ω)) r₀ (X k ω) -
          compMinVal (f ω (restartedEpochStart TEp (k + 1))
            (xBar (restartedEpochStart TEp (k + 1)) ω)) r₀) P) →
        ∫ ω, (TauCeti.compositeObj (f ω (restartedEpochStart TEp K)
            (xBar (restartedEpochStart TEp K) ω)) r₀ (X K ω) -
          compMinVal (f ω (restartedEpochStart TEp K)
            (xBar (restartedEpochStart TEp K) ω)) r₀) ∂P ≤ 91 * G_asymp := by
  intro μHat G_asymp; have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
  have hG_pos : 0 < G_asymp := asympGapError_pos hμHat hL hΔ hσ
  by_cases hcase1 : D₀ ≤ Real.exp 1 * G_asymp
  · refine ⟨1, fun _ ↦ 1 / (2 * L), fun _ ↦ 0, le_rfl, fun _ ↦ ⟨by positivity, le_rfl⟩, ?_, ?_⟩
    · simp only [restartedEpochStart_def, Finset.sum_const_zero, Nat.cast_zero]
      have := mul_nonneg (by positivity : 0 ≤ L / μHat)
        (le_max_right (Real.log (D₀ / G_asymp)) 0); positivity
    · intro H _ _ _ _ Ω mΩ P _ ℱ f gradf r₀ gEpoch xEpoch xhatEpoch X xBar z
        hf hr _ _ hx0_dom hD0_pt hrun _ _ _ _ _ _ hMeas_curr _
      have hT0 : restartedEpochStart (fun _ ↦ 0) 1 = 0 := by simp [restartedEpochStart_def]
      have hX1 : ∀ ω, X 1 ω = X 0 ω := fun ω ↦ by
        obtain ⟨havg, hx0_eq, hX_succ⟩ := (isRestartedAvgPSGRun_iff.1 (hrun ω)) 0 Nat.zero_lt_one
        rw [hX_succ, havg.xhat_zero, hx0_eq]
      have hmeas1 := hMeas_curr 1 le_rfl; rw [hT0] at hmeas1 ⊢
      have hbd1 : ∀ ω, TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 1 ω) -
          compMinVal (f ω 0 (xBar 0 ω)) r₀ ≤ D₀ := fun ω ↦ by rw [hX1 ω]; exact hD0_pt ω
      have hnn1 : ∀ ω, 0 ≤ TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (X 1 ω) -
          compMinVal (f ω 0 (xBar 0 ω)) r₀ := fun ω ↦ by
        rw [hX1 ω]; exact sub_nonneg.2 (compMinVal_le_compositeObj (hf ω 0 _) hr (hx0_dom ω))
      have hmono := integral_mono (integrable_bounded_nonneg_gap hmeas1 hnn1 hbd1)
        (integrable_const D₀) hbd1
      rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hmono
      exact hmono.trans (hcase1.trans (mul_le_mul_of_nonneg_right
        (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 91)) hG_pos.le))
  · have hD₀_gt : Real.exp 1 * G_asymp < D₀ := not_le.1 hcase1
    have hD₀_pos : 0 < D₀ := (mul_pos (Real.exp_pos 1) hG_pos).trans hD₀_gt
    by_cases hlow : IsLowDriftToNoiseGap μHat L ΔBar σ
    · let K := epochCountGap μHat L ΔBar σ; let ηEp := epochStepGap μHat L ΔBar σ
      let TEp := epochLenGap μHat L ΔBar σ D₀
      have hK3 := three_le_epochCountGap hμHat hL hΔ hσ hlow
      have hstart_eq : ∀ k, restartedEpochStart TEp k = epochStartGap μHat L ΔBar σ D₀ k :=
        fun k ↦ by rw [restartedEpochStart_def, epochStartGap_def]
      refine ⟨K, ηEp, TEp, by omega, epochStepGap_mem_Ioc hμHat hL hΔ hσ hlow, ?_, ?_⟩
      · rw [hstart_eq K, ← totalHorizonGap_def]
        exact gap_low_horizon_le hμHat hL hμL hΔ hσ hD₀_pos hlow
      · intro H _ _ _ _ Ω mΩ P _ ℱ f gradf r₀ gEpoch xEpoch xhatEpoch X xBar z
          hf hr hγlip hxBar hx0_dom hD0_pt hrun hℱ0 hx_meas hxBar_meas hz_md hz_eq hgap
          hMeas_curr hMeas_prev
        simp_rw [hstart_eq] at hx_meas hz_eq hMeas_curr hMeas_prev ⊢
        rw [← totalHorizonGap_def]
        have hepoch : ∀ ω, IsEpochAvgPSGRunGap μHat μ L ΔBar σ D₀ r₀ (fun k s ↦ gEpoch k s ω)
            (fun k s ↦ xEpoch k s ω) (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω) :=
          fun ω ↦ isEpochAvgPSGRunGap_iff.2 (isRestartedAvgPSGRun_iff.1 (hrun ω))
        have hgap_u := hasFuncGapSecondMoments_iff.1 hgap
        have hz_cond := (isMartingaleDifference_iff.1 hz_md).2.2
        have htrack := (time_to_track_gap_exp
          (zEpoch := fun k s ↦ z (epochStartGap μHat L ΔBar σ D₀ k + s))
          hf hr hγ0 hγ hγlip hxBar hx0_dom hlow hD₀_pos hD0_pt hepoch hℱ0 hx_meas hxBar_meas
          (fun _ _ _ _ ↦ hz_md.stronglyMeasurable_succ _) (fun _ _ _ _ ↦ hz_cond _)
          hz_eq hΔ hσ hgap_u.2.2.2.1 (fun _ _ _ _ ↦ hgap_u.2.2.2.2.1 _)
          (fun i t hit ↦ ⟨(hgap_u.2.2.2.2.2 i t hit).1, (hgap_u.2.2.2.2.2 i t hit).2.1⟩)
          (fun _ _ i _ s his ↦ (hgap_u.2.2.2.2.2 _ _ (Nat.add_lt_add_left his _)).2.2)
          hMeas_curr hMeas_prev).2.2
        have hbds := asympGapError_bounds_of_isLowDriftToNoiseGap hμHat hL hΔ hσ hlow
        exact htrack.trans ((mul_le_mul_of_nonneg_right eleven_mul_last_gap_le_ninety_one
          (by positivity)).trans (mul_le_mul_of_nonneg_left hbds.1 (by norm_num)))
    · let T := Nat.ceil ((4 * L / μHat) * Real.log (D₀ / G_asymp))
      refine ⟨1, fun _ ↦ 1 / (2 * L), fun _ ↦ T, le_rfl, fun _ ↦ ⟨by positivity, le_rfl⟩, ?_, ?_⟩
      · rw [show restartedEpochStart (fun _ ↦ T) 1 = T by simp [restartedEpochStart_def]]
        have hlog_gt1 : 1 < Real.log (D₀ / G_asymp) := by
          simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
            ((lt_div_iff₀ hG_pos).2 hD₀_gt)
        have h1_lt : 1 < (L / μHat) * Real.log (D₀ / G_asymp) := by
          nlinarith [(one_le_div hμHat).2 hμL]
        have hceil := Nat.ceil_lt_add_one
          (by positivity : 0 ≤ (4 * L / μHat) * Real.log (D₀ / G_asymp))
        rw [max_eq_left (by linarith)]; have hsig_nn : 0 ≤ σ ^ 2 / (μHat * G_asymp) := by
          positivity
        linarith [hceil, h1_lt, show (4 * L / μHat) * Real.log (D₀ / G_asymp) =
          4 * ((L / μHat) * Real.log (D₀ / G_asymp)) by ring]
      · intro H _ _ _ _ Ω mΩ P _ ℱ f gradf r₀ gEpoch xEpoch xhatEpoch X xBar z
          hf hr hγlip hxBar hx0_dom hD0_pt hrun hℱ0 hx_meas hxBar_meas hz_md hz_eq hgap
          hMeas_curr hMeas_prev
        have hT_eq : restartedEpochStart (fun _ ↦ T) 1 = T := by simp [restartedEpochStart_def]
        have h0_eq : restartedEpochStart (fun _ ↦ T) 0 = 0 := restartedEpochStart_zero _
        have hX0_eq : xEpoch 0 0 = X 0 :=
          funext fun ω ↦ ((isRestartedAvgPSGRun_iff.1 (hrun ω)) 0 Nat.zero_lt_one).2.1
        have hX1_eq : X 1 = xhatEpoch 0 T :=
          funext fun ω ↦ ((isRestartedAvgPSGRun_iff.1 (hrun ω)) 0 Nat.zero_lt_one).2.2
        have havg0 : ∀ ω, IsAvgPSGRun μHat μ (fun _ ↦ r₀) (fun _ ↦ 1 / (2 * L))
            (fun s ↦ gEpoch 0 s ω) (fun s ↦ xEpoch 0 s ω) (fun s ↦ xhatEpoch 0 s ω) :=
          fun ω ↦ ((isRestartedAvgPSGRun_iff.1 (hrun ω)) 0 Nat.zero_lt_one).1
        obtain ⟨c₁, hc₁⟩ := stronglyMeasurable_bot_iff.1 (by
          have h := hx_meas 0 Nat.zero_lt_one 0 (Nat.zero_le T)
          rwa [h0_eq, Nat.zero_add, hℱ0] at h)
        obtain ⟨c₂, hc₂⟩ := stronglyMeasurable_bot_iff.1 (by
          have h := hxBar_meas 0; rwa [hℱ0] at h)
        have hmeas0 := hMeas_curr 0 (Nat.zero_le 1); rw [h0_eq, ← hX0_eq] at hmeas0
        have hnn0 : ∀ ω, 0 ≤ TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (xEpoch 0 0 ω) -
            compMinVal (f ω 0 (xBar 0 ω)) r₀ := fun ω ↦ by
          rw [hX0_eq]; exact sub_nonneg.2 (compMinVal_le_compositeObj (hf ω 0 _) hr (hx0_dom ω))
        have hbd0 : ∀ ω, TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (xEpoch 0 0 ω) -
            compMinVal (f ω 0 (xBar 0 ω)) r₀ ≤ D₀ := fun ω ↦ by rw [hX0_eq]; exact hD0_pt ω
        have hInt0 := integrable_bounded_nonneg_gap hmeas0 hnn0 hbd0
        have hMeas_x0 := hMeas_prev 0 Nat.zero_lt_one; rw [hT_eq, ← hX0_eq] at hMeas_x0
        have hMeas_xhat := hMeas_curr 1 le_rfl; rw [hT_eq, hX1_eq] at hMeas_xhat
        have hbd_c := (expected_func_gap_memLp_at hf hr hγ0 hγ hγlip hxBar havg0
          (fun ω ↦ by rw [hX0_eq]; exact hx0_dom ω) T
          (fun s hs ↦ by have h := hx_meas 0 Nat.zero_lt_one s hs; rwa [h0_eq, Nat.zero_add] at h)
          hxBar_meas hz_md (by rw [hc₁]; exact memLp_const c₁) (by rw [hc₂]; exact memLp_const c₂)
          (fun s hs ω ↦ by
            have h := hz_eq 0 Nat.zero_lt_one s hs ω; rwa [h0_eq, Nat.zero_add] at h)
          hgap (by positivity : 0 < 1 / (2 * L)) le_rfl hInt0 hMeas_x0 hMeas_xhat).2.2.2.2
        obtain ⟨ω₀⟩ := not_isEmpty_iff.1 fun (hemp : IsEmpty Ω) ↦
          (zero_ne_one : (0 : ENNReal) ≠ 1) <| by
            simpa [Set.univ_eq_empty_iff.2 hemp] using measure_univ (μ := P)
        obtain ⟨_, _, _, h1ρ_nn, hρ_ge⟩ := rhoHat_props (hf ω₀ 0 0).pos_mu hL
          (hf ω₀ 0 0).mu_le_L hμHat (by dsimp only [μHat]; linarith)
          (by positivity : 0 < 1 / (2 * L)) le_rfl
        have hμη_le1 : μHat * (1 / (2 * L)) / 2 ≤ 1 := by
          have hm := mul_le_mul_of_nonneg_right hμL (by positivity : 0 ≤ 1 / (2 * L))
          rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at hm; linarith
        have hm_ceil := mul_le_mul_of_nonneg_left (Nat.le_ceil _ :
          (4 * L / μHat) * Real.log (D₀ / G_asymp) ≤ (T : ℝ))
          (by positivity : 0 ≤ μHat * (1 / (2 * L)) / 2)
        rw [show μHat * (1 / (2 * L)) / 2 * ((4 * L / μHat) * Real.log (D₀ / G_asymp)) =
          Real.log (D₀ / G_asymp) by field_simp [hμHat.ne', hL.ne']; ring] at hm_ceil
        have hneg : -(μHat * (1 / (2 * L)) / 2) * (T : ℝ) ≤ -Real.log (D₀ / G_asymp) := by
          dsimp only [T] at *; linarith
        have h1ρ_le : (1 - μHat * (1 / (2 * L)) / (2 - μ * (1 / (2 * L)))) ^ T ≤
            G_asymp / D₀ :=
          (pow_le_pow_left₀ h1ρ_nn (by linarith) T).trans
            ((one_sub_pow_le_exp_neg hμη_le1 T).trans ((Real.exp_le_exp.2 hneg).trans_eq
              (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])))
        have hint0_le : ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (xEpoch 0 0 ω) -
            compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P ≤ D₀ := by
          have hm := integral_mono hInt0 (integrable_const D₀) hbd0
          rwa [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hm
        have hopt_le : 3 * (1 - μHat * (1 / (2 * L)) / (2 - μ * (1 / (2 * L)))) ^ T *
            ∫ ω, (TauCeti.compositeObj (f ω 0 (xBar 0 ω)) r₀ (xEpoch 0 0 ω) -
              compMinVal (f ω 0 (xBar 0 ω)) r₀) ∂P ≤ 3 * G_asymp :=
          ((mul_le_mul (mul_le_mul_of_nonneg_left h1ρ_le (by norm_num)) hint0_le
            (integral_nonneg hnn0) (by positivity)).trans_eq (by field_simp [hD₀_pos.ne']))
        have hG_eq : G_asymp = (1 / (2 * L)) * σ ^ 2 + ΔBar ^ 2 / (μHat * (1 / (2 * L)) ^ 2) := by
          dsimp only [G_asymp]; rw [asympGapError_def,
            optStepSizeGap_of_not_isLowDriftToNoiseGap hμHat hL hΔ hσ hlow, asympGapObj_def]
        have hfloor_le : (1 / (2 * L)) * σ ^ 2 +
            88 * ΔBar ^ 2 / (μHat * (1 / (2 * L)) ^ 2) ≤ 88 * G_asymp := by
          rw [hG_eq]; have hnn_sig : 0 ≤ (1 / (2 * L)) * σ ^ 2 := by positivity
          linarith [show 88 * ΔBar ^ 2 / (μHat * (1 / (2 * L)) ^ 2) =
            88 * (ΔBar ^ 2 / (μHat * (1 / (2 * L)) ^ 2)) by ring]
        rw [hT_eq, hX1_eq]; linarith [hbd_c, hopt_le, hfloor_le]

end UnconditionalSchedules

/-! ### Decision-Independent (`γ = 0`) Online Optimization Guarantees -/

section OnlineSpecializations

/-- **Expected distance for online proximal stochastic gradient**: under `IsStochasticFramework`
and `HasBoundedSecondMoments` on composite minimizers `xStar t ω = compMinimizer (f ω t) (r t)`
with constant learning rate `0 < η ≤ 1 / (2 * L)`, the expected squared distance satisfies
`𝔼[‖x_t - xStar_t‖^2] ≤ (1 - μ * η)^t * 𝔼[‖x_0 - xStar_0‖^2]` plus
`2 * (η * σ^2 / μ + (Δ / (μ * η))^2)`. -/
theorem expected_distance_static {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μ L Δ σ η : ℝ}
    {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r : ℕ → H → EReal}
    {x g xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : ∀ t, InGamma0 (r t))
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hsf : IsStochasticFramework P ℱ x xStar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) - g t ω)
    (hmom : HasBoundedSecondMoments P xStar z Δ σ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * L)) (t : ℕ) :
    ∫ ω, ‖x t ω - xStar t ω‖ ^ 2 ∂P ≤
      (1 - μ * η) ^ t * ∫ ω, ‖x 0 ω - xStar 0 ω‖ ^ 2 ∂P +
        2 * (η * σ ^ 2 / μ + (Δ / (μ * η)) ^ 2) := by
  obtain ⟨ω₀⟩ := not_isEmpty_iff.1 fun (hemp : IsEmpty Ω) ↦
    (zero_ne_one : (0 : ENNReal) ≠ 1) <| by
      simpa [Set.univ_eq_empty_iff.2 hemp] using measure_univ (μ := P)
  have h := expected_distance (f := fun ω s _ ↦ f ω s) (gradf := fun ω s _ ↦ gradf ω s) (γ := 0)
    (fun ω s _ ↦ hf ω s) hr le_rfl (hf ω₀ 0).pos_mu (fun _ _ _ _ _ ↦ by simp)
    (fun s ω ↦ by rw [hxStar s ω, eqPoint_const_eq_compMinimizer])
    hrun hsf hz_eq hmom hη_pos hη_le t
  simpa only [sub_zero] using h

/-- Deterministic initial-distance corollary of `expected_distance_static` using `ℱ 0 = ⊥`
(`𝔼[‖x_0 - xStar_0‖^2] = ‖x 0 ω₀ - xStar 0 ω₀‖^2`). -/
theorem expected_distance_static_det {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {μ L Δ σ η : ℝ}
    {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r : ℕ → H → EReal}
    {x g xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : ∀ t, InGamma0 (r t))
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) (r t))
    (hrun : ∀ ω, IsPSGRun r (fun _ ↦ η) (fun t ↦ g t ω) (fun t ↦ x t ω))
    (hsf : IsStochasticFramework P ℱ x xStar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) - g t ω)
    (hmom : HasBoundedSecondMoments P xStar z Δ σ)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * L)) (ω₀ : Ω) (t : ℕ) :
    ∫ ω, ‖x t ω - xStar t ω‖ ^ 2 ∂P ≤
      (1 - μ * η) ^ t * ‖x 0 ω₀ - xStar 0 ω₀‖ ^ 2 +
        2 * (η * σ ^ 2 / μ + (Δ / (μ * η)) ^ 2) := by
  have hx0 := hsf.stronglyMeasurable_x 0; have hb0 := hsf.stronglyMeasurable_xBar 0
  rw [hsf.filtration_zero] at hx0 hb0
  obtain ⟨c₁, hc₁⟩ := stronglyMeasurable_bot_iff.1 hx0
  obtain ⟨c₂, hc₂⟩ := stronglyMeasurable_bot_iff.1 hb0
  have hint_eq : ∫ ω, ‖x 0 ω - xStar 0 ω‖ ^ 2 ∂P = ‖x 0 ω₀ - xStar 0 ω₀‖ ^ 2 := by
    rw [show (fun ω ↦ ‖x 0 ω - xStar 0 ω‖ ^ 2) = fun _ ↦ ‖c₁ - c₂‖ ^ 2 by ext ω; simp [hc₁, hc₂],
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    simp [hc₁, hc₂]
  rw [← hint_eq]; exact expected_distance_static hf hr hxStar hrun hsf hz_eq hmom hη_pos hη_le t

/-- **Expected time-to-track for online PSG in the low drift-to-noise regime**:
decision-independent (`γ = 0`) specialization of `time_to_track_exp` for composite minimizers
`xStar`. -/
theorem time_to_track_exp_static
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L Δ σ D : ℝ} {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H}
    {r : ℕ → H → EReal} {η : ℕ → ℝ} {x g xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : ∀ t, InGamma0 (r t))
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) (r t))
    (hsf : IsStochasticFramework P ℱ x xStar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) - g t ω)
    (hmom : HasBoundedSecondMoments P xStar z Δ σ)
    (hlow : IsLowDriftToNoiseDist μ L Δ σ) (hD_pos : 0 < D)
    (hD0 : ∀ ω, ‖x 0 ω - xStar 0 ω‖ ^ 2 ≤ D)
    (hrun : ∀ ω, IsEpochPSGRunDist μ L Δ σ D r η (fun t ↦ g t ω) (fun t ↦ x t ω)) :
    let E_low := (Δ * σ ^ 2 / μ ^ 2) ^ ((2 : ℝ) / 3); let T := totalHorizonDist μ L Δ σ D
    (T : ℝ) ≤ 33 * ((L / μ) * max (Real.log (μ * L * D / σ ^ 2)) 0 + σ ^ 2 / (μ ^ 2 * E_low)) ∧
      (L / μ) * max (Real.log (μ * L * D / σ ^ 2)) 0 + σ ^ 2 / (μ ^ 2 * E_low) ≤
        (L / μ) * max (Real.log (D / E_low)) 0 + σ ^ 2 / (μ ^ 2 * E_low) ∧
      ∫ ω, ‖x T ω - xStar T ω‖ ^ 2 ∂P ≤ 2 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * E_low := by
  obtain ⟨ω₀⟩ := not_isEmpty_iff.1 fun (hemp : IsEmpty Ω) ↦
    (zero_ne_one : (0 : ENNReal) ≠ 1) <| by
      simpa [Set.univ_eq_empty_iff.2 hemp] using measure_univ (μ := P)
  have h := time_to_track_exp (f := fun ω t _ ↦ f ω t) (gradf := fun ω t _ ↦ gradf ω t) (γ := 0)
    (fun ω t _ ↦ hf ω t) hr le_rfl (hf ω₀ 0).pos_mu (fun _ _ _ _ _ ↦ by simp)
    (fun t ω ↦ by rw [hxStar t ω, eqPoint_const_eq_compMinimizer]) hsf hz_eq hmom
    (by simpa only [sub_zero] using hlow) hD_pos hD0
    (fun ω ↦ by simpa only [sub_zero] using hrun ω)
  simpa only [sub_zero] using h

/-- **Unconditional expected time-to-track for online PSG**: decision-independent (`γ = 0`)
specialization of `dist_schedule_exp_dec` across both low and high drift-to-noise regimes. -/
theorem dist_schedule_exp_static {μ L Δ σ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L) (hΔ : 0 < Δ) (hσ : 0 < σ) (D₀ : ℝ) :
    let E_asymp := asympDistError μ L Δ σ
    ∃ (η : ℕ → ℝ) (T : ℕ),
      (∀ t, 0 < η t ∧ η t ≤ 1 / (2 * L)) ∧
      (T : ℝ) ≤ 66 * ((L / μ) * max (Real.log (D₀ / E_asymp)) 0 + σ ^ 2 / (μ ^ 2 * E_asymp)) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [Nontrivial H] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
        [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
        {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H}
        {r : ℕ → H → EReal} {x g xStar z : ℕ → Ω → H},
        (∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) →
        (∀ t, InGamma0 (r t)) →
        (∀ t ω, xStar t ω = compMinimizer (f ω t) (r t)) →
        IsStochasticFramework P ℱ x xStar z →
        (∀ t ω, z t ω = gradf ω t (x t ω) - g t ω) →
        HasBoundedSecondMoments P xStar z Δ σ →
        (∀ ω, IsPSGRun r η (fun t ↦ g t ω) (fun t ↦ x t ω)) →
        (∀ ω, ‖x 0 ω - xStar 0 ω‖ ^ 2 ≤ D₀) →
        ∫ ω, ‖x T ω - xStar T ω‖ ^ 2 ∂P ≤ 2 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * E_asymp := by
  intro E_asymp
  obtain ⟨η, T, hη, hT, htrack⟩ := dist_schedule_exp_dec (γ := 0) le_rfl hμ hL
    (by simpa only [sub_zero] using hμL) hΔ hσ D₀
  simp only [sub_zero] at hT htrack
  refine ⟨η, T, hη, hT, ?_⟩
  intro H _ _ _ _ Ω mΩ P _ ℱ f gradf r x g xStar z hf hr hxStar hsf hz_eq hmom hrun hD0_pt
  exact htrack (f := fun ω t _ ↦ f ω t) (gradf := fun ω t _ ↦ gradf ω t)
    (fun ω t _ ↦ hf ω t) hr (fun _ _ _ _ _ ↦ by simp)
    (fun t ω ↦ by rw [hxStar t ω, eqPoint_const_eq_compMinimizer]) hsf hz_eq hmom hrun hD0_pt

/-- **Expected function gap for averaged online PSG**: under `IsStochasticFramework`,
`HasStaticFuncGapSecondMoments`, static regularizer `r₀`, and `0 < η ≤ 1 / (2 * L)`, both
finite-time bounds (with exact rate `ρ = μ * η / (2 - μ * η)` as well as `(1 - μ * η / 2) ^ t`)
and the asymptotic `Filter.limsup` bound hold. -/
theorem expected_func_gap_static {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {μ L Δ σ η : ℝ} {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H}
    {r₀ : H → EReal} {x g xhat xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : InGamma0 r₀)
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) r₀)
    (hrun : ∀ ω, IsAvgPSGRun μ μ (fun _ ↦ r₀) (fun _ ↦ η)
      (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω))
    (hx0_dom : ∀ ω, r₀ (x 0 ω) ≠ ⊤) (hsf : IsStochasticFramework P ℱ x xStar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) - g t ω)
    (hgap : HasStaticFuncGapSecondMoments P gradf z xStar μ Δ σ)
    (hη_pos : 0 < η) (hη : η ≤ 1 / (2 * L))
    (hInt0 : Integrable (fun ω ↦
      TauCeti.compositeObj (f ω 0) r₀ (x 0 ω) - compMinVal (f ω 0) r₀) P)
    (hMeas_x0 : ∀ t, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω t) r₀ (x 0 ω) - compMinVal (f ω t) r₀) P)
    (hMeas_xhat : ∀ t, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω t) r₀ (xhat t ω) - compMinVal (f ω t) r₀) P) :
    let ρ := μ * η / (2 - μ * η)
    (∀ t, ∫ ω, (TauCeti.compositeObj (f ω t) r₀ (xhat t ω) - compMinVal (f ω t) r₀) ∂P ≤
      (1 - ρ) ^ t * ∫ ω, (TauCeti.compositeObj (f ω t) r₀ (x 0 ω) - compMinVal (f ω t) r₀ +
        (μ / 4) * ‖x 0 ω - xStar t ω‖ ^ 2) ∂P + η * σ ^ 2 + 8 * Δ ^ 2 / (μ * η ^ 2)) ∧
    (∀ t, ∫ ω, (TauCeti.compositeObj (f ω t) r₀ (x 0 ω) - compMinVal (f ω t) r₀ +
        (μ / 4) * ‖x 0 ω - xStar t ω‖ ^ 2) ∂P ≤
      3 * ∫ ω, (TauCeti.compositeObj (f ω 0) r₀ (x 0 ω) - compMinVal (f ω 0) r₀) ∂P +
        5 * μ * Δ ^ 2 * (t : ℝ) ^ 2) ∧
    (∀ t, ∫ ω, (TauCeti.compositeObj (f ω t) r₀ (xhat t ω) - compMinVal (f ω t) r₀) ∂P ≤
      3 * (1 - ρ) ^ t * ∫ ω, (TauCeti.compositeObj (f ω 0) r₀ (x 0 ω) -
        compMinVal (f ω 0) r₀) ∂P + η * σ ^ 2 + 88 * Δ ^ 2 / (μ * η ^ 2)) ∧
    (∀ t, ∫ ω, (TauCeti.compositeObj (f ω t) r₀ (xhat t ω) - compMinVal (f ω t) r₀) ∂P ≤
      3 * (1 - μ * η / 2) ^ t * ∫ ω, (TauCeti.compositeObj (f ω 0) r₀ (x 0 ω) -
        compMinVal (f ω 0) r₀) ∂P + η * σ ^ 2 + 88 * Δ ^ 2 / (μ * η ^ 2)) ∧
    Filter.limsup (fun t ↦ ∫ ω, (TauCeti.compositeObj (f ω t) r₀ (xhat t ω) -
        compMinVal (f ω t) r₀) ∂P) atTop ≤ η * σ ^ 2 + 8 * Δ ^ 2 / (μ * η ^ 2) := by
  intro ρ; have hμ : 0 < μ := (hasStaticFuncGapSecondMoments_iff.1 hgap).1
  have hrun' : ∀ ω, IsAvgPSGRun (μ - 2 * 0) μ (fun _ ↦ r₀) (fun _ ↦ η)
      (fun t ↦ g t ω) (fun t ↦ x t ω) (fun t ↦ xhat t ω) := by
    simpa only [mul_zero, sub_zero] using hrun
  have hgap' : HasFuncGapSecondMoments P (fun ω k (_ : H) u ↦ gradf ω k u) z xStar
      (μ - 2 * 0) Δ σ := by simpa only [mul_zero, sub_zero] using hgap.toHasFuncGapSecondMoments
  have hxBar' : ∀ t ω, xStar t ω = eqPoint (fun _ ↦ f ω t) r₀ := fun t ω ↦ by
    rw [hxStar t ω, eqPoint_const_eq_compMinimizer]
  have hall := expected_func_gap (f := fun ω t _ ↦ f ω t) (gradf := fun ω t _ ↦ gradf ω t)
    (γ := 0) (fun ω t _ ↦ hf ω t) hr le_rfl (half_pos hμ) (fun _ _ _ _ _ ↦ by simp)
    hxBar' hrun' hx0_dom hsf hz_eq hgap' hη_pos hη hInt0 hMeas_x0 hMeas_xhat
  simp only [mul_zero, sub_zero] at hall
  have hhalf : ∀ t, ∫ ω, (TauCeti.compositeObj (f ω t) r₀ (xhat t ω) -
      compMinVal (f ω t) r₀) ∂P ≤ 3 * (1 - μ * η / 2) ^ t *
      ∫ ω, (TauCeti.compositeObj (f ω 0) r₀ (x 0 ω) - compMinVal (f ω 0) r₀) ∂P +
      η * σ ^ 2 + 88 * Δ ^ 2 / (μ * η ^ 2) := fun t ↦ by
    simpa only [mul_zero, sub_zero] using expected_func_gap_dec (f := fun ω s _ ↦ f ω s)
      (gradf := fun ω s _ ↦ gradf ω s) (γ := 0) (fun ω s _ ↦ hf ω s) hr le_rfl (half_pos hμ)
      (fun _ _ _ _ _ ↦ by simp) hxBar' hrun' hx0_dom hsf hz_eq hgap' hη_pos hη
      hInt0 hMeas_x0 hMeas_xhat t
  exact ⟨hall.1, hall.2.1, hall.2.2.1, hhalf, hall.2.2.2⟩

/-- **Expected time-to-track for averaged online PSG in the low drift-to-noise regime**:
decision-independent (`γ = 0`) specialization of `time_to_track_gap_exp` under
`HasStaticFuncGapSecondMoments`. -/
theorem time_to_track_gap_exp_static
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L Δ σ D : ℝ} {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H}
    {r₀ : H → EReal} {gEpoch xEpoch xhatEpoch : ℕ → ℕ → Ω → H} {X xStar z : ℕ → Ω → H}
    (hf : ∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) (hr : InGamma0 r₀)
    (hxStar : ∀ t ω, xStar t ω = compMinimizer (f ω t) r₀) (hx0_dom : ∀ ω, r₀ (X 0 ω) ≠ ⊤)
    (hlow : IsLowDriftToNoiseGap μ L Δ σ) (hD_pos : 0 < D)
    (hD0 : ∀ ω, TauCeti.compositeObj (f ω 0) r₀ (X 0 ω) - compMinVal (f ω 0) r₀ ≤ D)
    (hrun : ∀ ω, IsEpochAvgPSGRunGap μ μ L Δ σ D r₀ (fun k s ↦ gEpoch k s ω)
      (fun k s ↦ xEpoch k s ω) (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω))
    (hℱ0 : ℱ 0 = ⊥)
    (hx_meas : ∀ k < epochCountGap μ L Δ σ, ∀ s ≤ epochLenGap μ L Δ σ D k,
      StronglyMeasurable[ℱ (epochStartGap μ L Δ σ D k + s)] (xEpoch k s))
    (hxStar_meas : ∀ t, StronglyMeasurable[ℱ t] (xStar t))
    (hz_md : IsMartingaleDifference z ℱ P)
    (hz_eq : ∀ k < epochCountGap μ L Δ σ, ∀ s < epochLenGap μ L Δ σ D k,
      ∀ ω, z (epochStartGap μ L Δ σ D k + s) ω =
        gradf ω (epochStartGap μ L Δ σ D k + s) (xEpoch k s ω) - gEpoch k s ω)
    (hgap : HasStaticFuncGapSecondMoments P gradf z xStar μ Δ σ)
    (hMeas_curr : ∀ k ≤ epochCountGap μ L Δ σ, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω (epochStartGap μ L Δ σ D k)) r₀ (X k ω) -
        compMinVal (f ω (epochStartGap μ L Δ σ D k)) r₀) P)
    (hMeas_prev : ∀ k < epochCountGap μ L Δ σ, AEMeasurable (fun ω ↦
      TauCeti.compositeObj (f ω (epochStartGap μ L Δ σ D (k + 1))) r₀ (X k ω) -
        compMinVal (f ω (epochStartGap μ L Δ σ D (k + 1))) r₀) P) :
    let G_low := μ * (Δ * σ ^ 2 / μ ^ 2) ^ ((2 : ℝ) / 3)
    let K := epochCountGap μ L Δ σ; let T := totalHorizonGap μ L Δ σ D
    (T : ℝ) ≤ 49 * ((L / μ) * max (Real.log (L * D / σ ^ 2)) 0 + σ ^ 2 / (μ * G_low)) ∧
      (L / μ) * max (Real.log (L * D / σ ^ 2)) 0 + σ ^ 2 / (μ * G_low) ≤
        (L / μ) * max (Real.log (D / G_low)) 0 + σ ^ 2 / (μ * G_low) ∧
      ∫ ω, (TauCeti.compositeObj (f ω T) r₀ (X K ω) - compMinVal (f ω T) r₀) ∂P ≤
        11 * (1 / 2 + (250 : ℝ) ^ ((1 : ℝ) / 3)) * G_low := by
  have hgap_dec := hasFuncGapSecondMoments_iff.1 hgap.toHasFuncGapSecondMoments
  have hμ := hgap_dec.1; have hΔ := hgap_dec.2.1; have hσ := hgap_dec.2.2.1
  have hz_cond := (isMartingaleDifference_iff.1 hz_md).2.2
  have hμ0 : μ - 2 * 0 = μ := by ring
  have h := time_to_track_gap_exp (f := fun ω t _ ↦ f ω t) (gradf := fun ω t _ ↦ gradf ω t)
    (γ := 0) (zEpoch := fun k s ↦ z (epochStartGap (μ - 2 * 0) L Δ σ D k + s))
    (fun ω t _ ↦ hf ω t) hr le_rfl (half_pos hμ) (fun _ _ _ _ _ ↦ by simp)
    (fun t ω ↦ by rw [hxStar t ω, eqPoint_const_eq_compMinimizer]) hx0_dom
    (by rwa [hμ0]) hD_pos hD0 (fun ω ↦ by rw [hμ0]; exact hrun ω) hℱ0
    (by rw [hμ0]; exact hx_meas) hxStar_meas
    (fun _ _ _ _ ↦ hz_md.stronglyMeasurable_succ _) (fun _ _ _ _ ↦ hz_cond _)
    (by rw [hμ0]; exact hz_eq) hΔ hσ hgap_dec.2.2.2.1
    (fun _ _ _ _ ↦ hgap_dec.2.2.2.2.1 _)
    (fun i t hit ↦ ⟨(hgap_dec.2.2.2.2.2 i t hit).1,
      by rw [hμ0]; exact (hgap_dec.2.2.2.2.2 i t hit).2.1⟩)
    (fun _ _ i _ s his ↦ (hgap_dec.2.2.2.2.2 _ _ (Nat.add_lt_add_left his _)).2.2)
    (by rw [hμ0]; exact hMeas_curr) (by rw [hμ0]; exact hMeas_prev)
  simpa only [mul_zero, sub_zero] using h

/-- **Unconditional expected time-to-track for averaged online PSG**: decision-independent
(`γ = 0`) specialization of `gap_schedule_exp_dec` across both low and high drift-to-noise
regimes under `HasStaticFuncGapSecondMoments`. -/
theorem gap_schedule_exp_static {μ L Δ σ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L) (hΔ : 0 < Δ) (hσ : 0 < σ) (D₀ : ℝ) :
    let G_asymp := asympGapError μ L Δ σ
    ∃ (K : ℕ) (ηEp : ℕ → ℝ) (TEp : ℕ → ℕ),
      1 ≤ K ∧ (∀ k, 0 < ηEp k ∧ ηEp k ≤ 1 / (2 * L)) ∧
      ((restartedEpochStart TEp K : ℝ) ≤
        98 * ((L / μ) * max (Real.log (D₀ / G_asymp)) 0 + σ ^ 2 / (μ * G_asymp))) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        [Nontrivial H] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
        [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
        {f : Ω → ℕ → H → ℝ} {gradf : Ω → ℕ → H → H} {r₀ : H → EReal}
        {gEpoch xEpoch xhatEpoch : ℕ → ℕ → Ω → H} {X xStar z : ℕ → Ω → H},
        (∀ ω t, IsSmoothStronglyConvex μ L (f ω t) (gradf ω t)) →
        InGamma0 r₀ →
        (∀ t ω, xStar t ω = compMinimizer (f ω t) r₀) →
        (∀ ω, r₀ (X 0 ω) ≠ ⊤) →
        (∀ ω, TauCeti.compositeObj (f ω 0) r₀ (X 0 ω) - compMinVal (f ω 0) r₀ ≤ D₀) →
        (∀ ω, IsRestartedAvgPSGRun μ μ K ηEp TEp r₀
          (fun k s ↦ gEpoch k s ω) (fun k s ↦ xEpoch k s ω)
          (fun k s ↦ xhatEpoch k s ω) (fun k ↦ X k ω)) →
        ℱ 0 = ⊥ →
        (∀ k < K, ∀ s ≤ TEp k,
          StronglyMeasurable[ℱ (restartedEpochStart TEp k + s)] (xEpoch k s)) →
        (∀ t, StronglyMeasurable[ℱ t] (xStar t)) →
        IsMartingaleDifference z ℱ P →
        (∀ k < K, ∀ s < TEp k, ∀ ω,
          z (restartedEpochStart TEp k + s) ω =
            gradf ω (restartedEpochStart TEp k + s) (xEpoch k s ω) - gEpoch k s ω) →
        HasStaticFuncGapSecondMoments P gradf z xStar μ Δ σ →
        (∀ k ≤ K, AEMeasurable (fun ω ↦
          TauCeti.compositeObj (f ω (restartedEpochStart TEp k)) r₀ (X k ω) -
          compMinVal (f ω (restartedEpochStart TEp k)) r₀) P) →
        (∀ k < K, AEMeasurable (fun ω ↦
          TauCeti.compositeObj (f ω (restartedEpochStart TEp (k + 1))) r₀ (X k ω) -
          compMinVal (f ω (restartedEpochStart TEp (k + 1))) r₀) P) →
        ∫ ω, (TauCeti.compositeObj (f ω (restartedEpochStart TEp K)) r₀ (X K ω) -
          compMinVal (f ω (restartedEpochStart TEp K)) r₀) ∂P ≤ 91 * G_asymp := by
  intro G_asymp
  obtain ⟨K, ηEp, TEp, hK, hη, hT, htrack⟩ := gap_schedule_exp_dec (γ := 0) le_rfl
    (half_pos hμ) hL (by simpa only [mul_zero, sub_zero] using hμL) hΔ hσ D₀
  simp only [mul_zero, sub_zero] at hT htrack
  refine ⟨K, ηEp, TEp, hK, hη, hT, ?_⟩
  intro H _ _ _ _ Ω mΩ P _ ℱ f gradf r₀ gEpoch xEpoch xhatEpoch X xStar z
    hf hr hxStar hx0_dom hD0_pt hrun hℱ0 hx_meas hxStar_meas hz_md hz_eq hgap
    hMeas_curr hMeas_prev
  exact htrack (f := fun ω t _ ↦ f ω t) (gradf := fun ω t _ ↦ gradf ω t)
    (fun ω t _ ↦ hf ω t) hr (fun _ _ _ _ _ ↦ by simp)
    (fun t ω ↦ by rw [hxStar t ω, eqPoint_const_eq_compMinimizer])
    hx0_dom hD0_pt hrun hℱ0 hx_meas hxStar_meas hz_md hz_eq
    hgap.toHasFuncGapSecondMoments hMeas_curr hMeas_prev

end OnlineSpecializations

end Papers.arxiv_2108_07356

end
