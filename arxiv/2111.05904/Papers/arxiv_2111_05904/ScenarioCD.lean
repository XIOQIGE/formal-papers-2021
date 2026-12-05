module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac E. Weintraub, Alexander Von Moll,
   Christian Carrizales, Nicholas Hanlon, Zachariah Fuchs, "An Optimal Engagement Zone Avoidance
   Scenario in 2-D", arXiv:2111.05904, https://arxiv.org/abs/2111.05904. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_05904.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Scenarios C and D: Soft-Constrained and Fixed-Time Pontryagin Necessary Conditions

This module formalizes the Pontryagin control Hamiltonians, piecewise interior/exterior regimes,
costate differential equations, heading stationarity conditions, global interior Hamiltonian
minimization, and boundary-value problem characterizations for Scenarios C and D in Weintraub et
al., *An Optimal Engagement Zone Avoidance Scenario in 2-D* (`arXiv:2111.05904`), in Lean with
standard axioms.

In Scenario C, the target vehicle minimizes the mixed arrival-time and soft engagement-zone penalty
functional `costC`, whereas in Scenario D the arrival time is fixed (`tf = t_go`) and the target
minimizes the integrated penalty `costD`. Both scenarios share identical state-costate-control
optimality conditions on unconstrained exterior arcs and penalized interior arcs, differing only in
whether the terminal time is free or prescribed.

## Main declarations

- `Papers.arxiv_2111_05904.hamiltonianC`, `Papers.arxiv_2111_05904.hamiltonianCInterior`,
  `Papers.arxiv_2111_05904.hamiltonianD`: Pontryagin Hamiltonians for Scenarios C and D, smooth
  Cartesian interior branch, agreement with `Dynamics.pontryaginHamiltonian`, piecewise
  exterior/interior specializations, and local neighborhood agreement (`Filter.EventuallyEq`) on
  strict interior and strict exterior engagement-zone regimes.
- `Papers.arxiv_2111_05904.costateRhsCx`, `Papers.arxiv_2111_05904.costateRhsCy`,
  `Papers.arxiv_2111_05904.costateRhsC`: repaired interior costate dynamics `ṗ = -∂H_C/∂x`,
  verified via exact partial derivative theorems (`hasDerivAt_hamiltonianCInterior_x`,
  `hasDerivAt_hamiltonianCInterior_y`, `hasDerivAt_hamiltonianC_x`, `hasDerivAt_hamiltonianC_y`)
  alongside vanishing exterior partials (`hasDerivAt_hamiltonianC_x_outside`,
  `hasDerivAt_hamiltonianC_y_outside`).
- `Papers.arxiv_2111_05904.interiorSwitchingVec`,
  `Papers.arxiv_2111_05904.interiorMinHeadingC`: effective interior switching vector and wrapped
  minimizing heading in `(-π, π]`, with exact heading derivative
  (`hasDerivAt_hamiltonianC_heading`), stationarity, global minimization
  (`hamiltonianCInterior_interiorMinHeadingC_le`), uniqueness on `admissibleHeadingSet`, and
  repaired closed-form cosine and `Real.arccos` identities.
- `Papers.arxiv_2111_05904.paperPrintedCostateRhsCx`,
  `Papers.arxiv_2111_05904.paperPrintedCostateRhsCy`,
  `Papers.arxiv_2111_05904.paperPrintedCostateRhs_counterexample`,
  `Papers.arxiv_2111_05904.paperPrintedHeadingC1`,
  `Papers.arxiv_2111_05904.paperPrintedHeadingC2`,
  `Papers.arxiv_2111_05904.paperPrintedHeadingC_counterexample`: counterexamples to the printed
  partial derivatives and inverse-cosine control formulas on genuine interior states.

## Source correspondence

Section IV.C–IV.D (lines 496–587) of `arXiv:2111.05904`:
- Scenario C Pontryagin Hamiltonian and exterior/interior branches (`eq:HamiltonianC1`,
  `eq:HamiltonianC2`, `eq:HamiltonianC3`, lines 499–527): `hamiltonianC`,
  `hamiltonianC_eq_pontryaginHamiltonian`, `hamiltonianC_outside_ez`, `hamiltonianC_inside_ez`,
  `hamiltonianC_one_inside_ez`, `hamiltonianCInterior`, `hamiltonianCInterior_one_weight`,
  `hamiltonianC_eq_hamiltonianCInterior`, `hamiltonianC_eventuallyEq_hamiltonianCInterior_nhds_x`,
  `hamiltonianC_eventuallyEq_hamiltonianCInterior_nhds_heading`.
- Costate differential equations inside and outside the engagement zone (`eq:costatesC1`,
  `eq:partialsC`, lines 518, 530–545, 562): `costateRhsCx`, `costateRhsCy`, `costateRhsC`,
  `hasDerivAt_hamiltonianCInterior_x`, `hasDerivAt_hamiltonianCInterior_y`,
  `hasDerivAt_hamiltonianC_x`, `hasDerivAt_hamiltonianC_y`,
  `hasDerivAt_hamiltonianC_x_outside`, `hasDerivAt_hamiltonianC_y_outside`.
- Heading stationarity, exterior minimizer, interior optimal control, and arrival-time bounds
  (`eq:StationaryC`, `eq:OptimControlC1`, `eq:OptimControlC2`, lines 518, 546–570):
  `hamiltonianC_outside_min_at_neg_costate`, `hasDerivAt_hamiltonianCInterior_heading`,
  `hasDerivAt_hamiltonianCInterior_one_heading`, `hasDerivAt_hamiltonianC_heading`,
  `interiorSwitchingVec`, `hamiltonianCInterior_eq_inner_switchingVec`, `interiorMinHeadingC`,
  `hamiltonianCInterior_stationary_at_interiorMinHeadingC`,
  `hamiltonianCInterior_interiorMinHeadingC_le`, `cos_interiorMinHeadingC_one`,
  `cos_interiorMinHeadingC_one_cleared`, `interiorMinHeadingC_one_eq_arccos`,
  `scenarioC_arrivalTime_bounds`.
- Scenario D fixed-arrival-time Hamiltonian and shared optimality conditions (`eq:HamiltonianD1`,
  lines 572–587): `hamiltonianD`, `hamiltonianD_eq_hamiltonianC_one`,
  `hamiltonianD_eq_pontryaginHamiltonian`, `hasDerivAt_hamiltonianD_x`, `hasDerivAt_hamiltonianD_y`,
  `hasDerivAt_hamiltonianD_heading`, `hamiltonianD_outside_ez`,
  `costD_eq_zero_and_le_of_ezAvoiding`.

## Formalization notes

Two algebraic discrepancies appear in Section IV.C of `arXiv:2111.05904` (v1, lines 539–561):
1. In `eq:partialsC` (lines 540–544), differentiating `(x_T^2 + y_T^2)⁻¹` with respect to `x_T` and
   `y_T` omits the chain-rule factor of `2` in the first rational term (printing
   `R_{\mathrm{max}} x_T / (2 (x_T^2 + y_T^2)^2)` instead of
   `R_{\mathrm{max}} x_T / (x_T^2 + y_T^2)^2`, and analogously for `y_T`), and implicitly sets the
   penalty weight `k_{EZ} = 1` relative to `eq:ObjectiveC`. Disproved on a genuine strict interior
   state in `paperPrintedCostateRhs_counterexample`; repaired in `costateRhsCx` and `costateRhsCy`.
2. In `eq:OptimControlC1` and `eq:OptimControlC2` (lines 554–560), solving the stationarity equation
   `eq:StationaryC` omits the outer square-root radical in the normalization denominator, prints
   `R_{\mathrm{max}}` instead of `R_{\mathrm{max}}^2` in the middle denominator term of
   `eq:OptimControlC1`, introduces an extra factor of `2` and omits the speed factor `v_T` in the
   numerator of `eq:OptimControlC2`, and omits the quadrant sign selection needed when taking
   `\cos⁻¹`. Disproved on a genuine strict interior state in `paperPrintedHeadingC_counterexample`;
   repaired in `interiorMinHeadingC`, `cos_interiorMinHeadingC_one`, and
   `cos_interiorMinHeadingC_one_cleared`.
-/

public section

namespace Papers.arxiv_2111_05904

open Filter Topology Set

/-! ### Scenario C and D Pontryagin Hamiltonians and smooth interior representation -/

/-- Pontryagin control Hamiltonian `⟨p, f(x, ψT)⟩ + kEZ * ezPenalty Rmax x ψT` for Scenario C with
target speed `vT`, maximum engagement zone radius `Rmax`, and nonnegative penalty weight `kEZ`. -/
noncomputable def hamiltonianC (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) : ℝ :=
  inner ℝ p (targetVelocity vT ψT) + kEZ * ezPenalty Rmax x ψT

/-- Definitional unfolding of `hamiltonianC`. -/
lemma hamiltonianC_def (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianC vT Rmax kEZ x p ψT =
      inner ℝ p (targetVelocity vT ψT) + kEZ * ezPenalty Rmax x ψT := by rfl

/-- Pointwise evaluation of `hamiltonianC`. -/
@[grind =]
lemma hamiltonianC_apply (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianC vT Rmax kEZ x p ψT =
      inner ℝ p (targetVelocity vT ψT) + kEZ * ezPenalty Rmax x ψT := by rfl

/-- Agreement of `hamiltonianC` with the general `Dynamics.pontryaginHamiltonian` for planar target
kinematics and weighted engagement-zone running penalty. -/
lemma hamiltonianC_eq_pontryaginHamiltonian (vT Rmax kEZ t : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianC vT Rmax kEZ x p ψT =
      Dynamics.pontryaginHamiltonian (fun _ _ u ↦ targetVelocity vT u)
        (fun _ y u ↦ kEZ * ezPenalty Rmax y u) t x p ψT := by
  rw [hamiltonianC_def, Dynamics.pontryaginHamiltonian_apply, add_comm]

/-- Wrapping the heading angle into `(-π, π]` leaves `hamiltonianC` unchanged. -/
@[simp]
lemma hamiltonianC_wrapHeading (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianC vT Rmax kEZ x p (wrapHeading ψT) = hamiltonianC vT Rmax kEZ x p ψT := by
  rw [hamiltonianC_def, hamiltonianC_def, targetVelocity_wrapHeading, ezPenalty_wrapHeading]

/-- At zero penalty weight `kEZ = 0`, `hamiltonianC` reduces to the unconstrained kinematic
Hamiltonian `p 0 * vT * cos ψT + p 1 * vT * sin ψT`. -/
@[simp]
lemma hamiltonianC_zero_weight (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianC vT Rmax 0 x p ψT = p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT := by
  rw [hamiltonianC_def, zero_mul, add_zero, inner_targetVelocity]

/-- Outside or on the boundary of the engagement zone (`ezPathConstraint Rmax x ψT ≤ 0`) away from
the origin (`x ≠ 0`), `hamiltonianC` reduces to `p 0 * vT * cos ψT + p 1 * vT * sin ψT`. -/
lemma hamiltonianC_outside_ez {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {vT Rmax kEZ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {ψT : ℝ}
    (hc : ezPathConstraint Rmax x ψT ≤ 0) :
    hamiltonianC vT Rmax kEZ x p ψT = p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT := by
  rw [hamiltonianC_def, ezPenalty_eq_zero_of_nonpos hx hc, mul_zero, add_zero, inner_targetVelocity]

/-- Inside or on the boundary of the engagement zone (`0 ≤ ezPathConstraint Rmax x ψT`),
`hamiltonianC` evaluates to the range-ratio formula with `ezMaxRange` and `targetRange`. -/
lemma hamiltonianC_inside_ez {vT Rmax kEZ : ℝ} {x p : EuclideanSpace ℝ (Fin 2)} {ψT : ℝ}
    (hc : 0 ≤ ezPathConstraint Rmax x ψT) :
    hamiltonianC vT Rmax kEZ x p ψT =
      p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT +
        kEZ * (ezMaxRange Rmax (bearingAngle x ψT) / targetRange x - 1) := by
  have hle : targetRange x ≤ ezMaxRange Rmax (bearingAngle x ψT) := by
    rw [ezPathConstraint_def] at hc
    linarith
  rw [hamiltonianC_def, inner_targetVelocity, ezPenalty_def, ite_eq_left hle]

/-- Specialization of `hamiltonianC_inside_ez` to unit penalty weight `kEZ = 1`. -/
lemma hamiltonianC_one_inside_ez {vT Rmax : ℝ} {x p : EuclideanSpace ℝ (Fin 2)} {ψT : ℝ}
    (hc : 0 ≤ ezPathConstraint Rmax x ψT) :
    hamiltonianC vT Rmax 1 x p ψT =
      p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT +
        ezMaxRange Rmax (bearingAngle x ψT) / targetRange x - 1 := by
  rw [hamiltonianC_inside_ez hc]
  ring

/-- Smooth rational-radical expression representing the Scenario C Hamiltonian on the interior (and
boundary) branch of the engagement zone in Cartesian coordinates. -/
noncomputable def hamiltonianCInterior (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2))
    (ψT : ℝ) : ℝ :=
  p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT +
    kEZ * ((Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) - 1)

/-- Definitional unfolding of `hamiltonianCInterior`. -/
lemma hamiltonianCInterior_def (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianCInterior vT Rmax kEZ x p ψT =
      p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT +
        kEZ * ((Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) - 1) := by rfl

/-- Pointwise evaluation of `hamiltonianCInterior`. -/
@[grind =]
lemma hamiltonianCInterior_apply (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianCInterior vT Rmax kEZ x p ψT =
      p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT +
        kEZ * ((Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) - 1) := by rfl

/-- Wrapping the heading angle into `(-π, π]` leaves `hamiltonianCInterior` unchanged. -/
@[simp]
lemma hamiltonianCInterior_wrapHeading (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2))
    (ψT : ℝ) :
    hamiltonianCInterior vT Rmax kEZ x p (wrapHeading ψT) =
      hamiltonianCInterior vT Rmax kEZ x p ψT := by
  rw [hamiltonianCInterior_def, hamiltonianCInterior_def, cos_wrapHeading, sin_wrapHeading]

/-- At unit penalty weight `kEZ = 1`, `hamiltonianCInterior` simplifies directly to the unweighted
Cartesian interior Hamiltonian expression. -/
@[simp]
lemma hamiltonianCInterior_one_weight (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianCInterior vT Rmax 1 x p ψT =
      p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT +
        (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) - 1 := by
  rw [hamiltonianCInterior_def]
  ring

/-- Inside or on the boundary of the engagement zone (`0 ≤ ezPathConstraint Rmax x ψT`) away from
the origin (`x ≠ 0`), `hamiltonianC` equals `hamiltonianCInterior`. -/
lemma hamiltonianC_eq_hamiltonianCInterior {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {vT Rmax kEZ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {ψT : ℝ}
    (hc : 0 ≤ ezPathConstraint Rmax x ψT) :
    hamiltonianC vT Rmax kEZ x p ψT = hamiltonianCInterior vT Rmax kEZ x p ψT := by
  rw [hamiltonianC_def, inner_targetVelocity, ezPenalty_eq_cartesian_of_nonneg hx hc,
    hamiltonianCInterior_def]

/-- Joint continuity of `(x, ψT) ↦ ezPathConstraint Rmax x ψT` at any pair with `x ≠ 0`. -/
private lemma continuousAt_ezPathConstraint_uncurry {Rmax : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) {ψT : ℝ} :
    ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ezPathConstraint Rmax q.1 q.2)
      (x, ψT) := by
  let g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦
    (Rmax / 2) *
        (1 - (q.1 0 * Real.cos q.2 + q.1 1 * Real.sin q.2) /
          Real.sqrt (q.1 0 ^ 2 + q.1 1 ^ 2)) -
      Real.sqrt (q.1 0 ^ 2 + q.1 1 ^ 2)
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1 0 :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0).continuous.comp continuous_fst
  have hx1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1 1 :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1).continuous.comp continuous_fst
  have hrad : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.sqrt (q.1 0 ^ 2 + q.1 1 ^ 2) :=
    Real.continuous_sqrt.comp ((hx0.pow 2).add (hx1.pow 2))
  have hnum : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      q.1 0 * Real.cos q.2 + q.1 1 * Real.sin q.2 :=
    (hx0.mul (Real.continuous_cos.comp continuous_snd)).add
      (hx1.mul (Real.continuous_sin.comp continuous_snd))
  have hrad_ne : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (coord_sq_pos_iff.mpr hx)).ne'
  have hg : ContinuousAt g (x, ψT) := by
    refine (continuousAt_const.mul (continuousAt_const.sub ?_)).sub hrad.continuousAt
    exact hnum.continuousAt.div hrad.continuousAt hrad_ne
  refine hg.congr_of_eventuallyEq ?_
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) × ℝ | q.1 ≠ 0} :=
    isOpen_compl_singleton.preimage continuous_fst
  filter_upwards [hopen.mem_nhds hx] with q hq
  exact ezPathConstraint_eq_cartesian hq Rmax q.2

/-- On the strict interior of the engagement zone (`x ≠ 0` and `0 < ezPathConstraint Rmax x ψT`),
`y ↦ hamiltonianC vT Rmax kEZ y p ψT` agrees with `y ↦ hamiltonianCInterior vT Rmax kEZ y p ψT`
in a neighborhood of `x`. -/
lemma hamiltonianC_eventuallyEq_hamiltonianCInterior_nhds_x
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) {Rmax ψT : ℝ}
    (hc : 0 < ezPathConstraint Rmax x ψT) (vT kEZ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (fun y ↦ hamiltonianC vT Rmax kEZ y p ψT) =ᶠ[𝓝 x]
      (fun y ↦ hamiltonianCInterior vT Rmax kEZ y p ψT) := by
  have hcont : ContinuousAt (fun y ↦ ezPathConstraint Rmax y ψT) x :=
    ContinuousAt.comp (g := fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ezPathConstraint Rmax q.1 q.2)
      (f := fun y ↦ (y, ψT)) (continuousAt_ezPathConstraint_uncurry hx)
      (continuous_id.prodMk continuous_const).continuousAt
  have hpos : ∀ᶠ y in 𝓝 x, 0 < ezPathConstraint Rmax y ψT :=
    hcont.eventually (Ioi_mem_nhds hc)
  have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_compl_singleton.mem_nhds hx
  filter_upwards [hne, hpos] with y hy hyc
  exact hamiltonianC_eq_hamiltonianCInterior hy hyc.le

/-- On the strict interior of the engagement zone (`x ≠ 0` and `0 < ezPathConstraint Rmax x ψT`),
`θ ↦ hamiltonianC vT Rmax kEZ x p θ` agrees with `θ ↦ hamiltonianCInterior vT Rmax kEZ x p θ` in
a neighborhood of `ψT`. -/
lemma hamiltonianC_eventuallyEq_hamiltonianCInterior_nhds_heading
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) {Rmax ψT : ℝ}
    (hc : 0 < ezPathConstraint Rmax x ψT) (vT kEZ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianC vT Rmax kEZ x p =ᶠ[𝓝 ψT] hamiltonianCInterior vT Rmax kEZ x p := by
  have hcont : ContinuousAt (fun θ ↦ ezPathConstraint Rmax x θ) ψT :=
    ContinuousAt.comp (g := fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ezPathConstraint Rmax q.1 q.2)
      (f := fun θ ↦ (x, θ)) (continuousAt_ezPathConstraint_uncurry hx)
      (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hcont.eventually (Ioi_mem_nhds hc)] with θ hθ
  exact hamiltonianC_eq_hamiltonianCInterior hx hθ.le

/-- On the strict exterior of the engagement zone (`x ≠ 0` and `ezPathConstraint Rmax x ψT < 0`),
`y ↦ hamiltonianC vT Rmax kEZ y p ψT` is locally constant in `y` near `x`, coinciding with the
kinematic term `p 0 * vT * cos ψT + p 1 * vT * sin ψT`. -/
lemma hamiltonianC_eventuallyEq_outside_nhds_x
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) {Rmax ψT : ℝ}
    (hc : ezPathConstraint Rmax x ψT < 0) (vT kEZ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (fun y ↦ hamiltonianC vT Rmax kEZ y p ψT) =ᶠ[𝓝 x]
      (fun _ ↦ p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT) := by
  have hcont : ContinuousAt (fun y ↦ ezPathConstraint Rmax y ψT) x :=
    ContinuousAt.comp (g := fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ezPathConstraint Rmax q.1 q.2)
      (f := fun y ↦ (y, ψT)) (continuousAt_ezPathConstraint_uncurry hx)
      (continuous_id.prodMk continuous_const).continuousAt
  have hneg : ∀ᶠ y in 𝓝 x, ezPathConstraint Rmax y ψT < 0 :=
    hcont.eventually (Iio_mem_nhds hc)
  have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_compl_singleton.mem_nhds hx
  filter_upwards [hne, hneg] with y hy hyc
  exact hamiltonianC_outside_ez hy hyc.le

/-- Pontryagin control Hamiltonian `⟨p, f(x, ψT)⟩ + ezPenalty Rmax x ψT` for Scenario D
(fixed-time arrival while distancing from the engagement zone origin). -/
noncomputable def hamiltonianD (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) : ℝ :=
  inner ℝ p (targetVelocity vT ψT) + ezPenalty Rmax x ψT

/-- Definitional unfolding of `hamiltonianD`. -/
lemma hamiltonianD_def (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianD vT Rmax x p ψT =
      inner ℝ p (targetVelocity vT ψT) + ezPenalty Rmax x ψT := by rfl

/-- Pointwise evaluation of `hamiltonianD`. -/
@[grind =]
lemma hamiltonianD_apply (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianD vT Rmax x p ψT =
      inner ℝ p (targetVelocity vT ψT) + ezPenalty Rmax x ψT := by rfl

/-- `hamiltonianD` coincides identically with `hamiltonianC` at unit penalty weight `kEZ = 1`. -/
@[simp, grind =]
lemma hamiltonianD_eq_hamiltonianC_one (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianD vT Rmax x p ψT = hamiltonianC vT Rmax 1 x p ψT := by
  rw [hamiltonianD_def, hamiltonianC_def, one_mul]

/-- Agreement of `hamiltonianD` with `Dynamics.pontryaginHamiltonian` for planar target kinematics
and running cost `ezPenalty Rmax`. -/
lemma hamiltonianD_eq_pontryaginHamiltonian (vT Rmax t : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianD vT Rmax x p ψT =
      Dynamics.pontryaginHamiltonian (fun _ _ u ↦ targetVelocity vT u)
        (fun _ y u ↦ ezPenalty Rmax y u) t x p ψT := by
  rw [hamiltonianD_def, Dynamics.pontryaginHamiltonian_apply, add_comm]

/-- Outside or on the boundary of the engagement zone (`ezPathConstraint Rmax x ψT ≤ 0`) away from
the origin (`x ≠ 0`), `hamiltonianD` reduces to `p 0 * vT * cos ψT + p 1 * vT * sin ψT`. -/
lemma hamiltonianD_outside_ez {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {vT Rmax : ℝ} {p : EuclideanSpace ℝ (Fin 2)} {ψT : ℝ}
    (hc : ezPathConstraint Rmax x ψT ≤ 0) :
    hamiltonianD vT Rmax x p ψT = p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT := by
  rw [hamiltonianD_eq_hamiltonianC_one, hamiltonianC_outside_ez hx hc]

/-! ### Costate dynamics inside and outside the engagement zone -/

/-- Horizontal (`x`) component of the repaired Scenario C costate right-hand side `-∂H_C/∂x_T` on
the interior of the engagement zone. -/
noncomputable def costateRhsCx (Rmax kEZ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) : ℝ :=
  kEZ * ((Rmax * x 0 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) *
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
    (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
      (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.cos ψT))

/-- Definitional unfolding of `costateRhsCx`. -/
lemma costateRhsCx_def (Rmax kEZ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    costateRhsCx Rmax kEZ x ψT =
      kEZ * ((Rmax * x 0 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
        (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.cos ψT)) := by rfl

/-- Pointwise evaluation of `costateRhsCx`. -/
@[grind =]
lemma costateRhsCx_apply (Rmax kEZ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    costateRhsCx Rmax kEZ x ψT =
      kEZ * ((Rmax * x 0 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
        (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.cos ψT)) := by rfl

/-- Specialization of `costateRhsCx` to unit penalty weight `kEZ = 1`. -/
@[simp]
lemma costateRhsCx_one_weight (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    costateRhsCx Rmax 1 x ψT =
      (Rmax * x 0 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
        (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.cos ψT) := by
  rw [costateRhsCx_def, one_mul]

/-- Vertical (`y`) component of the repaired Scenario C costate right-hand side `-∂H_C/∂y_T` on
the interior of the engagement zone. -/
noncomputable def costateRhsCy (Rmax kEZ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) : ℝ :=
  kEZ * ((Rmax * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) *
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
    (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
      (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.sin ψT))

/-- Definitional unfolding of `costateRhsCy`. -/
lemma costateRhsCy_def (Rmax kEZ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    costateRhsCy Rmax kEZ x ψT =
      kEZ * ((Rmax * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
        (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.sin ψT)) := by rfl

/-- Pointwise evaluation of `costateRhsCy`. -/
@[grind =]
lemma costateRhsCy_apply (Rmax kEZ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    costateRhsCy Rmax kEZ x ψT =
      kEZ * ((Rmax * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
        (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.sin ψT)) := by rfl

/-- Specialization of `costateRhsCy` to unit penalty weight `kEZ = 1`. -/
@[simp]
lemma costateRhsCy_one_weight (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    costateRhsCy Rmax 1 x ψT =
      (Rmax * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
        (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.sin ψT) := by
  rw [costateRhsCy_def, one_mul]

/-- Planar costate right-hand side vector `(costateRhsCx, costateRhsCy)ᵀ` inside the engagement
zone for Scenario C (and Scenario D at `kEZ = 1`). -/
noncomputable def costateRhsC (Rmax kEZ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (costateRhsCx Rmax kEZ x ψT) (costateRhsCy Rmax kEZ x ψT)

/-- Definitional unfolding of `costateRhsC`. -/
lemma costateRhsC_def (Rmax kEZ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    costateRhsC Rmax kEZ x ψT =
      vec2 (costateRhsCx Rmax kEZ x ψT) (costateRhsCy Rmax kEZ x ψT) := by rfl

/-- Horizontal (`0`) coordinate of `costateRhsC`. -/
@[simp, grind =]
lemma costateRhsC_zero (Rmax kEZ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    costateRhsC Rmax kEZ x ψT 0 = costateRhsCx Rmax kEZ x ψT := by
  rw [costateRhsC_def, vec2_zero]

/-- Vertical (`1`) coordinate of `costateRhsC`. -/
@[simp, grind =]
lemma costateRhsC_one (Rmax kEZ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    costateRhsC Rmax kEZ x ψT 1 = costateRhsCy Rmax kEZ x ψT := by
  rw [costateRhsC_def, vec2_one]

/-- Wrapping the heading angle into `(-π, π]` leaves `costateRhsC` unchanged. -/
@[simp]
lemma costateRhsC_wrapHeading (Rmax kEZ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    costateRhsC Rmax kEZ x (wrapHeading ψT) = costateRhsC Rmax kEZ x ψT := by
  rw [costateRhsC_def, costateRhsC_def, costateRhsCx_def, costateRhsCx_def, costateRhsCy_def,
    costateRhsCy_def, cos_wrapHeading, sin_wrapHeading]

private lemma continuous_vec2_fst (b : ℝ) : Continuous fun s : ℝ ↦ vec2 s b := by
  have heq : (fun s : ℝ ↦ vec2 s b) = fun s ↦ s • vec2 1 0 + b • vec2 0 1 := by
    ext s i
    fin_cases i <;> simp [vec2_smul, vec2_add]
  rw [heq]
  exact (continuous_id.smul continuous_const).add continuous_const

private lemma continuous_vec2_snd (a : ℝ) : Continuous fun s : ℝ ↦ vec2 a s := by
  have heq : (fun s : ℝ ↦ vec2 a s) = fun s ↦ a • vec2 1 0 + s • vec2 0 1 := by
    ext s i
    fin_cases i <;> simp [vec2_smul, vec2_add]
  rw [heq]
  exact continuous_const.add (continuous_id.smul continuous_const)

private lemma hasDerivAt_penaltyKernel {a b : ℝ} (hpos : 0 < a ^ 2 + b ^ 2) (Rmax c d : ℝ) :
    HasDerivAt
      (fun s ↦ (Rmax / (2 * (s ^ 2 + b ^ 2))) * (Real.sqrt (s ^ 2 + b ^ 2) - s * c - b * d))
      (-(Rmax * a / (a ^ 2 + b ^ 2) ^ 2) * (Real.sqrt (a ^ 2 + b ^ 2) - a * c - b * d) +
        (Rmax / (2 * (a ^ 2 + b ^ 2))) * (a / Real.sqrt (a ^ 2 + b ^ 2) - c))
      a := by
  have hne : a ^ 2 + b ^ 2 ≠ 0 := hpos.ne'
  have hrad_ne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hr2 : HasDerivAt (fun s ↦ s ^ 2 + b ^ 2) (2 * a) a := by
    simpa using (hasDerivAt_pow 2 a).add_const (b ^ 2)
  have hf1 : HasDerivAt (fun s ↦ Rmax / (2 * (s ^ 2 + b ^ 2)))
      (-(Rmax * a / (a ^ 2 + b ^ 2) ^ 2)) a := by
    refine ((hasDerivAt_const a Rmax).div (hr2.const_mul 2)
      (mul_ne_zero two_ne_zero hne)).congr_deriv ?_
    field_simp [hne]
    ring
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (s ^ 2 + b ^ 2))
      (a / Real.sqrt (a ^ 2 + b ^ 2)) a := by
    refine (hr2.sqrt hne).congr_deriv ?_
    field_simp [hrad_ne]
  have hf2 : HasDerivAt (fun s ↦ Real.sqrt (s ^ 2 + b ^ 2) - s * c - b * d)
      (a / Real.sqrt (a ^ 2 + b ^ 2) - c) a := by
    have hlin : HasDerivAt (fun s ↦ s * c) c a := by
      simpa using (hasDerivAt_id a).mul_const c
    exact (hsqrt.sub hlin).sub_const (b * d)
  exact hf1.mul hf2

/-- Partial derivative of `hamiltonianCInterior` with respect to `x_T` (`x 0`) at any `x ≠ 0`:
`∂H_C/∂x_T = -costateRhsCx Rmax kEZ x ψT`. -/
theorem hasDerivAt_hamiltonianCInterior_x {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (vT Rmax kEZ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    HasDerivAt (fun s ↦ hamiltonianCInterior vT Rmax kEZ (vec2 s (x 1)) p ψT)
      (-costateRhsCx Rmax kEZ x ψT) (x 0) := by
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := coord_sq_pos_iff.mpr hx
  have hk := hasDerivAt_penaltyKernel hpos Rmax (Real.cos ψT) (Real.sin ψT)
  have hfull := ((hk.sub_const 1).const_mul kEZ).const_add
    (p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT)
  have hfn : (fun s ↦ p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT +
      kEZ * ((Rmax / (2 * (s ^ 2 + x 1 ^ 2))) *
        (Real.sqrt (s ^ 2 + x 1 ^ 2) - s * Real.cos ψT - x 1 * Real.sin ψT) - 1)) =
      (fun s ↦ hamiltonianCInterior vT Rmax kEZ (vec2 s (x 1)) p ψT) := by
    ext s
    rw [hamiltonianCInterior_def, vec2_zero, vec2_one]
  rw [hfn] at hfull
  refine hfull.congr_deriv ?_
  rw [costateRhsCx_def]
  ring

/-- Partial derivative of `hamiltonianCInterior` with respect to `y_T` (`x 1`) at any `x ≠ 0`:
`∂H_C/∂y_T = -costateRhsCy Rmax kEZ x ψT`. -/
theorem hasDerivAt_hamiltonianCInterior_y {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (vT Rmax kEZ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    HasDerivAt (fun s ↦ hamiltonianCInterior vT Rmax kEZ (vec2 (x 0) s) p ψT)
      (-costateRhsCy Rmax kEZ x ψT) (x 1) := by
  have hpos : 0 < x 1 ^ 2 + x 0 ^ 2 := by
    linarith [coord_sq_pos_iff.mpr hx]
  have hk := hasDerivAt_penaltyKernel hpos Rmax (Real.sin ψT) (Real.cos ψT)
  have hfull := ((hk.sub_const 1).const_mul kEZ).const_add
    (p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT)
  have hfn : (fun s ↦ p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT +
      kEZ * ((Rmax / (2 * (s ^ 2 + x 0 ^ 2))) *
        (Real.sqrt (s ^ 2 + x 0 ^ 2) - s * Real.sin ψT - x 0 * Real.cos ψT) - 1)) =
      (fun s ↦ hamiltonianCInterior vT Rmax kEZ (vec2 (x 0) s) p ψT) := by
    ext s
    rw [hamiltonianCInterior_def, vec2_zero, vec2_one]
    have hcomm : s ^ 2 + x 0 ^ 2 = x 0 ^ 2 + s ^ 2 := add_comm _ _
    rw [hcomm]
    ring
  rw [hfn] at hfull
  refine hfull.congr_deriv ?_
  rw [costateRhsCy_def]
  have hcomm : x 1 ^ 2 + x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := add_comm _ _
  rw [hcomm]
  ring

/-- On the strict interior of the engagement zone (`x ≠ 0` and `0 < ezPathConstraint Rmax x ψT`),
the partial derivative of the piecewise `hamiltonianC` with respect to `x_T` equals
`-costateRhsCx Rmax kEZ x ψT`. -/
theorem hasDerivAt_hamiltonianC_x {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {Rmax ψT : ℝ} (hc : 0 < ezPathConstraint Rmax x ψT)
    (vT kEZ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ hamiltonianC vT Rmax kEZ (vec2 s (x 1)) p ψT)
      (-costateRhsCx Rmax kEZ x ψT) (x 0) := by
  have hev_x := hamiltonianC_eventuallyEq_hamiltonianCInterior_nhds_x hx hc vT kEZ p
  have hcont : ContinuousAt (fun s ↦ vec2 s (x 1)) (x 0) :=
    (continuous_vec2_fst (x 1)).continuousAt
  have hev : (fun s ↦ hamiltonianC vT Rmax kEZ (vec2 s (x 1)) p ψT) =ᶠ[𝓝 (x 0)]
      (fun s ↦ hamiltonianCInterior vT Rmax kEZ (vec2 s (x 1)) p ψT) := by
    rw [← vec2_eta x] at hev_x
    exact hcont.eventually hev_x
  exact (hasDerivAt_hamiltonianCInterior_x hx vT Rmax kEZ p ψT).congr_of_eventuallyEq hev

/-- On the strict interior of the engagement zone (`x ≠ 0` and `0 < ezPathConstraint Rmax x ψT`),
the partial derivative of the piecewise `hamiltonianC` with respect to `y_T` equals
`-costateRhsCy Rmax kEZ x ψT`. -/
theorem hasDerivAt_hamiltonianC_y {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {Rmax ψT : ℝ} (hc : 0 < ezPathConstraint Rmax x ψT)
    (vT kEZ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ hamiltonianC vT Rmax kEZ (vec2 (x 0) s) p ψT)
      (-costateRhsCy Rmax kEZ x ψT) (x 1) := by
  have hev_x := hamiltonianC_eventuallyEq_hamiltonianCInterior_nhds_x hx hc vT kEZ p
  have hcont : ContinuousAt (fun s ↦ vec2 (x 0) s) (x 1) :=
    (continuous_vec2_snd (x 0)).continuousAt
  have hev : (fun s ↦ hamiltonianC vT Rmax kEZ (vec2 (x 0) s) p ψT) =ᶠ[𝓝 (x 1)]
      (fun s ↦ hamiltonianCInterior vT Rmax kEZ (vec2 (x 0) s) p ψT) := by
    rw [← vec2_eta x] at hev_x
    exact hcont.eventually hev_x
  exact (hasDerivAt_hamiltonianCInterior_y hx vT Rmax kEZ p ψT).congr_of_eventuallyEq hev

/-- On the strict exterior of the engagement zone (`x ≠ 0` and `ezPathConstraint Rmax x ψT < 0`),
the partial derivative of `hamiltonianC` with respect to `x_T` vanishes, so `ṗ_x = 0` on
unconstrained exterior arcs. -/
theorem hasDerivAt_hamiltonianC_x_outside {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {Rmax ψT : ℝ} (hc : ezPathConstraint Rmax x ψT < 0)
    (vT kEZ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ hamiltonianC vT Rmax kEZ (vec2 s (x 1)) p ψT) 0 (x 0) := by
  have hev_x := hamiltonianC_eventuallyEq_outside_nhds_x hx hc vT kEZ p
  have hcont : ContinuousAt (fun s ↦ vec2 s (x 1)) (x 0) :=
    (continuous_vec2_fst (x 1)).continuousAt
  have hev : (fun s ↦ hamiltonianC vT Rmax kEZ (vec2 s (x 1)) p ψT) =ᶠ[𝓝 (x 0)]
      (fun _ ↦ p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT) := by
    rw [← vec2_eta x] at hev_x
    exact hcont.eventually hev_x
  exact (hasDerivAt_const (x 0) _).congr_of_eventuallyEq hev

/-- On the strict exterior of the engagement zone (`x ≠ 0` and `ezPathConstraint Rmax x ψT < 0`),
the partial derivative of `hamiltonianC` with respect to `y_T` vanishes, so `ṗ_y = 0` on
unconstrained exterior arcs. -/
theorem hasDerivAt_hamiltonianC_y_outside {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {Rmax ψT : ℝ} (hc : ezPathConstraint Rmax x ψT < 0)
    (vT kEZ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ hamiltonianC vT Rmax kEZ (vec2 (x 0) s) p ψT) 0 (x 1) := by
  have hev_x := hamiltonianC_eventuallyEq_outside_nhds_x hx hc vT kEZ p
  have hcont : ContinuousAt (fun s ↦ vec2 (x 0) s) (x 1) :=
    (continuous_vec2_snd (x 0)).continuousAt
  have hev : (fun s ↦ hamiltonianC vT Rmax kEZ (vec2 (x 0) s) p ψT) =ᶠ[𝓝 (x 1)]
      (fun _ ↦ p 0 * vT * Real.cos ψT + p 1 * vT * Real.sin ψT) := by
    rw [← vec2_eta x] at hev_x
    exact hcont.eventually hev_x
  exact (hasDerivAt_const (x 1) _).congr_of_eventuallyEq hev

/-- Horizontal costate expression printed verbatim in the source paper (with `1 / (2 (x^2 + y^2)^2)`
omitting the chain-rule factor of `2` from differentiating `(x^2 + y^2)⁻¹`). -/
noncomputable def paperPrintedCostateRhsCx (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    ℝ :=
  (Rmax * x 0 / (2 * (x 0 ^ 2 + x 1 ^ 2) ^ 2)) *
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
    (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
      (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.cos ψT)

/-- Definitional unfolding of `paperPrintedCostateRhsCx`. -/
lemma paperPrintedCostateRhsCx_def (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    paperPrintedCostateRhsCx Rmax x ψT =
      (Rmax * x 0 / (2 * (x 0 ^ 2 + x 1 ^ 2) ^ 2)) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
        (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.cos ψT) := by rfl

/-- Vertical costate expression printed verbatim in the source paper (with `1 / (2 (x^2 + y^2)^2)`
omitting the chain-rule factor of `2` from differentiating `(x^2 + y^2)⁻¹`). -/
noncomputable def paperPrintedCostateRhsCy (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    ℝ :=
  (Rmax * x 1 / (2 * (x 0 ^ 2 + x 1 ^ 2) ^ 2)) *
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
    (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
      (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.sin ψT)

/-- Definitional unfolding of `paperPrintedCostateRhsCy`. -/
lemma paperPrintedCostateRhsCy_def (Rmax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    paperPrintedCostateRhsCy Rmax x ψT =
      (Rmax * x 1 / (2 * (x 0 ^ 2 + x 1 ^ 2) ^ 2)) *
          (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - x 0 * Real.cos ψT - x 1 * Real.sin ψT) -
        (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.sin ψT) := by rfl

/-- Concrete counterexample showing that at `vT = 1`, `Rmax = 4`, `kEZ = 1`, `x = (3/5, 4/5)ᵀ`,
`p = (1, 1)ᵀ`, and `ψT = -π/2` — satisfying `0 < vT`, `0 < Rmax`, `x ≠ 0`,
`ψT ∈ admissibleHeadingSet`, and strict engagement-zone interiority `0 < ezPathConstraint 4 x ψT` —
both components of `-∂H_C/∂x` disagree with `paperPrintedCostateRhsCx` and
`paperPrintedCostateRhsCy`. -/
theorem paperPrintedCostateRhs_counterexample :
    let x := vec2 (3 / 5) (4 / 5)
    let p := vec2 1 1
    let ψT := -Real.pi / 2
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 ∧ x ≠ 0 ∧ ψT ∈ admissibleHeadingSet ∧
      0 < ezPathConstraint 4 x ψT ∧
      -deriv (fun s ↦ hamiltonianC 1 4 1 (vec2 s (x 1)) p ψT) (x 0) ≠
        paperPrintedCostateRhsCx 4 x ψT ∧
      -deriv (fun s ↦ hamiltonianC 1 4 1 (vec2 (x 0) s) p ψT) (x 1) ≠
        paperPrintedCostateRhsCy 4 x ψT := by
  dsimp only
  have hx : vec2 (3 / 5) (4 / 5) ≠ 0 := by
    rw [ne_zero_iff_coord, vec2_zero]
    exact Or.inl (by norm_num)
  have hsq : (vec2 (3 / 5) (4 / 5) 0) ^ 2 + (vec2 (3 / 5) (4 / 5) 1) ^ 2 = 1 := by
    rw [vec2_zero, vec2_one]
    norm_num
  have hsqrt : Real.sqrt ((vec2 (3 / 5) (4 / 5) 0) ^ 2 + (vec2 (3 / 5) (4 / 5) 1) ^ 2) = 1 := by
    rw [hsq, Real.sqrt_one]
  have hcos : Real.cos (-Real.pi / 2) = 0 := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hsin : Real.sin (-Real.pi / 2) = -1 := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hpsi : -Real.pi / 2 ∈ admissibleHeadingSet := by
    rw [mem_admissibleHeadingSet_iff]
    constructor <;> linarith [Real.pi_pos]
  have hc : 0 < ezPathConstraint 4 (vec2 (3 / 5) (4 / 5)) (-Real.pi / 2) := by
    rw [ezPathConstraint_eq_cartesian hx, hsqrt, vec2_zero, vec2_one, hcos, hsin]
    norm_num
  have hdx := (hasDerivAt_hamiltonianC_x hx hc 1 1 (vec2 1 1)).deriv
  have hdy := (hasDerivAt_hamiltonianC_y hx hc 1 1 (vec2 1 1)).deriv
  refine ⟨by norm_num, by norm_num, hx, hpsi, hc, ?_, ?_⟩
  · rw [hdx, neg_neg, costateRhsCx_one_weight, paperPrintedCostateRhsCx_def, hsq, Real.sqrt_one,
      vec2_zero, vec2_one, hcos, hsin]
    norm_num
  · rw [hdy, neg_neg, costateRhsCy_one_weight, paperPrintedCostateRhsCy_def, hsq, Real.sqrt_one,
      vec2_zero, vec2_one, hcos, hsin]
    norm_num

/-! ### Heading stationarity, interior optimal control, and source counterexamples -/

/-- Derivative of `hamiltonianCInterior` with respect to the heading control `ψT`. -/
theorem hasDerivAt_hamiltonianCInterior_heading (vT Rmax kEZ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    HasDerivAt (hamiltonianCInterior vT Rmax kEZ x p)
      (-p 0 * vT * Real.sin ψT + p 1 * vT * Real.cos ψT +
        kEZ * (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (x 0 * Real.sin ψT - x 1 * Real.cos ψT))
      ψT := by
  have hcos := Real.hasDerivAt_cos ψT
  have hsin := Real.hasDerivAt_sin ψT
  have hkin := (hcos.const_mul (p 0 * vT)).add (hsin.const_mul (p 1 * vT))
  have hrad := ((hcos.const_mul (x 0)).const_sub (Real.sqrt (x 0 ^ 2 + x 1 ^ 2))).sub
    (hsin.const_mul (x 1))
  have hpen := ((hrad.const_mul (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2)))).sub_const 1).const_mul kEZ
  have htot := hkin.add hpen
  refine (htot.congr_of_eventuallyEq (.of_forall fun θ ↦ ?_)).congr_deriv (by ring)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [hamiltonianCInterior_def]

/-- Specialization of `hasDerivAt_hamiltonianCInterior_heading` to unit penalty weight `kEZ = 1`. -/
theorem hasDerivAt_hamiltonianCInterior_one_heading (vT Rmax : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    HasDerivAt (hamiltonianCInterior vT Rmax 1 x p)
      (-p 0 * vT * Real.sin ψT + p 1 * vT * Real.cos ψT +
        (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) * (x 0 * Real.sin ψT - x 1 * Real.cos ψT))
      ψT := by
  refine (hasDerivAt_hamiltonianCInterior_heading vT Rmax 1 x p ψT).congr_deriv ?_
  ring

/-- On the strict interior of the engagement zone (`x ≠ 0` and `0 < ezPathConstraint Rmax x ψT`),
the heading derivative of the piecewise `hamiltonianC` agrees with that of `hamiltonianCInterior`.
-/
theorem hasDerivAt_hamiltonianC_heading {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {Rmax ψT : ℝ} (hc : 0 < ezPathConstraint Rmax x ψT)
    (vT kEZ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (hamiltonianC vT Rmax kEZ x p)
      (-p 0 * vT * Real.sin ψT + p 1 * vT * Real.cos ψT +
        kEZ * (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) *
          (x 0 * Real.sin ψT - x 1 * Real.cos ψT))
      ψT :=
  (hasDerivAt_hamiltonianCInterior_heading vT Rmax kEZ x p ψT).congr_of_eventuallyEq
    (hamiltonianC_eventuallyEq_hamiltonianCInterior_nhds_heading hx hc vT kEZ p)

/-- Effective interior switching vector with coordinates
`p_x v_T - k_EZ R_max x_T / (2(x_T^2 + y_T^2))` and `p_y v_T - k_EZ R_max y_T / (2(x_T^2 + y_T^2))`
governing the harmonic `cos ψT` and `sin ψT` dependence of `hamiltonianCInterior`. -/
noncomputable def interiorSwitchingVec (vT Rmax kEZ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (p 0 * vT - kEZ * Rmax * x 0 / (2 * (x 0 ^ 2 + x 1 ^ 2)))
    (p 1 * vT - kEZ * Rmax * x 1 / (2 * (x 0 ^ 2 + x 1 ^ 2)))

/-- Definitional unfolding of `interiorSwitchingVec`. -/
lemma interiorSwitchingVec_def (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    interiorSwitchingVec vT Rmax kEZ x p =
      vec2 (p 0 * vT - kEZ * Rmax * x 0 / (2 * (x 0 ^ 2 + x 1 ^ 2)))
        (p 1 * vT - kEZ * Rmax * x 1 / (2 * (x 0 ^ 2 + x 1 ^ 2))) := by rfl

/-- Horizontal (`0`) coordinate of `interiorSwitchingVec`. -/
@[simp, grind =]
lemma interiorSwitchingVec_zero (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    interiorSwitchingVec vT Rmax kEZ x p 0 =
      p 0 * vT - kEZ * Rmax * x 0 / (2 * (x 0 ^ 2 + x 1 ^ 2)) := by
  rw [interiorSwitchingVec_def, vec2_zero]

/-- Vertical (`1`) coordinate of `interiorSwitchingVec`. -/
@[simp, grind =]
lemma interiorSwitchingVec_one (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    interiorSwitchingVec vT Rmax kEZ x p 1 =
      p 1 * vT - kEZ * Rmax * x 1 / (2 * (x 0 ^ 2 + x 1 ^ 2)) := by
  rw [interiorSwitchingVec_def, vec2_one]

/-- Decomposition of `hamiltonianCInterior` into a heading-independent radial term plus the
harmonic linear combination `A_x cos ψT + A_y sin ψT` where `A = interiorSwitchingVec`. -/
lemma hamiltonianCInterior_eq_inner_switchingVec (vT Rmax kEZ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianCInterior vT Rmax kEZ x p ψT =
      kEZ * (Rmax / (2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) - 1) +
        (interiorSwitchingVec vT Rmax kEZ x p 0 * Real.cos ψT +
          interiorSwitchingVec vT Rmax kEZ x p 1 * Real.sin ψT) := by
  rw [hamiltonianCInterior_def, interiorSwitchingVec_zero, interiorSwitchingVec_one]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
    ring
  · have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := coord_sq_pos_iff.mpr hx
    generalize hr : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = r
    have hr_ne : r ≠ 0 := hr ▸ (Real.sqrt_pos.mpr hpos).ne'
    have hsq : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := by rw [← hr, Real.sq_sqrt hpos.le]
    rw [hsq]
    field_simp [hr_ne]
    ring

/-- Repaired Scenario C (and D) interior minimizing heading angle in `(-π, π]`, defined by wrapping
the four-quadrant angle of `-interiorSwitchingVec vT Rmax kEZ x p` into `admissibleHeadingSet`. -/
noncomputable def interiorMinHeadingC (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  wrapHeading (losAngle (-interiorSwitchingVec vT Rmax kEZ x p))

/-- Definitional unfolding of `interiorMinHeadingC`. -/
lemma interiorMinHeadingC_def (vT Rmax kEZ : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    interiorMinHeadingC vT Rmax kEZ x p =
      wrapHeading (losAngle (-interiorSwitchingVec vT Rmax kEZ x p)) := by rfl

/-- `interiorMinHeadingC` always takes values in `admissibleHeadingSet = (-π, π]`. -/
lemma interiorMinHeadingC_mem_admissibleHeadingSet (vT Rmax kEZ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    interiorMinHeadingC vT Rmax kEZ x p ∈ admissibleHeadingSet :=
  wrapHeading_mem_admissibleHeadingSet _

private lemma norm_mul_cos_interiorMinHeadingC (vT Rmax kEZ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    ‖interiorSwitchingVec vT Rmax kEZ x p‖ * Real.cos (interiorMinHeadingC vT Rmax kEZ x p) =
      -interiorSwitchingVec vT Rmax kEZ x p 0 := by
  have h := targetRange_mul_cos_losAngle (-interiorSwitchingVec vT Rmax kEZ x p)
  rw [targetRange_eq_norm, norm_neg] at h
  rw [interiorMinHeadingC_def, cos_wrapHeading]
  exact h

private lemma norm_mul_sin_interiorMinHeadingC (vT Rmax kEZ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    ‖interiorSwitchingVec vT Rmax kEZ x p‖ * Real.sin (interiorMinHeadingC vT Rmax kEZ x p) =
      -interiorSwitchingVec vT Rmax kEZ x p 1 := by
  have h := targetRange_mul_sin_losAngle (-interiorSwitchingVec vT Rmax kEZ x p)
  rw [targetRange_eq_norm, norm_neg] at h
  rw [interiorMinHeadingC_def, sin_wrapHeading]
  exact h

/-- When `interiorSwitchingVec vT Rmax kEZ x p ≠ 0`, the cosine of `interiorMinHeadingC` equals
`-A_x / ‖A‖`. -/
lemma cos_interiorMinHeadingC {vT Rmax kEZ : ℝ} {x p : EuclideanSpace ℝ (Fin 2)}
    (hA : interiorSwitchingVec vT Rmax kEZ x p ≠ 0) :
    Real.cos (interiorMinHeadingC vT Rmax kEZ x p) =
      -interiorSwitchingVec vT Rmax kEZ x p 0 / ‖interiorSwitchingVec vT Rmax kEZ x p‖ := by
  rw [eq_div_iff (norm_ne_zero_iff.mpr hA), mul_comm, norm_mul_cos_interiorMinHeadingC]

/-- When `interiorSwitchingVec vT Rmax kEZ x p ≠ 0`, the sine of `interiorMinHeadingC` equals
`-A_y / ‖A‖`. -/
lemma sin_interiorMinHeadingC {vT Rmax kEZ : ℝ} {x p : EuclideanSpace ℝ (Fin 2)}
    (hA : interiorSwitchingVec vT Rmax kEZ x p ≠ 0) :
    Real.sin (interiorMinHeadingC vT Rmax kEZ x p) =
      -interiorSwitchingVec vT Rmax kEZ x p 1 / ‖interiorSwitchingVec vT Rmax kEZ x p‖ := by
  rw [eq_div_iff (norm_ne_zero_iff.mpr hA), mul_comm, norm_mul_sin_interiorMinHeadingC]

/-- The interior Hamiltonian `hamiltonianCInterior` satisfies exact heading stationarity
(`∂H_C/∂ψT = 0`) at `interiorMinHeadingC vT Rmax kEZ x p`. -/
theorem hamiltonianCInterior_stationary_at_interiorMinHeadingC (vT Rmax kEZ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (hamiltonianCInterior vT Rmax kEZ x p) 0
      (interiorMinHeadingC vT Rmax kEZ x p) := by
  set A := interiorSwitchingVec vT Rmax kEZ x p
  set ψ := interiorMinHeadingC vT Rmax kEZ x p
  refine (hasDerivAt_hamiltonianCInterior_heading vT Rmax kEZ x p ψ).congr_deriv ?_
  have hrewrite :
      -p 0 * vT * Real.sin ψ + p 1 * vT * Real.cos ψ +
        kEZ * (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) * (x 0 * Real.sin ψ - x 1 * Real.cos ψ) =
      -A 0 * Real.sin ψ + A 1 * Real.cos ψ := by
    simp only [A, interiorSwitchingVec_zero, interiorSwitchingVec_one]
    ring
  rw [hrewrite]
  rcases eq_or_ne A 0 with hA0 | hAne
  · simp [hA0]
  · rw [cos_interiorMinHeadingC hAne, sin_interiorMinHeadingC hAne]
    ring

/-- Evaluation of `hamiltonianCInterior` at its minimizer `interiorMinHeadingC`. -/
lemma hamiltonianCInterior_at_interiorMinHeadingC (vT Rmax kEZ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianCInterior vT Rmax kEZ x p (interiorMinHeadingC vT Rmax kEZ x p) =
      kEZ * (Rmax / (2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) - 1) -
        ‖interiorSwitchingVec vT Rmax kEZ x p‖ := by
  rw [hamiltonianCInterior_eq_inner_switchingVec]
  set A := interiorSwitchingVec vT Rmax kEZ x p
  rcases eq_or_ne A 0 with hA0 | hAne
  · simp [hA0]
  · have hnorm : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hAne
    rw [cos_interiorMinHeadingC hAne, sin_interiorMinHeadingC hAne]
    have hsq : A 0 ^ 2 + A 1 ^ 2 = ‖A‖ ^ 2 := (norm_sq_eq_coord A).symm
    have halg : A 0 * (-A 0 / ‖A‖) + A 1 * (-A 1 / ‖A‖) = -(A 0 ^ 2 + A 1 ^ 2) / ‖A‖ := by ring
    rw [halg, hsq]
    field_simp [hnorm]
    ring

/-- `interiorMinHeadingC` globally minimizes `hamiltonianCInterior vT Rmax kEZ x p` over all real
heading angles `ψT`. -/
theorem hamiltonianCInterior_interiorMinHeadingC_le (vT Rmax kEZ : ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (ψT : ℝ) :
    hamiltonianCInterior vT Rmax kEZ x p (interiorMinHeadingC vT Rmax kEZ x p) ≤
      hamiltonianCInterior vT Rmax kEZ x p ψT := by
  rw [hamiltonianCInterior_at_interiorMinHeadingC, hamiltonianCInterior_eq_inner_switchingVec]
  set A := interiorSwitchingVec vT Rmax kEZ x p
  have hcs : inner ℝ (-A) (targetVelocity 1 ψT) ≤ ‖-A‖ * ‖targetVelocity 1 ψT‖ :=
    real_inner_le_norm (-A) (targetVelocity 1 ψT)
  rw [inner_targetVelocity, norm_neg, norm_targetVelocity, abs_one, mul_one] at hcs
  have hneg0 : (-A) 0 = -A 0 := rfl
  have hneg1 : (-A) 1 = -A 1 := rfl
  rw [hneg0, hneg1] at hcs
  linarith

/-- When `interiorSwitchingVec vT Rmax kEZ x p ≠ 0`, `interiorMinHeadingC vT Rmax kEZ x p` is the
unique minimizer of `hamiltonianCInterior vT Rmax kEZ x p` in `admissibleHeadingSet = (-π, π]`. -/
theorem eq_interiorMinHeadingC_of_le {vT Rmax kEZ : ℝ} {x p : EuclideanSpace ℝ (Fin 2)}
    (hA : interiorSwitchingVec vT Rmax kEZ x p ≠ 0) {ψT : ℝ}
    (hψ : ψT ∈ admissibleHeadingSet)
    (hle : hamiltonianCInterior vT Rmax kEZ x p ψT ≤
      hamiltonianCInterior vT Rmax kEZ x p (interiorMinHeadingC vT Rmax kEZ x p)) :
    ψT = interiorMinHeadingC vT Rmax kEZ x p := by
  set A := interiorSwitchingVec vT Rmax kEZ x p
  set ψ₀ := interiorMinHeadingC vT Rmax kEZ x p
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hne : ‖A‖ ≠ 0 := hpos.ne'
  rw [hamiltonianCInterior_eq_inner_switchingVec,
    hamiltonianCInterior_at_interiorMinHeadingC] at hle
  have hlin : A 0 * Real.cos ψT + A 1 * Real.sin ψT ≤ -‖A‖ := by linarith
  have hAsq : A 0 ^ 2 + A 1 ^ 2 = ‖A‖ ^ 2 := (norm_sq_eq_coord A).symm
  have hsum_sq : (Real.cos ψT + A 0 / ‖A‖) ^ 2 + (Real.sin ψT + A 1 / ‖A‖) ^ 2 ≤ 0 := by
    have hexp :
        (Real.cos ψT + A 0 / ‖A‖) ^ 2 + (Real.sin ψT + A 1 / ‖A‖) ^ 2 =
          (Real.cos ψT ^ 2 + Real.sin ψT ^ 2) + (A 0 ^ 2 + A 1 ^ 2) / ‖A‖ ^ 2 +
            2 * (A 0 * Real.cos ψT + A 1 * Real.sin ψT) / ‖A‖ := by
      field_simp [hne]
      ring
    rw [hexp, Real.cos_sq_add_sin_sq, hAsq, div_self (pow_ne_zero 2 hne)]
    have hdiv : 2 * (A 0 * Real.cos ψT + A 1 * Real.sin ψT) / ‖A‖ ≤ 2 * (-‖A‖) / ‖A‖ :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    have hsimp : 2 * (-‖A‖) / ‖A‖ = -2 := by field_simp [hne]
    linarith
  have hcos_eq : Real.cos ψT = Real.cos ψ₀ := by
    have hc0 : Real.cos ψT + A 0 / ‖A‖ = 0 := by
      nlinarith [sq_nonneg (Real.cos ψT + A 0 / ‖A‖), sq_nonneg (Real.sin ψT + A 1 / ‖A‖)]
    have hcos₀ : Real.cos ψ₀ = -A 0 / ‖A‖ := cos_interiorMinHeadingC hA
    rw [neg_div] at hcos₀
    linarith
  have hsin_eq : Real.sin ψT = Real.sin ψ₀ := by
    have hs0 : Real.sin ψT + A 1 / ‖A‖ = 0 := by
      nlinarith [sq_nonneg (Real.cos ψT + A 0 / ‖A‖), sq_nonneg (Real.sin ψT + A 1 / ‖A‖)]
    have hsin₀ : Real.sin ψ₀ = -A 1 / ‖A‖ := sin_interiorMinHeadingC hA
    rw [neg_div] at hsin₀
    linarith
  have hψ_Ioc : ψT ∈ Set.Ioc (-Real.pi) Real.pi := by
    rwa [← admissibleHeadingSet_def]
  have hψ₀_Ioc : ψ₀ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [← admissibleHeadingSet_def]
    exact interiorMinHeadingC_mem_admissibleHeadingSet vT Rmax kEZ x p
  calc ψT = Complex.arg (Complex.cos ↑ψT + Complex.sin ↑ψT * Complex.I) :=
        (Complex.arg_cos_add_sin_mul_I hψ_Ioc).symm
    _ = Complex.arg (↑(Real.cos ψT) + ↑(Real.sin ψT) * Complex.I) := by
        rw [Complex.ofReal_cos, Complex.ofReal_sin]
    _ = Complex.arg (↑(Real.cos ψ₀) + ↑(Real.sin ψ₀) * Complex.I) := by rw [hcos_eq, hsin_eq]
    _ = Complex.arg (Complex.cos ↑ψ₀ + Complex.sin ↑ψ₀ * Complex.I) := by
        rw [Complex.ofReal_cos, Complex.ofReal_sin]
    _ = ψ₀ := Complex.arg_cos_add_sin_mul_I hψ₀_Ioc

private lemma norm_sq_interiorSwitchingVec_one {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (vT Rmax : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖interiorSwitchingVec vT Rmax 1 x p‖ ^ 2 =
      vT ^ 2 * (p 0 ^ 2 + p 1 ^ 2) + Rmax ^ 2 / (4 * (x 0 ^ 2 + x 1 ^ 2)) -
        (vT * Rmax / (x 0 ^ 2 + x 1 ^ 2)) * (x 0 * p 0 + x 1 * p 1) := by
  have hr2_ne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := (coord_sq_pos_iff.mpr hx).ne'
  rw [norm_sq_eq_coord, interiorSwitchingVec_zero, interiorSwitchingVec_one]
  field_simp [hr2_ne]
  ring

/-- Repaired closed-form cosine identity for the optimal interior heading at unit penalty weight
`kEZ = 1` (`x ≠ 0` and nonzero switching vector), restoring the square-root radical and `Rmax ^ 2`
exponent in the normalization denominator. -/
theorem cos_interiorMinHeadingC_one {vT Rmax : ℝ} {x p : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hA : interiorSwitchingVec vT Rmax 1 x p ≠ 0) :
    Real.cos (interiorMinHeadingC vT Rmax 1 x p) =
      (Rmax * x 0 / (2 * (x 0 ^ 2 + x 1 ^ 2)) - p 0 * vT) /
        Real.sqrt (vT ^ 2 * (p 0 ^ 2 + p 1 ^ 2) + Rmax ^ 2 / (4 * (x 0 ^ 2 + x 1 ^ 2)) -
          (vT * Rmax / (x 0 ^ 2 + x 1 ^ 2)) * (x 0 * p 0 + x 1 * p 1)) := by
  rw [cos_interiorMinHeadingC hA, ← norm_sq_interiorSwitchingVec_one hx vT Rmax p,
    Real.sqrt_sq (norm_nonneg _), interiorSwitchingVec_zero]
  ring

/-- Cleared-denominator form of `cos_interiorMinHeadingC_one`, restoring both the square-root
radical and the speed factor `vT` in the numerator. -/
theorem cos_interiorMinHeadingC_one_cleared {vT Rmax : ℝ} {x p : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hA : interiorSwitchingVec vT Rmax 1 x p ≠ 0) :
    Real.cos (interiorMinHeadingC vT Rmax 1 x p) =
      (Rmax * x 0 - 2 * p 0 * vT * (x 0 ^ 2 + x 1 ^ 2)) /
        Real.sqrt ((x 0 ^ 2 + x 1 ^ 2) *
          (4 * vT ^ 2 * (x 0 ^ 2 + x 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) + Rmax ^ 2 -
            4 * vT * Rmax * (x 0 * p 0 + x 1 * p 1))) := by
  have hr2_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := coord_sq_pos_iff.mpr hx
  have h2r2_pos : 0 < 2 * (x 0 ^ 2 + x 1 ^ 2) := by linarith
  have h2r2_ne : 2 * (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := h2r2_pos.ne'
  rw [cos_interiorMinHeadingC_one hx hA]
  set D := vT ^ 2 * (p 0 ^ 2 + p 1 ^ 2) + Rmax ^ 2 / (4 * (x 0 ^ 2 + x 1 ^ 2)) -
    (vT * Rmax / (x 0 ^ 2 + x 1 ^ 2)) * (x 0 * p 0 + x 1 * p 1)
  have hnum : Rmax * x 0 / (2 * (x 0 ^ 2 + x 1 ^ 2)) - p 0 * vT =
      (Rmax * x 0 - 2 * p 0 * vT * (x 0 ^ 2 + x 1 ^ 2)) / (2 * (x 0 ^ 2 + x 1 ^ 2)) := by
    field_simp [h2r2_ne]
  have hden : (2 * (x 0 ^ 2 + x 1 ^ 2)) * Real.sqrt D =
      Real.sqrt ((x 0 ^ 2 + x 1 ^ 2) *
        (4 * vT ^ 2 * (x 0 ^ 2 + x 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) + Rmax ^ 2 -
          4 * vT * Rmax * (x 0 * p 0 + x 1 * p 1))) := by
    rw [← Real.sqrt_sq h2r2_pos.le, ← Real.sqrt_mul (sq_nonneg _) D]
    congr 1
    simp only [D]
    field_simp [hr2_pos.ne']
    ring
  rw [hnum, div_div, hden]

/-- On the upper closed semicircle `0 ≤ sin (interiorMinHeadingC vT Rmax 1 x p)` (equivalently
`interiorMinHeadingC vT Rmax 1 x p ∈ [0, π]`), `interiorMinHeadingC vT Rmax 1 x p` is given
directly by `Real.arccos` of the repaired cleared-denominator ratio. -/
theorem interiorMinHeadingC_one_eq_arccos {vT Rmax : ℝ} {x p : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hA : interiorSwitchingVec vT Rmax 1 x p ≠ 0)
    (hsin : 0 ≤ Real.sin (interiorMinHeadingC vT Rmax 1 x p)) :
    interiorMinHeadingC vT Rmax 1 x p =
      Real.arccos ((Rmax * x 0 - 2 * p 0 * vT * (x 0 ^ 2 + x 1 ^ 2)) /
        Real.sqrt ((x 0 ^ 2 + x 1 ^ 2) *
          (4 * vT ^ 2 * (x 0 ^ 2 + x 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) + Rmax ^ 2 -
            4 * vT * Rmax * (x 0 * p 0 + x 1 * p 1)))) := by
  set ψ := interiorMinHeadingC vT Rmax 1 x p
  have hmem := mem_admissibleHeadingSet_iff.mp
    (interiorMinHeadingC_mem_admissibleHeadingSet vT Rmax 1 x p)
  have hψ_nonneg : 0 ≤ ψ := by
    by_contra hlt
    push Not at hlt
    linarith [Real.sin_neg_of_neg_of_neg_pi_lt hlt hmem.1]
  rw [← cos_interiorMinHeadingC_one_cleared hx hA, Real.arccos_cos hψ_nonneg hmem.2]

/-- First optimal interior heading formula printed verbatim in the source paper (omitting the
square-root radical in the denominator and printing `Rmax` instead of `Rmax ^ 2`). -/
noncomputable def paperPrintedHeadingC1 (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arccos ((Rmax * x 0 / (2 * (x 0 ^ 2 + x 1 ^ 2)) - p 0 * vT) /
    (vT ^ 2 * (p 0 ^ 2 + p 1 ^ 2) + Rmax / (4 * (x 0 ^ 2 + x 1 ^ 2)) -
      (vT * Rmax / (x 0 ^ 2 + x 1 ^ 2)) * (x 0 * p 0 + x 1 * p 1)))

/-- Definitional unfolding of `paperPrintedHeadingC1`. -/
lemma paperPrintedHeadingC1_def (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    paperPrintedHeadingC1 vT Rmax x p =
      Real.arccos ((Rmax * x 0 / (2 * (x 0 ^ 2 + x 1 ^ 2)) - p 0 * vT) /
        (vT ^ 2 * (p 0 ^ 2 + p 1 ^ 2) + Rmax / (4 * (x 0 ^ 2 + x 1 ^ 2)) -
          (vT * Rmax / (x 0 ^ 2 + x 1 ^ 2)) * (x 0 * p 0 + x 1 * p 1))) := by rfl

/-- Second optimal interior heading formula printed verbatim in the source paper (omitting the
square-root radical in the denominator and omitting the speed factor `vT` in the numerator). -/
noncomputable def paperPrintedHeadingC2 (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arccos ((2 * Rmax * x 0 - 4 * p 0 * (x 0 ^ 2 + x 1 ^ 2)) /
    (4 * vT ^ 2 * (x 0 ^ 2 + x 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) + Rmax ^ 2 -
      4 * vT * Rmax * (x 0 * p 0 + x 1 * p 1)))

/-- Definitional unfolding of `paperPrintedHeadingC2`. -/
lemma paperPrintedHeadingC2_def (vT Rmax : ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    paperPrintedHeadingC2 vT Rmax x p =
      Real.arccos ((2 * Rmax * x 0 - 4 * p 0 * (x 0 ^ 2 + x 1 ^ 2)) /
        (4 * vT ^ 2 * (x 0 ^ 2 + x 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) + Rmax ^ 2 -
          4 * vT * Rmax * (x 0 * p 0 + x 1 * p 1))) := by rfl

/-- Concrete counterexample at `vT = 2`, `Rmax = 12`, `kEZ = 1`, `x = (3/5, 4/5)ᵀ`, and
`p = (4, 0)ᵀ` showing that:
1. Both `paperPrintedHeadingC1` and `paperPrintedHeadingC2` have `Real.arccos` arguments strictly in
   `(-1, 1)` (specifically `-22/47` and `-1/106`), belong to `admissibleHeadingSet`, and place
   `(x, ψ)` strictly inside the engagement zone (`0 < ezPathConstraint 12 x ψ`).
2. Neither `paperPrintedHeadingC1` nor `paperPrintedHeadingC2` satisfies the heading stationarity
   condition `∂H_C/∂ψT = 0` (`deriv (hamiltonianC 2 12 1 x p) ψ ≠ 0`), and neither equals the true
   minimizer `interiorMinHeadingC 2 12 1 x p`, which lies strictly inside `(0, π)` and the
   engagement zone and satisfies `deriv (hamiltonianC 2 12 1 x p) ψ* = 0`. -/
theorem paperPrintedHeadingC_counterexample :
    let x := vec2 (3 / 5) (4 / 5)
    let p := vec2 4 0
    let ψ₁ := paperPrintedHeadingC1 2 12 x p
    let ψ₂ := paperPrintedHeadingC2 2 12 x p
    let ψ_star := interiorMinHeadingC 2 12 1 x p
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 12 ∧ x ≠ 0 ∧ interiorSwitchingVec 2 12 1 x p ≠ 0 ∧
      ψ₁ ∈ admissibleHeadingSet ∧ ψ₂ ∈ admissibleHeadingSet ∧ ψ_star ∈ Set.Ioo 0 Real.pi ∧
      0 < ezPathConstraint 12 x ψ₁ ∧ 0 < ezPathConstraint 12 x ψ₂ ∧
      0 < ezPathConstraint 12 x ψ_star ∧
      deriv (hamiltonianC 2 12 1 x p) ψ_star = 0 ∧
      deriv (hamiltonianC 2 12 1 x p) ψ₁ ≠ 0 ∧
      deriv (hamiltonianC 2 12 1 x p) ψ₂ ≠ 0 ∧
      ψ₁ ≠ ψ_star ∧ ψ₂ ≠ ψ_star := by
  dsimp only
  set x := vec2 (3 / 5) (4 / 5)
  set p := vec2 4 0
  set ψ₁ := paperPrintedHeadingC1 2 12 x p
  set ψ₂ := paperPrintedHeadingC2 2 12 x p
  set ψ_star := interiorMinHeadingC 2 12 1 x p
  have hx : x ≠ 0 := by
    rw [ne_zero_iff_coord, vec2_zero]
    exact Or.inl (by norm_num)
  have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    simp only [x, vec2_zero, vec2_one]
    norm_num
  have hA0 : interiorSwitchingVec 2 12 1 x p 0 = 22 / 5 := by
    rw [interiorSwitchingVec_zero, hsq]
    simp only [x, p, vec2_zero]
    norm_num
  have hA1 : interiorSwitchingVec 2 12 1 x p 1 = -24 / 5 := by
    rw [interiorSwitchingVec_one, hsq]
    simp only [x, p, vec2_one]
    norm_num
  have hA : interiorSwitchingVec 2 12 1 x p ≠ 0 := by
    rw [ne_zero_iff_coord, hA0]
    exact Or.inl (by norm_num)
  have hψ₁_eq : ψ₁ = Real.arccos (-22 / 47) := by
    change paperPrintedHeadingC1 2 12 x p = _
    rw [paperPrintedHeadingC1_def, hsq]
    simp only [x, p, vec2_zero, vec2_one]
    congr 1
    norm_num
  have hψ₂_eq : ψ₂ = Real.arccos (-1 / 106) := by
    change paperPrintedHeadingC2 2 12 x p = _
    rw [paperPrintedHeadingC2_def, hsq]
    simp only [x, p, vec2_zero, vec2_one]
    congr 1
    norm_num
  have hcos₁ : Real.cos ψ₁ = -22 / 47 := by
    rw [hψ₁_eq]
    exact Real.cos_arccos (by norm_num) (by norm_num)
  have hcos₂ : Real.cos ψ₂ = -1 / 106 := by
    rw [hψ₂_eq]
    exact Real.cos_arccos (by norm_num) (by norm_num)
  have hsin₁ : Real.sin ψ₁ = Real.sqrt (1 - (-22 / 47 : ℝ) ^ 2) := by
    rw [hψ₁_eq]
    exact Real.sin_arccos _
  have hsin₂ : Real.sin ψ₂ = Real.sqrt (1 - (-1 / 106 : ℝ) ^ 2) := by
    rw [hψ₂_eq]
    exact Real.sin_arccos _
  have hψ₁_mem : ψ₁ ∈ admissibleHeadingSet := by
    rw [mem_admissibleHeadingSet_iff, hψ₁_eq]
    have hpos : 0 < Real.arccos (-22 / 47) := Real.arccos_pos.mpr (by norm_num)
    exact ⟨by linarith [Real.pi_pos], Real.arccos_le_pi _⟩
  have hψ₂_mem : ψ₂ ∈ admissibleHeadingSet := by
    rw [mem_admissibleHeadingSet_iff, hψ₂_eq]
    have hpos : 0 < Real.arccos (-1 / 106) := Real.arccos_pos.mpr (by norm_num)
    exact ⟨by linarith [Real.pi_pos], Real.arccos_le_pi _⟩
  have hez_of_cos_nonpos : ∀ θ : ℝ, Real.cos θ ≤ 0 → 0 < ezPathConstraint 12 x θ := by
    intro θ hcos_le
    rw [ezPathConstraint_eq_cartesian hx, hsq, Real.sqrt_one]
    simp only [x, vec2_zero, vec2_one]
    have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
    nlinarith
  have hc₁ : 0 < ezPathConstraint 12 x ψ₁ := hez_of_cos_nonpos ψ₁ (by linarith [hcos₁])
  have hc₂ : 0 < ezPathConstraint 12 x ψ₂ := hez_of_cos_nonpos ψ₂ (by linarith [hcos₂])
  have hnormA_pos : 0 < ‖interiorSwitchingVec 2 12 1 x p‖ := norm_pos_iff.mpr hA
  have hcos_star_neg : Real.cos ψ_star < 0 := by
    rw [cos_interiorMinHeadingC hA, hA0]
    exact div_neg_of_neg_of_pos (by norm_num) hnormA_pos
  have hsin_star_pos : 0 < Real.sin ψ_star := by
    rw [sin_interiorMinHeadingC hA, hA1]
    exact div_pos (by norm_num) hnormA_pos
  have hψ_star_Ioo : ψ_star ∈ Set.Ioo 0 Real.pi := by
    have hmem : -Real.pi < ψ_star ∧ ψ_star ≤ Real.pi :=
      mem_admissibleHeadingSet_iff.mp (interiorMinHeadingC_mem_admissibleHeadingSet 2 12 1 x p)
    refine ⟨?_, hmem.2.lt_of_ne ?_⟩
    · by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with hlt | heq
      · linarith [Real.sin_neg_of_neg_of_neg_pi_lt hlt hmem.1]
      · rw [heq, Real.sin_zero] at hsin_star_pos
        linarith
    · intro hpi
      rw [hpi, Real.sin_pi] at hsin_star_pos
      linarith
  have hc_star : 0 < ezPathConstraint 12 x ψ_star := hez_of_cos_nonpos ψ_star hcos_star_neg.le
  have hstat_star : deriv (hamiltonianC 2 12 1 x p) ψ_star = 0 := by
    have hev := hamiltonianC_eventuallyEq_hamiltonianCInterior_nhds_heading hx hc_star 2 1 p
    exact ((hamiltonianCInterior_stationary_at_interiorMinHeadingC 2 12 1 x p).congr_of_eventuallyEq
      hev).deriv
  have hderiv_ne₁ : deriv (hamiltonianC 2 12 1 x p) ψ₁ ≠ 0 := by
    rw [(hasDerivAt_hamiltonianC_heading hx hc₁ 2 1 p).deriv, hsq, hcos₁, hsin₁]
    simp only [x, p, vec2_zero, vec2_one]
    intro hzero
    have h1 : Real.sqrt (1 - (-22 / 47 : ℝ) ^ 2) = 24 / 47 := by
      have hsub : (1 : ℝ) - (-22 / 47 : ℝ) ^ 2 = 1725 / 2209 := by norm_num
      linarith
    have hsq1 := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (by norm_num)] at hsq1
    norm_num at hsq1
  have hderiv_ne₂ : deriv (hamiltonianC 2 12 1 x p) ψ₂ ≠ 0 := by
    rw [(hasDerivAt_hamiltonianC_heading hx hc₂ 2 1 p).deriv, hsq, hcos₂, hsin₂]
    simp only [x, p, vec2_zero, vec2_one]
    intro hzero
    have h2 : Real.sqrt (1 - (-1 / 106 : ℝ) ^ 2) = 12 / (11 * 106) := by linarith
    have hsq2 := congrArg (· ^ 2) h2
    rw [Real.sq_sqrt (by norm_num)] at hsq2
    norm_num at hsq2
  have hne₁ : ψ₁ ≠ ψ_star := fun heq ↦ hderiv_ne₁ (heq ▸ hstat_star)
  have hne₂ : ψ₂ ≠ ψ_star := fun heq ↦ hderiv_ne₂ (heq ▸ hstat_star)
  exact ⟨by norm_num, by norm_num, hx, hA, hψ₁_mem, hψ₂_mem, hψ_star_Ioo, hc₁, hc₂, hc_star,
    hstat_star, hderiv_ne₁, hderiv_ne₂, hne₁, hne₂⟩

/-! ### Scenario D fixed-arrival-time optimality consequences -/

/-- On the strict interior of the engagement zone (`x ≠ 0` and `0 < ezPathConstraint Rmax x ψT`),
the partial derivative of `hamiltonianD` with respect to `x_T` equals `-costateRhsCx Rmax 1 x ψT`.
-/
theorem hasDerivAt_hamiltonianD_x {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {Rmax ψT : ℝ} (hc : 0 < ezPathConstraint Rmax x ψT)
    (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ hamiltonianD vT Rmax (vec2 s (x 1)) p ψT)
      (-costateRhsCx Rmax 1 x ψT) (x 0) := by
  simpa only [hamiltonianD_eq_hamiltonianC_one] using hasDerivAt_hamiltonianC_x hx hc vT 1 p

/-- On the strict interior of the engagement zone (`x ≠ 0` and `0 < ezPathConstraint Rmax x ψT`),
the partial derivative of `hamiltonianD` with respect to `y_T` equals `-costateRhsCy Rmax 1 x ψT`.
-/
theorem hasDerivAt_hamiltonianD_y {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {Rmax ψT : ℝ} (hc : 0 < ezPathConstraint Rmax x ψT)
    (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ hamiltonianD vT Rmax (vec2 (x 0) s) p ψT)
      (-costateRhsCy Rmax 1 x ψT) (x 1) := by
  simpa only [hamiltonianD_eq_hamiltonianC_one] using hasDerivAt_hamiltonianC_y hx hc vT 1 p

/-- On the strict exterior of the engagement zone (`x ≠ 0` and `ezPathConstraint Rmax x ψT < 0`),
`hamiltonianD` has zero `x_T` partial derivative, so costates remain constant outside the
engagement zone. -/
theorem hasDerivAt_hamiltonianD_x_outside {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {Rmax ψT : ℝ} (hc : ezPathConstraint Rmax x ψT < 0)
    (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ hamiltonianD vT Rmax (vec2 s (x 1)) p ψT) 0 (x 0) := by
  simpa only [hamiltonianD_eq_hamiltonianC_one] using
    hasDerivAt_hamiltonianC_x_outside hx hc vT 1 p

/-- On the strict exterior of the engagement zone (`x ≠ 0` and `ezPathConstraint Rmax x ψT < 0`),
`hamiltonianD` has zero `y_T` partial derivative, so costates remain constant outside the
engagement zone. -/
theorem hasDerivAt_hamiltonianD_y_outside {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {Rmax ψT : ℝ} (hc : ezPathConstraint Rmax x ψT < 0)
    (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ hamiltonianD vT Rmax (vec2 (x 0) s) p ψT) 0 (x 1) := by
  simpa only [hamiltonianD_eq_hamiltonianC_one] using
    hasDerivAt_hamiltonianC_y_outside hx hc vT 1 p

/-- On the strict interior of the engagement zone (`x ≠ 0` and `0 < ezPathConstraint Rmax x ψT`),
the heading derivative of `hamiltonianD` coincides with the unit-weight Scenario C stationarity
expression. -/
theorem hasDerivAt_hamiltonianD_heading {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {Rmax ψT : ℝ} (hc : 0 < ezPathConstraint Rmax x ψT)
    (vT : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (hamiltonianD vT Rmax x p)
      (-p 0 * vT * Real.sin ψT + p 1 * vT * Real.cos ψT +
        (Rmax / (2 * (x 0 ^ 2 + x 1 ^ 2))) * (x 0 * Real.sin ψT - x 1 * Real.cos ψT))
      ψT := by
  have h := hasDerivAt_hamiltonianC_heading hx hc vT 1 p
  have hfn : hamiltonianC vT Rmax 1 x p = hamiltonianD vT Rmax x p := by
    ext θ
    rw [hamiltonianD_eq_hamiltonianC_one]
  rw [hfn] at h
  exact h.congr_deriv (by ring)

/-- Any admissible trajectory `(x_star, ψ_star)` on the specified arrival horizon `[0, tgo]` that
avoids the engagement zone incurs zero Scenario D penalty (`costD Rmax tgo x_star ψ_star = 0`) and
is globally optimal among all penalty-admissible trajectories `(x, ψT)` with terminal time `tgo`.
-/
theorem costD_eq_zero_and_le_of_ezAvoiding {vT Rmax tgo : ℝ}
    {x₀ xf : EuclideanSpace ℝ (Fin 2)} {x_star : ℝ → EuclideanSpace ℝ (Fin 2)} {ψ_star : ℝ → ℝ}
    (hadm_star : IsAdmissibleTrajectory vT tgo x₀ xf x_star ψ_star)
    (hez_star : IsEzAvoidingTrajectory Rmax tgo x_star ψ_star) :
    costD Rmax tgo x_star ψ_star = 0 ∧
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (ψT : ℝ → ℝ),
        IsPenaltyAdmissibleTrajectory vT Rmax tgo x₀ xf x ψT →
          costD Rmax tgo x_star ψ_star ≤ costD Rmax tgo x ψT := by
  have hzero : costD Rmax tgo x_star ψ_star = 0 :=
    costD_eq_zero_of_ezAvoiding hadm_star.nonneg_tf hez_star
  refine ⟨hzero, fun x ψT hpen ↦ ?_⟩
  rw [hzero]
  exact costD_nonneg_of_penaltyAdmissible hpen

/-- Outside or on the engagement zone boundary
(`ezPathConstraint Rmax x (wrapHeading (losAngle (-p))) ≤ 0`) with `x ≠ 0`, `0 ≤ vT`, and
`0 ≤ kEZ`, the constant-costate heading `wrapHeading (losAngle (-p))` in `admissibleHeadingSet`
globally minimizes the piecewise `hamiltonianC vT Rmax kEZ x p` over all headings `ψT`. -/
theorem hamiltonianC_outside_min_at_neg_costate {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    {vT Rmax kEZ : ℝ} (hv : 0 ≤ vT) (hk : 0 ≤ kEZ) (p : EuclideanSpace ℝ (Fin 2))
    (hc : ezPathConstraint Rmax x (wrapHeading (losAngle (-p))) ≤ 0) (ψT : ℝ) :
    hamiltonianC vT Rmax kEZ x p (wrapHeading (losAngle (-p))) ≤
      hamiltonianC vT Rmax kEZ x p ψT := by
  set ψ₀ := wrapHeading (losAngle (-p))
  rw [hamiltonianC_outside_ez hx hc, hamiltonianC_def, inner_targetVelocity]
  have hpen_nonneg : 0 ≤ kEZ * ezPenalty Rmax x ψT :=
    mul_nonneg hk (ezPenalty_nonneg hx Rmax ψT)
  have hmin : p 0 * vT * Real.cos ψ₀ + p 1 * vT * Real.sin ψ₀ = -vT * ‖p‖ := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
      have hnorm : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
      have hc₀ : Real.cos ψ₀ = -p 0 / ‖p‖ := by
        rw [cos_wrapHeading, cos_losAngle hnp, targetRange_eq_norm, norm_neg]
        rfl
      have hs₀ : Real.sin ψ₀ = -p 1 / ‖p‖ := by
        rw [sin_wrapHeading, sin_losAngle hnp, targetRange_eq_norm, norm_neg]
        rfl
      rw [hc₀, hs₀]
      have hsq : p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := (norm_sq_eq_coord p).symm
      have halg :
          p 0 * vT * (-p 0 / ‖p‖) + p 1 * vT * (-p 1 / ‖p‖) =
            -vT * (p 0 ^ 2 + p 1 ^ 2) / ‖p‖ := by ring
      rw [halg, hsq]
      field_simp [hnorm]
  have hcs : inner ℝ (-p) (targetVelocity vT ψT) ≤ ‖-p‖ * ‖targetVelocity vT ψT‖ :=
    real_inner_le_norm (-p) (targetVelocity vT ψT)
  rw [inner_targetVelocity, norm_neg, norm_targetVelocity_of_nonneg hv] at hcs
  have hneg0 : (-p) 0 = -p 0 := rfl
  have hneg1 : (-p) 1 = -p 1 := rfl
  rw [hneg0, hneg1] at hcs
  linarith

/-- Arrival-time bounds for Scenario C relative to Scenario A (`tfA = dist xf x₀ / vT`) and any
engagement-zone-avoiding Scenario B trajectory on `[0, tfB]`: if `(xC, ψC)` is penalty-admissible
on `[0, tfC]` with `0 < vT`, `0 ≤ kEZ`, and `costC Rmax kEZ tfC xC ψC ≤ costC Rmax kEZ tfB xB ψB`,
then `dist xf x₀ / vT ≤ tfC ≤ tfB`, with strict upper inequality `tfC < tfB` whenever
`0 < kEZ * costD Rmax tfC xC ψC` (or `costC Rmax kEZ tfC xC ψC < tfB`). -/
theorem scenarioC_arrivalTime_bounds {vT Rmax kEZ tfC tfB : ℝ}
    (hv : 0 < vT) (hk : 0 ≤ kEZ) {x₀ xf : EuclideanSpace ℝ (Fin 2)}
    {xC xB : ℝ → EuclideanSpace ℝ (Fin 2)} {ψC ψB : ℝ → ℝ}
    (hadmC : IsPenaltyAdmissibleTrajectory vT Rmax tfC x₀ xf xC ψC)
    (hadmB : IsAdmissibleTrajectory vT tfB x₀ xf xB ψB)
    (hezB : IsEzAvoidingTrajectory Rmax tfB xB ψB)
    (hopt : costC Rmax kEZ tfC xC ψC ≤ costC Rmax kEZ tfB xB ψB) :
    (dist xf x₀ / vT ≤ tfC ∧ tfC ≤ tfB) ∧
      ((0 < kEZ * costD Rmax tfC xC ψC ∨ costC Rmax kEZ tfC xC ψC < tfB) →
        tfC ∈ Set.Ico (dist xf x₀ / vT) tfB) := by
  obtain ⟨hkinC, -, -⟩ := isPenaltyAdmissibleTrajectory_iff.mp hadmC
  obtain ⟨htfC, hx₀, hxf, hx_cont, -, hv_int, F, hderiv⟩ := isAdmissibleTrajectory_iff.mp hkinC
  have htfA_le : dist xf x₀ / vT ≤ tfC := by
    rw [div_le_iff₀ hv, dist_eq_norm]
    rcases eq_or_ne (xf - x₀) 0 with hzero | hne
    · rw [hzero, norm_zero]
      exact mul_nonneg htfC hv.le
    · have hpos : 0 < ‖xf - x₀‖ := norm_pos_iff.mpr hne
      have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
        htfC hx_cont (p := fun _ ↦ xf - x₀) continuousOn_const hv_int (w := fun _ ↦ 0)
        intervalIntegrable_const hderiv (fun t _ ↦ hasDerivAt_const t _)
      rw [hx₀, mem_terminalSet_iff.mp hxf, ← inner_sub_right, real_inner_self_eq_norm_sq] at hibp
      have hint_lhs := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn
        htfC hx_cont (p := fun _ ↦ xf - x₀) continuousOn_const hv_int (w := fun _ ↦ 0)
        intervalIntegrable_const
      have hle_int : ∫ t in (0 : ℝ)..tfC,
            (inner ℝ (xf - x₀) (targetVelocity vT (ψC t)) +
              inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) (xC t)) ≤
          ∫ _t in (0 : ℝ)..tfC, (‖xf - x₀‖ * vT) := by
        refine intervalIntegral.integral_mono_on htfC hint_lhs intervalIntegrable_const
          fun t _ ↦ ?_
        rw [inner_zero_left, add_zero]
        calc inner ℝ (xf - x₀) (targetVelocity vT (ψC t))
            ≤ ‖xf - x₀‖ * ‖targetVelocity vT (ψC t)‖ := real_inner_le_norm _ _
          _ = ‖xf - x₀‖ * vT := by rw [norm_targetVelocity_of_nonneg hv.le]
      rw [hibp, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
      nlinarith
  have hcostB : costC Rmax kEZ tfB xB ψB = tfB := by
    rw [costC_eq_costB_of_ezAvoiding hadmB.nonneg_tf hezB, costB_eq]
  have hle_costC : tfC ≤ costC Rmax kEZ tfC xC ψC :=
    tf_le_costC_of_penaltyAdmissible hk hadmC
  have htfB_ge : tfC ≤ tfB := hle_costC.trans (hcostB ▸ hopt)
  refine ⟨⟨htfA_le, htfB_ge⟩, fun hstrict ↦ ⟨htfA_le, ?_⟩⟩
  rw [costC_eq_add_mul_costD] at hopt hstrict
  rw [hcostB] at hopt
  have hpen_nonneg : 0 ≤ kEZ * costD Rmax tfC xC ψC :=
    mul_nonneg hk (costD_nonneg_of_penaltyAdmissible hadmC)
  rcases hstrict with hpos | hlt
  · linarith
  · linarith

end Papers.arxiv_2111_05904
