module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. G. Birgin, J. M. Martínez, "Accelerated
   derivative-free nonlinear least-squares applied to the estimation of Manning coefficients",
   arXiv:2104.02823, https://arxiv.org/abs/2104.02823, DOI:
   https://doi.org/10.1007/s10589-021-00344-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02823.PracticalAlgorithm
public import Papers.arxiv_2104_02823.SaintVenantModel

import Mathlib.NumberTheory.Real.Irrational

/-!
# End-to-End Manning Coefficient Estimation and Convergence Witness

This module bridges the Lax-Friedrichs Saint-Venant forward observation model from
`Papers.arxiv_2104_02823.SaintVenantModel` with the practical derivative-free nonlinear
least-squares global convergence theory from `Papers.arxiv_2104_02823.PracticalAlgorithm`
(Section 4 of E. G. Birgin and J. M. Martínez, *Accelerated derivative-free nonlinear least-squares
applied to the estimation of Manning coefficients*, `arXiv:2104.02823v1`), proved under standard
Lean axioms.

## Main declarations

- **End-to-end Lax-Friedrichs Saint-Venant Manning estimation**:
  - `Papers.arxiv_2104_02823.nonlinearLeastSquaresObj_manningResidualVec`,
    `Papers.arxiv_2104_02823.manningSumSq_eq_two_mul_nonlinearLeastSquaresObj`,
    `Papers.arxiv_2104_02823.meetsStoppingTolerance_iff_nonlinearLeastSquaresObj_le`,
    `Papers.arxiv_2104_02823.manning_laxFriedrichs_alg31_global_convergence`.
- **Multi-dimensional Lax-Friedrichs Saint-Venant non-vacuity witness (`nx = 2`, `|S| = 3`)**:
  - `Papers.arxiv_2104_02823.manningWitnessObsSet`,
    `Papers.arxiv_2104_02823.manningWitnessBaseVel`,
    `Papers.arxiv_2104_02823.manningWitnessObsValues`,
    `Papers.arxiv_2104_02823.manningWitnessResidualVec`,
    `Papers.arxiv_2104_02823.nonlinearLeastSquaresObj_manningWitnessResidualVec`,
    `Papers.arxiv_2104_02823.gradient_manningWitnessObj`,
    `Papers.arxiv_2104_02823.isBounded_sublevel_manningWitnessObj`,
    `Papers.arxiv_2104_02823.exists_manning_laxFriedrichs_alg31_witness`.

## Source correspondence

Anchored to `bmsesem.tex` (`arXiv:2104.02823v1`, Section 4
``, lines 813–944):
- Equations ``, ``, ``:
  `Papers.arxiv_2104_02823.manningSumSq_eq_two_mul_nonlinearLeastSquaresObj`,
  `Papers.arxiv_2104_02823.meetsStoppingTolerance_iff_nonlinearLeastSquaresObj_le`,
  `Papers.arxiv_2104_02823.manning_laxFriedrichs_alg31_global_convergence`,
  `Papers.arxiv_2104_02823.exists_manning_laxFriedrichs_alg31_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set
open scoped Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2104_02823

/-! ### Lax-Friedrichs Saint-Venant Manning-coefficient least-squares convergence bridge -/

section ManningConvergenceBridge

private lemma neBot_atTop_inf_principal_of_infinite_alg31 {K : Set ℕ} (hK : K.Infinite) :
    (atTop ⊓ 𝓟 K).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro S hS
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hS
  obtain ⟨k, hkK, hkN⟩ := hK.exists_gt N
  exact ⟨k, hN k hkN.le, hkK⟩

/-- Evaluating `nonlinearLeastSquaresObj` on `manningResidualVec S y yObs` gives half the
sum-of-squares objective `manningSumSq S y yObs`. -/
theorem nonlinearLeastSquaresObj_manningResidualVec {nt nx : ℕ}
    (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξ : EuclideanSpace ℝ (Fin nx)) :
    nonlinearLeastSquaresObj (manningResidualVec S y yObs) ξ =
      (1 / 2 : ℝ) * manningSumSq S y yObs ξ := by
  rw [nonlinearLeastSquaresObj_apply, norm_sq_manningResidualVec]

/-- The Manning-coefficient sum-of-squares objective `manningSumSq S y yObs` equals twice the
nonlinear least-squares objective `nonlinearLeastSquaresObj (manningResidualVec S y yObs)`. -/
theorem manningSumSq_eq_two_mul_nonlinearLeastSquaresObj {nt nx : ℕ}
    (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ξ : EuclideanSpace ℝ (Fin nx)) :
    manningSumSq S y yObs ξ =
      2 * nonlinearLeastSquaresObj (manningResidualVec S y yObs) ξ := by
  rw [two_mul_nonlinearLeastSquaresObj, norm_sq_manningResidualVec]

/-- Equivalence between `MeetsStoppingTolerance` and the scaled `nonlinearLeastSquaresObj`
threshold `(1 / 2) * ε * ∑ idx ∈ S, (yObs idx) ^ 2`. -/
theorem meetsStoppingTolerance_iff_nonlinearLeastSquaresObj_le {nt nx : ℕ}
    (S : Finset (FullObsIndex nt nx))
    (y : EuclideanSpace ℝ (Fin nx) → FullObsIndex nt nx → ℝ)
    (yObs : FullObsIndex nt nx → ℝ) (ε : ℝ) (ξBar : EuclideanSpace ℝ (Fin nx)) :
    MeetsStoppingTolerance S y yObs ε ξBar ↔
      nonlinearLeastSquaresObj (manningResidualVec S y yObs) ξBar ≤
        (1 / 2 : ℝ) * ε * ∑ idx ∈ S, (yObs idx) ^ 2 := by
  rw [meetsStoppingTolerance_iff_half_norm_sq_le, nonlinearLeastSquaresObj_apply]

/-- End-to-end global convergence of the practical nonlinear least-squares algorithm applied to
spatially varying Manning-coefficient estimation in the Lax-Friedrichs Saint-Venant forward model
`manningResidualVec S (laxFriedrichsForwardObs ...) yObs`, discharging `C^1` smoothness
automatically via `contDiff_manningResidualVec_laxFriedrichs`. -/
theorem manning_laxFriedrichs_alg31_global_convergence {nt nx : ℕ} (hnx : 0 < nx)
    {p : Seminorm ℝ (EuclideanSpace ℝ (Fin nx))} (hp : ∀ z, p z = 0 → z = 0)
    (S : Finset (FullObsIndex nt nx))
    (θ dx dt g width hRef zbSlope : ℝ) (initState : Fin (nx + 1) → Fin 2 → ℝ)
    (yObs : FullObsIndex nt nx → ℝ)
    {fTarget Δ γ : ℝ} {η : ℕ → ℝ}
    {x xRed v d : ℕ → EuclideanSpace ℝ (Fin nx)} {α : ℕ → ℝ}
    {xTrial : ℕ → EuclideanSpace ℝ (Fin nx)}
    (hRun : IsAlg31Run p
      (manningResidualVec S
        (laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState) yObs)
      fTarget Δ γ η x xRed v d α xTrial)
    (hBounded : Bornology.IsBounded
      {z | nonlinearLeastSquaresObj
        (manningResidualVec S
          (laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState) yObs) z ≤
        nonlinearLeastSquaresObj
          (manningResidualVec S
            (laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState) yObs) (x 0) +
          ∑' k, η k})
    {K₁ : Set ℕ} (hK₁ : K₁.Infinite)
    (hv : Tendsto
      (fun k ↦ p (v k -
        (p (∇ (nonlinearLeastSquaresObj
            (manningResidualVec S
              (laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState) yObs))
            (x k)))⁻¹ •
          ∇ (nonlinearLeastSquaresObj
              (manningResidualVec S
                (laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState) yObs))
            (x k)))
      (atTop ⊓ 𝓟 K₁) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    (∃ k : ℕ,
      nonlinearLeastSquaresObj
        (manningResidualVec S
          (laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState) yObs) (x k) ≤
        fTarget + ε) ∨
    ∃ ξStar : EuclideanSpace ℝ (Fin nx),
      MapClusterPt ξStar atTop x ∧
      (∀ d' : EuclideanSpace ℝ (Fin nx),
        0 ≤ ⟪∇ (nonlinearLeastSquaresObj
            (manningResidualVec S
              (laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState) yObs))
            ξStar, d'⟫_ℝ) ∧
      ∇ (nonlinearLeastSquaresObj
          (manningResidualVec S
            (laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState) yObs))
          ξStar = 0 ∧
      (fderiv ℝ
          (manningResidualVec S
            (laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState) yObs)
          ξStar).toLinearMap.adjoint
        (manningResidualVec S
          (laxFriedrichsForwardObs hnx θ dx dt g width hRef zbSlope initState) yObs ξStar) = 0 :=
  alg31_global_convergence_of_contDiff hp
    (contDiff_manningResidualVec_laxFriedrichs hnx S θ dx dt g width hRef zbSlope initState yObs)
    hRun hBounded hK₁ hv hε

end ManningConvergenceBridge

/-! ### Multi-dimensional Lax-Friedrichs Saint-Venant non-vacuity witness (`nx = 2`, `|S| = 3`) -/

section ManningWitness

/-- Three-velocity observation index set `{(0, 0, 1), (0, 1, 1), (0, 2, 1)}` on a two-segment
(`nx = 2`), single-step (`nt = 1`) channel mesh. -/
def manningWitnessObsSet : Finset (FullObsIndex 1 2) :=
  {(0, 0, 1), (0, 1, 1), (0, 2, 1)}

theorem manningWitnessObsSet_def :
    manningWitnessObsSet = ({(0, 0, 1), (0, 1, 1), (0, 2, 1)} : Finset (FullObsIndex 1 2)) := by
  rw [manningWitnessObsSet]

@[simp, grind =]
theorem card_manningWitnessObsSet : manningWitnessObsSet.card = 3 := by
  decide

/-- Baseline post-step velocity `1 - Δt * g * bedSlopeFactor(zbSlope)` produced by one
Lax-Friedrichs step from `uniformChannelState 5 (6 / 5) 1` at zero friction (`ξ = 0`) with physical
channel parameters `θ = 9 / 10`, `Δx = 6`, `Δt = 1 / 10`, `g = 98 / 10`, `width = 5`,
`hRef = 6 / 5`, and `zbSlope = -1 / 1000`. -/
def manningWitnessBaseVel : ℝ :=
  1 - (1 / 10 : ℝ) * ((98 / 10 : ℝ) * bedSlopeFactor (-1 / 1000 : ℝ))

theorem manningWitnessBaseVel_def :
    manningWitnessBaseVel =
      1 - (1 / 10 : ℝ) * ((98 / 10 : ℝ) * bedSlopeFactor (-1 / 1000 : ℝ)) := by
  rw [manningWitnessBaseVel]

/-- Observed channel values on `FullObsIndex 1 2` pairing exact uniform friction
`ξ = (1 / 25, 1 / 25)` at node `0` with symmetric `∓ 1` velocity measurement perturbations at nodes
`1` and `2` (which share the downstream segment coefficient `ξ 1`), creating an overdetermined
incompatible residual with strictly positive minimum `1` attained uniquely at
`ξStar = (1 / 25, 1 / 25)`. -/
def manningWitnessObsValues (idx : FullObsIndex 1 2) : ℝ :=
  ![manningWitnessBaseVel - (37 / 2400 : ℝ) * (1 / 25 : ℝ),
    manningWitnessBaseVel - (37 / 2400 : ℝ) * (1 / 25 : ℝ) - 1,
    manningWitnessBaseVel - (37 / 2400 : ℝ) * (1 / 25 : ℝ) + 1] idx.2.1

theorem manningWitnessObsValues_def (idx : FullObsIndex 1 2) :
    manningWitnessObsValues idx =
      ![manningWitnessBaseVel - (37 / 2400 : ℝ) * (1 / 25 : ℝ),
        manningWitnessBaseVel - (37 / 2400 : ℝ) * (1 / 25 : ℝ) - 1,
        manningWitnessBaseVel - (37 / 2400 : ℝ) * (1 / 25 : ℝ) + 1] idx.2.1 := by
  rw [manningWitnessObsValues]

/-- Concrete `ℝ² → ℝ³` residual map `manningResidualVec` for the `nx = 2`, `nt = 1` Lax-Friedrichs
Saint-Venant rectangular channel model with parameters `θ = 9 / 10`, `dx = 6`, `dt = 1 / 10`,
`g = 98 / 10`, `width = 5`, `hRef = 6 / 5`, `zbSlope = -1 / 1000`, and
`initState = uniformChannelState 5 (6 / 5) 1`. -/
def manningWitnessResidualVec :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin manningWitnessObsSet.card) :=
  manningResidualVec manningWitnessObsSet
    (laxFriedrichsForwardObs Nat.zero_lt_two (9 / 10) 6 (1 / 10) (98 / 10) 5 (6 / 5)
      (-1 / 1000) (uniformChannelState 5 (6 / 5) 1))
    manningWitnessObsValues

theorem manningWitnessResidualVec_def :
    manningWitnessResidualVec =
      manningResidualVec manningWitnessObsSet
        (laxFriedrichsForwardObs Nat.zero_lt_two (9 / 10) 6 (1 / 10) (98 / 10) 5 (6 / 5)
          (-1 / 1000) (uniformChannelState 5 (6 / 5) 1))
        manningWitnessObsValues := by
  rw [manningWitnessResidualVec]

private lemma laxFriedrichsForwardObs_manningWitness (ξ : EuclideanSpace ℝ (Fin 2)) :
    let y := laxFriedrichsForwardObs (nt := 1) Nat.zero_lt_two (9 / 10) 6 (1 / 10) (98 / 10)
      5 (6 / 5) (-1 / 1000) (uniformChannelState 5 (6 / 5) 1)
    y ξ (0, 0, 1) = manningWitnessBaseVel - (37 / 2400 : ℝ) * ξ 0 ∧
      y ξ (0, 1, 1) = manningWitnessBaseVel - (37 / 2400 : ℝ) * ξ 1 ∧
      y ξ (0, 2, 1) = manningWitnessBaseVel - (37 / 2400 : ℝ) * ξ 1 := by
  intro y
  have heval : ∀ j : Fin 3,
      y ξ (0, j, 1) =
        manningWitnessBaseVel -
          (37 / 2400 : ℝ) *
            ξ ⟨min j.val 1, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)⟩ := by
    intro j
    dsimp only [y]
    rw [laxFriedrichsForwardObs_mk]
    change laxFriedrichsChannelTrajectory Nat.zero_lt_two (9 / 10) 6 (1 / 10) (98 / 10)
      5 (6 / 5) (-1 / 1000) (uniformChannelState 5 (6 / 5) 1) ξ (0 + 1) j 1 = _
    rw [laxFriedrichsChannelTrajectory_succ, laxFriedrichsChannelTrajectory_zero,
      laxFriedrichsChannelStep_one]
    simp only [uniformChannelState_zero, uniformChannelState_one, sub_self, zero_div, add_zero,
      rectWettedPerimeter_def, rectWettedArea_def, manningWitnessBaseVel_def]
    ring
  exact ⟨by simpa using heval 0, by simpa using heval 1, by simpa using heval 2⟩

/-- Closed-form quadratic expression for the Lax-Friedrichs Saint-Venant nonlinear least-squares
objective `nonlinearLeastSquaresObj manningWitnessResidualVec ξ`, exhibiting its strictly positive
global minimum `1` at `ξStar = (1 / 25, 1 / 25)`. -/
theorem nonlinearLeastSquaresObj_manningWitnessResidualVec (ξ : EuclideanSpace ℝ (Fin 2)) :
    nonlinearLeastSquaresObj manningWitnessResidualVec ξ =
      (1 / 2 : ℝ) * (37 / 2400 : ℝ) ^ 2 * (ξ 0 - 1 / 25) ^ 2 +
        (37 / 2400 : ℝ) ^ 2 * (ξ 1 - 1 / 25) ^ 2 + 1 := by
  obtain ⟨hy0, hy1, hy2⟩ := laxFriedrichsForwardObs_manningWitness ξ
  rw [manningWitnessResidualVec_def, nonlinearLeastSquaresObj_manningResidualVec,
    manningSumSq_def, manningWitnessObsSet_def]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hy0, hy1, hy2, manningWitnessObsValues_def, manningWitnessObsValues_def,
    manningWitnessObsValues_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Explicit `HasGradientAt` formula for `nonlinearLeastSquaresObj manningWitnessResidualVec`. -/
theorem hasGradientAt_manningWitnessObj (ξ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (nonlinearLeastSquaresObj manningWitnessResidualVec)
      (WithLp.toLp 2 ![(37 / 2400 : ℝ) ^ 2 * (ξ 0 - 1 / 25),
        2 * (37 / 2400 : ℝ) ^ 2 * (ξ 1 - 1 / 25)]) ξ := by
  let gξ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(37 / 2400 : ℝ) ^ 2 * (ξ 0 - 1 / 25),
      2 * (37 / 2400 : ℝ) ^ 2 * (ξ 1 - 1 / 25)]
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hexpand :
      (fun h : EuclideanSpace ℝ (Fin 2) ↦
        nonlinearLeastSquaresObj manningWitnessResidualVec (ξ + h) -
          nonlinearLeastSquaresObj manningWitnessResidualVec ξ - ⟪gξ, h⟫_ℝ) =
      fun h ↦ (1 / 2 : ℝ) * (37 / 2400 : ℝ) ^ 2 * (h 0) ^ 2 +
        (37 / 2400 : ℝ) ^ 2 * (h 1) ^ 2 := by
    ext h
    rw [nonlinearLeastSquaresObj_manningWitnessResidualVec,
      nonlinearLeastSquaresObj_manningWitnessResidualVec, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [gξ, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [hexpand, Asymptotics.isLittleO_iff]
  intro c hc
  let K : ℝ := (37 / 2400 : ℝ) ^ 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
    (div_pos hc hK_pos)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_lt : ‖h‖ * K < c := (lt_div_iff₀ hK_pos).mp hh
  have hsq_sum : (h 0) ^ 2 + (h 1) ^ 2 = ‖h‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hval_nonneg : 0 ≤ (1 / 2 : ℝ) * K * (h 0) ^ 2 + K * (h 1) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hval_nonneg]
  have hle_K : (1 / 2 : ℝ) * K * (h 0) ^ 2 + K * (h 1) ^ 2 ≤ K * ‖h‖ ^ 2 := by
    nlinarith [sq_nonneg (h 0), hsq_sum]
  have hmul : K * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
    calc
      K * ‖h‖ ^ 2 = (‖h‖ * K) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh_lt.le (norm_nonneg h)
  exact hle_K.trans hmul

/-- Explicit Riesz gradient of `nonlinearLeastSquaresObj manningWitnessResidualVec`. -/
theorem gradient_manningWitnessObj (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∇ (nonlinearLeastSquaresObj manningWitnessResidualVec) ξ =
      WithLp.toLp 2 ![(37 / 2400 : ℝ) ^ 2 * (ξ 0 - 1 / 25),
        2 * (37 / 2400 : ℝ) ^ 2 * (ξ 1 - 1 / 25)] :=
  (hasGradientAt_manningWitnessObj ξ).gradient

/-- The gradient `∇ (nonlinearLeastSquaresObj manningWitnessResidualVec) ξ` vanishes if and only if
`ξ = (1 / 25, 1 / 25)`. -/
theorem gradient_manningWitnessObj_eq_zero_iff (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∇ (nonlinearLeastSquaresObj manningWitnessResidualVec) ξ = 0 ↔
      ξ = WithLp.toLp 2 ![1 / 25, 1 / 25] := by
  rw [gradient_manningWitnessObj]
  constructor
  · intro h0
    have hc0 : (37 / 2400 : ℝ) ^ 2 * (ξ 0 - 1 / 25) = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    have hc1 : 2 * (37 / 2400 : ℝ) ^ 2 * (ξ 1 - 1 / 25) = 0 := by
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
  · rintro rfl; ext i; fin_cases i <;> simp

/-- Every sublevel set `{ξ | nonlinearLeastSquaresObj manningWitnessResidualVec ξ ≤ C}` is bounded
in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_sublevel_manningWitnessObj (C : ℝ) :
    Bornology.IsBounded {ξ | nonlinearLeastSquaresObj manningWitnessResidualVec ξ ≤ C} := by
  let ξStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 25, 1 / 25]
  let K : ℝ := (1 / 2 : ℝ) * (37 / 2400 : ℝ) ^ 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine (Metric.isBounded_closedBall (x := ξStar) (r := Real.sqrt (max C 1 / K))).subset
    fun ξ hξ ↦ ?_
  rw [Set.mem_ofPred_eq, nonlinearLeastSquaresObj_manningWitnessResidualVec] at hξ
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hnorm_sq : ‖ξ - ξStar‖ ^ 2 = (ξ 0 - 1 / 25) ^ 2 + (ξ 1 - 1 / 25) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [ξStar, Real.norm_eq_abs, sq_abs]
  have hle_C : K * ‖ξ - ξStar‖ ^ 2 ≤ C := by
    dsimp only [K]; nlinarith [sq_nonneg (ξ 1 - 1 / 25), hnorm_sq, hξ]
  have hK_mul : K * ‖ξ - ξStar‖ ^ 2 ≤ max C 1 := hle_C.trans (le_max_left C 1)
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hK_pos).mpr (by linarith))

private lemma isSubproblemDirection_neg_of_norm_eq_one
    {x v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    IsSubproblemDirection (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) Set.univ 1 x v (-v) := by
  refine isSubproblemDirection_iff.mpr ⟨by simp [hv], mem_univ _, fun d' hd' _ ↦ ?_⟩
  rw [coe_normSeminorm] at hd'
  have hcs : -⟪v, d'⟫_ℝ ≤ 1 :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm v d').trans (by rw [hv, one_mul]; exact hd'))
  have hself : ⟪v, -v⟫_ℝ = -1 := by rw [inner_neg_right, real_inner_self_eq_norm_sq, hv, one_pow]
  linarith

private lemma manningWitness_norm_grad_rat (q : ℚ) :
    let f := nonlinearLeastSquaresObj manningWitnessResidualVec
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2 + (q : ℝ), 1 / 25]
    let vUnit : EuclideanSpace ℝ (Fin 2) := ‖∇ f z‖⁻¹ • ∇ f z
    ∇ f z ≠ 0 ∧ ‖vUnit‖ = 1 ∧ ∃ s : ℚ, vUnit = WithLp.toLp 2 ![(s : ℝ), 0] := by
  intro f z vUnit
  have hδ_irr : Irrational (Real.sqrt 2 + ((q - 1 / 25 : ℚ) : ℝ)) :=
    irrational_sqrt_two.add_ratCast (q - 1 / 25)
  have hδ_ne : Real.sqrt 2 + (q : ℝ) - 1 / 25 ≠ 0 := by
    have heq : Real.sqrt 2 + (q : ℝ) - 1 / 25 = Real.sqrt 2 + ((q - 1 / 25 : ℚ) : ℝ) := by
      push_cast; ring
    exact heq ▸ hδ_irr.ne_zero
  let c₀ : ℝ := (37 / 2400 : ℝ) ^ 2 * (Real.sqrt 2 + (q : ℝ) - 1 / 25)
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (by positivity) hδ_ne
  have hgrad_z : ∇ f z = WithLp.toLp 2 ![c₀, 0] := by
    dsimp only [f]; rw [gradient_manningWitnessObj]
    ext i; fin_cases i <;> simp [z, c₀]
  have hgrad_ne : ∇ f z ≠ 0 := by
    rw [hgrad_z]; intro h0
    exact hc₀_ne (by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0)
  have hnorm_grad : ‖∇ f z‖ = |c₀| := by
    have hsq : ‖∇ f z‖ ^ 2 = |c₀| ^ 2 := by
      rw [hgrad_z, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  classical
  let s : ℚ := if 0 < c₀ then 1 else -1
  have hs_eq : |c₀|⁻¹ * c₀ = (s : ℝ) := by
    rcases lt_or_gt_of_ne hc₀_ne with hneg | hpos
    · simp [s, not_lt.mpr hneg.le, abs_of_neg hneg, inv_mul_cancel₀ hc₀_ne]
    · simp [s, hpos, abs_of_pos hpos, inv_mul_cancel₀ hc₀_ne]
  have hv_eq : vUnit = WithLp.toLp 2 ![(s : ℝ), 0] := by
    dsimp only [vUnit]; rw [hnorm_grad, hgrad_z]
    ext i; fin_cases i <;> simp [hs_eq]
  have hnorm1 : ‖vUnit‖ = 1 := by
    have hs_norm : ‖(s : ℝ)‖ = 1 := by
      dsimp only [s]; split_ifs <;> norm_num
    have hsq : ‖vUnit‖ ^ 2 = 1 ^ 2 := by
      rw [hv_eq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hs_norm]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  exact ⟨hgrad_ne, hnorm1, s, hv_eq⟩

/-- Concrete multi-dimensional (`nx = 2`, `|S| = 3 > nx`) non-vacuity witness for the practical
nonlinear least-squares algorithm on the Lax-Friedrichs Saint-Venant Manning-coefficient estimation
problem (`manningWitnessResidualVec`): starting from the irrational offset `x 0 = (√2, 1 / 25)`
with `κ = 0` spline reduction `xRed k = splineReductionMap (x k) 0 ...` (`nRed = 2 ≤ nx`) and
Euclidean norm `normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))`, there exists an explicit infinite run
`(x, xRed, v, d, α, xTrial)` with `fTarget = 0`, `Δ = 1`, `γ = 1 / 2`, and
`η k = (1 / 2) ^ (k + 1)` that keeps `∇ f (x k) ≠ 0` at every iteration `k : ℕ`, simultaneously
inhabits all hypotheses of `alg31_exists_clusterPt_and_inner_gradient_nonneg`,
`alg31_inner_gradient_nonneg_of_norm_le`, `alg31_global_convergence`, and
`manning_laxFriedrichs_alg31_global_convergence` on `K₁ = Set.univ`, strictly excludes the
`f (x k) ≤ fTarget + 1 / 2` branch (`c = 1`, `ε = 1 / 2`), and converges
(`Tendsto x atTop (𝓝 ξStar)`) to the unique stationary Manning parameter
`ξStar = (1 / 25, 1 / 25)`. -/
theorem exists_manning_laxFriedrichs_alg31_witness :
    let p := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
    let F := manningWitnessResidualVec
    let f := nonlinearLeastSquaresObj F
    let η : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    let ξStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 25, 1 / 25]
    manningWitnessObsSet.card = 3 ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2), 1 ≤ f ξ - 0) ∧
      (∀ C : ℝ, Bornology.IsBounded {ξ | f ξ ≤ C}) ∧
      (∃! z : EuclideanSpace ℝ (Fin 2), ∇ f z = 0) ∧
      ∃ x xRed v d : ℕ → EuclideanSpace ℝ (Fin 2),
        ∃ α : ℕ → ℝ, ∃ xTrial : ℕ → EuclideanSpace ℝ (Fin 2),
          x 0 = WithLp.toLp 2 ![Real.sqrt 2, 1 / 25] ∧
          (∀ k, xRed k = splineReductionMap (x k) 0 Fin.elim0 (fun j ↦ Fin.elim0 j)) ∧
          IsAlg31Run p F 0 1 (1 / 2) η x xRed v d α xTrial ∧
          (∀ k, ∇ f (x k) ≠ 0) ∧
          (∀ k, v k = (p (∇ f (x k)))⁻¹ • ∇ f (x k)) ∧
          Tendsto (fun k ↦ p (v k - (p (∇ f (x k)))⁻¹ • ∇ f (x k)))
            (atTop ⊓ 𝓟 Set.univ) (𝓝 0) ∧
          (¬ ∃ k, f (x k) ≤ 0 + (1 / 2 : ℝ)) ∧
          Tendsto x (atTop ⊓ 𝓟 Set.univ) (𝓝 ξStar) ∧
          MapClusterPt ξStar atTop x ∧
          (∃ dBar, MapClusterPt dBar (atTop ⊓ 𝓟 Set.univ) d) ∧
          (∀ dBar, MapClusterPt dBar (atTop ⊓ 𝓟 Set.univ) d → 0 ≤ ⟪∇ f ξStar, dBar⟫_ℝ) ∧
          (∀ d' : EuclideanSpace ℝ (Fin 2), p d' ≤ 1 → 0 ≤ ⟪∇ f ξStar, d'⟫_ℝ) ∧
          ∇ f ξStar = 0 ∧
          (fderiv ℝ F ξStar).toLinearMap.adjoint (F ξStar) = 0 := by
  intro p F f η ξStar
  have hge1 : ∀ ξ : EuclideanSpace ℝ (Fin 2), 1 ≤ f ξ - 0 := by
    intro ξ; dsimp only [f, F]
    rw [sub_zero, nonlinearLeastSquaresObj_manningWitnessResidualVec]
    have h0 : 0 ≤ (1 / 2 : ℝ) * (37 / 2400 : ℝ) ^ 2 * (ξ 0 - 1 / 25) ^ 2 := by positivity
    have h1 : 0 ≤ (37 / 2400 : ℝ) ^ 2 * (ξ 1 - 1 / 25) ^ 2 := by positivity
    linarith
  have huniq : ∃! z : EuclideanSpace ℝ (Fin 2), ∇ f z = 0 :=
    ⟨ξStar, (gradient_manningWitnessObj_eq_zero_iff ξStar).mpr rfl,
      fun z hz ↦ (gradient_manningWitnessObj_eq_zero_iff z).mp hz⟩
  have hF_smooth : ContDiff ℝ 1 F := by
    dsimp only [F]; rw [manningWitnessResidualVec_def]
    exact contDiff_manningResidualVec_laxFriedrichs Nat.zero_lt_two manningWitnessObsSet
      (9 / 10) 6 (1 / 10) (98 / 10) 5 (6 / 5) (-1 / 1000) (uniformChannelState 5 (6 / 5) 1)
      manningWitnessObsValues
  have hf_smooth : ContDiff ℝ 1 f := contDiff_nonlinearLeastSquaresObj hF_smooth
  have hf_cont : Continuous f := hf_smooth.continuous
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp only [η]; positivity
  have hη_sum : Summable η := by
    have heq : η = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ext k; dsimp only [η]; ring
    rw [heq]; exact summable_geometric_two.mul_left (1 / 2)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2, 1 / 25]
  let vOf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ ‖∇ f z‖⁻¹ • ∇ f z
  let stepX : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun k z ↦
    let dk := -vOf z
    z + backtrackingStepsize f 0 (1 / 2) (η k) z dk • dk
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec x₀ stepX
  let xRed : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ splineReductionMap (x k) 0 Fin.elim0 (fun j ↦ Fin.elim0 j)
  let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ vOf (x k)
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ -v k
  let α : ℕ → ℝ := fun k ↦ backtrackingStepsize f 0 (1 / 2) (η k) (x k) (d k)
  let xTrial : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ x k + α k • d k
  have hx_rat : ∀ k : ℕ, ∃ q : ℚ, x k = WithLp.toLp 2 ![Real.sqrt 2 + (q : ℝ), 1 / 25] := by
    intro k
    induction k with
    | zero => refine ⟨0, ?_⟩; ext i; fin_cases i <;> simp [x, x₀]
    | succ k ih =>
        obtain ⟨q, hq⟩ := ih
        obtain ⟨-, -, s, hs⟩ := manningWitness_norm_grad_rat q
        have hbt := isBacktrackingStep_backtrackingStepsize hf_cont 0 (1 / 2) (hη_pos k)
          (x k) (-vOf (x k))
        obtain ⟨j, hj_eq, -, -⟩ := isBacktrackingStep_iff.mp hbt
        refine ⟨q - (1 / 2 : ℚ) ^ j * s, ?_⟩
        change stepX k (x k) = _; dsimp only [stepX]
        have hvk : vOf (x k) = WithLp.toLp 2 ![(s : ℝ), 0] := by rwa [hq]
        rw [hj_eq, hvk, hq]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
            Matrix.cons_val_zero, smul_eq_mul]
          push_cast; ring
        · simp
  have hgrad_ne_all : ∀ k : ℕ, ∇ f (x k) ≠ 0 := fun k ↦ by
    obtain ⟨q, hq⟩ := hx_rat k; rw [hq]; exact (manningWitness_norm_grad_rat q).1
  have hv_norm_all : ∀ k : ℕ, ‖v k‖ = 1 := fun k ↦ by
    obtain ⟨q, hq⟩ := hx_rat k
    change ‖vOf (x k)‖ = 1; rw [hq]; exact (manningWitness_norm_grad_rat q).2.1
  have hRun : IsAlg31Run p F 0 1 (1 / 2) η x xRed v d α xTrial := by
    refine isAlg31Run_iff.mpr ⟨zero_lt_one, ⟨by norm_num, by norm_num⟩, hη_pos, hη_sum,
      fun k ↦ ⟨?_, fun hle ↦ by linarith [hge1 (x k)]⟩⟩
    intro hlt
    have hxRed_eq : xRed k = x k := splineReductionMap_zero_val (x k) Fin.elim0 _
    have hrej : ¬ IsAlg31ReductionAccepted F 0 (1 / 2) (η k) (x k) (xRed k) := by
      rw [hxRed_eq, isAlg31ReductionAccepted_iff]; exact fun h ↦ h.1 rfl
    have hbt := isBacktrackingStep_backtrackingStepsize hf_cont 0 (1 / 2) (hη_pos k) (x k) (d k)
    refine isAlg31Step_iff.mpr ⟨hlt, Or.inr ⟨hrej, ?_,
      isSubproblemDirection_neg_of_norm_eq_one (hv_norm_all k), hbt, rfl⟩, le_rfl⟩
    simpa [p] using hv_norm_all k
  have hv_align : ∀ k, v k = (p (∇ f (x k)))⁻¹ • ∇ f (x k) := fun _ ↦ rfl
  have hv_tendsto :
      Tendsto (fun k ↦ p (v k - (p (∇ f (x k)))⁻¹ • ∇ f (x k)))
        (atTop ⊓ 𝓟 Set.univ) (𝓝 0) := by
    have hzero : (fun k ↦ p (v k - (p (∇ f (x k)))⁻¹ • ∇ f (x k))) = fun _ ↦ (0 : ℝ) := by
      ext k; simp [hv_align k]
    rw [hzero]; exact tendsto_const_nhds
  have hnot_tol : ¬ ∃ k, f (x k) ≤ 0 + (1 / 2 : ℝ) := by rintro ⟨k, hk⟩; linarith [hge1 (x k)]
  have hAway : ∃ c > 0, ∀ k, c ≤ f (x k) - 0 := ⟨1, zero_lt_one, fun k ↦ hge1 (x k)⟩
  have hx_tendsto_atTop : Tendsto x atTop (𝓝 ξStar) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨r, hr_pos, hfreq_ex⟩ := hnot
    let Kr : Set ℕ := {k : ℕ | r ≤ dist (x k) ξStar}
    have hKr_inf : Kr.Infinite :=
      Nat.frequently_atTop_iff_infinite.mp (Filter.frequently_atTop.mpr hfreq_ex)
    let Ssub : Set (EuclideanSpace ℝ (Fin 2)) := closure {z | f z ≤ f (x 0) + ∑' i, η i}
    have hx_mem_S : ∀ k, x k ∈ Ssub := fun k ↦ subset_closure (hRun.le_init_add_tsum k)
    have hne_Kr : (atTop ⊓ 𝓟 Kr).NeBot := neBot_atTop_inf_principal_of_infinite_alg31 hKr_inf
    have hmap_ne : (Filter.map x (atTop ⊓ 𝓟 Kr)).NeBot := hne_Kr.map x
    have hcomp_S : IsCompact Ssub :=
      (isBounded_sublevel_manningWitnessObj (f (x 0) + ∑' i, η i)).isCompact_closure
    obtain ⟨z, -, hz_cl⟩ :=
      @IsCompact.exists_clusterPt _ _ _ hcomp_S (Filter.map x (atTop ⊓ 𝓟 Kr)) hmap_ne
        (tendsto_principal.mpr (Eventually.of_forall hx_mem_S))
    obtain ⟨K₂, hK₂_sub, hK₂_inf, hz_lim⟩ :=
      mapClusterPt_atTop_inf_principal_iff_exists_infinite_tendsto.mp hz_cl
    have hne_K₂ : (atTop ⊓ 𝓟 K₂).NeBot := neBot_atTop_inf_principal_of_infinite_alg31 hK₂_inf
    have hdist_ge : r ≤ dist z ξStar := by
      refine ge_of_tendsto (hz_lim.dist tendsto_const_nhds) ?_
      filter_upwards [mem_inf_of_right (mem_principal_self K₂)] with k hk using hK₂_sub hk
    have hv_K₂ := hv_tendsto.mono_left (inf_le_inf_left _ (principal_mono.mpr (subset_univ K₂)))
    have hz_grad0 :=
      alg31_gradient_eq_zero_of_boundedAway (fun _ hz0 ↦ norm_eq_zero.mp hz0) hf_smooth hRun
        hAway hK₂_inf hz_lim hv_K₂
    rw [(gradient_manningWitnessObj_eq_zero_iff z).mp hz_grad0, dist_self] at hdist_ge
    linarith
  have hx_tendsto : Tendsto x (atTop ⊓ 𝓟 Set.univ) (𝓝 ξStar) := by simpa using hx_tendsto_atTop
  have h23 :=
    alg31_exists_clusterPt_and_inner_gradient_nonneg (fun _ hz0 ↦ norm_eq_zero.mp hz0) hf_smooth
      hRun hAway Set.infinite_univ hx_tendsto
  have h24 :=
    alg31_inner_gradient_nonneg_of_norm_le (fun _ hz0 ↦ norm_eq_zero.mp hz0) hf_smooth
      hRun hAway Set.infinite_univ hx_tendsto hv_tendsto
  have hconv :=
    manning_laxFriedrichs_alg31_global_convergence Nat.zero_lt_two
      (fun _ hz0 ↦ norm_eq_zero.mp hz0) manningWitnessObsSet
      (9 / 10) 6 (1 / 10) (98 / 10) 5 (6 / 5) (-1 / 1000) (uniformChannelState 5 (6 / 5) 1)
      manningWitnessObsValues hRun
      (isBounded_sublevel_manningWitnessObj (f (x 0) + ∑' k, η k))
      Set.infinite_univ hv_tendsto (by norm_num : (0 : ℝ) < 1 / 2)
  rcases hconv with htol | ⟨zStar, -, -, hz_grad0, hz_adj0⟩
  · exact False.elim (hnot_tol htol)
  · have hz_eq : zStar = ξStar := (gradient_manningWitnessObj_eq_zero_iff zStar).mp hz_grad0
    rw [hz_eq] at hz_grad0 hz_adj0
    exact ⟨card_manningWitnessObsSet, hge1, isBounded_sublevel_manningWitnessObj, huniq,
      x, xRed, v, d, α, xTrial, rfl, fun _ ↦ rfl, hRun, hgrad_ne_all, hv_align, hv_tendsto,
      hnot_tol, hx_tendsto, hx_tendsto_atTop.mapClusterPt, h23.1, h23.2, h24, hz_grad0, hz_adj0⟩

end ManningWitness

end Papers.arxiv_2104_02823

end
