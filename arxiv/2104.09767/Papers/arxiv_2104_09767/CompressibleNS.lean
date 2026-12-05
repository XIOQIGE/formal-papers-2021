module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa E. Danis, Jue Yan, "A new direct
   discontinuous Galerkin method with interface correction for two-dimensional compressible
   Navier-Stokes equations", arXiv:2104.09767 (v1), https://arxiv.org/abs/2104.09767, DOI:
   https://doi.org/10.1016/j.jcp.2021.110904. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09767.CompressibleState
public import Papers.arxiv_2104_09767.NavierStokesFluxes

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# 2D Compressible Navier–Stokes PDE System and Local Lax–Friedrichs Convective Flux

Formalization of the continuous 2D compressible Navier–Stokes PDE system and the local
Lax–Friedrichs convective numerical flux from Section 2.2 of Mustafa E. Danis and Jue Yan,
*A new direct discontinuous Galerkin method with interface correction for two-dimensional
compressible Navier-Stokes equations* (`arXiv:2104.09767v1`), re-exporting `CompressibleState`
and `NavierStokesFluxes`.

## Main declarations

- **PDE system**: `timeDerivState`, `convFluxDiv`, `viscousFluxDiv`,
  `IsClassicalCompressibleNSSolutionOn`, `isClassicalCompressibleNSSolutionOn_const`.
- **Local Lax–Friedrichs convective numerical flux**: `laxFriedrichsAlpha`,
  `laxFriedrichsAlpha_comm`, `laxFriedrichsAlpha_self`, `laxFriedrichsAlpha_nonneg`,
  `laxFriedrichsAlpha_pos`, `laxFriedrichsConvFlux`, `laxFriedrichsConvFlux_consistent`,
  `laxFriedrichsConvFlux_consistent_smul`, `laxFriedrichsConvFlux_normal_conservation`.
- **Non-vacuity witnesses**: `witnessState_laxFriedrichs_consistent`,
  `witnessState_const_ns_solution`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex` (lines 218–295):
  - ``: `timeDerivState`, `convFluxDiv`, `viscousFluxDiv`,
    `IsClassicalCompressibleNSSolutionOn`.
  - ``: `laxFriedrichsAlpha`, `laxFriedrichsConvFlux`,
    `laxFriedrichsConvFlux_consistent`, `laxFriedrichsConvFlux_normal_conservation`.

## Formalization Notes

See `Papers/arxiv_2104_09767/NavierStokesFluxes.lean` and `README.md#formalization-notes` for
the `y`-direction convective flux `convFluxY` (``, lines 232–234).
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open Set

/-! ### 1. Continuous 2D Compressible Navier–Stokes Equations -/

section ContinuousEquations

/-- Time partial derivative `∂_t Q^(m)` of a time-dependent state field. -/
noncomputable def timeDerivState (Q : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 4) : ℝ :=
  deriv (fun s ↦ Q s x m) t

/-- Spatial divergence `(∇ · F_c(Q))^(m) = ∂_x (f_c(Q))^(m) + ∂_y (g_c(Q))^(m)` of the
convective flux. -/
noncomputable def convFluxDiv (γ : ℝ) (Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 4) : ℝ :=
  fderiv ℝ (fun y ↦ convFluxX γ (Q y) m) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ convFluxY γ (Q y) m) x (EuclideanSpace.single 1 1)

/-- Spatial divergence `(∇ · F_v(Q, ∇Q))^(m) = ∂_x (f_v(Q, ∇Q))^(m) + ∂_y (g_v(Q, ∇Q))^(m)`
of the viscous flux with state-dependent viscosity `μ`. -/
noncomputable def viscousFluxDiv (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 4) : ℝ :=
  fderiv ℝ (fun y ↦ viscousFluxX γ Pr (μ (Q y)) (Q y) (spatialFieldGrad Q y) m) x
      (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ viscousFluxY γ Pr (μ (Q y)) (Q y) (spatialFieldGrad Q y) m) x
      (EuclideanSpace.single 1 1)

/-- Classical solution predicate for the 2D compressible Navier–Stokes equations
`∂_t Q + ∇ · F_c(Q) = ∇ · F_v(Q, ∇Q)` on `I × Ω` with guarded admissibility, positive constants,
and regularity in time and space. -/
def IsClassicalCompressibleNSSolutionOn (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (Q : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) : Prop :=
  1 < γ ∧ 0 < Pr ∧
    ∀ t ∈ I, ∀ x ∈ Ω,
      IsAdmissibleState (Q t x) ∧
      0 < μ (Q t x) ∧
      DifferentiableAt ℝ (fun s ↦ Q s x) t ∧
      ContDiffAt ℝ 2 (Q t) x ∧
      ∀ m : Fin 4,
        timeDerivState Q t x m + convFluxDiv γ (Q t) x m = viscousFluxDiv γ Pr μ (Q t) x m

/-- Any spatially and temporally uniform admissible state with positive viscosity is a classical
solution of the 2D compressible Navier–Stokes equations. -/
theorem isClassicalCompressibleNSSolutionOn_const {γ Pr : ℝ} {μ : (Fin 4 → ℝ) → ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} {Q₀ : Fin 4 → ℝ}
    (hγ : 1 < γ) (hPr : 0 < Pr) (hQ₀ : IsAdmissibleState Q₀) (hμ : 0 < μ Q₀) :
    IsClassicalCompressibleNSSolutionOn γ Pr μ I Ω (fun _ _ ↦ Q₀) := by
  refine ⟨hγ, hPr, fun _ _ _ _ ↦ ⟨hQ₀, hμ, differentiableAt_const _, contDiffAt_const, ?_⟩⟩
  intro m
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin 2), spatialFieldGrad (fun _ ↦ Q₀) y = 0 := by
    intro y
    ext m' i
    simp [spatialFieldGrad_apply]
  simp [timeDerivState, convFluxDiv, viscousFluxDiv, hgrad]

end ContinuousEquations

/-! ### 2. Local Lax–Friedrichs Convective Numerical Flux -/

section LaxFriedrichs

/-- Local Lax–Friedrichs wave-speed dissipation coefficient
`α(Q^-, Q^+) = max (‖u^-‖ + a^-, ‖u^+‖ + a^+)`. -/
noncomputable def laxFriedrichsAlpha (γ : ℝ) (QMinus QPlus : Fin 4 → ℝ) : ℝ :=
  max (‖velVec QMinus‖ + soundSpeed γ QMinus) (‖velVec QPlus‖ + soundSpeed γ QPlus)

theorem laxFriedrichsAlpha_def (γ : ℝ) (QMinus QPlus : Fin 4 → ℝ) :
    laxFriedrichsAlpha γ QMinus QPlus =
      max (‖velVec QMinus‖ + soundSpeed γ QMinus) (‖velVec QPlus‖ + soundSpeed γ QPlus) :=
  rfl

/-- Symmetry of the local Lax–Friedrichs dissipation coefficient `α(Q^-, Q^+) = α(Q^+, Q^-)`. -/
theorem laxFriedrichsAlpha_comm (γ : ℝ) (QMinus QPlus : Fin 4 → ℝ) :
    laxFriedrichsAlpha γ QMinus QPlus = laxFriedrichsAlpha γ QPlus QMinus :=
  max_comm _ _

/-- Diagonal evaluation `α(Q, Q) = ‖u(Q)‖ + a(Q)`. -/
@[simp, grind =]
theorem laxFriedrichsAlpha_self (γ : ℝ) (Q : Fin 4 → ℝ) :
    laxFriedrichsAlpha γ Q Q = ‖velVec Q‖ + soundSpeed γ Q :=
  max_self _

/-- Nonnegativity of the local Lax–Friedrichs dissipation coefficient. -/
theorem laxFriedrichsAlpha_nonneg (γ : ℝ) (QMinus QPlus : Fin 4 → ℝ) :
    0 ≤ laxFriedrichsAlpha γ QMinus QPlus :=
  le_max_of_le_left (add_nonneg (norm_nonneg _) (soundSpeed_nonneg γ QMinus))

/-- Strict positivity of `laxFriedrichsAlpha` when `1 < γ` and at least one trace state is
admissible. -/
theorem laxFriedrichsAlpha_pos {γ : ℝ} {QMinus QPlus : Fin 4 → ℝ} (hγ : 1 < γ)
    (hQ : IsAdmissibleState QMinus ∨ IsAdmissibleState QPlus) :
    0 < laxFriedrichsAlpha γ QMinus QPlus := by
  rcases hQ with hM | hP
  · exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (norm_nonneg _) (soundSpeed_pos hγ hM))
      (le_max_left _ _)
  · exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (norm_nonneg _) (soundSpeed_pos hγ hP))
      (le_max_right _ _)

/-- Local Lax–Friedrichs convective numerical flux on an interface with unit/outward normal `n`:
`{{f_c(Q)}} n_1 + {{g_c(Q)}} n_2 - α [[Q]]`. -/
noncomputable def laxFriedrichsConvFlux (γ : ℝ) (QMinus QPlus : Fin 4 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  fun m ↦
    (convFluxX γ QMinus m + convFluxX γ QPlus m) / 2 * n 0 +
      (convFluxY γ QMinus m + convFluxY γ QPlus m) / 2 * n 1 -
      laxFriedrichsAlpha γ QMinus QPlus * (QPlus m - QMinus m)

theorem laxFriedrichsConvFlux_def (γ : ℝ) (QMinus QPlus : Fin 4 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    laxFriedrichsConvFlux γ QMinus QPlus n =
      fun m ↦
        (convFluxX γ QMinus m + convFluxX γ QPlus m) / 2 * n 0 +
          (convFluxY γ QMinus m + convFluxY γ QPlus m) / 2 * n 1 -
          laxFriedrichsAlpha γ QMinus QPlus * (QPlus m - QMinus m) :=
  rfl

@[simp, grind =]
theorem laxFriedrichsConvFlux_apply (γ : ℝ) (QMinus QPlus : Fin 4 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (m : Fin 4) :
    laxFriedrichsConvFlux γ QMinus QPlus n m =
      (convFluxX γ QMinus m + convFluxX γ QPlus m) / 2 * n 0 +
        (convFluxY γ QMinus m + convFluxY γ QPlus m) / 2 * n 1 -
        laxFriedrichsAlpha γ QMinus QPlus * (QPlus m - QMinus m) :=
  rfl

/-- Consistency of the local Lax–Friedrichs convective numerical flux with the physical normal flux
`f_c(Q) n_1 + g_c(Q) n_2` along continuous states `Q^- = Q^+ = Q`. -/
theorem laxFriedrichsConvFlux_consistent (γ : ℝ) (Q : Fin 4 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    laxFriedrichsConvFlux γ Q Q n =
      fun m ↦ convFluxX γ Q m * n 0 + convFluxY γ Q m * n 1 := by
  ext m
  rw [laxFriedrichsConvFlux_apply]
  ring

/-- Vector scalar-multiplication form of consistency:
`laxFriedrichsConvFlux γ Q Q n = n 0 • convFluxX γ Q + n 1 • convFluxY γ Q`. -/
theorem laxFriedrichsConvFlux_consistent_smul (γ : ℝ) (Q : Fin 4 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    laxFriedrichsConvFlux γ Q Q n = n 0 • convFluxX γ Q + n 1 • convFluxY γ Q := by
  ext m
  rw [laxFriedrichsConvFlux_consistent, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Normal conservation of the local Lax–Friedrichs convective numerical flux across an interior
interface between neighboring cells:
`F̂_c(Q^-, Q^+) · n + F̂_c(Q^+, Q^-) · (-n) = 0`. -/
theorem laxFriedrichsConvFlux_normal_conservation (γ : ℝ) (QMinus QPlus : Fin 4 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    laxFriedrichsConvFlux γ QMinus QPlus n + laxFriedrichsConvFlux γ QPlus QMinus (-n) = 0 := by
  ext m
  rw [Pi.add_apply, laxFriedrichsConvFlux_apply, laxFriedrichsConvFlux_apply, PiLp.neg_apply,
    PiLp.neg_apply, laxFriedrichsAlpha_comm γ QPlus QMinus, Pi.zero_apply]
  ring

end LaxFriedrichs

/-! ### 3. PDE and Flux Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Consistency of the local Lax–Friedrichs convective flux on `witnessState`. -/
theorem witnessState_laxFriedrichs_consistent :
    laxFriedrichsConvFlux airGamma witnessState witnessState (WithLp.toLp 2 ![1, 0]) =
      convFluxX airGamma witnessState := by
  rw [laxFriedrichsConvFlux_consistent]
  ext m
  simp

/-- The uniform constant field equal to `witnessState` satisfies
`IsClassicalCompressibleNSSolutionOn` for air with Sutherland viscosity. -/
theorem witnessState_const_ns_solution :
    IsClassicalCompressibleNSSolutionOn airGamma airPrandtl
      (sutherlandViscosityState 1 1 1 1) Set.univ Set.univ (fun _ _ ↦ witnessState) :=
  isClassicalCompressibleNSSolutionOn_const one_lt_airGamma airPrandtl_pos
    witnessState_isAdmissible witnessState_sutherland_pos

end NonVacuityWitnesses

end Papers.arxiv_2104_09767
