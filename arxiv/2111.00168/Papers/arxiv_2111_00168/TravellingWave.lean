module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. O. Fatoyinbo, R. G. Brown, D. J. W.
   Simpson, B. van Brunt, "Pattern Formation in a Spatially-Extended Model of Pacemaker Dynamics
   in Smooth Muscle Cells", arXiv:2111.00168 (v1), https://arxiv.org/abs/2111.00168. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2111_00168.Model

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Travelling Wave Reduction, Phase-Space Linearization, and Spectral Multiplicity

This module formalizes, under standard Lean axioms, the travelling-wave reduction and equilibrium
spectral analysis of the nondimensionalised Morris–Lecar reaction–diffusion model for smooth muscle
cells:

1. **Moving-frame PDE and stationary wave reduction**: moving-frame coordinate $\zeta = X - c\tau$,
   `IsMovingFrameRDSol` and its equivalence with `IsWholeLineRDSol`, the coupled stationary wave
   equation `IsStationaryWaveCurve`, and equivalence with travelling-wave PDE solutions.
2. **First-order 3D travelling-wave ODE, reflection symmetry, pulses, and fronts**:
   phase-space states `twState` in `Fin 3 → ℝ`, smooth vector field `travellingWaveVec`, exact
   bijection between `IsStationaryWaveCurve` and `IsTravellingWaveODESol`, spatial reflection
   duality between speeds $c$ and $-c$, asymptotic equilibrium necessity at $\zeta \to \pm\infty$,
   homoclinic pulses `IsTravellingPulseSol`, heteroclinic fronts `IsTravellingFrontSol`,
   nonvanishing voltage slope, and lifting to whole-line PDE solutions.
3. **Linearization, characteristic cubic, and hyperbolic eigenvalue counts**: explicit $3 \times 3$
   Jacobian `travellingWaveJacobian`, Fréchet derivative `hasFDerivAt_travellingWaveVec`,
   characteristic cubic coefficients `twCubicP2`, `twCubicP1`, `twCubicP0`, complex determinant
   root characterization, general cubic root-splitting theorems, `(1, 2)` stable/unstable root
   count at linearly stable equilibria for $c > 0$, `(2, 1)` duality for $c < 0$ and dissipative
   saddles, and the sign-change criterion for two distinct positive real eigenvalues.

## Main declarations

* **Moving-frame PDE and stationary reduction**: `movingCoord`, `IsMovingFrameRDSol`,
  `isWholeLineRDSol_of_isMovingFrameRDSol`, `isMovingFrameRDSol_of_isWholeLineRDSol`,
  `isWholeLineRDSol_movingCoord_iff`, `IsStationaryWaveCurve`, `isMovingFrameRDSol_stationary_iff`,
  `IsStationaryWaveCurve.isWholeLineRDSol`, `isWholeLineRDSol_travelling_iff`,
  `isWholeLineRDSol_travelling_iff_of_ne_zero`.
* **First-order 3D travelling-wave ODE, symmetry, pulses, and fronts**: `twState`,
  `travellingWaveVec`, `contDiff_travellingWaveVec`, `IsTravellingWaveODESol`,
  `IsTravellingWaveODESol.isStationaryWaveCurve`, `IsStationaryWaveCurve.isTravellingWaveODESol`,
  `isTravellingWaveODESol_iff_isStationaryWaveCurve`, `isTravellingWaveODESol_reflect_iff`,
  `isWholeLineRDSol_reflect_iff`, `isEquilibrium_travellingWaveVec_iff`,
  `equilibrium_of_tendsto_atTop`, `equilibrium_of_tendsto_atBot`, `IsTravellingPulseSol`,
  `IsTravellingFrontSol`, `IsTravellingPulseSol.exists_slope_ne_zero`,
  `IsTravellingFrontSol.exists_slope_ne_zero`, `IsTravellingPulseSol.isWholeLineRDSol`,
  `IsTravellingFrontSol.isWholeLineRDSol`.
* **Jacobian, characteristic cubic, and spectral classification**: `travellingWaveJacobian`,
  `hasFDerivAt_travellingWaveVec`, `twCubicP2`, `twCubicP1`, `twCubicP0`,
  `charpoly_travellingWaveJacobian`, `eval_charpoly_travellingWaveJacobian_complex`,
  `cubic_one_neg_two_pos_re_of_P1_neg_P0_pos`, `cubic_two_neg_one_pos_re_of_P1_nonpos_P0_neg`,
  `travellingWaveJacobian_stable_one_neg_two_pos`,
  `travellingWaveJacobian_neg_speed_two_neg_one_pos`,
  `travellingWaveJacobian_saddle_two_neg_one_pos`,
  `exists_two_distinct_pos_real_eigenvalues_of_eval_neg`.

## Source correspondence

- `BMB_II.tex`:
  - `\label{sec:6}`,
    `\label{eq:boundaryvalues}`: moving-frame transformation $\zeta = X - c \tau$, stationary
    travelling-wave equations, 3D first-order ODE reduction, reflection symmetry, and asymptotic
    boundary conditions for pulses and fronts.
  - `\label{sec:A1}`, `\label{eq:cubicpoly}`: linearization of the
    travelling-wave ODE and characteristic cubic
    $\lambda^3 + P_2 \lambda^2 + P_1 \lambda + P_0 = 0$.

## Formalization Notes

- For every $D > 0$, $c > 0$, and linearly stable single-cell equilibrium $(V_\pm, N_\pm)$
  ($f_V + g_N < 0$ and $f_V g_N - f_N g_V > 0$), the characteristic cubic has $P_1 < 0$ and
  $P_0 > 0$, so `travellingWaveJacobian` has exactly one negative real eigenvalue and two
  eigenvalues with strictly positive real part (`travellingWaveJacobian_stable_one_neg_two_pos`),
  giving a 1D stable manifold and 2D unstable manifold in forward $\zeta = X - c \tau$ (and vice
  versa for $c < 0$ or backward $\zeta$; see `travellingWaveJacobian_neg_speed_two_neg_one_pos` and
  `README.md#formalization-notes`).
-/

@[expose] public noncomputable section

open Filter Matrix Polynomial Set Topology

namespace Papers.arxiv_2111_00168

/-! ### 1. Moving-Frame PDE and Stationary Wave Reduction -/

/-- Moving-frame spatial coordinate $\zeta = X - c \tau$ propagating at wave speed $c$. -/
def movingCoord (c X τ : ℝ) : ℝ := X - c * τ

theorem movingCoord_def (c X τ : ℝ) : movingCoord c X τ = X - c * τ := rfl

@[simp, grind =]
theorem movingCoord_apply (c X τ : ℝ) : movingCoord c X τ = X - c * τ := rfl

theorem hasDerivAt_movingCoord_left (c X τ : ℝ) :
    HasDerivAt (fun Z ↦ movingCoord c Z τ) 1 X :=
  ((hasDerivAt_id X).sub_const (c * τ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

theorem hasDerivAt_movingCoord_right (c X τ : ℝ) :
    HasDerivAt (fun s ↦ movingCoord c X s) (-c) τ := by
  have hmul : HasDerivAt (fun s : ℝ ↦ (-c) * s) (-c) τ := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id τ).const_mul (-c)
  have hlin : HasDerivAt (fun s : ℝ ↦ X + (-c) * s) (-c) τ := by
    simpa only [zero_add] using hmul.const_add X
  exact hlin.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    change movingCoord c X s = X + (-c) * s; rw [movingCoord_def]; ring)

private lemma hasDerivAt_comp_moving_left {g : ℝ → ℝ} {g' : ℝ} (c X τ : ℝ)
    (hg : HasDerivAt g g' (X - c * τ)) :
    HasDerivAt (fun Z ↦ g (Z - c * τ)) g' X := by
  have h := (hg.comp X (hasDerivAt_movingCoord_left c X τ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  simpa only [Function.comp_def, movingCoord_def, mul_one] using h

private lemma hasDerivAt_comp_moving_right {g : ℝ → ℝ} {g' : ℝ} (c X τ : ℝ)
    (hg : HasDerivAt g g' (X - c * τ)) :
    HasDerivAt (fun s ↦ g (X - c * s)) (g' * (-c)) τ :=
  (hg.comp τ (hasDerivAt_movingCoord_right c X τ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Classical solution `(U, M)` of the Morris–Lecar reaction–diffusion PDE in the moving-frame
variables `(ζ, τ)` at wave speed `c`:
`∂_τ U = D ∂_ζζ U + c ∂_ζ U + f(U, M)` and `∂_τ M = c ∂_ζ M + g(U, M)`. -/
def IsMovingFrameRDSol (p : MorrisLecarParams) (D c : ℝ) (U M : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ D ∧ (∀ ζ τ, DifferentiableAt ℝ (fun ξ ↦ U ξ τ) ζ) ∧
    ∀ ζ τ, ∃ Uζ Uζζ Mζ : ℝ,
      HasDerivAt (fun ξ ↦ U ξ τ) Uζ ζ ∧
      HasDerivAt (fun ξ ↦ deriv (fun η ↦ U η τ) ξ) Uζζ ζ ∧
      HasDerivAt (fun ξ ↦ M ξ τ) Mζ ζ ∧
      HasDerivAt (fun s ↦ U ζ s)
        (D * Uζζ + c * Uζ + p.voltageReaction (U ζ τ) (M ζ τ)) τ ∧
      HasDerivAt (fun s ↦ M ζ s) (c * Mζ + p.gateReaction (U ζ τ) (M ζ τ)) τ

theorem isMovingFrameRDSol_def (p : MorrisLecarParams) (D c : ℝ) (U M : ℝ → ℝ → ℝ) :
    IsMovingFrameRDSol p D c U M = (0 ≤ D ∧ (∀ ζ τ, DifferentiableAt ℝ (fun ξ ↦ U ξ τ) ζ) ∧
      ∀ ζ τ, ∃ Uζ Uζζ Mζ : ℝ, HasDerivAt (fun ξ ↦ U ξ τ) Uζ ζ ∧
        HasDerivAt (fun ξ ↦ deriv (fun η ↦ U η τ) ξ) Uζζ ζ ∧
        HasDerivAt (fun ξ ↦ M ξ τ) Mζ ζ ∧
        HasDerivAt (fun s ↦ U ζ s)
          (D * Uζζ + c * Uζ + p.voltageReaction (U ζ τ) (M ζ τ)) τ ∧
        HasDerivAt (fun s ↦ M ζ s) (c * Mζ + p.gateReaction (U ζ τ) (M ζ τ)) τ) := rfl

@[simp, grind =]
theorem isMovingFrameRDSol_iff {p : MorrisLecarParams} {D c : ℝ} {U M : ℝ → ℝ → ℝ} :
    IsMovingFrameRDSol p D c U M ↔ 0 ≤ D ∧ (∀ ζ τ, DifferentiableAt ℝ (fun ξ ↦ U ξ τ) ζ) ∧
      ∀ ζ τ, ∃ Uζ Uζζ Mζ : ℝ, HasDerivAt (fun ξ ↦ U ξ τ) Uζ ζ ∧
        HasDerivAt (fun ξ ↦ deriv (fun η ↦ U η τ) ξ) Uζζ ζ ∧
        HasDerivAt (fun ξ ↦ M ξ τ) Mζ ζ ∧
        HasDerivAt (fun s ↦ U ζ s)
          (D * Uζζ + c * Uζ + p.voltageReaction (U ζ τ) (M ζ τ)) τ ∧
        HasDerivAt (fun s ↦ M ζ s) (c * Mζ + p.gateReaction (U ζ τ) (M ζ τ)) τ := Iff.rfl

private lemma hasDerivAt_moving_time_of_fderiv {F : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    {c X τ : ℝ} (hF : HasFDerivAt (Function.uncurry F) L (X - c * τ, τ)) :
    HasDerivAt (fun ξ ↦ F ξ τ) (L (1, 0)) (X - c * τ) ∧
      HasDerivAt (fun s ↦ F (X - c * τ) s) (L (0, 1)) τ ∧
      HasDerivAt (fun s ↦ F (X - c * s) s) (-c * L (1, 0) + L (0, 1)) τ := by
  let γ₁ : ℝ → ℝ × ℝ := fun ξ ↦ (ξ, τ)
  let γ₂ : ℝ → ℝ × ℝ := fun s ↦ (X - c * τ, s)
  let γ₃ : ℝ → ℝ × ℝ := fun s ↦ (X - c * s, s)
  have hleft : HasDerivAt γ₁ (1, 0) (X - c * τ) :=
    (hasDerivAt_id (X - c * τ)).prodMk (hasDerivAt_const (X - c * τ) τ)
  have hright : HasDerivAt γ₂ (0, 1) τ :=
    (hasDerivAt_const τ (X - c * τ)).prodMk (hasDerivAt_id τ)
  have hmov : HasDerivAt γ₃ (-c, 1) τ :=
    ((hasDerivAt_movingCoord_right c X τ).prodMk (hasDerivAt_id τ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hF₁ : HasDerivAt (Function.uncurry F ∘ γ₁) (L (1, 0)) (X - c * τ) :=
    HasFDerivAt.comp_hasDerivAt (X - c * τ) hF hleft
  have hF₂ : HasDerivAt (Function.uncurry F ∘ γ₂) (L (0, 1)) τ :=
    HasFDerivAt.comp_hasDerivAt τ hF hright
  have hF₃ : HasDerivAt (Function.uncurry F ∘ γ₃) (L (-c, 1)) τ :=
    HasFDerivAt.comp_hasDerivAt τ hF hmov
  have hlin : L (-c, 1) = -c * L (1, 0) + L (0, 1) := by
    have hvec : ((-c : ℝ), (1 : ℝ)) = (-c) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul]
  exact ⟨hF₁, hF₂, hF₃.congr_deriv hlin⟩

/-- Transforming a jointly differentiable moving-frame solution `(U, M)` along
`(X, τ) ↦ (X - c * τ, τ)` produces a whole-line classical solution of the Morris–Lecar
reaction–diffusion PDE. -/
theorem isWholeLineRDSol_of_isMovingFrameRDSol {p : MorrisLecarParams} {D c : ℝ}
    {U M : ℝ → ℝ → ℝ} (hU : Differentiable ℝ (Function.uncurry U))
    (hM : Differentiable ℝ (Function.uncurry M))
    (hsol : IsMovingFrameRDSol p D c U M) :
    IsWholeLineRDSol p D
      (fun X τ ↦ U (movingCoord c X τ) τ) (fun X τ ↦ M (movingCoord c X τ) τ) := by
  rw [isMovingFrameRDSol_iff] at hsol
  obtain ⟨hD, hUdiff, hderivs⟩ := hsol
  have hd1 : ∀ Y τ, HasDerivAt (fun Z ↦ U (Z - c * τ) τ)
      (deriv (fun η ↦ U η τ) (Y - c * τ)) Y := fun Y τ ↦
    hasDerivAt_comp_moving_left c Y τ (hUdiff (Y - c * τ) τ).hasDerivAt
  rw [isWholeLineRDSol_iff]
  refine ⟨hD, fun X τ ↦ (hd1 X τ).differentiableAt, fun X τ ↦ ?_⟩
  obtain ⟨Uζ, Uζζ, Mζ, hUζ, hUζζ, hMζ, hUτ, hMτ⟩ := hderivs (X - c * τ) τ
  obtain ⟨hU1, hU2, hUmov⟩ := hasDerivAt_moving_time_of_fderiv (hU (X - c * τ, τ)).hasFDerivAt
  obtain ⟨hM1, hM2, hMmov⟩ := hasDerivAt_moving_time_of_fderiv (hM (X - c * τ, τ)).hasFDerivAt
  refine ⟨Uζζ, ?_, ?_, ?_⟩
  · have heq : (fun Y ↦ deriv (fun Z ↦ U (movingCoord c Z τ) τ) Y) =
        fun Y ↦ deriv (fun η ↦ U η τ) (Y - c * τ) := funext fun Y ↦ (hd1 Y τ).deriv
    rw [heq]; exact hasDerivAt_comp_moving_left c X τ hUζζ
  · exact hUmov.congr_deriv (by rw [hU1.unique hUζ, hU2.unique hUτ, movingCoord_def]; ring)
  · exact hMmov.congr_deriv (by rw [hM1.unique hMζ, hM2.unique hMτ, movingCoord_def]; ring)

/-- Conversely, if `(X, τ) ↦ (U (X - c * τ) τ, M (X - c * τ) τ)` solves `IsWholeLineRDSol` for
jointly differentiable fields `(U, M)`, then `(U, M)` solves `IsMovingFrameRDSol`. -/
theorem isMovingFrameRDSol_of_isWholeLineRDSol {p : MorrisLecarParams} {D c : ℝ}
    {U M : ℝ → ℝ → ℝ} (hU : Differentiable ℝ (Function.uncurry U))
    (hM : Differentiable ℝ (Function.uncurry M))
    (hsol : IsWholeLineRDSol p D
      (fun X τ ↦ U (movingCoord c X τ) τ) (fun X τ ↦ M (movingCoord c X τ) τ)) :
    IsMovingFrameRDSol p D c U M := by
  rw [isWholeLineRDSol_iff] at hsol
  obtain ⟨hD, _, hderivs⟩ := hsol
  have hU_slice : ∀ ξ τ, HasDerivAt (fun η ↦ U η τ)
      (fderiv ℝ (Function.uncurry U) (ξ, τ) (1, 0)) ξ := fun ξ τ ↦
    ((hU (ξ, τ)).hasFDerivAt.comp_hasDerivAt ξ
      ((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ τ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hdV : ∀ Y τ, deriv (fun Z ↦ U (movingCoord c Z τ) τ) Y =
      deriv (fun η ↦ U η τ) (Y - c * τ) := fun Y τ ↦ by
    change deriv (fun Z ↦ U (Z - c * τ) τ) Y = deriv (fun η ↦ U η τ) (Y - c * τ)
    rw [(hasDerivAt_comp_moving_left c Y τ (hU_slice (Y - c * τ) τ)).deriv,
      (hU_slice (Y - c * τ) τ).deriv]
  rw [isMovingFrameRDSol_iff]
  refine ⟨hD, fun ζ τ ↦ (hU_slice ζ τ).differentiableAt, fun ζ τ ↦ ?_⟩
  let X := ζ + c * τ
  have hX : X - c * τ = ζ := add_sub_cancel_right ζ (c * τ)
  obtain ⟨VXX, hVXX, hVt, hNt⟩ := hderivs X τ
  obtain ⟨hU1, hU2, hUmov⟩ := hasDerivAt_moving_time_of_fderiv (hU (X - c * τ, τ)).hasFDerivAt
  obtain ⟨hM1, hM2, hMmov⟩ := hasDerivAt_moving_time_of_fderiv (hM (X - c * τ, τ)).hasFDerivAt
  rw [hX] at hU1 hU2 hUmov hM1 hM2 hMmov
  let Uζ := fderiv ℝ (Function.uncurry U) (ζ, τ) (1, 0)
  let Mζ := fderiv ℝ (Function.uncurry M) (ζ, τ) (1, 0)
  have hVt' : HasDerivAt (fun s ↦ U (X - c * s) s)
      (D * VXX + p.voltageReaction (U ζ τ) (M ζ τ)) τ := by
    simpa only [movingCoord_def, hX] using hVt
  have hNt' : HasDerivAt (fun s ↦ M (X - c * s) s) (p.gateReaction (U ζ τ) (M ζ τ)) τ := by
    simpa only [movingCoord_def, hX] using hNt
  refine ⟨Uζ, VXX, Mζ, hU1, ?_, hM1, ?_, ?_⟩
  · have hshift : HasDerivAt (fun ξ : ℝ ↦ ξ + c * τ) 1 ζ := (hasDerivAt_id ζ).add_const (c * τ)
    have hc := (hVXX.comp ζ hshift).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine (by simpa only [Function.comp_def, mul_one] using hc :
      HasDerivAt (fun ξ ↦ deriv (fun Z ↦ U (movingCoord c Z τ) τ) (ξ + c * τ)) VXX ζ
      ).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
    change deriv (fun η ↦ U η τ) ξ = deriv (fun Z ↦ U (movingCoord c Z τ) τ) (ξ + c * τ)
    rw [hdV (ξ + c * τ) τ, add_sub_cancel_right]
  · exact hU2.congr_deriv (by linarith [hUmov.unique hVt'])
  · exact hM2.congr_deriv (by linarith [hMmov.unique hNt'])

/-- Bidirectional moving-frame PDE equivalence for jointly differentiable space-time fields. -/
theorem isWholeLineRDSol_movingCoord_iff {p : MorrisLecarParams} {D c : ℝ}
    {U M : ℝ → ℝ → ℝ} (hU : Differentiable ℝ (Function.uncurry U))
    (hM : Differentiable ℝ (Function.uncurry M)) :
    IsWholeLineRDSol p D
        (fun X τ ↦ U (movingCoord c X τ) τ) (fun X τ ↦ M (movingCoord c X τ) τ) ↔
      IsMovingFrameRDSol p D c U M :=
  ⟨isMovingFrameRDSol_of_isWholeLineRDSol hU hM, isWholeLineRDSol_of_isMovingFrameRDSol hU hM⟩

/-- Stationary travelling-wave curve `(v, n)` satisfying the coupled wave ODE system
`D * v'' + c * v' + f(v, n) = 0` and `c * n' + g(v, n) = 0` in the wave coordinate `ζ`. -/
def IsStationaryWaveCurve (p : MorrisLecarParams) (D c : ℝ) (v n : ℝ → ℝ) : Prop :=
  (∀ ζ, DifferentiableAt ℝ v ζ) ∧
    ∀ ζ, ∃ v' v'' n' : ℝ, HasDerivAt v v' ζ ∧ HasDerivAt (deriv v) v'' ζ ∧
      HasDerivAt n n' ζ ∧ D * v'' + c * v' + p.voltageReaction (v ζ) (n ζ) = 0 ∧
      c * n' + p.gateReaction (v ζ) (n ζ) = 0

theorem isStationaryWaveCurve_def (p : MorrisLecarParams) (D c : ℝ) (v n : ℝ → ℝ) :
    IsStationaryWaveCurve p D c v n = ((∀ ζ, DifferentiableAt ℝ v ζ) ∧
      ∀ ζ, ∃ v' v'' n' : ℝ, HasDerivAt v v' ζ ∧ HasDerivAt (deriv v) v'' ζ ∧
        HasDerivAt n n' ζ ∧ D * v'' + c * v' + p.voltageReaction (v ζ) (n ζ) = 0 ∧
        c * n' + p.gateReaction (v ζ) (n ζ) = 0) := rfl

@[simp, grind =]
theorem isStationaryWaveCurve_iff {p : MorrisLecarParams} {D c : ℝ} {v n : ℝ → ℝ} :
    IsStationaryWaveCurve p D c v n ↔ (∀ ζ, DifferentiableAt ℝ v ζ) ∧
      ∀ ζ, ∃ v' v'' n' : ℝ, HasDerivAt v v' ζ ∧ HasDerivAt (deriv v) v'' ζ ∧
        HasDerivAt n n' ζ ∧ D * v'' + c * v' + p.voltageReaction (v ζ) (n ζ) = 0 ∧
        c * n' + p.gateReaction (v ζ) (n ζ) = 0 := Iff.rfl

/-- Time-independent solutions `(ζ, τ) ↦ (v ζ, n ζ)` of `IsMovingFrameRDSol` for `0 ≤ D` coincide
with `IsStationaryWaveCurve`. -/
theorem isMovingFrameRDSol_stationary_iff {p : MorrisLecarParams} {D c : ℝ} (hD : 0 ≤ D)
    (v n : ℝ → ℝ) :
    IsMovingFrameRDSol p D c (fun ζ _ ↦ v ζ) (fun ζ _ ↦ n ζ) ↔
      IsStationaryWaveCurve p D c v n := by
  rw [isMovingFrameRDSol_iff, isStationaryWaveCurve_iff]
  constructor
  · rintro ⟨_, hdiff, hsol⟩
    refine ⟨fun ζ ↦ hdiff ζ 0, fun ζ ↦ ?_⟩
    obtain ⟨v', v'', n', hv', hv'', hn', hvt, hnt⟩ := hsol ζ 0
    exact ⟨v', v'', n', hv', hv'', hn', hvt.unique (hasDerivAt_const 0 (v ζ)),
      hnt.unique (hasDerivAt_const 0 (n ζ))⟩
  · rintro ⟨hdiff, hcurve⟩
    refine ⟨hD, fun ζ _ ↦ hdiff ζ, fun ζ τ ↦ ?_⟩
    obtain ⟨v', v'', n', hv', hv'', hn', heq1, heq2⟩ := hcurve ζ
    exact ⟨v', v'', n', hv', hv'', hn',
      heq1.symm ▸ hasDerivAt_const τ (v ζ), heq2.symm ▸ hasDerivAt_const τ (n ζ)⟩

/-- Every `IsStationaryWaveCurve` generates a travelling-wave whole-line solution
`(X, τ) ↦ (v (X - c * τ), n (X - c * τ))` of `IsWholeLineRDSol` when `0 ≤ D`. -/
theorem IsStationaryWaveCurve.isWholeLineRDSol {p : MorrisLecarParams} {D c : ℝ}
    {v n : ℝ → ℝ} (hD : 0 ≤ D) (h : IsStationaryWaveCurve p D c v n) :
    IsWholeLineRDSol p D (fun X τ ↦ v (X - c * τ)) (fun X τ ↦ n (X - c * τ)) := by
  rw [isStationaryWaveCurve_iff] at h
  obtain ⟨hvdiff, hcurve⟩ := h
  have hd1 : ∀ Y τ, HasDerivAt (fun Z ↦ v (Z - c * τ)) (deriv v (Y - c * τ)) Y := fun Y τ ↦
    hasDerivAt_comp_moving_left c Y τ (hvdiff (Y - c * τ)).hasDerivAt
  rw [isWholeLineRDSol_iff]
  refine ⟨hD, fun X τ ↦ (hd1 X τ).differentiableAt, fun X τ ↦ ?_⟩
  obtain ⟨v', v'', n', hv', hv'', hn', heq1, heq2⟩ := hcurve (X - c * τ)
  refine ⟨v'', ?_, (hasDerivAt_comp_moving_right c X τ hv').congr_deriv (by linarith [heq1]),
    (hasDerivAt_comp_moving_right c X τ hn').congr_deriv (by linarith [heq2])⟩
  have heq : (fun Y ↦ deriv (fun Z ↦ v (Z - c * τ)) Y) = fun Y ↦ deriv v (Y - c * τ) :=
    funext fun Y ↦ (hd1 Y τ).deriv
  rw [heq]; exact hasDerivAt_comp_moving_left c X τ hv''

/-- Stationary-ansatz equivalence: for `0 ≤ D` and differentiable `n`, the travelling wave
`(X, τ) ↦ (v (X - c * τ), n (X - c * τ))` satisfies `IsWholeLineRDSol p D` if and only if `(v, n)`
satisfies `IsStationaryWaveCurve p D c`. -/
theorem isWholeLineRDSol_travelling_iff {p : MorrisLecarParams} {D c : ℝ}
    {v n : ℝ → ℝ} (hD : 0 ≤ D) (hn : Differentiable ℝ n) :
    IsWholeLineRDSol p D (fun X τ ↦ v (X - c * τ)) (fun X τ ↦ n (X - c * τ)) ↔
      IsStationaryWaveCurve p D c v n := by
  refine ⟨fun hsol ↦ ?_, fun hcurve ↦ hcurve.isWholeLineRDSol hD⟩
  rw [isWholeLineRDSol_iff] at hsol
  obtain ⟨_, hvdiff, hderivs⟩ := hsol
  have hv0 : (fun Z : ℝ ↦ v (Z - c * 0)) = v := by ext Z; simp
  have hv : ∀ ζ, DifferentiableAt ℝ v ζ := fun ζ ↦ by simpa only [hv0] using hvdiff ζ 0
  rw [isStationaryWaveCurve_iff]
  refine ⟨hv, fun ζ ↦ ?_⟩
  obtain ⟨v'', hv'', hvt, hnt⟩ := hderivs ζ 0
  have hv' : HasDerivAt v (deriv v ζ) ζ := (hv ζ).hasDerivAt
  have hn' : HasDerivAt n (deriv n ζ) ζ := (hn ζ).hasDerivAt
  have h0 : ζ - c * 0 = ζ := by ring
  have heq1 := (hasDerivAt_comp_moving_right c ζ 0 (h0.symm ▸ hv')).unique hvt
  have heq2 := (hasDerivAt_comp_moving_right c ζ 0 (h0.symm ▸ hn')).unique hnt
  simp only [mul_zero, sub_zero] at heq1 heq2
  exact ⟨deriv v ζ, v'', deriv n ζ, hv', by simpa only [hv0] using hv'', hn',
    by linarith, by linarith⟩

/-- For nonzero wave speed `c ≠ 0` and `0 ≤ D`, `IsWholeLineRDSol` of the travelling-wave ansatz
already forces differentiability of both `v` and `n`, giving an unconditional equivalence with
`IsStationaryWaveCurve`. -/
theorem isWholeLineRDSol_travelling_iff_of_ne_zero {p : MorrisLecarParams} {D c : ℝ}
    (hD : 0 ≤ D) (hc : c ≠ 0) (v n : ℝ → ℝ) :
    IsWholeLineRDSol p D (fun X τ ↦ v (X - c * τ)) (fun X τ ↦ n (X - c * τ)) ↔
      IsStationaryWaveCurve p D c v n := by
  refine ⟨fun hsol ↦ ?_, fun hcurve ↦ hcurve.isWholeLineRDSol hD⟩
  have hn : Differentiable ℝ n := fun ζ ↦ by
    obtain ⟨_, _, _, hnt⟩ := (isWholeLineRDSol_iff.mp hsol).2.2 0 (-ζ / c)
    have h1 : HasDerivAt (fun ξ : ℝ ↦ (-1 / c) * ξ) (-1 / c) ζ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id ζ).const_mul (-1 / c)
    have hlin : HasDerivAt (fun ξ : ℝ ↦ -ξ / c) (-1 / c) ζ :=
      h1.congr_of_eventuallyEq
        (Eventually.of_forall fun ξ ↦ show (-ξ / c : ℝ) = (-1 / c) * ξ by ring)
    have hfn : (fun ξ : ℝ ↦ n (0 - c * (-ξ / c))) = n := by
      ext ξ; congr 1; field_simp [hc]; ring
    exact hfn ▸ (hnt.differentiableAt.comp (g := fun s ↦ n (0 - c * s)) ζ hlin.differentiableAt)
  exact (isWholeLineRDSol_travelling_iff hD hn).mp hsol
/-! ### 2. First-Order 3D Travelling-Wave ODE, Reflection Symmetry, Pulses, and Fronts -/
/-- Three-component travelling-wave phase-space state `![V, W, N] : Fin 3 → ℝ` consisting of
membrane voltage `V`, voltage spatial slope `W = dV / dζ`, and potassium gate fraction `N`. -/
def twState (V W N : ℝ) : Fin 3 → ℝ := ![V, W, N]
theorem twState_def (V W N : ℝ) : twState V W N = ![V, W, N] := rfl
@[simp, grind =] theorem twState_zero (V W N : ℝ) : twState V W N 0 = V := rfl
@[simp, grind =] theorem twState_one (V W N : ℝ) : twState V W N 1 = W := rfl
@[simp, grind =] theorem twState_two (V W N : ℝ) : twState V W N 2 = N := rfl
theorem twState_eta (u : Fin 3 → ℝ) : twState (u 0) (u 1) (u 2) = u := by
  ext i; fin_cases i <;> rfl

theorem twState_inj {V₁ W₁ N₁ V₂ W₂ N₂ : ℝ} :
    twState V₁ W₁ N₁ = twState V₂ W₂ N₂ ↔ V₁ = V₂ ∧ W₁ = W₂ ∧ N₁ = N₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
    by simpa using congrFun h 2⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Right-hand side vector field of the three-dimensional first-order travelling-wave ODE:
`V' = W`, `W' = -(1 / D) * (c * W + f(V, N))`, `N' = -(1 / c) * g(V, N)`. -/
def travellingWaveVec (p : MorrisLecarParams) (D c : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, -(1 / D) * (c * u 1 + p.voltageReaction (u 0) (u 2)),
    -(1 / c) * p.gateReaction (u 0) (u 2)]

theorem travellingWaveVec_def (p : MorrisLecarParams) (D c : ℝ) (u : Fin 3 → ℝ) :
    travellingWaveVec p D c u = ![u 1, -(1 / D) * (c * u 1 + p.voltageReaction (u 0) (u 2)),
      -(1 / c) * p.gateReaction (u 0) (u 2)] := rfl

@[simp, grind =] theorem travellingWaveVec_zero (p : MorrisLecarParams) (D c : ℝ)
    (u : Fin 3 → ℝ) : travellingWaveVec p D c u 0 = u 1 := rfl
@[simp, grind =] theorem travellingWaveVec_one (p : MorrisLecarParams) (D c : ℝ)
    (u : Fin 3 → ℝ) :
    travellingWaveVec p D c u 1 = -(1 / D) * (c * u 1 + p.voltageReaction (u 0) (u 2)) := rfl
@[simp, grind =] theorem travellingWaveVec_two (p : MorrisLecarParams) (D c : ℝ)
    (u : Fin 3 → ℝ) : travellingWaveVec p D c u 2 = -(1 / c) * p.gateReaction (u 0) (u 2) := rfl

/-- Smoothness (`C^∞`) of the three-dimensional travelling-wave vector field `travellingWaveVec`. -/
@[fun_prop]
theorem contDiff_travellingWaveVec (p : MorrisLecarParams) (D c : ℝ) :
    ContDiff ℝ ⊤ (travellingWaveVec p D c) := by
  rw [contDiff_pi]
  intro i
  have hc0 : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ u 0) := contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0
  have hc1 : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ u 1) := contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
  have hc2 : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ u 2) := contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2
  have hreac := p.contDiff_reactionVec.comp (hc0.prodMk hc2)
  fin_cases i
  · simpa [travellingWaveVec_zero] using hc1
  · have hV : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ p.voltageReaction (u 0) (u 2)) :=
      contDiff_fst.comp hreac
    change ContDiff ℝ ⊤
      (fun u : Fin 3 → ℝ ↦ -(1 / D) * (c * u 1 + p.voltageReaction (u 0) (u 2)))
    fun_prop
  · have hN : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ p.gateReaction (u 0) (u 2)) :=
      contDiff_snd.comp hreac
    change ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ -(1 / c) * p.gateReaction (u 0) (u 2))
    fun_prop

theorem continuous_travellingWaveVec (p : MorrisLecarParams) (D c : ℝ) :
    Continuous (travellingWaveVec p D c) := (contDiff_travellingWaveVec p D c).continuous

/-- Classical trajectory `u : ℝ → Fin 3 → ℝ` of the first-order travelling-wave ODE
`du / dζ = travellingWaveVec p D c (u ζ)`. -/
def IsTravellingWaveODESol (p : MorrisLecarParams) (D c : ℝ) (u : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ ζ, HasDerivAt u (travellingWaveVec p D c (u ζ)) ζ

theorem isTravellingWaveODESol_def (p : MorrisLecarParams) (D c : ℝ) (u : ℝ → Fin 3 → ℝ) :
    IsTravellingWaveODESol p D c u = ∀ ζ, HasDerivAt u (travellingWaveVec p D c (u ζ)) ζ := rfl

@[simp, grind =]
theorem isTravellingWaveODESol_iff {p : MorrisLecarParams} {D c : ℝ} {u : ℝ → Fin 3 → ℝ} :
    IsTravellingWaveODESol p D c u ↔ ∀ ζ, HasDerivAt u (travellingWaveVec p D c (u ζ)) ζ :=
  Iff.rfl

/-- Componentwise characterization of `IsTravellingWaveODESol`. -/
theorem isTravellingWaveODESol_iff_coords {p : MorrisLecarParams} {D c : ℝ}
    {u : ℝ → Fin 3 → ℝ} :
    IsTravellingWaveODESol p D c u ↔
      ∀ ζ, HasDerivAt (fun ξ ↦ u ξ 0) (u ζ 1) ζ ∧
        HasDerivAt (fun ξ ↦ u ξ 1)
          (-(1 / D) * (c * u ζ 1 + p.voltageReaction (u ζ 0) (u ζ 2))) ζ ∧
        HasDerivAt (fun ξ ↦ u ξ 2) (-(1 / c) * p.gateReaction (u ζ 0) (u ζ 2)) ζ := by
  rw [isTravellingWaveODESol_iff]
  refine forall_congr' fun ζ ↦ ?_
  rw [hasDerivAt_pi]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Along any solution `u` of `IsTravellingWaveODESol`, the second component `u · 1` equals the
spatial derivative of the voltage component `u · 0`. -/
theorem IsTravellingWaveODESol.eq_deriv_zero {p : MorrisLecarParams} {D c : ℝ}
    {u : ℝ → Fin 3 → ℝ} (hu : IsTravellingWaveODESol p D c u) (ζ : ℝ) :
    u ζ 1 = deriv (fun ξ ↦ u ξ 0) ζ := ((isTravellingWaveODESol_iff_coords.mp hu ζ).1.deriv).symm

/-- Projecting the first and third components `(u · 0, u · 2)` of a solution of
`IsTravellingWaveODESol` yields a solution of `IsStationaryWaveCurve` whenever `D ≠ 0` and
`c ≠ 0`. -/
theorem IsTravellingWaveODESol.isStationaryWaveCurve {p : MorrisLecarParams} {D c : ℝ}
    {u : ℝ → Fin 3 → ℝ} (hD : D ≠ 0) (hc : c ≠ 0) (hu : IsTravellingWaveODESol p D c u) :
    IsStationaryWaveCurve p D c (fun ζ ↦ u ζ 0) (fun ζ ↦ u ζ 2) := by
  have hcoords := isTravellingWaveODESol_iff_coords.mp hu
  have hd : deriv (fun ξ ↦ u ξ 0) = fun ξ ↦ u ξ 1 := funext fun ξ ↦ (hu.eq_deriv_zero ξ).symm
  rw [isStationaryWaveCurve_iff]
  refine ⟨fun ζ ↦ (hcoords ζ).1.differentiableAt, fun ζ ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := hcoords ζ
  refine ⟨u ζ 1, -(1 / D) * (c * u ζ 1 + p.voltageReaction (u ζ 0) (u ζ 2)),
    -(1 / c) * p.gateReaction (u ζ 0) (u ζ 2), h0, hd ▸ h1, h2, ?_, ?_⟩
  · field_simp [hD]; ring
  · field_simp [hc]; ring

/-- Conversely, every `IsStationaryWaveCurve` `(v, n)` lifts via `ζ ↦ ![v ζ, deriv v ζ, n ζ]` to a
solution of `IsTravellingWaveODESol` when `D ≠ 0` and `c ≠ 0`. -/
theorem IsStationaryWaveCurve.isTravellingWaveODESol {p : MorrisLecarParams} {D c : ℝ}
    {v n : ℝ → ℝ} (hD : D ≠ 0) (hc : c ≠ 0) (h : IsStationaryWaveCurve p D c v n) :
    IsTravellingWaveODESol p D c (fun ζ ↦ ![v ζ, deriv v ζ, n ζ]) := by
  rw [isStationaryWaveCurve_iff] at h
  obtain ⟨_, hcurve⟩ := h
  rw [isTravellingWaveODESol_iff_coords]
  intro ζ
  obtain ⟨v', v'', n', hv', hv'', hn', heq1, heq2⟩ := hcurve ζ
  have hv'_eq : deriv v ζ = v' := hv'.deriv
  have hv''_eq : v'' = -(1 / D) * (c * deriv v ζ + p.voltageReaction (v ζ) (n ζ)) := by
    rw [hv'_eq]; apply (mul_right_inj' hD).mp
    calc D * v'' = -(c * v' + p.voltageReaction (v ζ) (n ζ)) := by linarith [heq1]
      _ = D * (-(1 / D) * (c * v' + p.voltageReaction (v ζ) (n ζ))) := by field_simp [hD]
  have hn'_eq : n' = -(1 / c) * p.gateReaction (v ζ) (n ζ) := by
    apply (mul_right_inj' hc).mp
    calc c * n' = -p.gateReaction (v ζ) (n ζ) := by linarith [heq2]
      _ = c * (-(1 / c) * p.gateReaction (v ζ) (n ζ)) := by field_simp [hc]
  exact ⟨hv'_eq ▸ hv', hv''_eq ▸ hv'', hn'_eq ▸ hn'⟩

/-- Exact bijection between first-order travelling-wave trajectories `u` and coupled second-order
stationary wave curves `(u · 0, u · 2)` for `D ≠ 0` and `c ≠ 0`. -/
theorem isTravellingWaveODESol_iff_isStationaryWaveCurve {p : MorrisLecarParams} {D c : ℝ}
    (hD : D ≠ 0) (hc : c ≠ 0) (u : ℝ → Fin 3 → ℝ) :
    IsTravellingWaveODESol p D c u ↔ (∀ ζ, u ζ 1 = deriv (fun ξ ↦ u ξ 0) ζ) ∧
      IsStationaryWaveCurve p D c (fun ζ ↦ u ζ 0) (fun ζ ↦ u ζ 2) := by
  refine ⟨fun hu ↦ ⟨hu.eq_deriv_zero, hu.isStationaryWaveCurve hD hc⟩, fun ⟨hW, hcurve⟩ ↦ ?_⟩
  have hlift := hcurve.isTravellingWaveODESol hD hc
  have hu_eq : (fun ζ ↦ ![u ζ 0, deriv (fun ξ ↦ u ξ 0) ζ, u ζ 2]) = u := by
    ext ζ i; fin_cases i <;> simp [hW]
  rwa [hu_eq] at hlift

/-- Exact equivalence between `IsStationaryWaveCurve` and `IsTravellingWaveODESol` of the jet lift
`ζ ↦ ![v ζ, deriv v ζ, n ζ]` when `D ≠ 0` and `c ≠ 0`. -/
theorem isStationaryWaveCurve_iff_isTravellingWaveODESol {p : MorrisLecarParams} {D c : ℝ}
    (hD : D ≠ 0) (hc : c ≠ 0) (v n : ℝ → ℝ) :
    IsStationaryWaveCurve p D c v n ↔
      IsTravellingWaveODESol p D c (fun ζ ↦ ![v ζ, deriv v ζ, n ζ]) :=
  ⟨fun h ↦ h.isTravellingWaveODESol hD hc, fun h ↦ h.isStationaryWaveCurve hD hc⟩

private lemma hasDerivAt_neg_real (t : ℝ) : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) t :=
  ((hasDerivAt_id t).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma isTravellingWaveODESol_reflect_of {p : MorrisLecarParams} {D c : ℝ}
    {u : ℝ → Fin 3 → ℝ} (hu : IsTravellingWaveODESol p D c u) :
    IsTravellingWaveODESol p D (-c) (fun ζ ↦ ![u (-ζ) 0, -u (-ζ) 1, u (-ζ) 2]) := by
  have hcoords := isTravellingWaveODESol_iff_coords.mp hu
  rw [isTravellingWaveODESol_iff_coords]
  intro ζ
  obtain ⟨h0, h1, h2⟩ := hcoords (-ζ)
  have hneg := hasDerivAt_neg_real ζ
  refine ⟨((h0.comp ζ hneg).congr_deriv (by change u (-ζ) 1 * -1 = -u (-ζ) 1; ring)
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl),
    ((h1.comp ζ hneg).neg.congr_deriv (by
      change -(-(1 / D) * (c * u (-ζ) 1 + p.voltageReaction (u (-ζ) 0) (u (-ζ) 2)) * -1) =
        -(1 / D) * (-c * -u (-ζ) 1 + p.voltageReaction (u (-ζ) 0) (u (-ζ) 2))
      ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl),
    ((h2.comp ζ hneg).congr_deriv (by
      change -(1 / c) * p.gateReaction (u (-ζ) 0) (u (-ζ) 2) * -1 =
        -(1 / -c) * p.gateReaction (u (-ζ) 0) (u (-ζ) 2)
      rw [div_neg, neg_neg]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)⟩

/-- Spatial reflection `ζ ↦ -ζ` with slope negation `W ↦ -W` maps solutions of
`IsTravellingWaveODESol` at speed `c` bijectively onto solutions at speed `-c`. -/
theorem isTravellingWaveODESol_reflect_iff (p : MorrisLecarParams) (D c : ℝ)
    (u : ℝ → Fin 3 → ℝ) :
    IsTravellingWaveODESol p D (-c) (fun ζ ↦ ![u (-ζ) 0, -u (-ζ) 1, u (-ζ) 2]) ↔
      IsTravellingWaveODESol p D c u := by
  refine ⟨fun h ↦ ?_, isTravellingWaveODESol_reflect_of⟩
  have h' := isTravellingWaveODESol_reflect_of h
  have hinvol : (fun ζ ↦
      ![(fun ξ ↦ ![u (-ξ) 0, -u (-ξ) 1, u (-ξ) 2]) (-ζ) 0,
        -(fun ξ ↦ ![u (-ξ) 0, -u (-ξ) 1, u (-ξ) 2]) (-ζ) 1,
        (fun ξ ↦ ![u (-ξ) 0, -u (-ξ) 1, u (-ξ) 2]) (-ζ) 2]) = u := by
    ext ζ i; fin_cases i <;> simp
  rwa [neg_neg, hinvol] at h'

private lemma isWholeLineRDSol_reflect_of {p : MorrisLecarParams} {D : ℝ} {V N : ℝ → ℝ → ℝ}
    (hsol : IsWholeLineRDSol p D V N) :
    IsWholeLineRDSol p D (fun X τ ↦ V (-X) τ) (fun X τ ↦ N (-X) τ) := by
  rw [isWholeLineRDSol_iff] at hsol ⊢
  obtain ⟨hD, hdiff, hderivs⟩ := hsol
  have hd1 : ∀ Y τ, HasDerivAt (fun Z ↦ V (-Z) τ) (-deriv (fun W ↦ V W τ) (-Y)) Y := fun Y τ ↦
    ((hdiff (-Y) τ).hasDerivAt.comp Y (hasDerivAt_neg_real Y)).congr_deriv (by ring)
  refine ⟨hD, fun X τ ↦ (hd1 X τ).differentiableAt, fun X τ ↦ ?_⟩
  obtain ⟨VXX, hVXX, hVt, hNt⟩ := hderivs (-X) τ
  refine ⟨VXX, ?_, hVt, hNt⟩
  have heq : (fun Y ↦ deriv (fun Z ↦ V (-Z) τ) Y) = fun Y ↦ -deriv (fun W ↦ V W τ) (-Y) :=
    funext fun Y ↦ (hd1 Y τ).deriv
  rw [heq]
  exact ((hVXX.comp X (hasDerivAt_neg_real X)).neg).congr_deriv (by ring)

/-- Spatial reflection invariance `X ↦ -X` of `IsWholeLineRDSol`, accounting for symmetric
initial perturbations generating counter-propagating waves at speeds `±c`. -/
theorem isWholeLineRDSol_reflect_iff (p : MorrisLecarParams) (D : ℝ) (V N : ℝ → ℝ → ℝ) :
    IsWholeLineRDSol p D (fun X τ ↦ V (-X) τ) (fun X τ ↦ N (-X) τ) ↔
      IsWholeLineRDSol p D V N := by
  refine ⟨fun h ↦ ?_, isWholeLineRDSol_reflect_of⟩
  simpa only [neg_neg] using isWholeLineRDSol_reflect_of h

/-- For `D ≠ 0` and `c ≠ 0`, `u : Fin 3 → ℝ` is an equilibrium of `travellingWaveVec p D c` if and
only if `u 1 = 0` and `(u 0, u 2)` is a single-cell equilibrium of `p`. -/
theorem isEquilibrium_travellingWaveVec_iff {p : MorrisLecarParams} {D c : ℝ}
    (hD : D ≠ 0) (hc : c ≠ 0) (u : Fin 3 → ℝ) :
    travellingWaveVec p D c u = 0 ↔ u 1 = 0 ∧ p.IsSingleCellEquilibrium (u 0) (u 2) := by
  rw [funext_iff, MorrisLecarParams.isSingleCellEquilibrium_iff]
  have hD' : -(1 / D) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hD)
  have hc' : -(1 / c) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hc)
  constructor
  · intro h
    have h0 : u 1 = 0 := by simpa using h 0
    have h1 : -(1 / D) * (c * u 1 + p.voltageReaction (u 0) (u 2)) = 0 := by simpa using h 1
    have h2 : -(1 / c) * p.gateReaction (u 0) (u 2) = 0 := by simpa using h 2
    rw [h0, mul_zero, zero_add, mul_eq_zero, or_iff_right hD'] at h1
    rw [mul_eq_zero, or_iff_right hc'] at h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, hf, hg⟩ i
    fin_cases i <;> simp [h0, hf, hg]

private lemma eq_zero_of_tendsto_atTop_of_hasDerivAt {ϕ ϕ' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t, HasDerivAt ϕ (ϕ' t) t) (ha : Tendsto ϕ atTop (𝓝 a))
    (hb : Tendsto ϕ' atTop (𝓝 b)) : b = 0 := by
  have hdiff : Differentiable ℝ ϕ := fun t ↦ (hderiv t).differentiableAt
  have hex : ∀ n : ℕ, ∃ ξ ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1), ϕ' ξ = ϕ (n + 1) - ϕ n := fun n ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope ϕ (by linarith : (n : ℝ) < (n : ℝ) + 1)
      hdiff.continuous.continuousOn (fun x _ ↦ (hdiff x).differentiableWithinAt)
    rw [(hderiv ξ).deriv, add_sub_cancel_left, div_one] at hslope
    exact ⟨ξ, hξ, hslope⟩
  choose ξ hξ hslope using hex
  have h1 := hb.comp (tendsto_atTop_mono (fun n ↦ (hξ n).1.le) tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ ↦ ϕ ((n : ℝ) + 1) - ϕ (n : ℝ)) atTop (𝓝 (a - a)) :=
    (ha.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
      (ha.comp tendsto_natCast_atTop_atTop)
  rw [sub_self, ← funext hslope] at h2
  exact tendsto_nhds_unique h1 h2

private lemma eq_zero_of_tendsto_atBot_of_hasDerivAt {ϕ ϕ' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ t, HasDerivAt ϕ (ϕ' t) t) (ha : Tendsto ϕ atBot (𝓝 a))
    (hb : Tendsto ϕ' atBot (𝓝 b)) : b = 0 := by
  have hneg : ∀ t, HasDerivAt (fun s ↦ ϕ (-s)) (-ϕ' (-t)) t := fun t ↦
    ((hderiv (-t)).comp t (hasDerivAt_neg_real t)).congr_deriv (by ring)
  exact neg_eq_zero.mp (eq_zero_of_tendsto_atTop_of_hasDerivAt hneg
    (ha.comp tendsto_neg_atTop_atBot) (hb.comp tendsto_neg_atTop_atBot).neg)

/-- Any forward asymptotic limit `uTop` as `ζ → +∞` of a solution of `IsTravellingWaveODESol` is
an equilibrium of `travellingWaveVec`. -/
theorem travellingWaveVec_eq_zero_of_tendsto_atTop {p : MorrisLecarParams} {D c : ℝ}
    {u : ℝ → Fin 3 → ℝ} {uTop : Fin 3 → ℝ} (hu : IsTravellingWaveODESol p D c u)
    (htop : Tendsto u atTop (𝓝 uTop)) : travellingWaveVec p D c uTop = 0 := by
  have hvec := (continuous_travellingWaveVec p D c).continuousAt.tendsto.comp htop
  ext i
  exact eq_zero_of_tendsto_atTop_of_hasDerivAt (fun ζ ↦ hasDerivAt_pi.mp (hu ζ) i)
    ((tendsto_pi_nhds.mp htop) i) ((tendsto_pi_nhds.mp hvec) i)

/-- Any backward asymptotic limit `uBot` as `ζ → -∞` of a solution of `IsTravellingWaveODESol` is
an equilibrium of `travellingWaveVec`. -/
theorem travellingWaveVec_eq_zero_of_tendsto_atBot {p : MorrisLecarParams} {D c : ℝ}
    {u : ℝ → Fin 3 → ℝ} {uBot : Fin 3 → ℝ} (hu : IsTravellingWaveODESol p D c u)
    (hbot : Tendsto u atBot (𝓝 uBot)) : travellingWaveVec p D c uBot = 0 := by
  have hvec := (continuous_travellingWaveVec p D c).continuousAt.tendsto.comp hbot
  ext i
  exact eq_zero_of_tendsto_atBot_of_hasDerivAt (fun ζ ↦ hasDerivAt_pi.mp (hu ζ) i)
    ((tendsto_pi_nhds.mp hbot) i) ((tendsto_pi_nhds.mp hvec) i)

/-- Necessity of asymptotic boundary conditions at `+∞`: for `D ≠ 0` and `c ≠ 0`, if `u` solves
`IsTravellingWaveODESol p D c` and `u ζ → uTop` as `ζ → +∞`, then
`travellingWaveVec p D c uTop = 0`, `uTop = ![uTop 0, 0, uTop 2]`, and `(uTop 0, uTop 2)` is a
single-cell equilibrium. -/
theorem equilibrium_of_tendsto_atTop {p : MorrisLecarParams} {D c : ℝ}
    {u : ℝ → Fin 3 → ℝ} {uTop : Fin 3 → ℝ} (hD : D ≠ 0) (hc : c ≠ 0)
    (hu : IsTravellingWaveODESol p D c u) (htop : Tendsto u atTop (𝓝 uTop)) :
    travellingWaveVec p D c uTop = 0 ∧ uTop = ![uTop 0, 0, uTop 2] ∧
      p.IsSingleCellEquilibrium (uTop 0) (uTop 2) := by
  have hzero := travellingWaveVec_eq_zero_of_tendsto_atTop hu htop
  obtain ⟨hW, heq⟩ := (isEquilibrium_travellingWaveVec_iff hD hc uTop).mp hzero
  exact ⟨hzero, by ext i; fin_cases i <;> simp [hW], heq⟩

/-- Necessity of asymptotic boundary conditions at `-∞`: for `D ≠ 0` and `c ≠ 0`, if `u` solves
`IsTravellingWaveODESol p D c` and `u ζ → uBot` as `ζ → -∞`, then
`travellingWaveVec p D c uBot = 0`, `uBot = ![uBot 0, 0, uBot 2]`, and `(uBot 0, uBot 2)` is a
single-cell equilibrium. -/
theorem equilibrium_of_tendsto_atBot {p : MorrisLecarParams} {D c : ℝ}
    {u : ℝ → Fin 3 → ℝ} {uBot : Fin 3 → ℝ} (hD : D ≠ 0) (hc : c ≠ 0)
    (hu : IsTravellingWaveODESol p D c u) (hbot : Tendsto u atBot (𝓝 uBot)) :
    travellingWaveVec p D c uBot = 0 ∧ uBot = ![uBot 0, 0, uBot 2] ∧
      p.IsSingleCellEquilibrium (uBot 0) (uBot 2) := by
  have hzero := travellingWaveVec_eq_zero_of_tendsto_atBot hu hbot
  obtain ⟨hW, heq⟩ := (isEquilibrium_travellingWaveVec_iff hD hc uBot).mp hzero
  exact ⟨hzero, by ext i; fin_cases i <;> simp [hW], heq⟩

/-- Homoclinic travelling-pulse solution `u : ℝ → Fin 3 → ℝ` of `IsTravellingWaveODESol` with
diffusivity `0 < D` and wave speed `0 < c`, departing from and asymptotic at both `±∞` to the
single-cell equilibrium `![V₀, 0, N₀]`. -/
def IsTravellingPulseSol (p : MorrisLecarParams) (D c V₀ N₀ : ℝ) (u : ℝ → Fin 3 → ℝ) : Prop :=
  0 < D ∧ 0 < c ∧ p.IsSingleCellEquilibrium V₀ N₀ ∧ IsTravellingWaveODESol p D c u ∧
    (∃ ζ, u ζ ≠ ![V₀, 0, N₀]) ∧ Tendsto u atTop (𝓝 ![V₀, 0, N₀]) ∧
    Tendsto u atBot (𝓝 ![V₀, 0, N₀])

theorem isTravellingPulseSol_def (p : MorrisLecarParams) (D c V₀ N₀ : ℝ)
    (u : ℝ → Fin 3 → ℝ) : IsTravellingPulseSol p D c V₀ N₀ u =
      (0 < D ∧ 0 < c ∧ p.IsSingleCellEquilibrium V₀ N₀ ∧ IsTravellingWaveODESol p D c u ∧
        (∃ ζ, u ζ ≠ ![V₀, 0, N₀]) ∧ Tendsto u atTop (𝓝 ![V₀, 0, N₀]) ∧
        Tendsto u atBot (𝓝 ![V₀, 0, N₀])) := rfl

@[simp, grind =]
theorem isTravellingPulseSol_iff {p : MorrisLecarParams} {D c V₀ N₀ : ℝ}
    {u : ℝ → Fin 3 → ℝ} : IsTravellingPulseSol p D c V₀ N₀ u ↔
      0 < D ∧ 0 < c ∧ p.IsSingleCellEquilibrium V₀ N₀ ∧ IsTravellingWaveODESol p D c u ∧
        (∃ ζ, u ζ ≠ ![V₀, 0, N₀]) ∧ Tendsto u atTop (𝓝 ![V₀, 0, N₀]) ∧
        Tendsto u atBot (𝓝 ![V₀, 0, N₀]) := Iff.rfl

/-- Heteroclinic travelling-front solution `u : ℝ → Fin 3 → ℝ` of `IsTravellingWaveODESol` with
diffusivity `0 < D` and wave speed `0 < c`, connecting distinct single-cell equilibria
`![VMinus, 0, NMinus]` at `-∞` and `![VPlus, 0, NPlus]` at `+∞`. -/
def IsTravellingFrontSol (p : MorrisLecarParams) (D c VMinus NMinus VPlus NPlus : ℝ)
    (u : ℝ → Fin 3 → ℝ) : Prop :=
  0 < D ∧ 0 < c ∧ p.IsSingleCellEquilibrium VMinus NMinus ∧
    p.IsSingleCellEquilibrium VPlus NPlus ∧ (VMinus, NMinus) ≠ (VPlus, NPlus) ∧
    IsTravellingWaveODESol p D c u ∧ Tendsto u atBot (𝓝 ![VMinus, 0, NMinus]) ∧
    Tendsto u atTop (𝓝 ![VPlus, 0, NPlus])

theorem isTravellingFrontSol_def (p : MorrisLecarParams) (D c VMinus NMinus VPlus NPlus : ℝ)
    (u : ℝ → Fin 3 → ℝ) : IsTravellingFrontSol p D c VMinus NMinus VPlus NPlus u =
      (0 < D ∧ 0 < c ∧ p.IsSingleCellEquilibrium VMinus NMinus ∧
        p.IsSingleCellEquilibrium VPlus NPlus ∧ (VMinus, NMinus) ≠ (VPlus, NPlus) ∧
        IsTravellingWaveODESol p D c u ∧ Tendsto u atBot (𝓝 ![VMinus, 0, NMinus]) ∧
        Tendsto u atTop (𝓝 ![VPlus, 0, NPlus])) := rfl

@[simp, grind =]
theorem isTravellingFrontSol_iff {p : MorrisLecarParams} {D c VMinus NMinus VPlus NPlus : ℝ}
    {u : ℝ → Fin 3 → ℝ} : IsTravellingFrontSol p D c VMinus NMinus VPlus NPlus u ↔
      0 < D ∧ 0 < c ∧ p.IsSingleCellEquilibrium VMinus NMinus ∧
        p.IsSingleCellEquilibrium VPlus NPlus ∧ (VMinus, NMinus) ≠ (VPlus, NPlus) ∧
        IsTravellingWaveODESol p D c u ∧ Tendsto u atBot (𝓝 ![VMinus, 0, NMinus]) ∧
        Tendsto u atTop (𝓝 ![VPlus, 0, NPlus]) := Iff.rfl

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f 0 x) (x : ℝ) :
    f x = f 0 :=
  is_const_of_deriv_eq_zero (fun y ↦ (hf y).differentiableAt) (fun y ↦ (hf y).deriv) x 0

private lemma tendsto_const_eq_of_eq {α : Type*} {l : Filter α} [NeBot l] {f : α → ℝ}
    {a b : ℝ} (hconst : ∀ x, f x = a) (hlim : Tendsto f l (𝓝 b)) : a = b := by
  have hc : Tendsto f l (𝓝 a) := by
    simpa only [funext hconst] using (tendsto_const_nhds : Tendsto (fun _ : α ↦ a) l (𝓝 a))
  exact tendsto_nhds_unique hc hlim

/-- Every travelling front has nonvanishing voltage slope `u ζ 1 ≠ 0` at some point `ζ : ℝ`. -/
theorem IsTravellingFrontSol.exists_slope_ne_zero {p : MorrisLecarParams}
    {D c VMinus NMinus VPlus NPlus : ℝ} {u : ℝ → Fin 3 → ℝ}
    (hfront : IsTravellingFrontSol p D c VMinus NMinus VPlus NPlus u) :
    ∃ ζ, u ζ 1 ≠ 0 := by
  rw [isTravellingFrontSol_iff] at hfront
  obtain ⟨_, _, heqM, heqP, hne, hu, hbot, htop⟩ := hfront
  by_contra hzero
  push Not at hzero
  have hcoords := isTravellingWaveODESol_iff_coords.mp hu
  have hV_const : ∀ ζ, u ζ 0 = u 0 0 :=
    const_of_hasDerivAt_zero fun ζ ↦ hzero ζ ▸ (hcoords ζ).1
  have hVM : u 0 0 = VMinus := tendsto_const_eq_of_eq hV_const ((tendsto_pi_nhds.mp hbot) 0)
  have hVP : u 0 0 = VPlus := tendsto_const_eq_of_eq hV_const ((tendsto_pi_nhds.mp htop) 0)
  have hVeq : VMinus = VPlus := hVM.symm.trans hVP
  have hgM : p.kRate VMinus * (p.nInf VMinus - NMinus) = 0 := by
    rw [← p.gateReaction_def]; exact (MorrisLecarParams.isSingleCellEquilibrium_iff.mp heqM).2
  have hgP : p.kRate VMinus * (p.nInf VMinus - NPlus) = 0 := by
    rw [hVeq, ← p.gateReaction_def]
    exact (MorrisLecarParams.isSingleCellEquilibrium_iff.mp heqP).2
  by_cases hk : p.kRate VMinus = 0
  · have hN_deriv0 : ∀ ζ, HasDerivAt (fun ξ ↦ u ξ 2) 0 ζ := fun ζ ↦ by
      have h2 := (hcoords ζ).2.2
      rw [hV_const ζ, hVM, p.gateReaction_def, hk, zero_mul, mul_zero] at h2
      exact h2
    have hN_const : ∀ ζ, u ζ 2 = u 0 2 := const_of_hasDerivAt_zero hN_deriv0
    have hNM : u 0 2 = NMinus := tendsto_const_eq_of_eq hN_const ((tendsto_pi_nhds.mp hbot) 2)
    have hNP : u 0 2 = NPlus := tendsto_const_eq_of_eq hN_const ((tendsto_pi_nhds.mp htop) 2)
    exact hne (Prod.ext hVeq (hNM.symm.trans hNP))
  · rw [mul_eq_zero, or_iff_right hk, sub_eq_zero] at hgM hgP
    exact hne (Prod.ext hVeq (hgM.symm.trans hgP))

/-- Every travelling pulse has nonvanishing voltage slope `u ζ 1 ≠ 0` at some point `ζ : ℝ`. -/
theorem IsTravellingPulseSol.exists_slope_ne_zero {p : MorrisLecarParams}
    {D c V₀ N₀ : ℝ} {u : ℝ → Fin 3 → ℝ}
    (hpulse : IsTravellingPulseSol p D c V₀ N₀ u) :
    ∃ ζ, u ζ 1 ≠ 0 := by
  rw [isTravellingPulseSol_iff] at hpulse
  obtain ⟨_, _, heq₀, hu, ⟨ζ₀, hne⟩, htop, hbot⟩ := hpulse
  by_contra hzero
  push Not at hzero
  have hcoords := isTravellingWaveODESol_iff_coords.mp hu
  have hV_const : ∀ ζ, u ζ 0 = u 0 0 :=
    const_of_hasDerivAt_zero fun ζ ↦ hzero ζ ▸ (hcoords ζ).1
  have hV₀ : u 0 0 = V₀ := tendsto_const_eq_of_eq hV_const ((tendsto_pi_nhds.mp htop) 0)
  have hV_all : ∀ ζ, u ζ 0 = V₀ := fun ζ ↦ (hV_const ζ).trans hV₀
  have hg₀ : p.kRate V₀ * (p.nInf V₀ - N₀) = 0 := by
    rw [← p.gateReaction_def]; exact (MorrisLecarParams.isSingleCellEquilibrium_iff.mp heq₀).2
  have hN_all : ∀ ζ, u ζ 2 = N₀ := by
    by_cases hk : p.kRate V₀ = 0
    · have hN_const : ∀ ζ, u ζ 2 = u 0 2 := const_of_hasDerivAt_zero fun ζ ↦ by
        have h2 := (hcoords ζ).2.2
        rw [hV_all ζ, p.gateReaction_def, hk, zero_mul, mul_zero] at h2; exact h2
      have hN₀ : u 0 2 = N₀ := tendsto_const_eq_of_eq hN_const ((tendsto_pi_nhds.mp htop) 2)
      exact fun ζ ↦ (hN_const ζ).trans hN₀
    · have hnInf : p.nInf V₀ = N₀ := sub_eq_zero.mp ((mul_eq_zero.mp hg₀).resolve_left hk)
      let α : ℝ := (1 / c) * p.kRate V₀
      have hexp : ∀ ζ, HasDerivAt (fun ξ ↦ Real.exp (-(α * ξ)) * (u ξ 2 - N₀)) 0 ζ := fun ζ ↦ by
        have h1 : HasDerivAt (fun ξ : ℝ ↦ (-α) * ξ) (-α) ζ := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id ζ).const_mul (-α)
        have hlin : HasDerivAt (fun ξ : ℝ ↦ -(α * ξ)) (-α) ζ :=
          h1.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ by ring)
        have he := (Real.hasDerivAt_exp (-(α * ζ))).comp ζ hlin
        have hd : HasDerivAt (fun ξ ↦ u ξ 2 - N₀) (α * (u ζ 2 - N₀)) ζ := by
          have h2 := (hcoords ζ).2.2.sub_const N₀
          rw [hV_all ζ, p.gateReaction_def, hnInf] at h2
          exact h2.congr_deriv (by dsimp [α]; ring)
        exact (he.mul hd).congr_deriv (by dsimp only [Function.comp_def]; ring)
      have hprod_const : ∀ ζ, Real.exp (-(α * ζ)) * (u ζ 2 - N₀) = u 0 2 - N₀ := fun ζ ↦ by
        simpa using const_of_hasDerivAt_zero hexp ζ
      have hform : ∀ ζ, u ζ 2 - N₀ = (u 0 2 - N₀) * Real.exp (α * ζ) := fun ζ ↦ by
        have h := congrArg (Real.exp (α * ζ) * ·) (hprod_const ζ)
        change Real.exp (α * ζ) * (Real.exp (-(α * ζ)) * (u ζ 2 - N₀)) =
          Real.exp (α * ζ) * (u 0 2 - N₀) at h
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at h
        exact h
      have htop_sub : Tendsto (fun ξ ↦ u ξ 2 - N₀) atTop (𝓝 0) := by
        have h2 : Tendsto (fun ξ ↦ u ξ 2) atTop (𝓝 N₀) := by
          simpa using (tendsto_pi_nhds.mp htop) 2
        simpa only [sub_self] using h2.sub (tendsto_const_nhds (x := N₀))
      have hbot_sub : Tendsto (fun ξ ↦ u ξ 2 - N₀) atBot (𝓝 0) := by
        have h2 : Tendsto (fun ξ ↦ u ξ 2) atBot (𝓝 N₀) := by
          simpa using (tendsto_pi_nhds.mp hbot) 2
        simpa only [sub_self] using h2.sub (tendsto_const_nhds (x := N₀))
      intro ζ
      by_cases hC : u 0 2 - N₀ = 0
      · have := hform ζ; rw [hC, zero_mul, sub_eq_zero] at this; exact this
      · exfalso
        rcases lt_trichotomy α 0 with hα_neg | hα_zero | hα_pos
        · have hlin : Tendsto (fun ξ : ℝ ↦ α * ξ) atBot atTop := by
            have heq : (fun ξ : ℝ ↦ α * ξ) = fun ξ ↦ (-α) * (-ξ) := by ext ξ; ring
            rw [heq]; exact tendsto_neg_atBot_atTop.const_mul_atTop (neg_pos.mpr hα_neg)
          have hlim_mul : Tendsto (fun ξ ↦ Real.exp (-(α * ξ)) * (u ξ 2 - N₀)) atBot (𝓝 0) := by
            have h1 : Tendsto (fun ξ ↦ Real.exp (-(α * ξ))) atBot (𝓝 0) :=
              Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
            simpa only [mul_zero] using h1.mul hbot_sub
          exact hC (tendsto_const_eq_of_eq hprod_const hlim_mul)
        · have hconst : ∀ ξ, u ξ 2 - N₀ = u 0 2 - N₀ := fun ξ ↦ by simpa [hα_zero] using hform ξ
          exact hC (tendsto_const_eq_of_eq hconst htop_sub)
        · have hlim_mul : Tendsto (fun ξ ↦ Real.exp (-(α * ξ)) * (u ξ 2 - N₀)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun ξ ↦ Real.exp (-(α * ξ))) atTop (𝓝 0) :=
              Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα_pos)
            simpa only [mul_zero] using h1.mul htop_sub
          exact hC (tendsto_const_eq_of_eq hprod_const hlim_mul)
  exact hne (by ext i; fin_cases i <;> [exact hV_all ζ₀; exact hzero ζ₀; exact hN_all ζ₀])

/-- Lifting any trajectory of `IsTravellingWaveODESol` with `0 < D` and `c ≠ 0` to a whole-line
solution of the Morris–Lecar reaction–diffusion PDE. -/
theorem IsTravellingWaveODESol.isWholeLineRDSol {p : MorrisLecarParams} {D c : ℝ}
    {u : ℝ → Fin 3 → ℝ} (hD : 0 < D) (hc : c ≠ 0) (hu : IsTravellingWaveODESol p D c u) :
    IsWholeLineRDSol p D (fun X τ ↦ u (X - c * τ) 0) (fun X τ ↦ u (X - c * τ) 2) :=
  (hu.isStationaryWaveCurve hD.ne' hc).isWholeLineRDSol hD.le

/-- Every homoclinic pulse `IsTravellingPulseSol` defines a classical travelling-wave solution of
`IsWholeLineRDSol`. -/
theorem IsTravellingPulseSol.isWholeLineRDSol {p : MorrisLecarParams} {D c V₀ N₀ : ℝ}
    {u : ℝ → Fin 3 → ℝ} (hpulse : IsTravellingPulseSol p D c V₀ N₀ u) :
    IsWholeLineRDSol p D (fun X τ ↦ u (X - c * τ) 0) (fun X τ ↦ u (X - c * τ) 2) := by
  obtain ⟨hD, hc, _, hu, _, _, _⟩ := isTravellingPulseSol_iff.mp hpulse
  exact hu.isWholeLineRDSol hD hc.ne'

/-- Every heteroclinic front `IsTravellingFrontSol` defines a classical travelling-wave solution of
`IsWholeLineRDSol`. -/
theorem IsTravellingFrontSol.isWholeLineRDSol {p : MorrisLecarParams}
    {D c VMinus NMinus VPlus NPlus : ℝ} {u : ℝ → Fin 3 → ℝ}
    (hfront : IsTravellingFrontSol p D c VMinus NMinus VPlus NPlus u) :
    IsWholeLineRDSol p D (fun X τ ↦ u (X - c * τ) 0) (fun X τ ↦ u (X - c * τ) 2) := by
  obtain ⟨hD, hc, _, _, _, hu, _, _⟩ := isTravellingFrontSol_iff.mp hfront
  exact hu.isWholeLineRDSol hD hc.ne'

/-! ### 3. Linearization, Characteristic Cubic, and Hyperbolic Eigenvalue Counts -/

/-- Three-by-three Jacobian matrix of `travellingWaveVec p D c` evaluated at voltage `V` and
potassium gate fraction `N`. -/
def travellingWaveJacobian (p : MorrisLecarParams) (D c V N : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0],
    ![-(1 / D) * p.fV V N, -(c / D), -(1 / D) * p.fN V],
    ![-(1 / c) * p.gV V N, 0, -(1 / c) * p.gN V]]

theorem travellingWaveJacobian_def (p : MorrisLecarParams) (D c V N : ℝ) :
    travellingWaveJacobian p D c V N = Matrix.of ![![0, 1, 0],
      ![-(1 / D) * p.fV V N, -(c / D), -(1 / D) * p.fN V],
      ![-(1 / c) * p.gV V N, 0, -(1 / c) * p.gN V]] := rfl

@[simp] theorem travellingWaveJacobian_zero_zero (p : MorrisLecarParams) (D c V N : ℝ) :
    travellingWaveJacobian p D c V N 0 0 = 0 := rfl
@[simp] theorem travellingWaveJacobian_zero_one (p : MorrisLecarParams) (D c V N : ℝ) :
    travellingWaveJacobian p D c V N 0 1 = 1 := rfl
@[simp] theorem travellingWaveJacobian_zero_two (p : MorrisLecarParams) (D c V N : ℝ) :
    travellingWaveJacobian p D c V N 0 2 = 0 := rfl
@[simp] theorem travellingWaveJacobian_one_zero (p : MorrisLecarParams) (D c V N : ℝ) :
    travellingWaveJacobian p D c V N 1 0 = -(1 / D) * p.fV V N := rfl
@[simp] theorem travellingWaveJacobian_one_one (p : MorrisLecarParams) (D c V N : ℝ) :
    travellingWaveJacobian p D c V N 1 1 = -(c / D) := rfl
@[simp] theorem travellingWaveJacobian_one_two (p : MorrisLecarParams) (D c V N : ℝ) :
    travellingWaveJacobian p D c V N 1 2 = -(1 / D) * p.fN V := rfl
@[simp] theorem travellingWaveJacobian_two_zero (p : MorrisLecarParams) (D c V N : ℝ) :
    travellingWaveJacobian p D c V N 2 0 = -(1 / c) * p.gV V N := rfl
@[simp] theorem travellingWaveJacobian_two_one (p : MorrisLecarParams) (D c V N : ℝ) :
    travellingWaveJacobian p D c V N 2 1 = 0 := rfl
@[simp] theorem travellingWaveJacobian_two_two (p : MorrisLecarParams) (D c V N : ℝ) :
    travellingWaveJacobian p D c V N 2 2 = -(1 / c) * p.gN V := rfl

/-- Exact Fréchet derivative of `travellingWaveVec p D c` at `u : Fin 3 → ℝ` when `p.v2 ≠ 0` and
`p.v4 ≠ 0`. -/
theorem hasFDerivAt_travellingWaveVec {p : MorrisLecarParams} (hv2 : p.v2 ≠ 0) (hv4 : p.v4 ≠ 0)
    (D c : ℝ) (u : Fin 3 → ℝ) :
    HasFDerivAt (travellingWaveVec p D c)
      (Matrix.toLin' (travellingWaveJacobian p D c (u 0) (u 2))).toContinuousLinearMap u := by
  let π := fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hreac : HasFDerivAt (fun v : Fin 3 → ℝ ↦ p.reactionVec (v 0, v 2))
      ((ODE.prodMatrixCLM (p.reactionJacobian (u 0) (u 2))).comp ((π 0).prod (π 2))) u :=
    ((p.hasFDerivAt_reactionVec hv2 hv4 (u 0) (u 2)).comp u
      ((π 0).hasFDerivAt.prodMk (π 2).hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hf := ((hasFDerivAt_fst (𝕜 := ℝ)).comp u hreac).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  have hg := ((hasFDerivAt_snd (𝕜 := ℝ)).comp u hreac).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  have hpi : HasFDerivAt (fun v : Fin 3 → ℝ ↦ fun i : Fin 3 ↦ travellingWaveVec p D c v i)
      (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
          (Matrix.toLin' (travellingWaveJacobian p D c (u 0) (u 2))).toContinuousLinearMap) u := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · refine ((π 1).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [π, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · refine ((((π 1).hasFDerivAt.const_mul c).add hf).const_mul (-(1 / D))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [π, ODE.prodMatrixCLM_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]; ring
    · refine ((hg.const_mul (-(1 / c))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [π, ODE.prodMatrixCLM_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]; ring
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_); ext i; simp

/-- Quadratic coefficient $P_2 = (g_N D + c^2) / (c D)$ of the characteristic cubic of
`travellingWaveJacobian`. -/
def twCubicP2 (p : MorrisLecarParams) (D c V : ℝ) : ℝ := (p.gN V * D + c ^ 2) / (c * D)
theorem twCubicP2_def (p : MorrisLecarParams) (D c V : ℝ) :
    twCubicP2 p D c V = (p.gN V * D + c ^ 2) / (c * D) := rfl
/-- Linear coefficient $P_1 = (g_N + f_V) / D$ of the characteristic cubic of
`travellingWaveJacobian`. -/
def twCubicP1 (p : MorrisLecarParams) (D V N : ℝ) : ℝ := (p.gN V + p.fV V N) / D
theorem twCubicP1_def (p : MorrisLecarParams) (D V N : ℝ) :
    twCubicP1 p D V N = (p.gN V + p.fV V N) / D := rfl
/-- Constant coefficient $P_0 = (f_V g_N - f_N g_V) / (c D)$ of the characteristic cubic of
`travellingWaveJacobian`. -/
def twCubicP0 (p : MorrisLecarParams) (D c V N : ℝ) : ℝ :=
  (p.fV V N * p.gN V - p.fN V * p.gV V N) / (c * D)
theorem twCubicP0_def (p : MorrisLecarParams) (D c V N : ℝ) :
    twCubicP0 p D c V N = (p.fV V N * p.gN V - p.fN V * p.gV V N) / (c * D) := rfl
/-- Explicit characteristic polynomial of `travellingWaveJacobian` when `D ≠ 0` and `c ≠ 0`. -/
theorem charpoly_travellingWaveJacobian (p : MorrisLecarParams) {D c : ℝ}
    (hD : D ≠ 0) (hc : c ≠ 0) (V N : ℝ) :
    (travellingWaveJacobian p D c V N).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (twCubicP2 p D c V) * Polynomial.X ^ 2 +
        Polynomial.C (twCubicP1 p D V N) * Polynomial.X +
        Polynomial.C (twCubicP0 p D c V N) := by
  let J := travellingWaveJacobian p D c V N
  have htr : -J.trace = twCubicP2 p D c V := by
    rw [Matrix.trace_fin_three, twCubicP2_def]; simp [J]; field_simp [hD, hc]
  have hm2 : (J 0 0 * J 1 1 - J 0 1 * J 1 0) + (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
      (J 1 1 * J 2 2 - J 1 2 * J 2 1) = twCubicP1 p D V N := by
    rw [twCubicP1_def]; simp [J]; field_simp [hD, hc]; ring
  have hdet : -J.det = twCubicP0 p D c V N := by
    rw [Matrix.det_fin_three, twCubicP0_def]; simp [J]; field_simp [hD, hc]; ring
  rw [Matrix.charpoly_fin_three_eq, ← htr, ← hm2, ← hdet, map_neg, map_neg]; ring

private lemma det_map_ofReal_sub_smul_eq_zero_iff (M : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℂ) :
    ((M.map Complex.ofReal) - lam • 1).det = 0 ↔ aeval lam M.charpoly = 0 := by
  have hneg : (M.map (algebraMap ℝ ℂ) - lam • 1).det =
      -(Matrix.scalar (Fin 3) lam - M.map (algebraMap ℝ ℂ)).det := by
    have hmat : M.map (algebraMap ℝ ℂ) - lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
        -(Matrix.scalar (Fin 3) lam - M.map (algebraMap ℝ ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    rw [hmat, Matrix.det_neg, Fintype.card_fin]; ring
  have haeval : aeval lam M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval lam := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  change (M.map (algebraMap ℝ ℂ) - lam • 1).det = 0 ↔ _
  rw [hneg, neg_eq_zero, ← Matrix.eval_charpoly, ← haeval]

/-- Complex eigenvalue equation of `travellingWaveJacobian` for `D ≠ 0` and `c ≠ 0`:
`det(J - λ I) = 0` over `ℂ` holds if and only if `λ ^ 3 + P_2 λ ^ 2 + P_1 λ + P_0 = 0`. -/
theorem eval_charpoly_travellingWaveJacobian_complex (p : MorrisLecarParams) {D c : ℝ}
    (hD : D ≠ 0) (hc : c ≠ 0) (V N : ℝ) (lam : ℂ) :
    ((travellingWaveJacobian p D c V N).map Complex.ofReal - lam • 1).det = 0 ↔
      lam ^ 3 + (twCubicP2 p D c V : ℂ) * lam ^ 2 +
        (twCubicP1 p D V N : ℂ) * lam + (twCubicP0 p D c V N : ℂ) = 0 := by
  rw [det_map_ofReal_sub_smul_eq_zero_iff, charpoly_travellingWaveJacobian p hD hc V N]
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; rfl

private lemma cubic_roots_split_eq {P2 P1 P0 r₁ a b : ℝ}
    (hc2 : P2 = a - r₁) (hc1 : P1 = b - r₁ * a) (hc0 : P0 = -r₁ * b) :
    let Q_poly : ℂ[X] := X ^ 2 + C (a : ℂ) * X + C (b : ℂ)
    ((X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0 : ℝ[X]).map (algebraMap ℝ ℂ)).roots =
        (r₁ : ℂ) ::ₘ Q_poly.roots ∧ Q_poly.roots.card = 2 := by
  intro Q_poly
  let L_poly : ℂ[X] := X - C (r₁ : ℂ)
  have hpoly_eq :
      (X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0 : ℝ[X]).map (algebraMap ℝ ℂ) = L_poly * Q_poly := by
    have hR : (X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0 : ℝ[X]) =
        (X - C r₁) * (X ^ 2 + C a * X + C b) := by
      rw [hc2, hc1, hc0]; simp only [map_sub, map_neg, map_mul]; ring
    rw [hR]; simp [L_poly, Q_poly]
  have hQ_deg : Q_poly.natDegree = 2 := by
    have hlow : (C (a : ℂ) * X + C (b : ℂ) : ℂ[X]).natDegree < (X ^ 2 : ℂ[X]).natDegree := by
      rw [natDegree_X_pow]; compute_degree!
    have hQ_add : Q_poly = X ^ 2 + (C (a : ℂ) * X + C (b : ℂ)) := by dsimp [Q_poly]; ring
    rw [hQ_add, natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]
  have hQ_ne : Q_poly ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; norm_num at hQ_deg
  refine ⟨?_, by rw [← hQ_deg, (IsAlgClosed.splits Q_poly).natDegree_eq_card_roots]⟩
  rw [hpoly_eq, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hQ_ne),
    Polynomial.roots_X_sub_C, Multiset.singleton_add]

private lemma cubic_roots_countP_split {P2 P1 P0 r₁ a b : ℝ}
    (hc2 : P2 = a - r₁) (hc1 : P1 = b - r₁ * a) (hc0 : P0 = -r₁ * b)
    (hquad : ∀ z : ℂ, z ^ 2 + (a : ℂ) * z + (b : ℂ) = 0 → 0 < z.re) (hr₁ : r₁ < 0) :
    ((X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0 : ℝ[X]).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ z.re < 0) = 1 ∧
    ((X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0 : ℝ[X]).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ 0 < z.re) = 2 := by
  let Q_poly : ℂ[X] := X ^ 2 + C (a : ℂ) * X + C (b : ℂ)
  obtain ⟨hroots_eq, hQ_card⟩ := cubic_roots_split_eq hc2 hc1 hc0
  have hQ_re_pos : ∀ z ∈ Q_poly.roots, 0 < z.re := fun z hz ↦ by
    have hroot : Q_poly.eval z = 0 := Polynomial.isRoot_of_mem_roots hz
    simp only [Q_poly, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hroot; exact hquad z hroot
  exact ⟨by rw [hroots_eq, Multiset.countP_cons_of_pos Q_poly.roots (by simpa using hr₁),
      Multiset.countP_eq_zero.mpr fun z hz ↦ not_lt.mpr (hQ_re_pos z hz).le],
    by rw [hroots_eq, Multiset.countP_cons_of_neg Q_poly.roots (by simpa using hr₁.le),
      Multiset.countP_eq_card.mpr hQ_re_pos, hQ_card]⟩

/-- General cubic root-splitting theorem for `P_1 ≤ 0` and `0 < P_0`: every complex root of
`z ^ 3 + P_2 z ^ 2 + P_1 z + P_0 = 0` has nonzero real part, there is a unique root with negative
real part (which is a negative real root `r₁ < 0`), the quadratic quotient has strictly negative
linear coefficient and strictly positive constant coefficient so both of its roots have strictly
positive real part, and the complex root multiset has stable count `1` and unstable count `2`. -/
theorem cubic_one_neg_two_pos_re_of_P1_nonpos_P0_pos {P2 P1 P0 : ℝ}
    (hP1 : P1 ≤ 0) (hP0 : 0 < P0) :
    (∀ z : ℂ, z ^ 3 + (P2 : ℂ) * z ^ 2 + (P1 : ℂ) * z + (P0 : ℂ) = 0 → z.re ≠ 0) ∧
    (∃ r₁ : ℝ, r₁ < 0 ∧ r₁ ^ 3 + P2 * r₁ ^ 2 + P1 * r₁ + P0 = 0 ∧
      (∀ z : ℂ, z.re < 0 →
        z ^ 3 + (P2 : ℂ) * z ^ 2 + (P1 : ℂ) * z + (P0 : ℂ) = 0 → z = (r₁ : ℂ)) ∧
      P2 + r₁ < 0 ∧ 0 < P1 + r₁ * (P2 + r₁) ∧
      ∀ z : ℂ,
        z ^ 2 + ((P2 + r₁ : ℝ) : ℂ) * z + ((P1 + r₁ * (P2 + r₁) : ℝ) : ℂ) = 0 → 0 < z.re) ∧
    ((X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0 : ℝ[X]).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ z.re < 0) = 1 ∧
    ((X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0 : ℝ[X]).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ 0 < z.re) = 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 3 + P2 * x ^ 2 + P1 * x + P0
  let B : ℝ := 1 + |P2| + |P1| + P0
  have hB_gt1 : 1 < B := by dsimp [B]; linarith [abs_nonneg P2, abs_nonneg P1]
  have hB_sq : B ≤ B ^ 2 := by nlinarith
  have h1_sq : 1 ≤ B ^ 2 := by nlinarith
  have hg_negB : g (-B) < 0 := by
    have hP2_le : P2 * B ^ 2 ≤ |P2| * B ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self P2) (sq_nonneg B)
    have hP1_le : -P1 * B ≤ |P1| * B ^ 2 :=
      (mul_le_mul_of_nonneg_right (neg_le_abs P1) (by linarith)).trans
        (mul_le_mul_of_nonneg_left hB_sq (abs_nonneg P1))
    have hP0_le : P0 ≤ P0 * B ^ 2 := by nlinarith
    have hdef : B - 1 = |P2| + |P1| + P0 := by dsimp [B]; ring
    dsimp [g]; nlinarith
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨r₁, hr₁_mem, hr₁⟩ := intermediate_value_Icc (by linarith : -B ≤ 0) hg_cont.continuousOn
    ⟨hg_negB.le, by dsimp [g]; linarith⟩
  have hr₁_ne0 : r₁ ≠ 0 := fun h0 ↦ by rw [h0] at hr₁; dsimp [g] at hr₁; linarith
  have hr₁_neg : r₁ < 0 := lt_of_le_of_ne hr₁_mem.2 hr₁_ne0
  dsimp [g] at hr₁
  let a : ℝ := P2 + r₁
  let b : ℝ := P1 + r₁ * (P2 + r₁)
  have hP0_eq : P0 = -r₁ * b := by
    have hb_eq : b = P1 + r₁ * P2 + r₁ ^ 2 := by dsimp [b]; ring
    rw [hb_eq]; linarith [hr₁]
  have hb_pos : 0 < b := by nlinarith [hP0_eq, hr₁_neg, hP0]
  have ha_neg : a < 0 := by
    have ha_rel : -r₁ * a = P1 - b := by dsimp [a, b]; ring
    nlinarith [ha_rel, hr₁_neg, hP1, hb_pos]
  have hquad_pos : ∀ z : ℂ, z ^ 2 + (a : ℂ) * z + (b : ℂ) = 0 → 0 < z.re := fun z hz ↦ by
    have hneg_z : (-z) ^ 2 + ((-a : ℝ) : ℂ) * (-z) + (b : ℂ) = 0 := by
      rw [Complex.ofReal_neg]; linear_combination hz
    simpa using (ODE.forall_re_neg_of_quadratic_iff (-a) b).mpr ⟨neg_pos.mpr ha_neg, hb_pos⟩
      (-z) hneg_z
  have hfacC : ∀ z : ℂ, z ^ 3 + (P2 : ℂ) * z ^ 2 + (P1 : ℂ) * z + (P0 : ℂ) =
      (z - (r₁ : ℂ)) * (z ^ 2 + (a : ℂ) * z + (b : ℂ)) := fun z ↦ by
    simpa only [a, b, Complex.ofReal_add, Complex.ofReal_mul] using
      Polynomial.cubic_factor_of_root (by exact_mod_cast hr₁) z
  have hhyp : ∀ z : ℂ, z ^ 3 + (P2 : ℂ) * z ^ 2 + (P1 : ℂ) * z + (P0 : ℂ) = 0 → z.re ≠ 0 := by
    intro z hz; rw [hfacC z, mul_eq_zero] at hz
    rcases hz with hlin | hq
    · rw [sub_eq_zero.mp hlin, Complex.ofReal_re]; exact hr₁_neg.ne
    · exact (hquad_pos z hq).ne'
  have huniq : ∀ z : ℂ, z.re < 0 →
      z ^ 3 + (P2 : ℂ) * z ^ 2 + (P1 : ℂ) * z + (P0 : ℂ) = 0 → z = (r₁ : ℂ) := by
    intro z hz_re hz; rw [hfacC z, mul_eq_zero] at hz
    rcases hz with hlin | hq
    · exact sub_eq_zero.mp hlin
    · exact absurd (hquad_pos z hq) (not_lt.mpr hz_re.le)
  obtain ⟨hcnt_neg, hcnt_pos⟩ := cubic_roots_countP_split (P2 := P2) (P1 := P1) (P0 := P0)
    (r₁ := r₁) (a := a) (b := b) (by dsimp [a]; ring) (by dsimp [a, b]; ring) hP0_eq
    hquad_pos hr₁_neg
  exact ⟨hhyp, ⟨r₁, hr₁_neg, hr₁, huniq, ha_neg, hb_pos, hquad_pos⟩, hcnt_neg, hcnt_pos⟩

/-- Strict-sign cubic root-splitting theorem (`P_1 < 0` and `0 < P_0`): specialization of
`cubic_one_neg_two_pos_re_of_P1_nonpos_P0_pos` to strict negativity of `P_1`. -/
theorem cubic_one_neg_two_pos_re_of_P1_neg_P0_pos {P2 P1 P0 : ℝ}
    (hP1 : P1 < 0) (hP0 : 0 < P0) :
    (∀ z : ℂ, z ^ 3 + (P2 : ℂ) * z ^ 2 + (P1 : ℂ) * z + (P0 : ℂ) = 0 → z.re ≠ 0) ∧
    (∃ r₁ : ℝ, r₁ < 0 ∧ r₁ ^ 3 + P2 * r₁ ^ 2 + P1 * r₁ + P0 = 0 ∧
      (∀ z : ℂ, z.re < 0 →
        z ^ 3 + (P2 : ℂ) * z ^ 2 + (P1 : ℂ) * z + (P0 : ℂ) = 0 → z = (r₁ : ℂ)) ∧
      P2 + r₁ < 0 ∧ 0 < P1 + r₁ * (P2 + r₁) ∧
      ∀ z : ℂ,
        z ^ 2 + ((P2 + r₁ : ℝ) : ℂ) * z + ((P1 + r₁ * (P2 + r₁) : ℝ) : ℂ) = 0 → 0 < z.re) ∧
    ((X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0 : ℝ[X]).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ z.re < 0) = 1 ∧
    ((X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0 : ℝ[X]).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ 0 < z.re) = 2 :=
  cubic_one_neg_two_pos_re_of_P1_nonpos_P0_pos hP1.le hP0

/-- Dual cubic root-splitting theorem for `P_1 ≤ 0` and `P_0 < 0`: every complex root of
`z ^ 3 + P_2 z ^ 2 + P_1 z + P_0 = 0` has nonzero real part, there is a unique root with positive
real part (a positive real root `r₁ > 0`), both roots of the quadratic quotient have strictly
negative real part, and the complex root multiset has stable count `2` and unstable count `1`. -/
theorem cubic_two_neg_one_pos_re_of_P1_nonpos_P0_neg {P2 P1 P0 : ℝ}
    (hP1 : P1 ≤ 0) (hP0 : P0 < 0) :
    (∀ z : ℂ, z ^ 3 + (P2 : ℂ) * z ^ 2 + (P1 : ℂ) * z + (P0 : ℂ) = 0 → z.re ≠ 0) ∧
    (∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ^ 3 + P2 * r₁ ^ 2 + P1 * r₁ + P0 = 0 ∧
      (∀ z : ℂ, 0 < z.re →
        z ^ 3 + (P2 : ℂ) * z ^ 2 + (P1 : ℂ) * z + (P0 : ℂ) = 0 → z = (r₁ : ℂ)) ∧
      0 < P2 + r₁ ∧ 0 < P1 + r₁ * (P2 + r₁) ∧
      ∀ z : ℂ,
        z ^ 2 + ((P2 + r₁ : ℝ) : ℂ) * z + ((P1 + r₁ * (P2 + r₁) : ℝ) : ℂ) = 0 → z.re < 0) ∧
    ((X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0 : ℝ[X]).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ z.re < 0) = 2 ∧
    ((X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0 : ℝ[X]).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ 0 < z.re) = 1 := by
  obtain ⟨hhyp', ⟨s₁, hs₁_neg, hs₁, huniq', ha', hb', _⟩, hcnt_neg', hcnt_pos'⟩ :=
    cubic_one_neg_two_pos_re_of_P1_nonpos_P0_pos (P2 := -P2) hP1 (neg_pos.mpr hP0)
  let r₁ : ℝ := -s₁
  have hr₁_pos : 0 < r₁ := neg_pos.mpr hs₁_neg
  have hr₁ : r₁ ^ 3 + P2 * r₁ ^ 2 + P1 * r₁ + P0 = 0 := by dsimp [r₁]; linear_combination -hs₁
  let a : ℝ := P2 + r₁
  let b : ℝ := P1 + r₁ * (P2 + r₁)
  have ha_pos : 0 < a := by dsimp [a, r₁]; linarith [ha']
  have hb_pos : 0 < b := by
    have hb_eq : b = P1 + s₁ * (-P2 + s₁) := by dsimp [b, r₁]; ring
    linarith [hb', hb_eq]
  have hquad_neg : ∀ z : ℂ, z ^ 2 + (a : ℂ) * z + (b : ℂ) = 0 → z.re < 0 :=
    (ODE.forall_re_neg_of_quadratic_iff a b).mpr ⟨ha_pos, hb_pos⟩
  have hhyp : ∀ z : ℂ, z ^ 3 + (P2 : ℂ) * z ^ 2 + (P1 : ℂ) * z + (P0 : ℂ) = 0 → z.re ≠ 0 := by
    intro z hz
    have hneg_z : (-z) ^ 3 + ((-P2 : ℝ) : ℂ) * (-z) ^ 2 + (P1 : ℂ) * (-z) +
        ((-P0 : ℝ) : ℂ) = 0 := by simp only [Complex.ofReal_neg]; linear_combination -hz
    simpa using hhyp' (-z) hneg_z
  have huniq : ∀ z : ℂ, 0 < z.re →
      z ^ 3 + (P2 : ℂ) * z ^ 2 + (P1 : ℂ) * z + (P0 : ℂ) = 0 → z = (r₁ : ℂ) := by
    intro z hz_re hz
    have hneg_z : (-z) ^ 3 + ((-P2 : ℝ) : ℂ) * (-z) ^ 2 + (P1 : ℂ) * (-z) +
        ((-P0 : ℝ) : ℂ) = 0 := by simp only [Complex.ofReal_neg]; linear_combination -hz
    simpa [r₁] using neg_eq_iff_eq_neg.mp (huniq' (-z) (by simpa using hz_re) hneg_z)
  let p : ℝ[X] := X ^ 3 + C P2 * X ^ 2 + C P1 * X + C P0
  let q : ℝ[X] := X ^ 3 + C (-P2) * X ^ 2 + C P1 * X + C (-P0)
  have hp_comp : p.comp (-X) = -q := by
    dsimp [p, q]; simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, map_neg]; ring
  have hmap : q.map (algebraMap ℝ ℂ) = -(p.map (algebraMap ℝ ℂ)).comp (-X) := by
    have h1 := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hp_comp
    simp only [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  have hq_roots : (q.map (algebraMap ℝ ℂ)).roots =
      ((p.map (algebraMap ℝ ℂ)).roots).map (fun x : ℂ ↦ -x) := by
    rw [hmap, Polynomial.roots_neg, Polynomial.roots_comp_neg_X]
  rw [hq_roots, Multiset.countP_map] at hcnt_neg' hcnt_pos'
  have hc1 : ((p.map (algebraMap ℝ ℂ)).roots.countP fun z : ℂ ↦ z.re < 0) = 2 := by
    rw [Multiset.countP_eq_card_filter]; simpa [Function.comp_def, Complex.neg_re] using hcnt_pos'
  have hc2 : ((p.map (algebraMap ℝ ℂ)).roots.countP fun z : ℂ ↦ 0 < z.re) = 1 := by
    rw [Multiset.countP_eq_card_filter]; simpa [Function.comp_def, Complex.neg_re] using hcnt_neg'
  exact ⟨hhyp, ⟨r₁, hr₁_pos, hr₁, huniq, ha_pos, hb_pos, hquad_neg⟩, hc1, hc2⟩

private lemma tw_cubic_clear_denom {p : MorrisLecarParams} {D c V N r : ℝ}
    (hD : D ≠ 0) (hc : c ≠ 0)
    (hroot : r ^ 3 + twCubicP2 p D c V * r ^ 2 + twCubicP1 p D V N * r +
      twCubicP0 p D c V N = 0) :
    c * D * r ^ 3 + (p.gN V * D + c ^ 2) * r ^ 2 +
      c * (p.gN V + p.fV V N) * r + (p.fV V N * p.gN V - p.fN V * p.gV V N) = 0 := by
  have hmul := congrArg ((c * D) * ·) hroot
  change (c * D) * (r ^ 3 + twCubicP2 p D c V * r ^ 2 + twCubicP1 p D V N * r +
    twCubicP0 p D c V N) = (c * D) * 0 at hmul
  rw [twCubicP2_def, twCubicP1_def, twCubicP0_def] at hmul
  have hlhs : (c * D) * (r ^ 3 + (p.gN V * D + c ^ 2) / (c * D) * r ^ 2 +
      (p.gN V + p.fV V N) / D * r +
      (p.fV V N * p.gN V - p.fN V * p.gV V N) / (c * D)) =
    c * D * r ^ 3 + (p.gN V * D + c ^ 2) * r ^ 2 +
      c * (p.gN V + p.fV V N) * r + (p.fV V N * p.gN V - p.fN V * p.gV V N) := by
    field_simp [hD, hc]
  rwa [hlhs, mul_zero] at hmul

private lemma mulVec_travellingWaveJacobian_explicit {p : MorrisLecarParams} {D c V N r : ℝ}
    (hD : D ≠ 0) (hc : c ≠ 0) (hden : c * r + p.gN V ≠ 0)
    (hroot : r ^ 3 + twCubicP2 p D c V * r ^ 2 + twCubicP1 p D V N * r +
      twCubicP0 p D c V N = 0) :
    ![1, r, -(p.gV V N) / (c * r + p.gN V)] ≠ 0 ∧
      travellingWaveJacobian p D c V N *ᵥ ![1, r, -(p.gV V N) / (c * r + p.gN V)] =
        r • ![1, r, -(p.gV V N) / (c * r + p.gN V)] := by
  have hne : (![1, r, -(p.gV V N) / (c * r + p.gN V)] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0; simp at h
  refine ⟨hne, ?_⟩
  have hpoly := tw_cubic_clear_denom hD hc hroot
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, travellingWaveJacobian_one_zero,
      travellingWaveJacobian_one_one, travellingWaveJacobian_one_two, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    apply (mul_right_inj' (mul_ne_zero hD hden)).mp
    have hsimp : D * (c * r + p.gN V) * (-(1 / D) * p.fV V N * 1 + -(c / D) * r +
        -(1 / D) * p.fN V * (-p.gV V N / (c * r + p.gN V))) =
      (-p.fV V N - c * r) * (c * r + p.gN V) + p.fN V * p.gV V N := by
      field_simp [hD, hden]; ring
    rw [hsimp]; linear_combination -hpoly
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; field_simp [hc, hden]; ring

private lemma denom_ne_zero_of_stable_cubic_root {p : MorrisLecarParams} {D c V N r : ℝ}
    (hD : D ≠ 0) (hc : c ≠ 0) (hprod_neg : c * r < 0)
    (htr : p.fV V N + p.gN V < 0) (hdet : 0 < p.fV V N * p.gN V - p.fN V * p.gV V N)
    (hroot : r ^ 3 + twCubicP2 p D c V * r ^ 2 + twCubicP1 p D V N * r +
      twCubicP0 p D c V N = 0) :
    c * r + p.gN V ≠ 0 := by
  intro hzero
  have hgN_eq : p.gN V = -c * r := by linarith
  have hgN_pos : 0 < p.gN V := by linarith
  have hpoly := tw_cubic_clear_denom hD hc hroot
  rw [hgN_eq] at hpoly
  have hfNgV : p.fN V * p.gV V N = 0 := by linarith
  rw [hfNgV, sub_zero] at hdet
  have hfV_pos : 0 < p.fV V N := pos_of_mul_pos_left hdet hgN_pos.le
  linarith

private lemma exists_real_eigenvector_of_charpoly_eval_eq_zero {M : Matrix (Fin 3) (Fin 3) ℝ}
    {r : ℝ} (hr : M.charpoly.eval r = 0) : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ M *ᵥ v = r • v := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hr
  obtain ⟨v, hv, hmv⟩ := hr
  refine ⟨v, hv, ?_⟩
  ext i
  have hi := congrFun hmv i
  simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
    Pi.zero_apply] at hi
  simp only [Pi.smul_apply, smul_eq_mul]; linarith

private lemma travellingWaveJacobian_stable_spec {p : MorrisLecarParams} {D c V N r : ℝ}
    (hD : D ≠ 0) (hc : c ≠ 0) (hprod : c * r < 0)
    (htr : p.fV V N + p.gN V < 0) (hdet : 0 < p.fV V N * p.gN V - p.fN V * p.gV V N)
    (hroot : r ^ 3 + twCubicP2 p D c V * r ^ 2 + twCubicP1 p D V N * r +
      twCubicP0 p D c V N = 0)
    (hhyp : ∀ z : ℂ, z ^ 3 + (twCubicP2 p D c V : ℂ) * z ^ 2 +
      (twCubicP1 p D V N : ℂ) * z + (twCubicP0 p D c V N : ℂ) = 0 → z.re ≠ 0)
    {P : ℂ → Prop}
    (huniq : ∀ z : ℂ, P z → z ^ 3 + (twCubicP2 p D c V : ℂ) * z ^ 2 +
      (twCubicP1 p D V N : ℂ) * z + (twCubicP0 p D c V N : ℂ) = 0 → z = (r : ℂ)) :
    (∀ lam : ℂ,
      ((travellingWaveJacobian p D c V N).map Complex.ofReal - lam • 1).det = 0 → lam.re ≠ 0) ∧
    (travellingWaveJacobian p D c V N).charpoly.eval r = 0 ∧
    (∀ lam : ℂ, P lam →
      ((travellingWaveJacobian p D c V N).map Complex.ofReal - lam • 1).det = 0 →
      lam = (r : ℂ)) ∧
    c * r + p.gN V ≠ 0 ∧ ![1, r, -(p.gV V N) / (c * r + p.gN V)] ≠ 0 ∧
    travellingWaveJacobian p D c V N *ᵥ ![1, r, -(p.gV V N) / (c * r + p.gN V)] =
      r • ![1, r, -(p.gV V N) / (c * r + p.gN V)] := by
  have heval : (travellingWaveJacobian p D c V N).charpoly.eval r = 0 := by
    rw [charpoly_travellingWaveJacobian p hD hc V N]
    simpa only [eval_add, eval_mul, eval_pow, eval_X, eval_C] using hroot
  have hden := denom_ne_zero_of_stable_cubic_root hD hc hprod htr hdet hroot
  obtain ⟨hv_ne, hmv⟩ := mulVec_travellingWaveJacobian_explicit hD hc hden hroot
  exact ⟨fun lam hl ↦ hhyp lam
      ((eval_charpoly_travellingWaveJacobian_complex p hD hc V N lam).mp hl),
    heval,
    fun lam hP hl ↦ huniq lam hP
      ((eval_charpoly_travellingWaveJacobian_complex p hD hc V N lam).mp hl),
    hden, hv_ne, hmv⟩

/-- Eigenvalue classification of `travellingWaveJacobian` at any linearly stable single-cell
equilibrium `(V, N)` with `0 < D` and `0 < c`: `P_1 < 0`, `0 < P_0`, every complex eigenvalue has
nonzero real part, the exact stable eigenvalue count is `1` (realized by a unique negative real
eigenvalue `r₁ < 0` with explicit eigenvector `![1, r₁, -g_V / (c r₁ + g_N)]`), and the exact
unstable eigenvalue count is `2`. -/
theorem travellingWaveJacobian_stable_one_neg_two_pos {p : MorrisLecarParams} {D c V N : ℝ}
    (hD : 0 < D) (hc : 0 < c) (hstab : p.IsLinearlyStableEquilibrium V N) :
    twCubicP1 p D V N < 0 ∧ 0 < twCubicP0 p D c V N ∧
    (∀ lam : ℂ,
      ((travellingWaveJacobian p D c V N).map Complex.ofReal - lam • 1).det = 0 → lam.re ≠ 0) ∧
    ((travellingWaveJacobian p D c V N).charpoly.map (algebraMap ℝ ℂ)).roots.countP
      (fun z : ℂ ↦ z.re < 0) = 1 ∧
    ((travellingWaveJacobian p D c V N).charpoly.map (algebraMap ℝ ℂ)).roots.countP
      (fun z : ℂ ↦ 0 < z.re) = 2 ∧
    ∃ r₁ : ℝ, r₁ < 0 ∧ (travellingWaveJacobian p D c V N).charpoly.eval r₁ = 0 ∧
      (∀ lam : ℂ, lam.re < 0 →
        ((travellingWaveJacobian p D c V N).map Complex.ofReal - lam • 1).det = 0 →
        lam = (r₁ : ℂ)) ∧
      c * r₁ + p.gN V ≠ 0 ∧ ![1, r₁, -(p.gV V N) / (c * r₁ + p.gN V)] ≠ 0 ∧
      travellingWaveJacobian p D c V N *ᵥ ![1, r₁, -(p.gV V N) / (c * r₁ + p.gN V)] =
        r₁ • ![1, r₁, -(p.gV V N) / (c * r₁ + p.gN V)] := by
  obtain ⟨_, htr, hdet⟩ := MorrisLecarParams.isLinearlyStableEquilibrium_iff.mp hstab
  have hP1 : twCubicP1 p D V N < 0 :=
    div_neg_of_neg_of_pos (by rw [add_comm]; exact htr) hD
  have hP0 : 0 < twCubicP0 p D c V N := div_pos hdet (mul_pos hc hD)
  have hchar := charpoly_travellingWaveJacobian p hD.ne' hc.ne' V N
  obtain ⟨hhyp, ⟨r₁, hr₁_neg, hr₁, huniq, _, _, _⟩, hcnt_neg, hcnt_pos⟩ :=
    cubic_one_neg_two_pos_re_of_P1_neg_P0_pos (P2 := twCubicP2 p D c V) hP1 hP0
  obtain ⟨hhyp', heval', huniq', hden, hv_ne, hmv⟩ :=
    travellingWaveJacobian_stable_spec hD.ne' hc.ne' (mul_neg_of_pos_of_neg hc hr₁_neg)
      htr hdet hr₁ hhyp huniq
  exact ⟨hP1, hP0, hhyp', hchar ▸ hcnt_neg, hchar ▸ hcnt_pos,
    r₁, hr₁_neg, heval', huniq', hden, hv_ne, hmv⟩

/-- Negative-speed / backward-coordinate spectral duality: for `0 < D`, `c < 0`, and any linearly
stable single-cell equilibrium `(V, N)`, `P_1 < 0` and `P_0 < 0`, so `travellingWaveJacobian` is
hyperbolic with exact stable eigenvalue count `2` and exact unstable eigenvalue count `1` (a unique
positive real eigenvalue with explicit real eigenvector). -/
theorem travellingWaveJacobian_neg_speed_two_neg_one_pos {p : MorrisLecarParams} {D c V N : ℝ}
    (hD : 0 < D) (hc : c < 0) (hstab : p.IsLinearlyStableEquilibrium V N) :
    twCubicP1 p D V N < 0 ∧ twCubicP0 p D c V N < 0 ∧
    (∀ lam : ℂ,
      ((travellingWaveJacobian p D c V N).map Complex.ofReal - lam • 1).det = 0 → lam.re ≠ 0) ∧
    ((travellingWaveJacobian p D c V N).charpoly.map (algebraMap ℝ ℂ)).roots.countP
      (fun z : ℂ ↦ z.re < 0) = 2 ∧
    ((travellingWaveJacobian p D c V N).charpoly.map (algebraMap ℝ ℂ)).roots.countP
      (fun z : ℂ ↦ 0 < z.re) = 1 ∧
    ∃ r₁ : ℝ, 0 < r₁ ∧ (travellingWaveJacobian p D c V N).charpoly.eval r₁ = 0 ∧
      (∀ lam : ℂ, 0 < lam.re →
        ((travellingWaveJacobian p D c V N).map Complex.ofReal - lam • 1).det = 0 →
        lam = (r₁ : ℂ)) ∧
      c * r₁ + p.gN V ≠ 0 ∧ ![1, r₁, -(p.gV V N) / (c * r₁ + p.gN V)] ≠ 0 ∧
      travellingWaveJacobian p D c V N *ᵥ ![1, r₁, -(p.gV V N) / (c * r₁ + p.gN V)] =
        r₁ • ![1, r₁, -(p.gV V N) / (c * r₁ + p.gN V)] := by
  obtain ⟨_, htr, hdet⟩ := MorrisLecarParams.isLinearlyStableEquilibrium_iff.mp hstab
  have hP1 : twCubicP1 p D V N < 0 :=
    div_neg_of_neg_of_pos (by rw [add_comm]; exact htr) hD
  have hP0 : twCubicP0 p D c V N < 0 := div_neg_of_pos_of_neg hdet (mul_neg_of_neg_of_pos hc hD)
  have hchar := charpoly_travellingWaveJacobian p hD.ne' hc.ne V N
  obtain ⟨hhyp, ⟨r₁, hr₁_pos, hr₁, huniq, _, _, _⟩, hcnt_neg, hcnt_pos⟩ :=
    cubic_two_neg_one_pos_re_of_P1_nonpos_P0_neg (P2 := twCubicP2 p D c V) hP1.le hP0
  obtain ⟨hhyp', heval', huniq', hden, hv_ne, hmv⟩ :=
    travellingWaveJacobian_stable_spec hD.ne' hc.ne (mul_neg_of_neg_of_pos hc hr₁_pos)
      htr hdet hr₁ hhyp huniq
  exact ⟨hP1, hP0, hhyp', hchar ▸ hcnt_neg, hchar ▸ hcnt_pos,
    r₁, hr₁_pos, heval', huniq', hden, hv_ne, hmv⟩

/-- Dissipative saddle spectral theorem: for `0 < D`, `0 < c`, `f_V + g_N ≤ 0`, and
`f_V g_N - f_N g_V < 0`, `travellingWaveJacobian` satisfies `P_1 ≤ 0` and `P_0 < 0` and is
hyperbolic with exact stable eigenvalue count `2` and exact unstable eigenvalue count `1` (realized
by a unique positive real eigenvalue and nonzero real eigenvector). -/
theorem travellingWaveJacobian_saddle_two_neg_one_pos {p : MorrisLecarParams} {D c V N : ℝ}
    (hD : 0 < D) (hc : 0 < c) (htr : p.fV V N + p.gN V ≤ 0)
    (hdet : p.fV V N * p.gN V - p.fN V * p.gV V N < 0) :
    twCubicP1 p D V N ≤ 0 ∧ twCubicP0 p D c V N < 0 ∧
    (∀ lam : ℂ,
      ((travellingWaveJacobian p D c V N).map Complex.ofReal - lam • 1).det = 0 → lam.re ≠ 0) ∧
    ((travellingWaveJacobian p D c V N).charpoly.map (algebraMap ℝ ℂ)).roots.countP
      (fun z : ℂ ↦ z.re < 0) = 2 ∧
    ((travellingWaveJacobian p D c V N).charpoly.map (algebraMap ℝ ℂ)).roots.countP
      (fun z : ℂ ↦ 0 < z.re) = 1 ∧
    ∃ (r₁ : ℝ) (v₁ : Fin 3 → ℝ), 0 < r₁ ∧
      (travellingWaveJacobian p D c V N).charpoly.eval r₁ = 0 ∧
      (∀ lam : ℂ, 0 < lam.re →
        ((travellingWaveJacobian p D c V N).map Complex.ofReal - lam • 1).det = 0 →
        lam = (r₁ : ℂ)) ∧
      v₁ ≠ 0 ∧ travellingWaveJacobian p D c V N *ᵥ v₁ = r₁ • v₁ := by
  have hP1 : twCubicP1 p D V N ≤ 0 := by
    rw [twCubicP1_def]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
  have hP0 : twCubicP0 p D c V N < 0 := by
    rw [twCubicP0_def]; exact div_neg_of_neg_of_pos hdet (mul_pos hc hD)
  have hchar := charpoly_travellingWaveJacobian p hD.ne' hc.ne' V N
  obtain ⟨hhyp, ⟨r₁, hr₁_pos, hr₁, huniq, _, _, _⟩, hcnt_neg, hcnt_pos⟩ :=
    cubic_two_neg_one_pos_re_of_P1_nonpos_P0_neg (P2 := twCubicP2 p D c V) hP1 hP0
  have heval_r₁ : (travellingWaveJacobian p D c V N).charpoly.eval r₁ = 0 := by
    rw [hchar]; simpa only [eval_add, eval_mul, eval_pow, eval_X, eval_C] using hr₁
  obtain ⟨v₁, hv₁_ne, hmv₁⟩ := exists_real_eigenvector_of_charpoly_eval_eq_zero heval_r₁
  exact ⟨hP1, hP0,
    fun lam hl ↦ hhyp lam
      ((eval_charpoly_travellingWaveJacobian_complex p hD.ne' hc.ne' V N lam).mp hl),
    hchar ▸ hcnt_neg, hchar ▸ hcnt_pos, r₁, v₁, hr₁_pos, heval_r₁,
    fun lam hre hl ↦ huniq lam hre
      ((eval_charpoly_travellingWaveJacobian_complex p hD.ne' hc.ne' V N lam).mp hl),
    hv₁_ne, hmv₁⟩

private lemma linearIndependent_pair_of_mulVec_eigenvalues {M : Matrix (Fin 3) (Fin 3) ℝ}
    {r₂ r₃ : ℝ} {v₂ v₃ : Fin 3 → ℝ} (hr_ne : r₂ ≠ r₃) (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0)
    (hm₂ : M *ᵥ v₂ = r₂ • v₂) (hm₃ : M *ᵥ v₃ = r₃ • v₃) : LinearIndependent ℝ ![v₂, v₃] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hlin : g 0 • v₂ + g 1 • v₃ = 0 := by simpa [Fin.sum_univ_two] using hg
  have hmul : M *ᵥ (g 0 • v₂ + g 1 • v₃) = 0 := by rw [hlin, Matrix.mulVec_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hm₂, hm₃, smul_smul,
    smul_smul] at hmul
  obtain ⟨j₂, hj₂⟩ := Function.ne_iff.mp hv₂
  have hdiff : (g 0 * (r₂ - r₃)) * v₂ j₂ = 0 := by
    have h1 := congrFun hmul j₂; have h2 := congrFun hlin j₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
    linear_combination h1 - r₃ * h2
  have hg0 : g 0 = 0 := by
    rcases mul_eq_zero.mp hdiff with hprod | hj₂0
    · exact (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hr_ne)
    · exact absurd hj₂0 hj₂
  rw [hg0, zero_smul, zero_add] at hlin
  obtain ⟨j₃, hj₃⟩ := Function.ne_iff.mp hv₃
  have hg1 : g 1 = 0 := by
    have h3 := congrFun hlin j₃; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
    exact (mul_eq_zero.mp h3).resolve_right hj₃
  intro i; fin_cases i <;> assumption

/-- Sign-change criterion for two distinct strictly positive real eigenvalues of
`travellingWaveJacobian`: if `D ≠ 0`, `c ≠ 0`, `0 < twCubicP0 p D c V N`, and there exists `m > 0`
at which the characteristic cubic evaluates strictly negatively, then `travellingWaveJacobian` has
two distinct positive real eigenvalues `0 < r₂ < m < r₃` with linearly independent real
eigenvectors in `Fin 3 → ℝ`. -/
theorem exists_two_distinct_pos_real_eigenvalues_of_eval_neg {p : MorrisLecarParams}
    {D c V N m : ℝ} (hD : D ≠ 0) (hc : c ≠ 0) (hP0 : 0 < twCubicP0 p D c V N) (hm : 0 < m)
    (heval : m ^ 3 + twCubicP2 p D c V * m ^ 2 + twCubicP1 p D V N * m +
      twCubicP0 p D c V N < 0) :
    ∃ (r₂ r₃ : ℝ) (v₂ v₃ : Fin 3 → ℝ), 0 < r₂ ∧ r₂ < m ∧ m < r₃ ∧
      (travellingWaveJacobian p D c V N).charpoly.eval r₂ = 0 ∧
      (travellingWaveJacobian p D c V N).charpoly.eval r₃ = 0 ∧ v₂ ≠ 0 ∧ v₃ ≠ 0 ∧
      travellingWaveJacobian p D c V N *ᵥ v₂ = r₂ • v₂ ∧
      travellingWaveJacobian p D c V N *ᵥ v₃ = r₃ • v₃ ∧ LinearIndependent ℝ ![v₂, v₃] := by
  let P2 := twCubicP2 p D c V
  let P1 := twCubicP1 p D V N
  let P0 := twCubicP0 p D c V N
  let g : ℝ → ℝ := fun x ↦ x ^ 3 + P2 * x ^ 2 + P1 * x + P0
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨r₂, hr₂_mem, hr₂⟩ := intermediate_value_Icc' hm.le hg_cont.continuousOn
    ⟨heval.le, by dsimp [g, P0]; linarith⟩
  have hr₂_pos : 0 < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h0 ↦ by
    rw [← h0] at hr₂; dsimp [g, P0] at hr₂; linarith
  have hr₂_lt : r₂ < m := lt_of_le_of_ne hr₂_mem.2 fun hm' ↦ by rw [hm'] at hr₂; linarith
  let B : ℝ := max (m + 1) (1 + |P2| + |P1| + |P0|)
  have hm_lt_B : m < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hB_ge : 1 + |P2| + |P1| + |P0| ≤ B := le_max_right _ _
  have hB_ge1 : 1 ≤ B := by linarith [abs_nonneg P2, abs_nonneg P1, abs_nonneg P0]
  have hB_sq : B ≤ B ^ 2 := by nlinarith
  have h1_sq : 1 ≤ B ^ 2 := by nlinarith
  have hgB : 0 < g B := by
    have hP2_ge : -|P2| * B ^ 2 ≤ P2 * B ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le.mp (neg_le_abs P2)) (sq_nonneg B)
    have hP1_ge : -|P1| * B ^ 2 ≤ P1 * B := by
      have := mul_le_mul_of_nonneg_right (neg_le.mp (neg_le_abs P1)) (by linarith : 0 ≤ B)
      nlinarith [abs_nonneg P1, hB_sq]
    have hP0_ge : -|P0| * B ^ 2 ≤ P0 := by
      have := neg_le.mp (neg_le_abs P0); nlinarith [abs_nonneg P0, h1_sq]
    have hsum_le : (|P2| + |P1| + |P0|) * B ^ 2 ≤ (B - 1) * B ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
    dsimp [g]; nlinarith
  obtain ⟨r₃, hr₃_mem, hr₃⟩ := intermediate_value_Icc hm_lt_B.le hg_cont.continuousOn
    ⟨heval.le, hgB.le⟩
  have hr₃_gt : m < r₃ := lt_of_le_of_ne hr₃_mem.1 fun hm' ↦ by rw [← hm'] at hr₃; linarith
  have hchar := charpoly_travellingWaveJacobian p hD hc V N
  have heval₂ : (travellingWaveJacobian p D c V N).charpoly.eval r₂ = 0 := by
    rw [hchar]; simpa only [g, P2, P1, P0, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hr₂
  have heval₃ : (travellingWaveJacobian p D c V N).charpoly.eval r₃ = 0 := by
    rw [hchar]; simpa only [g, P2, P1, P0, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hr₃
  obtain ⟨v₂, hv₂_ne, hmv₂⟩ := exists_real_eigenvector_of_charpoly_eval_eq_zero heval₂
  obtain ⟨v₃, hv₃_ne, hmv₃⟩ := exists_real_eigenvector_of_charpoly_eval_eq_zero heval₃
  exact ⟨r₂, r₃, v₂, v₃, hr₂_pos, hr₂_lt, hr₃_gt, heval₂, heval₃, hv₂_ne, hv₃_ne, hmv₂, hmv₃,
    linearIndependent_pair_of_mulVec_eigenvalues (hr₂_lt.trans hr₃_gt).ne hv₂_ne hv₃_ne hmv₂ hmv₃⟩

/-- Specialization of `exists_two_distinct_pos_real_eigenvalues_of_eval_neg` to a linearly stable
single-cell equilibrium `(V, N)` at `0 < D` and `0 < c`. -/
theorem MorrisLecarParams.IsLinearlyStableEquilibrium.exists_two_distinct_pos_real_eigenvalues
    {p : MorrisLecarParams} {D c V N m : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hstab : p.IsLinearlyStableEquilibrium V N) (hm : 0 < m)
    (heval : m ^ 3 + twCubicP2 p D c V * m ^ 2 + twCubicP1 p D V N * m +
      twCubicP0 p D c V N < 0) :
    ∃ (r₂ r₃ : ℝ) (v₂ v₃ : Fin 3 → ℝ), 0 < r₂ ∧ r₂ < m ∧ m < r₃ ∧
      (travellingWaveJacobian p D c V N).charpoly.eval r₂ = 0 ∧
      (travellingWaveJacobian p D c V N).charpoly.eval r₃ = 0 ∧ v₂ ≠ 0 ∧ v₃ ≠ 0 ∧
      travellingWaveJacobian p D c V N *ᵥ v₂ = r₂ • v₂ ∧
      travellingWaveJacobian p D c V N *ᵥ v₃ = r₃ • v₃ ∧ LinearIndependent ℝ ![v₂, v₃] :=
  exists_two_distinct_pos_real_eigenvalues_of_eval_neg hD.ne' hc.ne'
    (by rw [twCubicP0_def]; exact div_pos hstab.det_pos (mul_pos hc hD)) hm heval

end Papers.arxiv_2111_00168
