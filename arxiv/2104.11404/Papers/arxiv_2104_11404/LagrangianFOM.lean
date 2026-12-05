module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Matthew Copeland, Siu Wun Cheung,
   Kevin Huynh, Youngsoo Choi, "Reduced order models for Lagrangian hydrodynamics",
   arXiv:2104.11404, https://arxiv.org/abs/2104.11404, DOI:
   https://doi.org/10.1016/j.cma.2021.114259. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lagrangian Full-Order Model for Compressible Hydrodynamics (`arXiv:2104.11404`, Section 2)

Formalization of Section 2 (`\label{sec:FOM}`, lines 327–551) of Dylan Matthew Copeland,
Siu Wun Cheung, Kevin Huynh, and Youngsoo Choi, *Reduced order models for Lagrangian
hydrodynamics* (`arXiv:2104.11404`), covering the continuous Lagrangian compressible Euler PDE,
finite element spaces and Gram mass matrices, the semidiscrete full-order model and total discrete
energy conservation, midpoint RK2, energy-conserving RK2-average, RK4, and adaptive CFL stepping.

## Main declarations

- **Continuous Euler (`\eqref{eq:euler}`, `\eqref{eq:EOS}`)**: `isotropicStress`,
  `isSymm_isotropicStress_of_isSymm`,
  `isotropicStress_zero_artificial`, `eulerianDiv`,
  `eulerianTensorDiv`, `trace_deformationMatrix_eq_eulerianDiv`,
  `IsContinuousLagrangianEuler`,
  `IsContinuousLagrangianEuler.density_pos`,
  `IsContinuousLagrangianEuler.gamma_gt_one`,
  `IsContinuousLagrangianEuler.isochoric_inviscid_conservation`,
  `exists_isContinuousLagrangianEuler_fin_three`.
- **FEM spaces & mass matrices (Section 2.1)**: `kinematicW1pToLp`,
  `injective_kinematicW1pToLp`, `kinematicMassMatrix`,
  `posDef_kinematicMassMatrix`, `thermodynamicMassMatrix`,
  `posDef_thermodynamicMassMatrix`,
  `exists_posDef_femMassMatrices_fin_two`.
- **Semidiscrete FOM (`\eqref{eq:fom}`–`\eqref{eq:forceOneforceTv}`)**:
  `allOnesVec`, `forceOne`, `forceTv`,
  `combinedForce`, `stateFlattenEquiv`,
  `IsSemidiscreteFOMSol`, `isSemidiscreteFOMSol_iff_mass_mulDeriv`,
  `isSemidiscreteFOMSol_iff_combined`,
  `isSemidiscreteFOMSol_iff_combinedFlat`, `totalDiscreteEnergy`,
  `hasDerivAt_totalDiscreteEnergy_zero`, `totalDiscreteEnergy_const_on`,
  `exists_isSemidiscreteFOMSol_fin_two`.
- **Time integrators & adaptive stepping**
  (`\eqref{eq:midpointRK2}`–`\eqref{eq:adaptive-timestep}`):
  `midpointRK2Tableau`, `midpointRK2Tableau_isExplicit`,
  `midpointRK2Tableau_isNodeConsistent`,
  `midpointRK2Tableau_isOrderOne`, `midpointRK2Tableau_isOrderTwo`,
  `midpointRK2Tableau_explicitStep_eq`, `rk2AvgStage1`,
  `rk2AvgStep`, `rk2AvgRollout`,
  `totalDiscreteEnergy_rk2AvgStep_eq`,
  `totalDiscreteEnergy_rk2AvgRollout_eq`, `rk4Tableau`,
  `rk4Tableau_isExplicit`, `rk4Tableau_isNodeConsistent`,
  `rk4Tableau_isOrderOne`, `rk4Tableau_isOrderTwo`,
  `rk4Tableau_isOrderThree`, `rk4Tableau_explicitStep_eq`,
  `rk4Tableau_explicitStep_eq_rk4Step`, `cflTimestepEstimate`,
  `cflTimestepEstimate_pos`, `adaptiveStepIter`,
  `exists_adaptiveStepIter_terminates`,
  `exists_adaptiveStepIter_const_terminates`, `adaptiveStepNext`,
  `adaptiveStepNext_snd_pos`, `adaptiveStepNext_cfl_bound`.

## Source correspondence

Corresponds to `pap_rev.tex` (`\label{sec:FOM}`, lines 327–551):
- `\eqref{eq:euler}` & `\eqref{eq:EOS}` (lines 331–366): `isotropicStress`, `eulerianDiv`,
  `eulerianTensorDiv`, `IsContinuousLagrangianEuler`, `isochoric_inviscid_conservation`.
- Section 2.1 (lines 368–387): `kinematicW1pToLp`, `injective_kinematicW1pToLp`,
  `kinematicMassMatrix`, `posDef_kinematicMassMatrix`, `thermodynamicMassMatrix`,
  `posDef_thermodynamicMassMatrix`.
- `\eqref{eq:fom}`–`\eqref{eq:forceOneforceTv}` (lines 388–425): `allOnesVec`, `forceOne`,
  `forceTv`, `combinedForce`, `stateFlattenEquiv`, `IsSemidiscreteFOMSol`,
  `isSemidiscreteFOMSol_iff_mass_mulDeriv`, `isSemidiscreteFOMSol_iff_combined`,
  `totalDiscreteEnergy`, `hasDerivAt_totalDiscreteEnergy_zero`, `totalDiscreteEnergy_const_on`.
- `\eqref{eq:midpointRK2}` (lines 440–447): `midpointRK2Tableau`,
  `midpointRK2Tableau_explicitStep_eq`.
- `\eqref{eq:RK2-avg}` (lines 448–494): `rk2AvgStage1`, `rk2AvgStep`, `rk2AvgRollout`,
  `totalDiscreteEnergy_rk2AvgStep_eq`, `totalDiscreteEnergy_rk2AvgRollout_eq`.
- `\eqref{eq:RK4}`–`\eqref{eq:RK4coeff}` (lines 495–510): `rk4Tableau`,
  `rk4Tableau_explicitStep_eq`, `rk4Tableau_explicitStep_eq_rk4Step`.
- `\eqref{eq:adaptive-timestep}` & Steps 1–4 (lines 511–551): `cflTimestepEstimate`,
  `cflTimestepEstimate_pos`, `adaptiveStepIter`, `exists_adaptiveStepIter_terminates`,
  `adaptiveStepNext`, `adaptiveStepNext_snd_pos`, `adaptiveStepNext_cfl_bound`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_11404

open scoped Matrix InnerProductSpace

/-! ### 1. Continuous Lagrangian Compressible Euler Equations and Ideal Gas EOS -/

section ContinuousEuler

open scoped Matrix.Norms.Frobenius

/-- Isotropic stress tensor $\sigma = -p I + \sigma_a$ of a polytropic ideal gas with
$p = (\gamma - 1)\rho e$ and artificial viscosity stress $\sigma_a$. -/
def isotropicStress {d : ℕ} (γ ρ e : ℝ) (σa : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (-CompressibleEuler.polytropicPressure γ ρ e) • (1 : Matrix (Fin d) (Fin d) ℝ) + σa

/-- Definitional unfolding of `isotropicStress`. -/
theorem isotropicStress_def {d : ℕ} (γ ρ e : ℝ) (σa : Matrix (Fin d) (Fin d) ℝ) :
    isotropicStress γ ρ e σa =
      (-CompressibleEuler.polytropicPressure γ ρ e) • (1 : Matrix (Fin d) (Fin d) ℝ) + σa :=
  rfl

@[simp, grind =]
theorem isotropicStress_apply {d : ℕ} (γ ρ e : ℝ) (σa : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    isotropicStress γ ρ e σa i j =
      -(CompressibleEuler.polytropicPressure γ ρ e * (1 : Matrix (Fin d) (Fin d) ℝ) i j) +
        σa i j := by
  simp [isotropicStress_def]

/-- Symmetry of $\sigma_a$ implies symmetry of `isotropicStress γ ρ e σa`. -/
theorem isSymm_isotropicStress_of_isSymm {d : ℕ} (γ ρ e : ℝ) {σa : Matrix (Fin d) (Fin d) ℝ}
    (hσa : σa.IsSymm) : (isotropicStress γ ρ e σa).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [hσa.apply, Matrix.one_apply, eq_comm]

/-- Specialization of `isotropicStress` with vanishing artificial viscosity $\sigma_a = 0$. -/
@[simp, grind =]
theorem isotropicStress_zero_artificial {d : ℕ} (γ ρ e : ℝ) :
    isotropicStress γ ρ e (0 : Matrix (Fin d) (Fin d) ℝ) =
      (-CompressibleEuler.polytropicPressure γ ρ e) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [isotropicStress_def, add_zero]

/-- Eulerian spatial divergence $\nabla_y \cdot u(y) = \sum_{i=1}^d \partial_{y_i} u_i(y)$ via
Fréchet derivatives on $\mathbb{R}^d$. -/
def eulerianDiv {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ u y (EuclideanSpace.single i 1)).ofLp i

/-- Definitional unfolding of `eulerianDiv`. -/
theorem eulerianDiv_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    eulerianDiv u y = ∑ i : Fin d, (fderiv ℝ u y (EuclideanSpace.single i 1)).ofLp i :=
  rfl

/-- The trace of `Matrix.deformationMatrix u y` equals `eulerianDiv u y`. -/
theorem trace_deformationMatrix_eq_eulerianDiv {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    (Matrix.deformationMatrix u y).trace = eulerianDiv u y := by
  rw [Matrix.trace, eulerianDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i)
    (Matrix.deformationMatrix_mulVec u y (EuclideanSpace.single i (1 : ℝ)))
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.single_apply] using hmul

/-- Eulerian row-wise divergence $(\nabla_y \cdot \sigma(y))_i =
\sum_{j=1}^d \partial_{y_j} \sigma_{ij}(y)$ of a stress tensor field $\sigma$ on $\mathbb{R}^d$. -/
def eulerianTensorDiv {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    ∑ j : Fin d, fderiv ℝ (fun z ↦ σ z i j) y (EuclideanSpace.single j 1)

/-- Definitional unfolding of `eulerianTensorDiv`. -/
theorem eulerianTensorDiv_def {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    eulerianTensorDiv σ y = WithLp.toLp 2 fun i : Fin d ↦
      ∑ j : Fin d, fderiv ℝ (fun z ↦ σ z i j) y (EuclideanSpace.single j 1) :=
  rfl

@[simp, grind =]
theorem eulerianTensorDiv_apply {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (eulerianTensorDiv σ y).ofLp i =
      ∑ j : Fin d, fderiv ℝ (fun z ↦ σ z i j) y (EuclideanSpace.single j 1) :=
  rfl

section EulerPDE

variable {d : ℕ} (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) (tf γ : ℝ)
  (x v v_eul : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
  (ρ e : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
  (σ_eul σa : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
  (n : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
  (g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)

/-- Continuous Lagrangian compressible Euler PDE system on initial domain $\Omega_0 \subseteq
\mathbb{R}^d$ and time interval $[0, t_f]$ for a polytropic ideal gas with $\gamma > 1$, linking
Eulerian and Lagrangian velocities via `Continuum.timeLagrangianField` and enforcing the
unit-normal boundary condition $\langle v_{\mathrm{eul}}, n \rangle = g$ on $\partial\Omega(t)$. -/
def IsContinuousLagrangianEuler : Prop :=
  1 < γ ∧
    Continuum.timeLagrangianField v_eul x = v ∧
    (∀ X ∈ Ω₀, x X 0 = X) ∧
    (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, 0 < ρ X t) ∧
    (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
      σ_eul (x X t) t = isotropicStress γ (ρ X t) (e X t) (σa X t)) ∧
    (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, HasDerivAt (x X) (v X t) t) ∧
    (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, DifferentiableAt ℝ (fun y ↦ v_eul y t) (x X t)) ∧
    (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, ∀ i j : Fin d,
      DifferentiableAt ℝ (fun y ↦ σ_eul y t i j) (x X t)) ∧
    (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
      ∃ dv : EuclideanSpace ℝ (Fin d), HasDerivAt (v X) dv t ∧
        ρ X t • dv = eulerianTensorDiv (fun y ↦ σ_eul y t) (x X t)) ∧
    (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
      ∃ dρ : ℝ, HasDerivAt (ρ X) dρ t ∧
        dρ / ρ X t = -eulerianDiv (fun y ↦ v_eul y t) (x X t)) ∧
    (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
      ∃ de : ℝ, HasDerivAt (e X) de t ∧
        ρ X t * de =
          ⟪σ_eul (x X t) t, Matrix.deformationMatrix (fun y ↦ v_eul y t) (x X t)⟫_ℝ) ∧
    (∀ t ∈ Set.Icc 0 tf, ∀ y ∈ frontier ((fun X ↦ x X t) '' Ω₀),
      ‖n y t‖ = 1 ∧ ⟪v_eul y t, n y t⟫_ℝ = g y t)

/-- Definitional unfolding of `IsContinuousLagrangianEuler`. -/
theorem isContinuousLagrangianEuler_def :
    IsContinuousLagrangianEuler Ω₀ tf γ x v v_eul ρ e σ_eul σa n g =
      (1 < γ ∧ Continuum.timeLagrangianField v_eul x = v ∧ (∀ X ∈ Ω₀, x X 0 = X) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, 0 < ρ X t) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
          σ_eul (x X t) t = isotropicStress γ (ρ X t) (e X t) (σa X t)) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, HasDerivAt (x X) (v X t) t) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, DifferentiableAt ℝ (fun y ↦ v_eul y t) (x X t)) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, ∀ i j : Fin d,
          DifferentiableAt ℝ (fun y ↦ σ_eul y t i j) (x X t)) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
          ∃ dv : EuclideanSpace ℝ (Fin d), HasDerivAt (v X) dv t ∧
            ρ X t • dv = eulerianTensorDiv (fun y ↦ σ_eul y t) (x X t)) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
          ∃ dρ : ℝ, HasDerivAt (ρ X) dρ t ∧
            dρ / ρ X t = -eulerianDiv (fun y ↦ v_eul y t) (x X t)) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
          ∃ de : ℝ, HasDerivAt (e X) de t ∧
            ρ X t * de =
              ⟪σ_eul (x X t) t, Matrix.deformationMatrix (fun y ↦ v_eul y t) (x X t)⟫_ℝ) ∧
        (∀ t ∈ Set.Icc 0 tf, ∀ y ∈ frontier ((fun X ↦ x X t) '' Ω₀),
          ‖n y t‖ = 1 ∧ ⟪v_eul y t, n y t⟫_ℝ = g y t)) :=
  rfl

/-- Equivalence unfolding of `IsContinuousLagrangianEuler`. -/
theorem isContinuousLagrangianEuler_iff :
    IsContinuousLagrangianEuler Ω₀ tf γ x v v_eul ρ e σ_eul σa n g ↔
      (1 < γ ∧ Continuum.timeLagrangianField v_eul x = v ∧ (∀ X ∈ Ω₀, x X 0 = X) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, 0 < ρ X t) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
          σ_eul (x X t) t = isotropicStress γ (ρ X t) (e X t) (σa X t)) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, HasDerivAt (x X) (v X t) t) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, DifferentiableAt ℝ (fun y ↦ v_eul y t) (x X t)) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf, ∀ i j : Fin d,
          DifferentiableAt ℝ (fun y ↦ σ_eul y t i j) (x X t)) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
          ∃ dv : EuclideanSpace ℝ (Fin d), HasDerivAt (v X) dv t ∧
            ρ X t • dv = eulerianTensorDiv (fun y ↦ σ_eul y t) (x X t)) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
          ∃ dρ : ℝ, HasDerivAt (ρ X) dρ t ∧
            dρ / ρ X t = -eulerianDiv (fun y ↦ v_eul y t) (x X t)) ∧
        (∀ X ∈ Ω₀, ∀ t ∈ Set.Icc 0 tf,
          ∃ de : ℝ, HasDerivAt (e X) de t ∧
            ρ X t * de =
              ⟪σ_eul (x X t) t, Matrix.deformationMatrix (fun y ↦ v_eul y t) (x X t)⟫_ℝ) ∧
        (∀ t ∈ Set.Icc 0 tf, ∀ y ∈ frontier ((fun X ↦ x X t) '' Ω₀),
          ‖n y t‖ = 1 ∧ ⟪v_eul y t, n y t⟫_ℝ = g y t)) :=
  Iff.rfl

variable {Ω₀ tf γ x v v_eul ρ e σ_eul σa n g}

/-- Strict positivity of density along any trajectory in `Ω₀ × [0, tf]`. -/
theorem IsContinuousLagrangianEuler.density_pos
    (h : IsContinuousLagrangianEuler Ω₀ tf γ x v v_eul ρ e σ_eul σa n g)
    {X : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hX : X ∈ Ω₀) (ht : t ∈ Set.Icc 0 tf) :
    0 < ρ X t :=
  h.2.2.2.1 X hX t ht

/-- The adiabatic index of a continuous Lagrangian Euler solution satisfies `1 < γ`. -/
theorem IsContinuousLagrangianEuler.gamma_gt_one
    (h : IsContinuousLagrangianEuler Ω₀ tf γ x v v_eul ρ e σ_eul σa n g) : 1 < γ :=
  h.1

/-- In an isochoric flow ($\nabla_y \cdot v_{\mathrm{eul}} = 0$), `HasDerivAt (ρ X) 0 t`. -/
theorem IsContinuousLagrangianEuler.hasDerivAt_density_zero_of_div_eq_zero
    (h : IsContinuousLagrangianEuler Ω₀ tf γ x v v_eul ρ e σ_eul σa n g)
    {X : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hX : X ∈ Ω₀) (ht : t ∈ Set.Icc 0 tf)
    (hdiv : eulerianDiv (fun y ↦ v_eul y t) (x X t) = 0) : HasDerivAt (ρ X) 0 t := by
  obtain ⟨dρ, hdρ, hmass⟩ := h.2.2.2.2.2.2.2.2.2.1 X hX t ht
  rw [hdiv, neg_zero, div_eq_zero_iff] at hmass
  exact hmass.resolve_right (h.density_pos hX ht).ne' ▸ hdρ

/-- In an inviscid ($\sigma_a = 0$) isochoric ($\nabla_y \cdot v_{\mathrm{eul}} = 0$) flow,
`HasDerivAt (e X) 0 t`. -/
theorem IsContinuousLagrangianEuler.hasDerivAt_energy_zero_of_inviscid_isochoric
    (h : IsContinuousLagrangianEuler Ω₀ tf γ x v v_eul ρ e σ_eul σa n g)
    {X : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hX : X ∈ Ω₀) (ht : t ∈ Set.Icc 0 tf)
    (hσa : σa X t = 0) (hdiv : eulerianDiv (fun y ↦ v_eul y t) (x X t) = 0) :
    HasDerivAt (e X) 0 t := by
  obtain ⟨de, hde, hener⟩ := h.2.2.2.2.2.2.2.2.2.2.1 X hX t ht
  have heos := h.2.2.2.2.1 X hX t ht
  rw [hσa, isotropicStress_zero_artificial] at heos
  rw [heos, Matrix.frobenius_real_inner_eq_sum_mul] at hener
  have hcontr :
      (∑ i : Fin d, ∑ j : Fin d,
        ((-CompressibleEuler.polytropicPressure γ (ρ X t) (e X t)) •
          (1 : Matrix (Fin d) (Fin d) ℝ)) i j *
          Matrix.deformationMatrix (fun y ↦ v_eul y t) (x X t) i j) =
        (-CompressibleEuler.polytropicPressure γ (ρ X t) (e X t)) *
          (Matrix.deformationMatrix (fun y ↦ v_eul y t) (x X t)).trace := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
    simp
  rw [hcontr, trace_deformationMatrix_eq_eulerianDiv, hdiv, mul_zero, mul_eq_zero] at hener
  exact hener.resolve_left (h.density_pos hX ht).ne' ▸ hde

/-- In an inviscid isochoric flow ($\sigma_a = 0$ and $\nabla_y \cdot v_{\mathrm{eul}} = 0$), both
density and specific internal energy have zero material time derivative. -/
theorem IsContinuousLagrangianEuler.isochoric_inviscid_conservation
    (h : IsContinuousLagrangianEuler Ω₀ tf γ x v v_eul ρ e σ_eul σa n g)
    {X : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hX : X ∈ Ω₀) (ht : t ∈ Set.Icc 0 tf)
    (hσa : σa X t = 0) (hdiv : eulerianDiv (fun y ↦ v_eul y t) (x X t) = 0) :
    HasDerivAt (ρ X) 0 t ∧ HasDerivAt (e X) 0 t :=
  ⟨h.hasDerivAt_density_zero_of_div_eq_zero hX ht hdiv,
    h.hasDerivAt_energy_zero_of_inviscid_isochoric hX ht hσa hdiv⟩

end EulerPDE

/-- Non-vacuity witness on $\mathbb{R}^3$: a uniformly translating ideal gas on $B(t v_0, 1)$
with $\gamma = 5 / 3$, $v_0 = (1, 0, 0)$, $\rho = 2$, and $e = 3$ solves
`IsContinuousLagrangianEuler`. -/
theorem exists_isContinuousLagrangianEuler_fin_three :
    ∃ (Ω₀ : Set (EuclideanSpace ℝ (Fin 3))) (tf γ : ℝ)
      (x v v_eul : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
      (ρ e : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
      (σ_eul σa : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (n : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
      (g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ),
      IsContinuousLagrangianEuler Ω₀ tf γ x v v_eul ρ e σ_eul σa n g ∧
        (∃ X ∈ Ω₀, v X 1 ≠ 0) := by
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let x : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun X t ↦ X + t • v₀
  let v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ v₀
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 2
  let e : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ 3
  let σ_eul : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun _ _ ↦ (-CompressibleEuler.polytropicPressure (5 / 3) 2 3) • 1
  let σa : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ 0
  let n : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun y t ↦ y - t • v₀
  let g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun y t ↦ ⟪v₀, y - t • v₀⟫_ℝ
  refine ⟨Ω₀, 1, 5 / 3, x, v, v, ρ, e, σ_eul, σa, n, g, ?_, 0, by simp [Ω₀], ?_⟩
  · refine ⟨by norm_num, ?_, fun X _ ↦ by simp [x], fun _ _ _ _ ↦ by norm_num, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · ext X t; rw [Continuum.timeLagrangianField_apply]
    · intro X _ t _; exact (isotropicStress_zero_artificial (5 / 3) 2 3).symm
    · intro X _ t _
      simpa [x, v] using (hasDerivAt_const t X).fun_add ((hasDerivAt_id t).smul_const v₀)
    · exact fun _ _ _ _ ↦ differentiableAt_const v₀
    · exact fun _ _ _ _ _ _ ↦ differentiableAt_const _
    · intro X _ t _
      refine ⟨0, hasDerivAt_const t v₀, ?_⟩
      simp only [smul_zero, eulerianTensorDiv_def]
      ext i; simp [σ_eul]
    · intro X _ t _
      refine ⟨0, hasDerivAt_const t (2 : ℝ), ?_⟩
      simp [eulerianDiv_def, v]
    · intro X _ t _
      refine ⟨0, hasDerivAt_const t (3 : ℝ), ?_⟩
      have hdm : Matrix.deformationMatrix (fun y ↦ v y t) (x X t) = 0 :=
        Matrix.deformationMatrix_eq_of_hasFDerivAt
          (by simpa [v] using hasFDerivAt_const v₀ (x X t))
      rw [hdm, inner_zero_right, mul_zero]
    · intro t _ y hy
      have him : ((fun X ↦ X + t • v₀) '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
          Metric.ball (t • v₀) 1 := by
        ext z
        simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm]
        exact ⟨fun ⟨X, hX, hXz⟩ ↦ by rw [← hXz]; simpa using hX,
          fun hz ↦ ⟨z - t • v₀, by simpa using hz, sub_add_cancel z (t • v₀)⟩⟩
      change y ∈ frontier ((fun X ↦ X + t • v₀) '' Metric.ball 0 1) at hy
      rw [him, frontier_ball (t • v₀) one_ne_zero, Metric.mem_sphere, dist_eq_norm] at hy
      exact ⟨hy, rfl⟩
  · intro h0
    have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp 0) h0
    norm_num [v, v₀, PiLp.single_apply] at h00

end ContinuousEuler

/-! ### 2. Finite Element Function Spaces and Gram Mass Matrices -/

section FiniteElementSpaces

/-- Linear embedding of $[H^1(\Omega_0)]^d$ (`Fin d → TauCeti.W1p volume Ω₀ 2`) into
$[L_2(\Omega_0)]^d$ (`PiLp 2`) via `TauCeti.W1p.valueL`. -/
def kinematicW1pToLp (d : ℕ) (Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    (Fin d → TauCeti.W1p MeasureTheory.volume Ω₀ 2) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin d ↦
        MeasureTheory.Lp ℝ 2
          (MeasureTheory.volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))) where
  toFun u := WithLp.toLp 2 (fun k : Fin d ↦ TauCeti.W1p.valueL (u k))
  map_add' u v := by ext k; simp [map_add]
  map_smul' c u := by ext k; simp [map_smul]

@[simp, grind =]
theorem kinematicW1pToLp_apply (d : ℕ)
    (Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (u : Fin d → TauCeti.W1p MeasureTheory.volume Ω₀ 2) (k : Fin d) :
    (kinematicW1pToLp d Ω₀ u) k = TauCeti.W1p.value (u k) :=
  TauCeti.W1p.valueL_apply (u k)

/-- `kinematicW1pToLp` is injective, proved via `TauCeti.W1p.coe_ae_eq_zero_of_value_ae_eq_zero`. -/
theorem injective_kinematicW1pToLp (d : ℕ)
    (Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    Function.Injective (kinematicW1pToLp d Ω₀) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  funext k
  have hk_val : TauCeti.W1p.value (u k) = 0 := by
    have hk := congrArg (fun z ↦ z k) hu
    simpa [kinematicW1pToLp_apply] using hk
  have hk_ae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value (u k) x = 0 :=
    hk_val ▸ MeasureTheory.Lp.coeFn_zero ℝ 2 _
  have hjet := TauCeti.W1p.coe_ae_eq_zero_of_value_ae_eq_zero (le_refl Ω₀) hk_ae
  apply Subtype.ext
  simp only [Pi.zero_apply, ZeroMemClass.coe_zero]
  apply MeasureTheory.Lp.ext
  filter_upwards [hjet, MeasureTheory.Lp.coeFn_zero
    (TauCeti.Sobolev1Jet (EuclideanSpace ℝ (Fin d))) 2
    (MeasureTheory.volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))] with x hx hz
  rw [hx, hz, Pi.zero_apply]

section MassMatrices

variable {d N_V N_E : ℕ} (Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
  (Φ_V : Fin N_V → (Fin d → TauCeti.W1p MeasureTheory.volume Ω₀ 2))
  (Φ_E : Fin N_E → MeasureTheory.Lp ℝ 2
    (MeasureTheory.volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))))

/-- Kinematic finite element Gram mass matrix associated with `Φ_V`. -/
def kinematicMassMatrix : Matrix (Fin N_V) (Fin N_V) ℝ :=
  Matrix.gramMass (kinematicW1pToLp d Ω₀) Φ_V

/-- Definitional unfolding of `kinematicMassMatrix`. -/
theorem kinematicMassMatrix_def :
    kinematicMassMatrix Ω₀ Φ_V = Matrix.gramMass (kinematicW1pToLp d Ω₀) Φ_V :=
  rfl

@[simp, grind =]
theorem kinematicMassMatrix_apply (i j : Fin N_V) :
    kinematicMassMatrix Ω₀ Φ_V i j =
      ⟪kinematicW1pToLp d Ω₀ (Φ_V j), kinematicW1pToLp d Ω₀ (Φ_V i)⟫_ℝ :=
  rfl

/-- Symmetry of `kinematicMassMatrix`. -/
theorem isSymm_kinematicMassMatrix : (kinematicMassMatrix Ω₀ Φ_V).IsSymm :=
  Matrix.isSymm_gramMass (kinematicW1pToLp d Ω₀) Φ_V

/-- Positive semidefiniteness of `kinematicMassMatrix`. -/
theorem posSemidef_kinematicMassMatrix : (kinematicMassMatrix Ω₀ Φ_V).PosSemidef :=
  Matrix.posSemidef_gramMass (kinematicW1pToLp d Ω₀) Φ_V

/-- Positive definiteness of `kinematicMassMatrix` for linearly independent `Φ_V`. -/
theorem posDef_kinematicMassMatrix {Φ_V : Fin N_V → (Fin d → TauCeti.W1p MeasureTheory.volume Ω₀ 2)}
    (hli : LinearIndependent ℝ Φ_V) : (kinematicMassMatrix Ω₀ Φ_V).PosDef :=
  Matrix.posDef_gramMass hli fun _ _ hab ↦ Subtype.ext (injective_kinematicW1pToLp d Ω₀ hab)

/-- Thermodynamic finite element Gram mass matrix associated with `Φ_E`. -/
def thermodynamicMassMatrix : Matrix (Fin N_E) (Fin N_E) ℝ :=
  Matrix.gramMass LinearMap.id Φ_E

/-- Definitional unfolding of `thermodynamicMassMatrix`. -/
theorem thermodynamicMassMatrix_def :
    thermodynamicMassMatrix Ω₀ Φ_E = Matrix.gramMass LinearMap.id Φ_E :=
  rfl

@[simp, grind =]
theorem thermodynamicMassMatrix_apply (i j : Fin N_E) :
    thermodynamicMassMatrix Ω₀ Φ_E i j = ⟪Φ_E j, Φ_E i⟫_ℝ :=
  rfl

/-- Symmetry of `thermodynamicMassMatrix`. -/
theorem isSymm_thermodynamicMassMatrix : (thermodynamicMassMatrix Ω₀ Φ_E).IsSymm :=
  Matrix.isSymm_gramMass LinearMap.id Φ_E

/-- Positive semidefiniteness of `thermodynamicMassMatrix`. -/
theorem posSemidef_thermodynamicMassMatrix : (thermodynamicMassMatrix Ω₀ Φ_E).PosSemidef :=
  Matrix.posSemidef_gramMass LinearMap.id Φ_E

/-- Positive definiteness of `thermodynamicMassMatrix` for linearly independent `Φ_E`. -/
theorem posDef_thermodynamicMassMatrix
    {Φ_E : Fin N_E → MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin d))))}
    (hli : LinearIndependent ℝ Φ_E) :
    (thermodynamicMassMatrix Ω₀ Φ_E).PosDef :=
  Matrix.posDef_gramMass hli fun _ _ hab ↦ Subtype.ext hab

end MassMatrices

/-- Non-vacuity witness on the 2D unit ball `Ω₀`: explicit linearly independent Sobolev and `L^2`
basis families yield positive definite `kinematicMassMatrix` and `thermodynamicMassMatrix`. -/
theorem exists_posDef_femMassMatrices_fin_two :
    ∃ (Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
      (Φ_V : Fin 2 → (Fin 2 → TauCeti.W1p MeasureTheory.volume Ω₀ 2))
      (Φ_E : Fin 1 → MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))))),
      (kinematicMassMatrix Ω₀ Φ_V).PosDef ∧ (thermodynamicMassMatrix Ω₀ Φ_E).PosDef := by
  let Ω₀ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simpa [Ω₀] using MeasureTheory.measure_ball_lt_top⟩
  have hvol_pos : 0 < MeasureTheory.volume (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.isOpen_ball.measure_pos MeasureTheory.volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hconst_ne : MeasureTheory.Lp.const 2
      (MeasureTheory.volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ) ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    have hnorm_eq := MeasureTheory.Lp.norm_const' (p := (2 : ENNReal))
      (μ := MeasureTheory.volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))))
      (c := (1 : ℝ)) (by norm_num) (by norm_num)
    have hreal_pos : 0 < (MeasureTheory.volume (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))).toReal :=
      ENNReal.toReal_pos (by simpa [Ω₀] using hvol_pos.ne')
        (by simpa [Ω₀] using MeasureTheory.measure_ball_lt_top.ne)
    have hpos :
        0 < ‖(1 : ℝ)‖ * (MeasureTheory.volume.restrict
          (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))).real Set.univ ^ (1 / (2 : ENNReal).toReal) := by
      simpa [MeasureTheory.measureReal_def] using Real.rpow_pos_of_pos hreal_pos _
    exact hpos.ne' (hnorm_eq.symm.trans (hnorm.trans norm_zero))
  have hw_ne : (TauCeti.W1p.const 1 : TauCeti.W1p MeasureTheory.volume Ω₀ 2) ≠ 0 := by
    intro h0
    have hval := congrArg TauCeti.W1p.value h0
    rw [TauCeti.W1p.value_const,
      ← TauCeti.W1p.valueL_apply (0 : TauCeti.W1p MeasureTheory.volume Ω₀ 2), map_zero] at hval
    exact hconst_ne hval
  let Φ_V : Fin 2 → (Fin 2 → TauCeti.W1p MeasureTheory.volume Ω₀ 2) :=
    fun i k ↦ if k = i then TauCeti.W1p.const 1 else 0
  let Φ_E : Fin 1 → MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.restrict (Ω₀ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun _ ↦ MeasureTheory.Lp.const 2 _ 1
  have hliV : LinearIndependent ℝ Φ_V := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc i
    have hsum : (∑ j : Fin 2, c j • Φ_V j) i = c i • TauCeti.W1p.const 1 := by
      fin_cases i <;> simp [Φ_V]
    rw [hsum, Pi.zero_apply, smul_eq_zero] at hi
    exact hi.resolve_right hw_ne
  have hliE : LinearIndependent ℝ Φ_E := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    simp only [Fin.sum_univ_one, smul_eq_zero] at hc
    exact hc.resolve_right hconst_ne
  exact ⟨Ω₀, Φ_V, Φ_E, posDef_kinematicMassMatrix Ω₀ hliV, posDef_thermodynamicMassMatrix Ω₀ hliE⟩

end FiniteElementSpaces

/-! ### 3. Semidiscrete Lagrangian Full-Order Model and Energy Conservation -/

section SemidiscreteFOM

/-- The constant vector of ones $\mathbf{1} \in \mathbb{R}^n$. -/
def allOnesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `allOnesVec`. -/
theorem allOnesVec_def (n : ℕ) : allOnesVec n = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem allOnesVec_apply (n : ℕ) (i : Fin n) : allOnesVec n i = 1 := rfl

section FOMDefs

variable {N_V N_E : ℕ}
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)

/-- Semidiscrete momentum force vector $\mathsf{F}^{\mathfrak{1}}(v, e, x) = F(v, e, x) \cdot
\mathbf{1} \in \mathbb{R}^{N_{\mathcal{V}}}$. -/
def forceOne (v : Fin N_V → ℝ) (e : Fin N_E → ℝ) (x : Fin N_V → ℝ) : Fin N_V → ℝ :=
  (F v e x) *ᵥ allOnesVec N_E

/-- Definitional unfolding of `forceOne`. -/
theorem forceOne_def : forceOne F = fun v e x ↦ (F v e x) *ᵥ allOnesVec N_E := rfl

@[simp, grind =]
theorem forceOne_apply (v : Fin N_V → ℝ) (e : Fin N_E → ℝ) (x : Fin N_V → ℝ) :
    forceOne F v e x = (F v e x) *ᵥ allOnesVec N_E :=
  rfl

/-- Semidiscrete energy force vector $\mathsf{F}^{tv}(v, e, x) = F(v, e, x)^T \cdot v \in
\mathbb{R}^{N_{\mathcal{E}}}$. -/
def forceTv (v : Fin N_V → ℝ) (e : Fin N_E → ℝ) (x : Fin N_V → ℝ) : Fin N_E → ℝ :=
  (F v e x)ᵀ *ᵥ v

/-- Definitional unfolding of `forceTv`. -/
theorem forceTv_def : forceTv F = fun v e x ↦ (F v e x)ᵀ *ᵥ v := rfl

@[simp, grind =]
theorem forceTv_apply (v : Fin N_V → ℝ) (e : Fin N_E → ℝ) (x : Fin N_V → ℝ) :
    forceTv F v e x = (F v e x)ᵀ *ᵥ v :=
  rfl

/-- Combined semidiscrete FOM vector field
$\mathsf{F}(v, e, x) = (-M_{\mathcal{V}}^{-1} \mathsf{F}^{\mathfrak{1}},
M_{\mathcal{E}}^{-1} \mathsf{F}^{tv}, v)$. -/
def combinedForce (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ) :=
  (-(M_V⁻¹ *ᵥ forceOne F w.1 w.2.1 w.2.2), M_E⁻¹ *ᵥ forceTv F w.1 w.2.1 w.2.2, w.1)

/-- Definitional unfolding of `combinedForce`. -/
theorem combinedForce_def :
    combinedForce M_V M_E F = fun w ↦
      (-(M_V⁻¹ *ᵥ forceOne F w.1 w.2.1 w.2.2), M_E⁻¹ *ᵥ forceTv F w.1 w.2.1 w.2.2, w.1) :=
  rfl

@[simp, grind =]
theorem combinedForce_apply (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    combinedForce M_V M_E F w =
      (-(M_V⁻¹ *ᵥ (F w.1 w.2.1 w.2.2 *ᵥ allOnesVec N_E)),
        M_E⁻¹ *ᵥ ((F w.1 w.2.1 w.2.2)ᵀ *ᵥ w.1), w.1) :=
  rfl

end FOMDefs

/-- Linear isomorphism flattening hydrodynamic state triples $(v, e, x)$ into
$\mathbb{R}^{2 N_{\mathcal{V}} + N_{\mathcal{E}}}$. -/
def stateFlattenEquiv (N_V N_E : ℕ) :
    ((Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) ≃ₗ[ℝ] (Fin (2 * N_V + N_E) → ℝ) where
  toFun w := Fin.append w.1 (Fin.append w.2.1 w.2.2) ∘ Fin.cast (by omega)
  invFun u :=
    let u' : Fin (N_V + (N_E + N_V)) → ℝ := u ∘ Fin.cast (by omega)
    (fun i ↦ u' (Fin.castAdd (N_E + N_V) i),
     fun j ↦ u' (Fin.natAdd N_V (Fin.castAdd N_V j)),
     fun k ↦ u' (Fin.natAdd N_V (Fin.natAdd N_E k)))
  left_inv w := by
    rcases w with ⟨v, e, x⟩
    ext i <;> simp
  right_inv u := by
    ext k
    simp only [Function.comp_apply]
    by_cases h1 : k.1 < N_V
    · have hk : k.cast (show 2 * N_V + N_E = N_V + (N_E + N_V) by omega) =
          Fin.castAdd (N_E + N_V) ⟨k.1, h1⟩ := rfl
      rw [hk, Fin.append_left]
      exact congrArg u (Fin.ext rfl)
    · by_cases h2 : k.1 < N_V + N_E
      · have hk : k.cast (show 2 * N_V + N_E = N_V + (N_E + N_V) by omega) =
            Fin.natAdd N_V (Fin.castAdd N_V ⟨k.1 - N_V, by omega⟩) :=
          Fin.ext (by simp; omega)
        rw [hk, Fin.append_right, Fin.append_left]
        exact congrArg u (Fin.ext (by simp; omega))
      · have hk : k.cast (show 2 * N_V + N_E = N_V + (N_E + N_V) by omega) =
            Fin.natAdd N_V (Fin.natAdd N_E ⟨k.1 - (N_V + N_E), by omega⟩) :=
          Fin.ext (by simp; omega)
        rw [hk, Fin.append_right, Fin.append_right]
        exact congrArg u (Fin.ext (by simp; omega))
  map_add' w₁ w₂ := by
    ext k
    simp only [Function.comp_apply, Pi.add_apply]
    refine Fin.addCases (fun i ↦ by simp)
      (Fin.addCases (fun j ↦ by simp) (fun l ↦ by simp)) (k.cast (by omega))
  map_smul' c w := by
    ext k
    simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply]
    refine Fin.addCases (fun i ↦ by simp)
      (Fin.addCases (fun j ↦ by simp) (fun l ↦ by simp)) (k.cast (by omega))

@[simp, grind =]
theorem stateFlattenEquiv_apply_fst (N_V N_E : ℕ)
    (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) (i : Fin N_V) :
    stateFlattenEquiv N_V N_E w ⟨i.1, by omega⟩ = w.1 i := by
  change Fin.append w.1 (Fin.append w.2.1 w.2.2) ⟨i.1, by omega⟩ = w.1 i
  rw [show (⟨i.1, by omega⟩ : Fin (N_V + (N_E + N_V))) = Fin.castAdd (N_E + N_V) i from rfl,
    Fin.append_left]

@[simp, grind =]
theorem stateFlattenEquiv_apply_snd (N_V N_E : ℕ)
    (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) (j : Fin N_E) :
    stateFlattenEquiv N_V N_E w ⟨N_V + j.1, by omega⟩ = w.2.1 j := by
  change Fin.append w.1 (Fin.append w.2.1 w.2.2) ⟨N_V + j.1, by omega⟩ = w.2.1 j
  rw [show (⟨N_V + j.1, by omega⟩ : Fin (N_V + (N_E + N_V))) =
      Fin.natAdd N_V (Fin.castAdd N_V j) from rfl,
    Fin.append_right, Fin.append_left]

@[simp, grind =]
theorem stateFlattenEquiv_apply_thd (N_V N_E : ℕ)
    (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) (k : Fin N_V) :
    stateFlattenEquiv N_V N_E w ⟨N_V + N_E + k.1, by omega⟩ = w.2.2 k := by
  change Fin.append w.1 (Fin.append w.2.1 w.2.2) ⟨N_V + N_E + k.1, by omega⟩ = w.2.2 k
  rw [show (⟨N_V + N_E + k.1, by omega⟩ : Fin (N_V + (N_E + N_V))) =
      Fin.natAdd N_V (Fin.natAdd N_E k) from Fin.ext (by simp [Fin.val_natAdd, add_assoc]),
    Fin.append_right, Fin.append_right]

@[simp, grind =]
theorem stateFlattenEquiv_symm_apply (N_V N_E : ℕ) (u : Fin (2 * N_V + N_E) → ℝ) :
    (stateFlattenEquiv N_V N_E).symm u =
      (fun i ↦ u ⟨i.1, by omega⟩, fun j ↦ u ⟨N_V + j.1, by omega⟩,
        fun k ↦ u ⟨N_V + N_E + k.1, by omega⟩) :=
  Prod.ext rfl (Prod.ext rfl (funext fun k ↦ congrArg u (Fin.ext (by simp [add_assoc]))))

private theorem mulVec_inv_mulVec_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (y : Fin n → ℝ) : M *ᵥ (M⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    Matrix.one_mulVec]

private theorem inv_mulVec_mulVec_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (y : Fin n → ℝ) : M⁻¹ *ᵥ (M *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    Matrix.one_mulVec]

section FOMSol

variable {N_V N_E : ℕ}
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
  (v : ℝ → (Fin N_V → ℝ)) (e : ℝ → (Fin N_E → ℝ)) (x : ℝ → (Fin N_V → ℝ)) (s : Set ℝ)

/-- Predicate asserting that `(v, e, x)` solves the semidiscrete Lagrangian FOM ODE system
$v' = -M_{\mathcal{V}}^{-1} \mathsf{F}^{\mathfrak{1}}$,
$e' = M_{\mathcal{E}}^{-1} \mathsf{F}^{tv}$, $x' = v$ on $s \subseteq \mathbb{R}$. -/
def IsSemidiscreteFOMSol : Prop :=
  ∀ t ∈ s,
    HasDerivAt v (-(M_V⁻¹ *ᵥ forceOne F (v t) (e t) (x t))) t ∧
      HasDerivAt e (M_E⁻¹ *ᵥ forceTv F (v t) (e t) (x t)) t ∧
      HasDerivAt x (v t) t

/-- Definitional unfolding of `IsSemidiscreteFOMSol`. -/
theorem isSemidiscreteFOMSol_def :
    IsSemidiscreteFOMSol M_V M_E F v e x s =
      ∀ t ∈ s,
        HasDerivAt v (-(M_V⁻¹ *ᵥ forceOne F (v t) (e t) (x t))) t ∧
          HasDerivAt e (M_E⁻¹ *ᵥ forceTv F (v t) (e t) (x t)) t ∧
          HasDerivAt x (v t) t :=
  rfl

/-- Equivalence unfolding of `IsSemidiscreteFOMSol`. -/
theorem isSemidiscreteFOMSol_iff :
    IsSemidiscreteFOMSol M_V M_E F v e x s ↔
      ∀ t ∈ s,
        HasDerivAt v (-(M_V⁻¹ *ᵥ forceOne F (v t) (e t) (x t))) t ∧
          HasDerivAt e (M_E⁻¹ *ᵥ forceTv F (v t) (e t) (x t)) t ∧
          HasDerivAt x (v t) t :=
  Iff.rfl

/-- For positive definite `M_V` and `M_E`, `IsSemidiscreteFOMSol` is equivalent to the
mass-matrix system $M_{\mathcal{V}} v' = -F \mathbf{1}$, $M_{\mathcal{E}} e' = F^T v$,
$x' = v$. -/
theorem isSemidiscreteFOMSol_iff_mass_mulDeriv {M_V : Matrix (Fin N_V) (Fin N_V) ℝ}
    {M_E : Matrix (Fin N_E) (Fin N_E) ℝ} (hMV : M_V.PosDef) (hME : M_E.PosDef) :
    IsSemidiscreteFOMSol M_V M_E F v e x s ↔
      ∀ t ∈ s,
        (∃ dv : Fin N_V → ℝ, HasDerivAt v dv t ∧
          M_V *ᵥ dv = -(F (v t) (e t) (x t) *ᵥ allOnesVec N_E)) ∧
        (∃ de : Fin N_E → ℝ, HasDerivAt e de t ∧
          M_E *ᵥ de = (F (v t) (e t) (x t))ᵀ *ᵥ v t) ∧
        HasDerivAt x (v t) t := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨hv, he, hx⟩ := h t ht
    exact ⟨⟨_, hv, by rw [Matrix.mulVec_neg, mulVec_inv_mulVec_of_posDef hMV, forceOne_apply]⟩,
      ⟨_, he, by rw [mulVec_inv_mulVec_of_posDef hME, forceTv_apply]⟩, hx⟩
  · obtain ⟨⟨dv, hdv, hMdv⟩, ⟨de, hde, hMde⟩, hx⟩ := h t ht
    have hdv_eq : dv = -(M_V⁻¹ *ᵥ forceOne F (v t) (e t) (x t)) := by
      have h1 := congrArg (M_V⁻¹ *ᵥ ·) hMdv
      rwa [inv_mulVec_mulVec_of_posDef hMV, Matrix.mulVec_neg] at h1
    have hde_eq : de = M_E⁻¹ *ᵥ forceTv F (v t) (e t) (x t) := by
      have h1 := congrArg (M_E⁻¹ *ᵥ ·) hMde
      rwa [inv_mulVec_mulVec_of_posDef hME] at h1
    exact ⟨hdv_eq ▸ hdv, hde_eq ▸ hde, hx⟩

/-- Equivalence between `IsSemidiscreteFOMSol` and the combined state-space ODE
$dw/dt = \mathsf{F}(w)$. -/
theorem isSemidiscreteFOMSol_iff_combined :
    IsSemidiscreteFOMSol M_V M_E F v e x s ↔
      ∀ t ∈ s,
        HasDerivAt (fun τ ↦ (v τ, e τ, x τ)) (combinedForce M_V M_E F (v t, e t, x t)) t := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨hv, he, hx⟩ := h t ht
    exact hv.prodMk (he.prodMk hx)
  · have htup := (h t ht).hasFDerivAt
    refine ⟨?_, ?_, ?_⟩
    · convert htup.fst.hasDerivAt; simp
    · convert htup.snd.fst.hasDerivAt; simp
    · convert htup.snd.snd.hasDerivAt; simp

/-- Equivalence between `IsSemidiscreteFOMSol` and the flattened combined ODE on
$\mathbb{R}^{2 N_{\mathcal{V}} + N_{\mathcal{E}}}$ via `stateFlattenEquiv`. -/
theorem isSemidiscreteFOMSol_iff_combinedFlat :
    IsSemidiscreteFOMSol M_V M_E F v e x s ↔
      ∀ t ∈ s,
        HasDerivAt (fun τ ↦ stateFlattenEquiv N_V N_E (v τ, e τ, x τ))
          (stateFlattenEquiv N_V N_E (combinedForce M_V M_E F (v t, e t, x t))) t := by
  let eCLM :
      ((Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) ≃L[ℝ] (Fin (2 * N_V + N_E) → ℝ) :=
    { stateFlattenEquiv N_V N_E with
      continuous_toFun :=
        (stateFlattenEquiv N_V N_E).toLinearMap.continuous_of_finiteDimensional
      continuous_invFun :=
        (stateFlattenEquiv N_V N_E).symm.toLinearMap.continuous_of_finiteDimensional }
  rw [isSemidiscreteFOMSol_iff_combined]
  refine forall₂_congr fun t _ ↦ ⟨fun ht ↦ eCLM.hasFDerivAt.comp_hasDerivAt t ht, fun ht ↦ ?_⟩
  have hr := eCLM.symm.hasFDerivAt.comp_hasDerivAt t ht
  have hcomp : (⇑eCLM.symm ∘ fun τ ↦ stateFlattenEquiv N_V N_E (v τ, e τ, x τ)) =
      fun τ ↦ (v τ, e τ, x τ) :=
    funext fun τ ↦ (stateFlattenEquiv N_V N_E).symm_apply_apply _
  have hder : (eCLM.symm : (Fin (2 * N_V + N_E) → ℝ) →L[ℝ] _)
        (stateFlattenEquiv N_V N_E (combinedForce M_V M_E F (v t, e t, x t))) =
      combinedForce M_V M_E F (v t, e t, x t) :=
    (stateFlattenEquiv N_V N_E).symm_apply_apply _
  rw [hcomp, hder] at hr
  exact hr

end FOMSol

/-- Discrete total hydrodynamic energy
$\frac{1}{2} v^T M_{\mathcal{V}} v + \mathbf{1}^T M_{\mathcal{E}} e$. -/
def totalDiscreteEnergy {N_V N_E : ℕ}
    (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (v : Fin N_V → ℝ) (e : Fin N_E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct v (M_V *ᵥ v) + dotProduct (allOnesVec N_E) (M_E *ᵥ e)

/-- Definitional unfolding of `totalDiscreteEnergy`. -/
theorem totalDiscreteEnergy_def {N_V N_E : ℕ}
    (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (v : Fin N_V → ℝ) (e : Fin N_E → ℝ) :
    totalDiscreteEnergy M_V M_E v e =
      (1 / 2 : ℝ) * dotProduct v (M_V *ᵥ v) + dotProduct (allOnesVec N_E) (M_E *ᵥ e) :=
  rfl

private theorem hasDerivAt_dotProduct_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {a : ℝ → Fin m → ℝ} {da : Fin m → ℝ} {b : ℝ → Fin n → ℝ} {db : Fin n → ℝ} {t : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) :
    HasDerivAt (fun τ ↦ dotProduct (a τ) (M *ᵥ b τ))
      (dotProduct da (M *ᵥ b t) + dotProduct (a t) (M *ᵥ db)) t := by
  have ha_i : ∀ i : Fin m, HasDerivAt (fun τ ↦ a τ i) (da i) t := hasDerivAt_pi.mp ha
  have hb_j : ∀ j : Fin n, HasDerivAt (fun τ ↦ b τ j) (db j) t := hasDerivAt_pi.mp hb
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun τ ↦ a τ i * (M *ᵥ b τ) i)
        (da i * (M *ᵥ b t) i + a t i * (M *ᵥ db) i) t := fun i ↦ by
    have hmul : HasDerivAt (fun τ ↦ (M *ᵥ b τ) i) ((M *ᵥ db) i) t := by
      simp only [Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun j _ ↦ (hb_j j).const_mul (M i j)
    exact (ha_i i).fun_mul hmul
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hterm i
  simpa [dotProduct, Finset.sum_add_distrib] using hsum

/-- Exact conservation of discrete total energy along any semidiscrete FOM trajectory when
`M_V` and `M_E` are positive definite. -/
theorem hasDerivAt_totalDiscreteEnergy_zero {N_V N_E : ℕ}
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {v : ℝ → (Fin N_V → ℝ)} {e : ℝ → (Fin N_E → ℝ)} {x : ℝ → (Fin N_V → ℝ)}
    {s : Set ℝ} (hsol : IsSemidiscreteFOMSol M_V M_E F v e x s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ totalDiscreteEnergy M_V M_E (v τ) (e τ)) 0 t := by
  obtain ⟨⟨dv, hdv, hMdv⟩, ⟨de, hde, hMde⟩, _⟩ :=
    (isSemidiscreteFOMSol_iff_mass_mulDeriv F v e x s hMV hME).mp hsol t ht
  have hkin := (hasDerivAt_dotProduct_mulVec M_V hdv hdv).const_mul (1 / 2 : ℝ)
  have hint := hasDerivAt_dotProduct_mulVec M_E (hasDerivAt_const t (allOnesVec N_E)) hde
  have htot := hkin.fun_add hint
  have hsymV : dotProduct dv (M_V *ᵥ v t) = dotProduct (v t) (M_V *ᵥ dv) :=
    hMV.isHermitian.isSymm.dotProduct_mulVec_comm
  have hcross : dotProduct (allOnesVec N_E) ((F (v t) (e t) (x t))ᵀ *ᵥ v t) =
      dotProduct (v t) (F (v t) (e t) (x t) *ᵥ allOnesVec N_E) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hderiv0 :
      (1 / 2 : ℝ) * (dotProduct dv (M_V *ᵥ v t) + dotProduct (v t) (M_V *ᵥ dv)) +
        (dotProduct (0 : Fin N_E → ℝ) (M_E *ᵥ e t) + dotProduct (allOnesVec N_E) (M_E *ᵥ de)) =
        0 := by
    rw [hsymV, hMdv, hMde, dotProduct_neg, hcross, zero_dotProduct, zero_add]
    ring
  simpa only [totalDiscreteEnergy_def, hderiv0] using htot

/-- Along a convex time interval `s`, `totalDiscreteEnergy` is constant on any semidiscrete FOM
trajectory when `M_V` and `M_E` are positive definite. -/
theorem totalDiscreteEnergy_const_on {N_V N_E : ℕ}
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {v : ℝ → (Fin N_V → ℝ)} {e : ℝ → (Fin N_E → ℝ)} {x : ℝ → (Fin N_V → ℝ)}
    {s : Set ℝ} (hs : Convex ℝ s) (hsol : IsSemidiscreteFOMSol M_V M_E F v e x s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    totalDiscreteEnergy M_V M_E (v t₁) (e t₁) = totalDiscreteEnergy M_V M_E (v t₂) (e t₂) := by
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · rfl
  · wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact (this ht₂ ht₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    have hIcc : Set.Icc t₁ t₂ ⊆ s := hs.ordConnected.out ht₁ ht₂
    exact (convex_Icc t₁ t₂).is_const_of_fderivWithin_eq_zero
      (fun τ hτ ↦ (hasDerivAt_totalDiscreteEnergy_zero hMV hME hsol
        (hIcc hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by
        have hd := hasDerivAt_totalDiscreteEnergy_zero hMV hME hsol (hIcc hτ)
        rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc hlt τ hτ) hd.differentiableAt,
          hd.hasFDerivAt.fderiv]
        simp)
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩

/-- Non-vacuity witness for `IsSemidiscreteFOMSol` with $N_{\mathcal{V}} = N_{\mathcal{E}} = 2$,
nontrivial skew force matrix $F$, time-varying energy and position, and conserved energy `5 / 2`. -/
theorem exists_isSemidiscreteFOMSol_fin_two :
    ∃ (M_V M_E : Matrix (Fin 2) (Fin 2) ℝ)
      (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (v e x : ℝ → (Fin 2 → ℝ)),
      M_V.PosDef ∧ M_E.PosDef ∧
      IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc 0 1) ∧
      totalDiscreteEnergy M_V M_E (v 0) (e 0) = 5 / 2 ∧ e 0 ≠ e 1 := by
  let M_V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let M_E : Matrix (Fin 2) (Fin 2) ℝ := 1
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ _ ↦ Matrix.of ![![1, -1], ![0, 0]]
  let v : ℝ → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
  let e : ℝ → (Fin 2 → ℝ) := fun t ↦ ![1 + t, 1 - t]
  let x : ℝ → (Fin 2 → ℝ) := fun t ↦ ![t, 0]
  refine ⟨M_V, M_E, F, v, e, x, Matrix.PosDef.one, Matrix.PosDef.one, ?_, ?_, ?_⟩
  · intro t _
    refine ⟨?_, ?_, ?_⟩
    · have hf1 : -(M_V⁻¹ *ᵥ forceOne F (v t) (e t) (x t)) = 0 := by
        have h0 : forceOne F (v t) (e t) (x t) = 0 := by
          ext i; fin_cases i <;> simp [forceOne_apply, Matrix.mulVec, dotProduct, F]
        rw [h0, Matrix.mulVec_zero, neg_zero]
      rw [hf1]; exact hasDerivAt_const t (![1, 0] : Fin 2 → ℝ)
    · have hftv : M_E⁻¹ *ᵥ forceTv F (v t) (e t) (x t) = ![1, -1] := by
        have h1 : forceTv F (v t) (e t) (x t) = ![1, -1] := by
          ext i; fin_cases i <;> simp [forceTv_apply, Matrix.mulVec, dotProduct, F, v]
        rw [h1]; simp [M_E]
      rw [hftv, hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [e] using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      · simpa [e] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    · rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [x, v] using hasDerivAt_id' t
      · simpa [x, v] using hasDerivAt_const t (0 : ℝ)
  · simp [totalDiscreteEnergy_def, M_V, M_E, v, e, dotProduct, Fin.sum_univ_two]; norm_num
  · intro h01; have h0 := congrFun h01 0; norm_num [e] at h0

end SemidiscreteFOM

/-! ### 4. Time Integrators and Adaptive Time Stepping -/

section MidpointRK2

/-- Two-stage explicit midpoint RK2 Butcher tableau with
$A = \begin{pmatrix} 0 & 0 \\ 1/2 & 0 \end{pmatrix}$, $b = (0, 1)$, and $c = (0, 1/2)$. -/
def midpointRK2Tableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 / 2 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 0 | _ => 1
  nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2

/-- Definitional unfolding of `midpointRK2Tableau`. -/
theorem midpointRK2Tableau_def : midpointRK2Tableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with | 1, 0 => 1 / 2 | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 0 | _ => 1,
      fun i ↦ match i.1 with | 0 => 0 | _ => 1 / 2⟩ :=
  rfl

@[simp, grind =]
theorem midpointRK2Tableau_matrix_apply (i j : Fin 2) :
    midpointRK2Tableau.matrix i j = match i.1, j.1 with | 1, 0 => 1 / 2 | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem midpointRK2Tableau_weights_apply (i : Fin 2) :
    midpointRK2Tableau.weights i = match i.1 with | 0 => 0 | _ => 1 :=
  rfl

@[simp, grind =]
theorem midpointRK2Tableau_nodes_apply (i : Fin 2) :
    midpointRK2Tableau.nodes i = match i.1 with | 0 => 0 | _ => 1 / 2 :=
  rfl

/-- `midpointRK2Tableau` is explicit. -/
theorem midpointRK2Tableau_isExplicit : midpointRK2Tableau.IsExplicit := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- `midpointRK2Tableau` is node-consistent. -/
theorem midpointRK2Tableau_isNodeConsistent : midpointRK2Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; rw [Fin.sum_univ_two]; fin_cases i <;> norm_num

/-- `midpointRK2Tableau` satisfies the order-1 Butcher condition. -/
theorem midpointRK2Tableau_isOrderOne : midpointRK2Tableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]; norm_num

/-- `midpointRK2Tableau` satisfies the order-2 Butcher conditions. -/
theorem midpointRK2Tableau_isOrderTwo : midpointRK2Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]
  norm_num [Fin.sum_univ_two]

/-- Closed-form evaluation of `midpointRK2Tableau.explicitStep` over any real module. -/
theorem midpointRK2Tableau_explicitStep_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (dt : ℝ) (w : E) :
    midpointRK2Tableau.explicitStep f dt w =
      let wHalf := w + (dt / 2) • f w
      w + dt • f wHalf := by
  have h1 : midpointRK2Tableau.explicitStages f dt w 1 = w + (dt / 2) • f w := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_two]
    simp [smul_smul, div_eq_mul_inv]
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_two]
  simp [h1]

end MidpointRK2

section RK2Avg

variable {N_V N_E : ℕ}
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)

/-- First stage of the energy-conserving RK2-average scheme computing $(v_{n+1/2}, e_{n+1/2},
x_{n+1/2})$. -/
def rk2AvgStage1 (dt : ℝ) (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ) :=
  let v₁ := w.1 - (dt / 2) • (M_V⁻¹ *ᵥ forceOne F w.1 w.2.1 w.2.2)
  let e₁ := w.2.1 + (dt / 2) • (M_E⁻¹ *ᵥ ((F w.1 w.2.1 w.2.2)ᵀ *ᵥ v₁))
  let x₁ := w.2.2 + (dt / 2) • v₁
  (v₁, e₁, x₁)

/-- Definitional unfolding of `rk2AvgStage1`. -/
theorem rk2AvgStage1_def :
    rk2AvgStage1 M_V M_E F = fun dt w ↦
      let v₁ := w.1 - (dt / 2) • (M_V⁻¹ *ᵥ forceOne F w.1 w.2.1 w.2.2)
      let e₁ := w.2.1 + (dt / 2) • (M_E⁻¹ *ᵥ ((F w.1 w.2.1 w.2.2)ᵀ *ᵥ v₁))
      let x₁ := w.2.2 + (dt / 2) • v₁
      (v₁, e₁, x₁) :=
  rfl

@[simp, grind =]
theorem rk2AvgStage1_apply (dt : ℝ) (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    rk2AvgStage1 M_V M_E F dt w =
      let v₁ := w.1 - (dt / 2) • (M_V⁻¹ *ᵥ (F w.1 w.2.1 w.2.2 *ᵥ allOnesVec N_E))
      let e₁ := w.2.1 + (dt / 2) • (M_E⁻¹ *ᵥ ((F w.1 w.2.1 w.2.2)ᵀ *ᵥ v₁))
      let x₁ := w.2.2 + (dt / 2) • v₁
      (v₁, e₁, x₁) :=
  rfl

/-- One full step of the energy-conserving RK2-average scheme via `rk2AvgStage1` and
$\bar{v}_{n+1/2} = (v_n + v_{n+1}) / 2$. -/
def rk2AvgStep (dt : ℝ) (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ) :=
  let wHalf := rk2AvgStage1 M_V M_E F dt w
  let vNext := w.1 - dt • (M_V⁻¹ *ᵥ forceOne F wHalf.1 wHalf.2.1 wHalf.2.2)
  let vAvg := (1 / 2 : ℝ) • (w.1 + vNext)
  let eNext := w.2.1 + dt • (M_E⁻¹ *ᵥ ((F wHalf.1 wHalf.2.1 wHalf.2.2)ᵀ *ᵥ vAvg))
  let xNext := w.2.2 + dt • vAvg
  (vNext, eNext, xNext)

/-- Definitional unfolding of `rk2AvgStep`. -/
theorem rk2AvgStep_def :
    rk2AvgStep M_V M_E F = fun dt w ↦
      let wHalf := rk2AvgStage1 M_V M_E F dt w
      let vNext := w.1 - dt • (M_V⁻¹ *ᵥ forceOne F wHalf.1 wHalf.2.1 wHalf.2.2)
      let vAvg := (1 / 2 : ℝ) • (w.1 + vNext)
      let eNext := w.2.1 + dt • (M_E⁻¹ *ᵥ ((F wHalf.1 wHalf.2.1 wHalf.2.2)ᵀ *ᵥ vAvg))
      let xNext := w.2.2 + dt • vAvg
      (vNext, eNext, xNext) :=
  rfl

@[simp, grind =]
theorem rk2AvgStep_apply (dt : ℝ) (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    rk2AvgStep M_V M_E F dt w =
      let v₁ := w.1 - (dt / 2) • (M_V⁻¹ *ᵥ (F w.1 w.2.1 w.2.2 *ᵥ allOnesVec N_E))
      let e₁ := w.2.1 + (dt / 2) • (M_E⁻¹ *ᵥ ((F w.1 w.2.1 w.2.2)ᵀ *ᵥ v₁))
      let x₁ := w.2.2 + (dt / 2) • v₁
      let vNext := w.1 - dt • (M_V⁻¹ *ᵥ (F v₁ e₁ x₁ *ᵥ allOnesVec N_E))
      let vAvg := (1 / 2 : ℝ) • (w.1 + vNext)
      let eNext := w.2.1 + dt • (M_E⁻¹ *ᵥ ((F v₁ e₁ x₁)ᵀ *ᵥ vAvg))
      let xNext := w.2.2 + dt • vAvg
      (vNext, eNext, xNext) :=
  rfl

@[grind =]
theorem rk2AvgStep_zero_step (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    rk2AvgStep M_V M_E F 0 w = w := by
  simp [rk2AvgStep_apply]

/-- Variable-timestep rollout trajectory generated by repeated `rk2AvgStep` updates. -/
def rk2AvgRollout (dts : ℕ → ℝ) (w₀ : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    ℕ → (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)
  | 0 => w₀
  | n + 1 => rk2AvgStep M_V M_E F (dts n) (rk2AvgRollout dts w₀ n)

@[simp, grind =]
theorem rk2AvgRollout_zero (dts : ℕ → ℝ) (w₀ : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    rk2AvgRollout M_V M_E F dts w₀ 0 = w₀ :=
  rfl

@[simp, grind =]
theorem rk2AvgRollout_succ (dts : ℕ → ℝ) (w₀ : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ))
    (n : ℕ) :
    rk2AvgRollout M_V M_E F dts w₀ (n + 1) =
      rk2AvgStep M_V M_E F (dts n) (rk2AvgRollout M_V M_E F dts w₀ n) :=
  rfl

/-- Exact one-step discrete total energy conservation for `rk2AvgStep` when `M_V` and `M_E` are
positive definite. -/
theorem totalDiscreteEnergy_rk2AvgStep_eq {M_V : Matrix (Fin N_V) (Fin N_V) ℝ}
    {M_E : Matrix (Fin N_E) (Fin N_E) ℝ} (hMV : M_V.PosDef) (hME : M_E.PosDef) (dt : ℝ)
    (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    totalDiscreteEnergy M_V M_E
        (rk2AvgStep M_V M_E F dt w).1 (rk2AvgStep M_V M_E F dt w).2.1 =
      totalDiscreteEnergy M_V M_E w.1 w.2.1 := by
  dsimp only [rk2AvgStep_def, totalDiscreteEnergy_def]
  set wHalf := rk2AvgStage1 M_V M_E F dt w
  set FHalf := F wHalf.1 wHalf.2.1 wHalf.2.2
  set vNext := w.1 - dt • (M_V⁻¹ *ᵥ forceOne F wHalf.1 wHalf.2.1 wHalf.2.2)
  set vAvg := (1 / 2 : ℝ) • (w.1 + vNext)
  set eNext := w.2.1 + dt • (M_E⁻¹ *ᵥ (FHalfᵀ *ᵥ vAvg))
  have hsym : dotProduct vNext (M_V *ᵥ w.1) = dotProduct w.1 (M_V *ᵥ vNext) :=
    hMV.isHermitian.isSymm.dotProduct_mulVec_comm
  have hdiffV :
      (1 / 2 : ℝ) * dotProduct vNext (M_V *ᵥ vNext) -
        (1 / 2 : ℝ) * dotProduct w.1 (M_V *ᵥ w.1) =
        dotProduct vAvg (M_V *ᵥ (vNext - w.1)) := by
    simp only [vAvg, Matrix.mulVec_sub, dotProduct_sub, smul_dotProduct, add_dotProduct,
      smul_eq_mul]
    linarith [hsym]
  have hMV_step : dotProduct vAvg (M_V *ᵥ (vNext - w.1)) =
      -(dt * dotProduct vAvg (FHalf *ᵥ allOnesVec N_E)) := by
    have hsub : vNext - w.1 = -(dt • (M_V⁻¹ *ᵥ forceOne F wHalf.1 wHalf.2.1 wHalf.2.2)) := by
      simp only [vNext]; abel
    rw [hsub, Matrix.mulVec_neg, Matrix.mulVec_smul, mulVec_inv_mulVec_of_posDef hMV,
      forceOne_apply, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have hdiffE :
      dotProduct (allOnesVec N_E) (M_E *ᵥ eNext) - dotProduct (allOnesVec N_E) (M_E *ᵥ w.2.1) =
        dt * dotProduct vAvg (FHalf *ᵥ allOnesVec N_E) := by
    have hsub : eNext - w.2.1 = dt • (M_E⁻¹ *ᵥ (FHalfᵀ *ᵥ vAvg)) := by
      simp only [eNext, add_sub_cancel_left]
    rw [← dotProduct_sub, ← Matrix.mulVec_sub, hsub, Matrix.mulVec_smul,
      mulVec_inv_mulVec_of_posDef hME, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_comm]
  linarith [hdiffV, hMV_step, hdiffE]

/-- Exact multi-step discrete total energy conservation along any adaptive `rk2AvgRollout`. -/
theorem totalDiscreteEnergy_rk2AvgRollout_eq {M_V : Matrix (Fin N_V) (Fin N_V) ℝ}
    {M_E : Matrix (Fin N_E) (Fin N_E) ℝ} (hMV : M_V.PosDef) (hME : M_E.PosDef)
    (dts : ℕ → ℝ) (w₀ : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) (n : ℕ) :
    totalDiscreteEnergy M_V M_E
        (rk2AvgRollout M_V M_E F dts w₀ n).1 (rk2AvgRollout M_V M_E F dts w₀ n).2.1 =
      totalDiscreteEnergy M_V M_E w₀.1 w₀.2.1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [rk2AvgRollout_succ, totalDiscreteEnergy_rk2AvgStep_eq F hMV hME, ih]

end RK2Avg

section RK4

/-- Classical four-stage explicit fourth-order Runge–Kutta (RK4) Butcher tableau. -/
def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
  weights := fun i ↦
    match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
  nodes := fun i ↦
    match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1

/-- Definitional unfolding of `rk4Tableau`. -/
theorem rk4Tableau_def : rk4Tableau =
    ⟨Matrix.of fun i j ↦
        match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ :=
  rfl

@[simp, grind =]
theorem rk4Tableau_matrix_apply (i j : Fin 4) :
    rk4Tableau.matrix i j =
      match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem rk4Tableau_weights_apply (i : Fin 4) :
    rk4Tableau.weights i =
      match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6 :=
  rfl

@[simp, grind =]
theorem rk4Tableau_nodes_apply (i : Fin 4) :
    rk4Tableau.nodes i = match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1 :=
  rfl

/-- `rk4Tableau` is explicit. -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- `rk4Tableau` is node-consistent. -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; rw [Fin.sum_univ_four]; fin_cases i <;> norm_num

/-- `rk4Tableau` satisfies the order-1 Butcher condition. -/
theorem rk4Tableau_isOrderOne : rk4Tableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]; norm_num

/-- `rk4Tableau` satisfies the order-2 Butcher conditions. -/
theorem rk4Tableau_isOrderTwo : rk4Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]
  norm_num [Fin.sum_univ_four]

/-- `rk4Tableau` satisfies the order-3 Butcher conditions. -/
theorem rk4Tableau_isOrderThree : rk4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four]; norm_num

/-- Closed-form four-stage evaluation of `rk4Tableau.explicitStep` over any real module. -/
theorem rk4Tableau_explicitStep_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → E) (dt : ℝ) (w : E) :
    rk4Tableau.explicitStep f dt w =
      let Y₁ := f w
      let Y₂ := f (w + (dt / 2) • Y₁)
      let Y₃ := f (w + (dt / 2) • Y₂)
      let Y₄ := f (w + dt • Y₃)
      w + (dt / 6) • (Y₁ + (2 : ℝ) • Y₂ + (2 : ℝ) • Y₃ + Y₄) := by
  have h1 : rk4Tableau.explicitStages f dt w 1 = w + (dt / 2) • f w := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]; simp [smul_smul, div_eq_mul_inv]
  have h2 : rk4Tableau.explicitStages f dt w 2 = w + (dt / 2) • f (w + (dt / 2) • f w) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
    simp [h1, smul_smul, div_eq_mul_inv]
  have h3 : rk4Tableau.explicitStages f dt w 3 =
      w + dt • f (w + (dt / 2) • f (w + (dt / 2) • f w)) := by
    rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]; simp [h2]
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_four]
  congr 1
  conv_lhs =>
    simp only [Fin.isValue, ButcherTableau.explicitStages_zero, h1, h2, h3,
      rk4Tableau_weights_apply, Fin.val_zero, Fin.val_one, Fin.val_two, smul_add, smul_smul]
    norm_num only
    rw [show dt * (1 / 3 : ℝ) = (dt / 6) * 2 by ring, show dt * (1 / 6 : ℝ) = dt / 6 by ring,
      ← smul_smul (dt / 6) 2, ← smul_smul (dt / 6) 2, ← smul_add, ← smul_add, ← smul_add]

/-- Identification of `rk4Tableau.explicitStep` with `rk4Step (fun _ ↦ f) dt t₀ w`. -/
theorem rk4Tableau_explicitStep_eq_rk4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (dt t₀ : ℝ) (w : E) :
    rk4Tableau.explicitStep f dt w = rk4Step (fun _ ↦ f) dt t₀ w := by
  rw [rk4Tableau_explicitStep_eq, rk4Step_eq_add_div_six_smul, rk4Stage4_apply, rk4Stage3_apply,
    rk4Stage2_apply, rk4Stage1_apply]

end RK4

section AdaptiveTimestepping

/-- CFL timestep estimate $\tau = \min_q \alpha \bigl(c_s(q)/h_{\min}(q) +
\alpha_\mu \mu_s(q)/(\rho(q) h_{\min}(q)^2)\bigr)^{-1}$ over finite nonempty `Q`. -/
def cflTimestepEstimate {Q : Type*} [Fintype Q] [Nonempty Q]
    (α αμ : ℝ) (cs μs ρ hMin : Q → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun q : Q ↦
    α * (cs q / hMin q + αμ * (μs q / (ρ q * hMin q ^ 2)))⁻¹

/-- Definitional unfolding of `cflTimestepEstimate`. -/
theorem cflTimestepEstimate_def {Q : Type*} [Fintype Q] [Nonempty Q]
    (α αμ : ℝ) (cs μs ρ hMin : Q → ℝ) :
    cflTimestepEstimate α αμ cs μs ρ hMin =
      Finset.univ.inf' Finset.univ_nonempty fun q : Q ↦
        α * (cs q / hMin q + αμ * (μs q / (ρ q * hMin q ^ 2)))⁻¹ :=
  rfl

/-- Every quadrature-stage local CFL bound dominates `cflTimestepEstimate`. -/
theorem cflTimestepEstimate_le {Q : Type*} [Fintype Q] [Nonempty Q]
    (α αμ : ℝ) (cs μs ρ hMin : Q → ℝ) (q : Q) :
    cflTimestepEstimate α αμ cs μs ρ hMin ≤
      α * (cs q / hMin q + αμ * (μs q / (ρ q * hMin q ^ 2)))⁻¹ :=
  Finset.inf'_le _ (Finset.mem_univ q)

/-- Strict positivity of `cflTimestepEstimate` under $\alpha > 0$, $\alpha_\mu, \mu_s \ge 0$, and
$c_s, \rho, h_{\min} > 0$. -/
theorem cflTimestepEstimate_pos {Q : Type*} [Fintype Q] [Nonempty Q]
    {α αμ : ℝ} (hα : 0 < α) (hαμ : 0 ≤ αμ) {cs μs ρ hMin : Q → ℝ}
    (hcs : ∀ q, 0 < cs q) (hμs : ∀ q, 0 ≤ μs q) (hρ : ∀ q, 0 < ρ q) (hh : ∀ q, 0 < hMin q) :
    0 < cflTimestepEstimate α αμ cs μs ρ hMin := by
  rw [cflTimestepEstimate_def, Finset.lt_inf'_iff]
  intro q _
  have h1 : 0 < cs q / hMin q := div_pos (hcs q) (hh q)
  have h2 : 0 ≤ αμ * (μs q / (ρ q * hMin q ^ 2)) :=
    mul_nonneg hαμ (div_nonneg (hμs q) (mul_pos (hρ q) (sq_pos_of_pos (hh q))).le)
  exact mul_pos hα (inv_pos.mpr (lt_of_lt_of_le h1 (le_add_of_nonneg_right h2)))

/-- Bounded-fuel Step 1–2 backtracking iteration shrinking `dt ← β₁ * dt` while `τEst dt ≤ dt`. -/
def adaptiveStepIter (β₁ : ℝ) (τEst : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, dt => dt
  | k + 1, dt => if τEst dt ≤ dt then adaptiveStepIter β₁ τEst k (β₁ * dt) else dt

@[simp, grind =]
theorem adaptiveStepIter_zero (β₁ : ℝ) (τEst : ℝ → ℝ) (dt : ℝ) :
    adaptiveStepIter β₁ τEst 0 dt = dt :=
  rfl

@[simp, grind =]
theorem adaptiveStepIter_succ (β₁ : ℝ) (τEst : ℝ → ℝ) (k : ℕ) (dt : ℝ) :
    adaptiveStepIter β₁ τEst (k + 1) dt =
      if τEst dt ≤ dt then adaptiveStepIter β₁ τEst k (β₁ * dt) else dt :=
  rfl

/-- Positivity preservation for `adaptiveStepIter` when $0 < \beta_1$ and $0 < \Delta t$. -/
theorem adaptiveStepIter_pos {β₁ : ℝ} (hβ₁ : 0 < β₁) (τEst : ℝ → ℝ) (k : ℕ) {dt : ℝ}
    (hdt : 0 < dt) : 0 < adaptiveStepIter β₁ τEst k dt := by
  induction k generalizing dt with
  | zero => exact hdt
  | succ m ih =>
    rw [adaptiveStepIter_succ]
    split_ifs
    · exact ih (mul_pos hβ₁ hdt)
    · exact hdt

/-- Immediate termination of `adaptiveStepIter` when `dt < τEst dt`. -/
theorem adaptiveStepIter_fixed_of_lt (β₁ : ℝ) (τEst : ℝ → ℝ) (k : ℕ) {dt : ℝ}
    (hlt : dt < τEst dt) : adaptiveStepIter β₁ τEst k dt = dt := by
  cases k with
  | zero => rfl
  | succ m => simp [adaptiveStepIter_succ, not_le.mpr hlt]

private theorem adaptiveStepIter_eq_mul_pow_of_lt {β₁ : ℝ} (τEst : ℝ → ℝ) (k : ℕ) (dt : ℝ)
    (hfail : adaptiveStepIter β₁ τEst k dt ≥ τEst (adaptiveStepIter β₁ τEst k dt)) :
    ∀ j ≤ k, adaptiveStepIter β₁ τEst j dt = β₁ ^ j * dt := by
  induction k generalizing dt with
  | zero => intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; simp
  | succ m ih =>
    intro j hj
    cases j with
    | zero => simp
    | succ r =>
      have hcond : τEst dt ≤ dt := by
        by_contra hlt
        rw [adaptiveStepIter_fixed_of_lt β₁ τEst (m + 1) (not_le.mp hlt)] at hfail
        exact hlt hfail
      have hm_fail :
          τEst (adaptiveStepIter β₁ τEst m (β₁ * dt)) ≤ adaptiveStepIter β₁ τEst m (β₁ * dt) := by
        simpa [adaptiveStepIter_succ, hcond] using hfail
      rw [adaptiveStepIter_succ, ite_eq_left hcond,
        ih (β₁ * dt) hm_fail r (Nat.le_of_succ_le_succ hj), pow_succ']
      ring

private theorem adaptiveStepIter_stabilizes {β₁ : ℝ} (τEst : ℝ → ℝ) {k : ℕ} {dt : ℝ}
    (hacc : adaptiveStepIter β₁ τEst k dt < τEst (adaptiveStepIter β₁ τEst k dt)) :
    ∀ m ≥ k, adaptiveStepIter β₁ τEst m dt = adaptiveStepIter β₁ τEst k dt := by
  induction k generalizing dt with
  | zero => exact fun m _ ↦ adaptiveStepIter_fixed_of_lt β₁ τEst m hacc
  | succ r ih =>
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    by_cases hcond : τEst dt ≤ dt
    · rw [adaptiveStepIter_succ, ite_eq_left hcond] at hacc
      have hadd : m' + (r + 1) = (m' + r) + 1 := by omega
      rw [hadd, adaptiveStepIter_succ, ite_eq_left hcond]
      conv_rhs => rw [adaptiveStepIter_succ, ite_eq_left hcond]
      exact ih hacc (m' + r) (Nat.le_add_left r m')
    · rw [adaptiveStepIter_fixed_of_lt β₁ τEst (r + 1) (not_le.mp hcond),
        adaptiveStepIter_fixed_of_lt β₁ τEst (m' + (r + 1)) (not_le.mp hcond)]

/-- Finite termination bound for `adaptiveStepIter` from `0 < dt` when $0 < \beta_1 < 1$ and
$\tau > 0$ satisfies `∀ r, τ ≤ τEst r`. -/
theorem exists_adaptiveStepIter_terminates {β₁ τ : ℝ} (hβ₁_pos : 0 < β₁) (hβ₁_lt : β₁ < 1)
    (hτ : 0 < τ) (τEst : ℝ → ℝ) (hEst : ∀ r, τ ≤ τEst r) {dt : ℝ} (hdt : 0 < dt) :
    ∃ K : ℕ,
      0 < adaptiveStepIter β₁ τEst K dt ∧
      adaptiveStepIter β₁ τEst K dt < τEst (adaptiveStepIter β₁ τEst K dt) ∧
        ∀ m ≥ K, adaptiveStepIter β₁ τEst m dt = adaptiveStepIter β₁ τEst K dt := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hτ hdt) hβ₁_lt
  have hK_lt : β₁ ^ K * dt < τ := (lt_div_iff₀ hdt).mp hK
  have hacc : adaptiveStepIter β₁ τEst K dt < τEst (adaptiveStepIter β₁ τEst K dt) := by
    by_contra hfail
    rw [adaptiveStepIter_eq_mul_pow_of_lt τEst K dt (not_lt.mp hfail) K le_rfl] at hfail
    exact hfail (hK_lt.trans_le (hEst _))
  exact ⟨K, adaptiveStepIter_pos hβ₁_pos τEst K hdt, hacc, adaptiveStepIter_stabilizes τEst hacc⟩

/-- Finite termination specialization of `exists_adaptiveStepIter_terminates` for constant
$\tau > 0$. -/
theorem exists_adaptiveStepIter_const_terminates {β₁ τ : ℝ} (hβ₁_pos : 0 < β₁)
    (hβ₁_lt : β₁ < 1) (hτ : 0 < τ) {dt : ℝ} (hdt : 0 < dt) :
    ∃ K : ℕ,
      0 < adaptiveStepIter β₁ (fun _ ↦ τ) K dt ∧
      adaptiveStepIter β₁ (fun _ ↦ τ) K dt < τ ∧
        ∀ m ≥ K, adaptiveStepIter β₁ (fun _ ↦ τ) m dt =
          adaptiveStepIter β₁ (fun _ ↦ τ) K dt :=
  exists_adaptiveStepIter_terminates hβ₁_pos hβ₁_lt hτ (fun _ ↦ τ) (fun _ ↦ le_rfl) hdt

/-- Full Steps 1–4 adaptive time-step controller advancing state and updating the candidate
timestep. -/
def adaptiveStepNext {W : Type*} (step : ℝ → W → W) (τEst : W → ℝ) (β₁ β₂ γ : ℝ) (k : ℕ)
    (s : W × ℝ) : W × ℝ :=
  let dtAcc := adaptiveStepIter β₁ (fun dt ↦ τEst (step dt s.1)) k s.2
  let wNext := step dtAcc s.1
  let τ := τEst wNext
  let dtNext := if dtAcc ≤ γ * τ then β₂ * dtAcc else dtAcc
  (wNext, dtNext)

/-- Definitional unfolding of `adaptiveStepNext`. -/
theorem adaptiveStepNext_def {W : Type*} (step : ℝ → W → W) (τEst : W → ℝ) (β₁ β₂ γ : ℝ)
    (k : ℕ) (s : W × ℝ) :
    adaptiveStepNext step τEst β₁ β₂ γ k s =
      let dtAcc := adaptiveStepIter β₁ (fun dt ↦ τEst (step dt s.1)) k s.2
      let wNext := step dtAcc s.1
      let τ := τEst wNext
      let dtNext := if dtAcc ≤ γ * τ then β₂ * dtAcc else dtAcc
      (wNext, dtNext) :=
  rfl

/-- Positivity of the updated timestep produced by `adaptiveStepNext`. -/
theorem adaptiveStepNext_snd_pos {W : Type*} (step : ℝ → W → W) (τEst : W → ℝ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (γ : ℝ) (k : ℕ) {s : W × ℝ} (hs : 0 < s.2) :
    0 < (adaptiveStepNext step τEst β₁ β₂ γ k s).2 := by
  dsimp only [adaptiveStepNext_def]
  have hacc := adaptiveStepIter_pos hβ₁ (fun dt ↦ τEst (step dt s.1)) k hs
  split_ifs
  · exact mul_pos hβ₂ hacc
  · exact hacc

/-- If Step 1–2 terminates below `τEst wNext` with `0 ≤ β₁`, `0 ≤ s.2`, `0 < β₂`, and
`β₂ * γ < 1`, then the adjusted next timestep remains strictly below `τEst wNext`. -/
theorem adaptiveStepNext_cfl_bound {W : Type*} (step : ℝ → W → W) (τEst : W → ℝ)
    {β₁ β₂ γ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hprod : β₂ * γ < 1)
    (k : ℕ) (s : W × ℝ) (hs : 0 ≤ s.2)
    (hacc :
      adaptiveStepIter β₁ (fun dt ↦ τEst (step dt s.1)) k s.2 <
        τEst (step (adaptiveStepIter β₁ (fun dt ↦ τEst (step dt s.1)) k s.2) s.1)) :
    (adaptiveStepNext step τEst β₁ β₂ γ k s).2 <
      τEst (adaptiveStepNext step τEst β₁ β₂ γ k s).1 := by
  dsimp only [adaptiveStepNext_def]
  set dtAcc := adaptiveStepIter β₁ (fun dt ↦ τEst (step dt s.1)) k s.2
  set τ := τEst (step dtAcc s.1)
  have hdt_nn : 0 ≤ dtAcc := by
    change 0 ≤ adaptiveStepIter β₁ (fun dt ↦ τEst (step dt s.1)) k s.2
    clear hacc
    induction k generalizing s with
    | zero => exact hs
    | succ m ih =>
      rw [adaptiveStepIter_succ]
      split_ifs
      · exact ih (s.1, β₁ * s.2) (mul_nonneg hβ₁ hs)
      · exact hs
  have hτ_pos : 0 < τ := hdt_nn.trans_lt hacc
  split_ifs with hle
  · calc β₂ * dtAcc ≤ β₂ * (γ * τ) := mul_le_mul_of_nonneg_left hle hβ₂.le
      _ = (β₂ * γ) * τ := by ring
      _ < 1 * τ := mul_lt_mul_of_pos_right hprod hτ_pos
      _ = τ := one_mul τ
  · exact hacc

end AdaptiveTimestepping

end Papers.arxiv_2104_11404
