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

public import Papers.arxiv_2104_09767.DDGICScheme

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Weak Boundary Conditions for the 2D Compressible Navier–Stokes DDGIC Method

Formalization of the five boundary condition families (periodic, inflow/farfield, partially
non-reflecting pressure outflow, adiabatic viscous no-slip wall, and symmetry plane) enforced
weakly through the convective and viscous numerical fluxes and interface correction in Section 2.3
of Mustafa E. Danis and Jue Yan, *A new direct discontinuous Galerkin method with interface
correction for two-dimensional compressible Navier-Stokes equations* (`arXiv:2104.09767v1`).

## Main declarations

- **Periodic boundary (`BC:periodic`)**: `periodicGhostState`, `periodicGhostGrad`,
  `periodicGhostHess`, `periodic_boundary_consistent`.
- **Inflow / farfield & DDG gradient flux degeneration (`BC:inflow_farfield`, Remarks 5–6)**:
  `inflowFarfieldGhostState`, `inflowFarfieldGhostState_primitives`,
  `inflowFarfieldGhostState_pressure`, `inflowFarfieldGhostState_isAdmissible`,
  `ddgGradFlux_eq_ipdg_of_eq_derivs`, `nsDDGGradFlux_eq_ipdg_of_eq_derivs`.
- **Partially non-reflecting pressure outflow (`BC:outflow`)**:
  `outflowGhostState`, `outflowGhostState_density`, `outflowGhostState_velVec`,
  `outflowGhostState_pressure`, `outflow_avg_pressure_eq`, `outflowGhostState_isAdmissible`.
- **Adiabatic viscous wall (`BC:adiabatic_wall`)**:
  `wallProjectedEnergyGrad`, `inner_wallProjectedEnergyGrad_normal`,
  `adiabaticWallGhostState`, `adiabaticWallGhostState_density`, `adiabaticWallGhostState_velVec`,
  `adiabaticWallGhostState_internalEnergy`, `adiabaticWallGhostState_temperature`,
  `adiabaticWallGhostState_pressure`, `adiabaticWallGhostState_isAdmissible`,
  `adiabaticWallGhostGrad`, `internalEnergyGrad_adiabaticWall_eq`,
  `adiabaticWall_normal_heat_flux_zero`, `fderiv_kineticEnergy_single`.
- **Symmetry plane (`BC:symmetry_plane`)**:
  `reflectAcrossNormal`, `inner_reflectAcrossNormal_normal`,
  `inner_reflectAcrossNormal_tangent`, `norm_reflectAcrossNormal`,
  `reflectAcrossNormal_involutive`, `symmetryPlaneGhostState`,
  `symmetryPlaneGhostState_density`, `symmetryPlaneGhostState_velVec`,
  `symmetryPlaneGhostState_normal_vel`, `symmetryPlaneGhostState_internalEnergy`,
  `symmetryPlaneGhostState_pressure`, `symmetryPlaneGhostState_isAdmissible`,
  `symmetryPlaneGhostGrad`, `symmetryPlane_normal_grad_density_zero`,
  `symmetryPlane_normal_grad_energy_zero`.
- **Non-vacuity witnesses**: `witnessState_inflow_degeneracy`,
  `witnessState_adiabaticWall_zero_heat_flux`, `witnessState_symmetryPlane_impermeable`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex` (lines 481–575):
  - `` (Section 2.3.1): `periodicGhostState`, `periodicGhostGrad`,
    `periodicGhostHess`.
  - `` & Remarks 5–6 (Section 2.3.2): `inflowFarfieldGhostState`,
    `ddgGradFlux_eq_ipdg_of_eq_derivs`, `nsDDGGradFlux_eq_ipdg_of_eq_derivs`.
  - `` (Section 2.3.3): `outflowGhostState`, `outflowGhostState_pressure`,
    `outflow_avg_pressure_eq`, `outflowGhostState_isAdmissible`.
  - `` (Section 2.3.4): `wallProjectedEnergyGrad`,
    `adiabaticWallGhostState`, `adiabaticWallGhostGrad`, `adiabaticWall_normal_heat_flux_zero`,
    `fderiv_kineticEnergy_single`.
  - `` (Section 2.3.5): `reflectAcrossNormal`,
    `symmetryPlaneGhostState`, `symmetryPlaneGhostGrad`.

## Formalization Notes

1. In `` (Section 2.3.4, lines 548 and 555), the prose specifies no-slip
   ghost velocity `(u_h^+, v_h^+) = (0, 0)` with all other thermodynamic variables equal to the
   interior state and zero normal internal-energy derivative `∂_n e_h^+ = 0`, whereas equation
   (30) repeats the outflow total-energy formula `(2 p_h^+ - p_h^-)/(γ - 1) + ½ ρ_h^- ((u_h^-)^2 +
   (v_h^-)^2)` in `Q_h^{+(4)}` and omits the `1/2` factor on kinetic energy in `∂_{x_i} Q_h^{+(4)}`.
   This module defines the physically consistent no-slip adiabatic ghost state
   `Q_h^+ = (ρ_h^-, 0, 0, ρ_h^- e_h^-)` (`adiabaticWallGhostState`) and consistent ghost gradient
   `adiabaticWallGhostGrad` satisfying `internalEnergyGrad Q_h^- (adiabaticWallGhostGrad ...) =
   wallProjectedEnergyGrad ...`.
2. In `` (Section 2.3.5, line 572), the displayed ghost gradient formula
   `∂_{x_i} Q_h^+ = ∂_{x_i} Q_h^- - 2 (∂_n Q_h^- · n) n_i` takes the dot product of the
   4-component normal derivative `∂_n Q_h^- ∈ ℝ^4` with the 2-component normal `n ∈ ℝ^2`. This
   module defines the dimensionally well-typed mirror-reflection ghost gradient
   `symmetryPlaneGhostGrad` satisfying scalar normal-derivative reflection on density and energy and
   mirror-vector gradient transformation on momentum.
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open scoped InnerProductSpace Matrix

/-! ### 1. Periodic Boundary Condition (`BC:periodic`) -/

section PeriodicBoundary

/-- Periodic ghost state `Q_h^+(x) = Q_h^-(x + L)` shifted by period vector `L ∈ ℝ²`. -/
def periodicGhostState (L : EuclideanSpace ℝ (Fin 2))
    (Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  Q (x + L)

/-- Periodic ghost first derivatives `∂_{x_i} Q_h^+(x) = ∂_{x_i} Q_h^-(x + L)`. -/
def periodicGhostGrad (L : EuclideanSpace ℝ (Fin 2))
    (dQ : EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  dQ (x + L)

/-- Periodic ghost second derivatives `∂_{x_i} ∂_{x_j} Q_h^+(x) = ∂_{x_i} ∂_{x_j} Q_h^-(x + L)`. -/
def periodicGhostHess (L : EuclideanSpace ℝ (Fin 2))
    (d2Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
  d2Q (x + L)

/-- If `(Q, dQ, d2Q)` are `L`-periodic at `x`, the periodic ghost traces coincide with the interior
traces so `nsInterfaceCorrection` vanishes and `nsDDGGradFlux` reduces to `dQ x`. -/
theorem periodic_boundary_consistent (L : EuclideanSpace ℝ (Fin 2))
    (γ Pr : ℝ) (μ : (Fin 4 → ℝ) → ℝ) (β₀ β₁ h_e : ℝ)
    (Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (dQ : EuclideanSpace ℝ (Fin 2) → Fin 4 → EuclideanSpace ℝ (Fin 2))
    (d2Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (x n gradPhi : EuclideanSpace ℝ (Fin 2))
    (hQ : Q (x + L) = Q x) (hdQ : dQ (x + L) = dQ x) (hd2Q : d2Q (x + L) = d2Q x)
    (m l : Fin 4) :
    nsDDGGradFlux β₀ β₁ h_e (Q x) (periodicGhostState L Q x) (dQ x)
        (periodicGhostGrad L dQ x) (d2Q x) (periodicGhostHess L d2Q x) n m = dQ x m ∧
      nsInterfaceCorrection γ Pr μ (Q x) (periodicGhostState L Q x) gradPhi n l = 0 := by
  simp [periodicGhostState, periodicGhostGrad, periodicGhostHess, hQ, hdQ, hd2Q]

end PeriodicBoundary

/-! ### 2. Inflow / Farfield Boundary and DDG Gradient Flux Degeneration (`BC:inflow_farfield`) -/

section InflowFarfieldBoundary

/-- Free-stream ghost conserved state
`Q_h^+ = (ρ_∞, ρ_∞ u_∞, ρ_∞ v_∞, p_∞/(γ - 1) + ½ ρ_∞ (u_∞² + v_∞²))` for inflow and farfield
boundaries (`BC:inflow_farfield`). -/
noncomputable def inflowFarfieldGhostState (γ ρ_inf u_inf v_inf p_inf : ℝ) : Fin 4 → ℝ :=
  ![ρ_inf, ρ_inf * u_inf, ρ_inf * v_inf,
    p_inf / (γ - 1) + (1 / 2 : ℝ) * ρ_inf * (u_inf ^ 2 + v_inf ^ 2)]

theorem inflowFarfieldGhostState_def (γ ρ_inf u_inf v_inf p_inf : ℝ) :
    inflowFarfieldGhostState γ ρ_inf u_inf v_inf p_inf =
      ![ρ_inf, ρ_inf * u_inf, ρ_inf * v_inf,
        p_inf / (γ - 1) + (1 / 2 : ℝ) * ρ_inf * (u_inf ^ 2 + v_inf ^ 2)] := rfl

/-- `inflowFarfieldGhostState` equals `conservedOfPrimitives` with internal energy
`e_∞ = p_∞ / ((γ - 1) ρ_∞)`. -/
theorem inflowFarfieldGhostState_eq_conservedOfPrimitives
    {γ ρ_inf : ℝ} (hγ : γ - 1 ≠ 0) (hρ : ρ_inf ≠ 0) (u_inf v_inf p_inf : ℝ) :
    inflowFarfieldGhostState γ ρ_inf u_inf v_inf p_inf =
      conservedOfPrimitives ρ_inf u_inf v_inf (p_inf / ((γ - 1) * ρ_inf)) := by
  ext m
  fin_cases m <;> simp [inflowFarfieldGhostState_def]
  field_simp

/-- Primitive recovery on `inflowFarfieldGhostState`. -/
theorem inflowFarfieldGhostState_primitives {γ ρ_inf : ℝ} (hγ : γ - 1 ≠ 0) (hρ : ρ_inf ≠ 0)
    (u_inf v_inf p_inf : ℝ) :
    inflowFarfieldGhostState γ ρ_inf u_inf v_inf p_inf 0 = ρ_inf ∧
      velX (inflowFarfieldGhostState γ ρ_inf u_inf v_inf p_inf) = u_inf ∧
      velY (inflowFarfieldGhostState γ ρ_inf u_inf v_inf p_inf) = v_inf := by
  rw [inflowFarfieldGhostState_eq_conservedOfPrimitives hγ hρ]
  exact ⟨rfl, velX_conservedOfPrimitives hρ, velY_conservedOfPrimitives hρ⟩

/-- Ideal-gas pressure of `inflowFarfieldGhostState` recovers `p_∞`. -/
theorem inflowFarfieldGhostState_pressure {γ ρ_inf : ℝ} (hγ : γ - 1 ≠ 0) (hρ : ρ_inf ≠ 0)
    (u_inf v_inf p_inf : ℝ) :
    pressure γ (inflowFarfieldGhostState γ ρ_inf u_inf v_inf p_inf) = p_inf := by
  rw [inflowFarfieldGhostState_eq_conservedOfPrimitives hγ hρ,
    pressure_conservedOfPrimitives γ hρ]
  field_simp

/-- Physical admissibility of `inflowFarfieldGhostState` for `1 < γ`, `0 < ρ_∞`, `0 < p_∞`. -/
theorem inflowFarfieldGhostState_isAdmissible {γ ρ_inf p_inf : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ_inf) (hp : 0 < p_inf) (u_inf v_inf : ℝ) :
    IsAdmissibleState (inflowFarfieldGhostState γ ρ_inf u_inf v_inf p_inf) := by
  have hγ0 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [inflowFarfieldGhostState_eq_conservedOfPrimitives hγ0 hρ.ne']
  exact isAdmissibleState_conservedOfPrimitives hρ
    (div_pos hp (mul_pos (sub_pos.mpr hγ) hρ))

/-- **Remark 6 (DDG gradient flux degeneration)**: whenever ghost first and second derivatives match
interior derivatives (`du^+ = du^-` and `d2u^+ = d2u^-`), the second-derivative jump vanishes and
`ddgGradFlux` degenerates to the IPDG-type formula `(β₀ / h_e) ⟦u⟧ n + ∇u^-`. -/
theorem ddgGradFlux_eq_ipdg_of_eq_derivs (β₀ β₁ h_e uMinus uPlus : ℝ)
    (duMinus : EuclideanSpace ℝ (Fin 2)) (d2uMinus : Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    ddgGradFlux β₀ β₁ h_e uMinus uPlus duMinus duMinus d2uMinus d2uMinus n =
      (β₀ * (scalarJump uMinus uPlus / h_e)) • n + duMinus := by
  ext i
  simp [ddgGradFlux_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Vector counterpart of Remark 6 (`eq:numvisc_flux_bQ` under `BC:inflow_farfield` / `BC:outflow`):
`nsDDGGradFlux` degenerates to `(β₀ / h_e) ⟦Q_h^(m)⟧ n + ∇Q_h^{-(m)}` when `dQ^+ = dQ^-` and
`d2Q^+ = d2Q^-`. -/
theorem nsDDGGradFlux_eq_ipdg_of_eq_derivs {N : ℕ} (β₀ β₁ h_e : ℝ)
    (QMinus QPlus : Fin N → ℝ) (dQMinus : Fin N → EuclideanSpace ℝ (Fin 2))
    (d2QMinus : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (m : Fin N) :
    nsDDGGradFlux β₀ β₁ h_e QMinus QPlus dQMinus dQMinus d2QMinus d2QMinus n m =
      (β₀ * (stateJump QMinus QPlus m / h_e)) • n + dQMinus m :=
  ddgGradFlux_eq_ipdg_of_eq_derivs β₀ β₁ h_e (QMinus m) (QPlus m) (dQMinus m) (d2QMinus m) n

end InflowFarfieldBoundary

/-! ### 3. Partially Non-Reflecting Pressure Outflow Boundary (`BC:outflow`) -/

section OutflowBoundary

/-- Partially non-reflecting pressure outflow ghost state (`BC:outflow`):
`Q_h^+ = (ρ_h^-, (ρ u)_h^-, (ρ v)_h^-, (2 p_out - p_h^-)/(γ - 1) + ½ ρ_h^- (u_h^-² + v_h^-²))`. -/
noncomputable def outflowGhostState (γ p_out : ℝ) (QMinus : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![QMinus 0, QMinus 1, QMinus 2,
    (2 * p_out - pressure γ QMinus) / (γ - 1) +
      (1 / 2 : ℝ) * QMinus 0 * (velX QMinus ^ 2 + velY QMinus ^ 2)]

theorem outflowGhostState_def (γ p_out : ℝ) (QMinus : Fin 4 → ℝ) :
    outflowGhostState γ p_out QMinus =
      ![QMinus 0, QMinus 1, QMinus 2,
        (2 * p_out - pressure γ QMinus) / (γ - 1) +
          (1 / 2 : ℝ) * QMinus 0 * (velX QMinus ^ 2 + velY QMinus ^ 2)] := rfl

@[simp, grind =]
theorem outflowGhostState_density (γ p_out : ℝ) (QMinus : Fin 4 → ℝ) :
    outflowGhostState γ p_out QMinus 0 = QMinus 0 := rfl

theorem outflowGhostState_velVec (γ p_out : ℝ) (QMinus : Fin 4 → ℝ) :
    velVec (outflowGhostState γ p_out QMinus) = velVec QMinus := by
  ext i; fin_cases i <;> rfl

/-- Pressure of `outflowGhostState γ p_out QMinus` equals `2 p_out - p(Q^-)`, so the arithmetic
interface average of interior and ghost pressures equals the target exit pressure `p_out`. -/
theorem outflowGhostState_pressure {γ : ℝ} (hγ : γ - 1 ≠ 0) (p_out : ℝ)
    {QMinus : Fin 4 → ℝ} (hρ : QMinus 0 ≠ 0) :
    pressure γ (outflowGhostState γ p_out QMinus) = 2 * p_out - pressure γ QMinus := by
  have hvx : velX (outflowGhostState γ p_out QMinus) = velX QMinus := rfl
  have hvy : velY (outflowGhostState γ p_out QMinus) = velY QMinus := rfl
  have hρ' : outflowGhostState γ p_out QMinus 0 ≠ 0 := hρ
  rw [pressure_eq_totalEnergy_sub_kinetic γ hρ', hvx, hvy]
  change (γ - 1) * (((2 * p_out - pressure γ QMinus) / (γ - 1) +
      (1 / 2 : ℝ) * QMinus 0 * (velX QMinus ^ 2 + velY QMinus ^ 2)) -
    QMinus 0 * (velX QMinus ^ 2 + velY QMinus ^ 2) / 2) = _
  field_simp
  ring

theorem outflow_avg_pressure_eq {γ : ℝ} (hγ : γ - 1 ≠ 0) (p_out : ℝ)
    {QMinus : Fin 4 → ℝ} (hρ : QMinus 0 ≠ 0) :
    scalarAvg (pressure γ QMinus) (pressure γ (outflowGhostState γ p_out QMinus)) = p_out := by
  rw [outflowGhostState_pressure hγ p_out hρ, scalarAvg_def]
  ring

/-- Physical admissibility of `outflowGhostState γ p_out QMinus` for `1 < γ`, `0 < QMinus 0`,
and positive reflected pressure margin `pressure γ QMinus < 2 * p_out`. -/
theorem outflowGhostState_isAdmissible {γ p_out : ℝ} (hγ : 1 < γ)
    {QMinus : Fin 4 → ℝ} (hρ : 0 < QMinus 0) (hp : pressure γ QMinus < 2 * p_out) :
    IsAdmissibleState (outflowGhostState γ p_out QMinus) := by
  rw [isAdmissibleState_def]
  refine ⟨hρ, ?_⟩
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have h_eq : internalEnergy (outflowGhostState γ p_out QMinus) =
      (2 * p_out - pressure γ QMinus) / ((γ - 1) * QMinus 0) := by
    have hp_eq := outflowGhostState_pressure hγ1.ne' p_out hρ.ne'
    rw [pressure_def, outflowGhostState_density] at hp_eq
    have hden : (γ - 1) * QMinus 0 ≠ 0 := mul_ne_zero hγ1.ne' hρ.ne'
    field_simp [hden]
    linarith
  rw [h_eq]
  exact div_pos (sub_pos.mpr hp) (mul_pos hγ1 hρ)

end OutflowBoundary

/-! ### 4. Adiabatic Viscous No-Slip Wall Boundary (`BC:adiabatic_wall`) -/

section AdiabaticWallBoundary

/-- Tangential projection `∇e_h^+ = ∇e_h^- - (∇e_h^- · n) n` of the internal energy gradient onto
an adiabatic wall with unit normal `n` (`BC:adiabatic_wall`, line 539). -/
noncomputable def wallProjectedEnergyGrad (QMinus : Fin 4 → ℝ) (DQMinus : Fin 4 → Fin 2 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let ge : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (internalEnergyGrad QMinus DQMinus)
  ge - ⟪ge, n⟫_ℝ • n

theorem wallProjectedEnergyGrad_def (QMinus : Fin 4 → ℝ) (DQMinus : Fin 4 → Fin 2 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    wallProjectedEnergyGrad QMinus DQMinus n =
      let ge : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (internalEnergyGrad QMinus DQMinus)
      ge - ⟪ge, n⟫_ℝ • n := rfl

/-- For a unit wall normal `‖n‖ = 1`, the normal derivative `∇e_h^+ · n` vanishes identically. -/
theorem inner_wallProjectedEnergyGrad_normal (QMinus : Fin 4 → ℝ) (DQMinus : Fin 4 → Fin 2 → ℝ)
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    ⟪wallProjectedEnergyGrad QMinus DQMinus n, n⟫_ℝ = 0 := by
  simp only [wallProjectedEnergyGrad, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]

/-- Physically consistent no-slip adiabatic wall ghost state (`BC:adiabatic_wall` prose, line 539):
zero velocity `(u_h^+, v_h^+) = (0, 0)` with density `ρ_h^+ = ρ_h^-` and specific internal energy
`e_h^+ = e_h^-`, giving `Q_h^+ = (ρ_h^-, 0, 0, ρ_h^- e_h^-)`. -/
noncomputable def adiabaticWallGhostState (QMinus : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![QMinus 0, 0, 0, QMinus 0 * internalEnergy QMinus]

theorem adiabaticWallGhostState_def (QMinus : Fin 4 → ℝ) :
    adiabaticWallGhostState QMinus = ![QMinus 0, 0, 0, QMinus 0 * internalEnergy QMinus] := rfl

@[simp, grind =]
theorem adiabaticWallGhostState_density (QMinus : Fin 4 → ℝ) :
    adiabaticWallGhostState QMinus 0 = QMinus 0 := rfl

/-- `adiabaticWallGhostState QMinus` equals
`conservedOfPrimitives (QMinus 0) 0 0 (internalEnergy QMinus)`. -/
private theorem adiabaticWallGhostState_eq_conservedOfPrimitives (QMinus : Fin 4 → ℝ) :
    adiabaticWallGhostState QMinus =
      conservedOfPrimitives (QMinus 0) 0 0 (internalEnergy QMinus) := by
  ext m; fin_cases m <;> simp [adiabaticWallGhostState_def]

/-- No-slip velocity `velVec (adiabaticWallGhostState QMinus) = 0`. -/
@[simp]
theorem adiabaticWallGhostState_velVec (QMinus : Fin 4 → ℝ) :
    velVec (adiabaticWallGhostState QMinus) = 0 := by
  ext i; fin_cases i <;> simp [velVec_zero, velVec_one, velX_def, velY_def,
    adiabaticWallGhostState_def]

/-- Preservation of specific internal energy `e_h^+ = e_h^-` across the adiabatic wall. -/
theorem adiabaticWallGhostState_internalEnergy {QMinus : Fin 4 → ℝ} (hρ : QMinus 0 ≠ 0) :
    internalEnergy (adiabaticWallGhostState QMinus) = internalEnergy QMinus := by
  rw [adiabaticWallGhostState_eq_conservedOfPrimitives,
    internalEnergy_conservedOfPrimitives hρ]

/-- Preservation of temperature `T_h^+ = T_h^-` across the adiabatic wall. -/
theorem adiabaticWallGhostState_temperature (c_v : ℝ) {QMinus : Fin 4 → ℝ} (hρ : QMinus 0 ≠ 0) :
    temperature c_v (adiabaticWallGhostState QMinus) = temperature c_v QMinus := by
  rw [temperature_def, temperature_def, adiabaticWallGhostState_internalEnergy hρ]

/-- Preservation of static pressure `p_h^+ = p_h^-` across the adiabatic wall. -/
theorem adiabaticWallGhostState_pressure (γ : ℝ) {QMinus : Fin 4 → ℝ} (hρ : QMinus 0 ≠ 0) :
    pressure γ (adiabaticWallGhostState QMinus) = pressure γ QMinus := by
  rw [pressure_def, pressure_def, adiabaticWallGhostState_density,
    adiabaticWallGhostState_internalEnergy hρ]

/-- Physical admissibility of `adiabaticWallGhostState QMinus` whenever `QMinus` is admissible. -/
theorem adiabaticWallGhostState_isAdmissible {QMinus : Fin 4 → ℝ}
    (hQ : IsAdmissibleState QMinus) :
    IsAdmissibleState (adiabaticWallGhostState QMinus) := by
  rw [isAdmissibleState_def, adiabaticWallGhostState_density,
    adiabaticWallGhostState_internalEnergy hQ.density_ne_zero]
  exact ⟨hQ.density_pos, hQ.internalEnergy_pos⟩

/-- Consistent adiabatic wall ghost conserved gradient `∂_{x_i} Q_h^+` (`BC:adiabatic_wall`
repaired with the `1/2` kinetic-energy factor):
`∂_{x_i} E_h^+ = (∂_{x_i} ρ_h^-) e_h^- + ρ_h^- (∂_{x_i} e_h^+) +
∂_{x_i}(½ ρ_h^- ((u_h^-)^2 + (v_h^-)^2))`. -/
noncomputable def adiabaticWallGhostGrad (QMinus : Fin 4 → ℝ) (DQMinus : Fin 4 → Fin 2 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) (m : Fin 4) (i : Fin 2) : ℝ :=
  match m with
  | 0 => DQMinus 0 i
  | 1 => DQMinus 1 i
  | 2 => DQMinus 2 i
  | 3 =>
      DQMinus 0 i * internalEnergy QMinus +
        QMinus 0 * wallProjectedEnergyGrad QMinus DQMinus n i +
        (velX QMinus * DQMinus 1 i + velY QMinus * DQMinus 2 i -
          (1 / 2 : ℝ) * (velX QMinus ^ 2 + velY QMinus ^ 2) * DQMinus 0 i)

/-- Reconstructing `internalEnergyGrad` at `QMinus` from `adiabaticWallGhostGrad` recovers
`wallProjectedEnergyGrad` exactly (verified because the `1/2` kinetic-energy factor is retained). -/
theorem internalEnergyGrad_adiabaticWall_eq {QMinus : Fin 4 → ℝ} (hρ : QMinus 0 ≠ 0)
    (DQMinus : Fin 4 → Fin 2 → ℝ) (n : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    internalEnergyGrad QMinus (adiabaticWallGhostGrad QMinus DQMinus n) i =
      wallProjectedEnergyGrad QMinus DQMinus n i := by
  rw [internalEnergyGrad_def]
  dsimp only [adiabaticWallGhostGrad]
  field_simp
  ring

/-- Zero normal heat flux `-(μ γ / Pr) (∇e_h^+ · n) = 0` at the adiabatic wall (`‖n‖ = 1`). -/
theorem adiabaticWall_normal_heat_flux_zero (γ Pr μ : ℝ) {QMinus : Fin 4 → ℝ} (hρ : QMinus 0 ≠ 0)
    (DQMinus : Fin 4 → Fin 2 → ℝ) {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    (μ * γ / Pr) *
      ⟪WithLp.toLp 2 (internalEnergyGrad QMinus (adiabaticWallGhostGrad QMinus DQMinus n)),
        n⟫_ℝ = 0 := by
  have heq : WithLp.toLp 2 (internalEnergyGrad QMinus (adiabaticWallGhostGrad QMinus DQMinus n)) =
      wallProjectedEnergyGrad QMinus DQMinus n := by
    ext i
    exact internalEnergyGrad_adiabaticWall_eq hρ DQMinus n i
  rw [heq, inner_wallProjectedEnergyGrad_normal QMinus DQMinus hn, mul_zero]

/-- Exact Fréchet derivative of kinetic energy density `½ ρ (u² + v²)` with respect to spatial
coordinate `i : Fin 2`, confirming the `½` kinetic-energy gradient term in
`adiabaticWallGhostGrad`. -/
theorem fderiv_kineticEnergy_single {Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hQ : DifferentiableAt ℝ Q x) (hρ : Q x 0 ≠ 0) (i : Fin 2) :
    fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * Q y 0 * (velX (Q y) ^ 2 + velY (Q y) ^ 2)) x
        (EuclideanSpace.single i 1) =
      velX (Q x) * spatialFieldGrad Q x 1 i + velY (Q x) * spatialFieldGrad Q x 2 i -
        (1 / 2 : ℝ) * (velX (Q x) ^ 2 + velY (Q x) ^ 2) * spatialFieldGrad Q x 0 i := by
  have h0 : DifferentiableAt ℝ (fun y ↦ Q y 0) x := differentiableAt_pi.mp hQ 0
  have hu : DifferentiableAt ℝ (fun y ↦ velX (Q y)) x := differentiableAt_velX_comp hQ hρ
  have hv : DifferentiableAt ℝ (fun y ↦ velY (Q y)) x := differentiableAt_velY_comp hQ hρ
  have hke : HasFDerivAt
      (fun y ↦ ((1 / 2 : ℝ) * Q y 0) * (velX (Q y) ^ 2 + velY (Q y) ^ 2))
      (((1 / 2 : ℝ) * Q x 0) •
          ((((2 : ℕ) • velX (Q x) ^ 1) • fderiv ℝ (fun y ↦ velX (Q y)) x) +
           (((2 : ℕ) • velY (Q x) ^ 1) • fderiv ℝ (fun y ↦ velY (Q y)) x)) +
        (velX (Q x) ^ 2 + velY (Q x) ^ 2) • ((1 / 2 : ℝ) • fderiv ℝ (fun y ↦ Q y 0) x)) x :=
    (h0.hasFDerivAt.const_mul (1 / 2 : ℝ)).mul ((hu.hasFDerivAt.pow 2).add (hv.hasFDerivAt.pow 2))
  have hke_eq : (fun y ↦ (1 / 2 : ℝ) * Q y 0 * (velX (Q y) ^ 2 + velY (Q y) ^ 2)) =
      fun y ↦ ((1 / 2 : ℝ) * Q y 0) * (velX (Q y) ^ 2 + velY (Q y) ^ 2) := rfl
  rw [hke_eq, hke.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_one,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [fderiv_velX_comp_single hQ hρ i, fderiv_velY_comp_single hQ hρ i,
    velXGrad_def, velYGrad_def, ← spatialFieldGrad_apply Q x 0 i]
  field_simp
  ring

end AdiabaticWallBoundary

/-! ### 5. Symmetry Plane Boundary (`BC:symmetry_plane`) -/

section SymmetryPlaneBoundary

/-- Householder mirror reflection `v - 2 (v · n) n` of a 2D vector across the symmetry plane with
normal `n`. -/
noncomputable def reflectAcrossNormal (n v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  v - (2 * ⟪v, n⟫_ℝ) • n

theorem reflectAcrossNormal_def (n v : EuclideanSpace ℝ (Fin 2)) :
    reflectAcrossNormal n v = v - (2 * ⟪v, n⟫_ℝ) • n := rfl

/-- Reflection negates the normal component `reflectAcrossNormal n v · n = -(v · n)` when `‖n‖ = 1`.
-/
theorem inner_reflectAcrossNormal_normal {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪reflectAcrossNormal n v, n⟫_ℝ = -⟪v, n⟫_ℝ := by
  simp only [reflectAcrossNormal, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  ring

/-- Reflection preserves any tangential component (`⟪t, n⟫ = 0`). -/
theorem inner_reflectAcrossNormal_tangent {n t : EuclideanSpace ℝ (Fin 2)}
    (ht : ⟪t, n⟫_ℝ = 0) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪reflectAcrossNormal n v, t⟫_ℝ = ⟪v, t⟫_ℝ := by
  have hnt : ⟪n, t⟫_ℝ = 0 := by rwa [real_inner_comm]
  simp [reflectAcrossNormal, inner_sub_left, real_inner_smul_left, hnt]

/-- Reflection is an Euclidean isometry (`‖reflectAcrossNormal n v‖ = ‖v‖`) when `‖n‖ = 1`. -/
theorem norm_reflectAcrossNormal {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖reflectAcrossNormal n v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), reflectAcrossNormal, norm_sub_sq_real,
    norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs, real_inner_smul_right]
  ring

/-- Reflection is an involution (`reflectAcrossNormal n (reflectAcrossNormal n v) = v`) when
`‖n‖ = 1`. -/
theorem reflectAcrossNormal_involutive {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    reflectAcrossNormal n (reflectAcrossNormal n v) = v := by
  rw [reflectAcrossNormal, inner_reflectAcrossNormal_normal hn, reflectAcrossNormal]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Symmetry-plane ghost state (`BC:symmetry_plane`):
`Q_h^+ = (ρ_h^-, ρ_h^- (u_h^- - 2 (u_h^- · n) n_1), ρ_h^- (v_h^- - 2 (u_h^- · n) n_2), E_h^-)`. -/
noncomputable def symmetryPlaneGhostState (n : EuclideanSpace ℝ (Fin 2))
    (QMinus : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let uRefl := reflectAcrossNormal n (velVec QMinus)
  ![QMinus 0, QMinus 0 * uRefl 0, QMinus 0 * uRefl 1, QMinus 3]

theorem symmetryPlaneGhostState_def (n : EuclideanSpace ℝ (Fin 2)) (QMinus : Fin 4 → ℝ) :
    symmetryPlaneGhostState n QMinus =
      let uRefl := reflectAcrossNormal n (velVec QMinus)
      ![QMinus 0, QMinus 0 * uRefl 0, QMinus 0 * uRefl 1, QMinus 3] := rfl

@[simp, grind =]
theorem symmetryPlaneGhostState_density (n : EuclideanSpace ℝ (Fin 2)) (QMinus : Fin 4 → ℝ) :
    symmetryPlaneGhostState n QMinus 0 = QMinus 0 := rfl

@[simp, grind =]
theorem symmetryPlaneGhostState_totalEnergy (n : EuclideanSpace ℝ (Fin 2)) (QMinus : Fin 4 → ℝ) :
    symmetryPlaneGhostState n QMinus 3 = QMinus 3 := rfl

/-- Velocity of `symmetryPlaneGhostState` is the mirror reflection `reflectAcrossNormal n u^-`. -/
theorem symmetryPlaneGhostState_velVec (n : EuclideanSpace ℝ (Fin 2))
    {QMinus : Fin 4 → ℝ} (hρ : QMinus 0 ≠ 0) :
    velVec (symmetryPlaneGhostState n QMinus) = reflectAcrossNormal n (velVec QMinus) := by
  ext i
  fin_cases i
  · change symmetryPlaneGhostState n QMinus 1 / symmetryPlaneGhostState n QMinus 0 = _
    dsimp [symmetryPlaneGhostState]
    field_simp
  · change symmetryPlaneGhostState n QMinus 2 / symmetryPlaneGhostState n QMinus 0 = _
    dsimp [symmetryPlaneGhostState]
    field_simp

/-- Average normal velocity `{{u_h}} · n` across a symmetry plane vanishes identically (`‖n‖ = 1`).
-/
theorem symmetryPlaneGhostState_normal_vel {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    {QMinus : Fin 4 → ℝ} (hρ : QMinus 0 ≠ 0) :
    ⟪(1 / 2 : ℝ) • (velVec QMinus + velVec (symmetryPlaneGhostState n QMinus)), n⟫_ℝ = 0 := by
  rw [symmetryPlaneGhostState_velVec n hρ, real_inner_smul_left, inner_add_left,
    inner_reflectAcrossNormal_normal hn]
  ring

/-- Because mirror reflection preserves kinetic energy `‖u^+‖² = ‖u^-‖²`, `symmetryPlaneGhostState`
preserves specific internal energy `e_h^+ = e_h^-`. -/
theorem symmetryPlaneGhostState_internalEnergy {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    {QMinus : Fin 4 → ℝ} (hρ : QMinus 0 ≠ 0) :
    internalEnergy (symmetryPlaneGhostState n QMinus) = internalEnergy QMinus := by
  rw [internalEnergy_eq_norm_velVec_sq, internalEnergy_eq_norm_velVec_sq,
    symmetryPlaneGhostState_density, symmetryPlaneGhostState_totalEnergy,
    symmetryPlaneGhostState_velVec n hρ, norm_reflectAcrossNormal hn]

/-- Symmetry-plane ghost state preserves static pressure `p_h^+ = p_h^-`. -/
theorem symmetryPlaneGhostState_pressure (γ : ℝ) {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    {QMinus : Fin 4 → ℝ} (hρ : QMinus 0 ≠ 0) :
    pressure γ (symmetryPlaneGhostState n QMinus) = pressure γ QMinus := by
  rw [pressure_def, pressure_def, symmetryPlaneGhostState_density,
    symmetryPlaneGhostState_internalEnergy hn hρ]

/-- Physical admissibility of `symmetryPlaneGhostState n QMinus` for unit normal `‖n‖ = 1` and
admissible `QMinus`. -/
theorem symmetryPlaneGhostState_isAdmissible {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    {QMinus : Fin 4 → ℝ} (hQ : IsAdmissibleState QMinus) :
    IsAdmissibleState (symmetryPlaneGhostState n QMinus) := by
  rw [isAdmissibleState_def, symmetryPlaneGhostState_density,
    symmetryPlaneGhostState_internalEnergy hn hQ.density_ne_zero]
  exact ⟨hQ.density_pos, hQ.internalEnergy_pos⟩

/-- Dimensionally consistent mirror-reflection ghost gradient `∂_{x_i} Q_h^+` across a symmetry
plane with unit normal `n` (repairing line 572 of `BC:symmetry_plane`):
- Scalar conserved variables (`ρ` for `m = 0` and `E` for `m = 3`) are even under mirror reflection
  `x ↦ R_n x`, so `∇Q_h^{+(m)} = R_n (∇Q_h^{-(m)}) = reflectAcrossNormal n (∇Q_h^{-(m)})`;
- Momentum `(ρ u, ρ v)` (`m = 1, 2`) is a vector field odd in the normal direction, so its Jacobian
  transforms by conjugation `D(Q_h^+)_{1..2} = R_n ∘ D(Q_h^-)_{1..2} ∘ R_n`. -/
noncomputable def symmetryPlaneGhostGrad (n : EuclideanSpace ℝ (Fin 2))
    (dQMinus : Fin 4 → EuclideanSpace ℝ (Fin 2)) (m : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match m with
  | 0 => reflectAcrossNormal n (dQMinus 0)
  | 1 =>
      let col0 := reflectAcrossNormal n (WithLp.toLp 2 ![dQMinus 1 0, dQMinus 2 0])
      let col1 := reflectAcrossNormal n (WithLp.toLp 2 ![dQMinus 1 1, dQMinus 2 1])
      reflectAcrossNormal n (WithLp.toLp 2 ![col0 0, col1 0])
  | 2 =>
      let col0 := reflectAcrossNormal n (WithLp.toLp 2 ![dQMinus 1 0, dQMinus 2 0])
      let col1 := reflectAcrossNormal n (WithLp.toLp 2 ![dQMinus 1 1, dQMinus 2 1])
      reflectAcrossNormal n (WithLp.toLp 2 ![col0 1, col1 1])
  | 3 => reflectAcrossNormal n (dQMinus 3)

@[simp]
theorem symmetryPlaneGhostGrad_zero (n : EuclideanSpace ℝ (Fin 2))
    (dQMinus : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    symmetryPlaneGhostGrad n dQMinus 0 = reflectAcrossNormal n (dQMinus 0) := rfl

theorem symmetryPlaneGhostGrad_one (n : EuclideanSpace ℝ (Fin 2))
    (dQMinus : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    symmetryPlaneGhostGrad n dQMinus 1 =
      let col0 := reflectAcrossNormal n (WithLp.toLp 2 ![dQMinus 1 0, dQMinus 2 0])
      let col1 := reflectAcrossNormal n (WithLp.toLp 2 ![dQMinus 1 1, dQMinus 2 1])
      reflectAcrossNormal n (WithLp.toLp 2 ![col0 0, col1 0]) := rfl

theorem symmetryPlaneGhostGrad_two (n : EuclideanSpace ℝ (Fin 2))
    (dQMinus : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    symmetryPlaneGhostGrad n dQMinus 2 =
      let col0 := reflectAcrossNormal n (WithLp.toLp 2 ![dQMinus 1 0, dQMinus 2 0])
      let col1 := reflectAcrossNormal n (WithLp.toLp 2 ![dQMinus 1 1, dQMinus 2 1])
      reflectAcrossNormal n (WithLp.toLp 2 ![col0 1, col1 1]) := rfl

@[simp]
theorem symmetryPlaneGhostGrad_three (n : EuclideanSpace ℝ (Fin 2))
    (dQMinus : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    symmetryPlaneGhostGrad n dQMinus 3 = reflectAcrossNormal n (dQMinus 3) := rfl

/-- Average normal density derivative `{{∇ρ_h}} · n = 0` at a symmetry plane (`‖n‖ = 1`). -/
theorem symmetryPlane_normal_grad_density_zero {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (dQMinus : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    ⟪(1 / 2 : ℝ) • (dQMinus 0 + symmetryPlaneGhostGrad n dQMinus 0), n⟫_ℝ = 0 := by
  simp only [symmetryPlaneGhostGrad, real_inner_smul_left, inner_add_left,
    inner_reflectAcrossNormal_normal hn]
  ring

/-- Average normal total-energy derivative `{{∇E_h}} · n = 0` at a symmetry plane (`‖n‖ = 1`). -/
theorem symmetryPlane_normal_grad_energy_zero {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (dQMinus : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    ⟪(1 / 2 : ℝ) • (dQMinus 3 + symmetryPlaneGhostGrad n dQMinus 3), n⟫_ℝ = 0 := by
  simp only [symmetryPlaneGhostGrad, real_inner_smul_left, inner_add_left,
    inner_reflectAcrossNormal_normal hn]
  ring

end SymmetryPlaneBoundary

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete inflow/farfield boundary witness on `witnessState` and `witnessTriLower` (`e = 0`,
outward unit normal `(1, 0)`): `inflowFarfieldGhostState` is admissible and `nsDDGGradFlux`
degenerates to the IPDG formula. -/
theorem witnessState_inflow_degeneracy
    (dQ : Fin 4 → EuclideanSpace ℝ (Fin 2)) (d2Q : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (m : Fin 4) :
    let Qinf := inflowFarfieldGhostState airGamma 1 1 0 1
    let n := triangleEdgeNormal witnessTriLower 0
    IsAdmissibleState Qinf ∧
      nsDDGGradFlux 4 0 1 witnessState Qinf dQ dQ d2Q d2Q n m =
        (4 * (stateJump witnessState Qinf m / 1)) • n + dQ m :=
  ⟨inflowFarfieldGhostState_isAdmissible one_lt_airGamma zero_lt_one zero_lt_one 1 0,
   nsDDGGradFlux_eq_ipdg_of_eq_derivs 4 0 1 witnessState _ dQ d2Q _ m⟩

/-- Concrete adiabatic viscous wall witness on `witnessState` and `witnessTriLower` (`e = 2`,
bottom wall): no-slip ghost velocity, preserved internal energy/pressure, and zero normal heat
flux. -/
theorem witnessState_adiabaticWall_zero_heat_flux (DQMinus : Fin 4 → Fin 2 → ℝ) :
    let n := triangleEdgeNormal witnessTriLower 2
    velVec (adiabaticWallGhostState witnessState) = 0 ∧
      pressure airGamma (adiabaticWallGhostState witnessState) = pressure airGamma witnessState ∧
      (1 * airGamma / airPrandtl) *
        ⟪WithLp.toLp 2
            (internalEnergyGrad witnessState (adiabaticWallGhostGrad witnessState DQMinus n)),
          n⟫_ℝ = 0 :=
  ⟨adiabaticWallGhostState_velVec witnessState,
   adiabaticWallGhostState_pressure airGamma witnessState_isAdmissible.density_ne_zero,
   adiabaticWall_normal_heat_flux_zero airGamma airPrandtl 1
     witnessState_isAdmissible.density_ne_zero DQMinus
     (norm_triangleEdgeNormal witnessTriLower 2)⟩

/-- Concrete symmetry-plane witness on `witnessState` and `witnessTriLower` (`e = 2`): zero average
normal velocity, preserved static pressure, and zero average normal density/energy gradients. -/
theorem witnessState_symmetryPlane_impermeable (dQMinus : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    let n := triangleEdgeNormal witnessTriLower 2
    ⟪(1 / 2 : ℝ) • (velVec witnessState + velVec (symmetryPlaneGhostState n witnessState)), n⟫_ℝ =
        0 ∧
      pressure airGamma (symmetryPlaneGhostState n witnessState) = pressure airGamma witnessState ∧
      ⟪(1 / 2 : ℝ) • (dQMinus 0 + symmetryPlaneGhostGrad n dQMinus 0), n⟫_ℝ = 0 ∧
      ⟪(1 / 2 : ℝ) • (dQMinus 3 + symmetryPlaneGhostGrad n dQMinus 3), n⟫_ℝ = 0 := by
  have hn := norm_triangleEdgeNormal witnessTriLower 2
  have hρ := witnessState_isAdmissible.density_ne_zero
  exact ⟨symmetryPlaneGhostState_normal_vel hn hρ,
    symmetryPlaneGhostState_pressure airGamma hn hρ,
    symmetryPlane_normal_grad_density_zero hn dQMinus,
    symmetryPlane_normal_grad_energy_zero hn dQMinus⟩

end NonVacuityWitnesses

end Papers.arxiv_2104_09767
