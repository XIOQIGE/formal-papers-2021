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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# 2D Compressible Navier–Stokes States, Equations of State, and Sutherland Viscosity

Formalization of conserved and primitive state variables, the calorically perfect ideal-gas
equation of state, physical admissibility, and Sutherland's dynamic viscosity law from Section 2.2
of Mustafa E. Danis and Jue Yan, *A new direct discontinuous Galerkin method with interface
correction for two-dimensional compressible Navier-Stokes equations* (`arXiv:2104.09767v1`).

## Main declarations

- **Conserved variables & constants**: `density`, `xMomentum`, `yMomentum`, `totalEnergy`,
  `airGamma`, `one_lt_airGamma`, `airPrandtl`, `airPrandtl_pos`, `spatialFieldGrad`.
- **Primitive variables & equation of state**: `velX`, `velY`, `velVec`, `norm_velVec_sq`,
  `internalEnergy`, `internalEnergy_eq_norm_velVec_sq`, `pressure`, `pressure_eq_of_ne_zero`,
  `pressure_eq_totalEnergy_sub_kinetic`, `temperature`, `internalEnergy_eq_cv_mul_temperature`,
  `soundSpeed`, `soundSpeed_eq_sqrt_gamma_mul_internalEnergy`, `soundSpeed_nonneg`.
- **Admissible states & primitive reconstruction**: `IsAdmissibleState`, `isAdmissibleState_iff`,
  `IsAdmissibleState.density_pos`, `IsAdmissibleState.density_ne_zero`,
  `IsAdmissibleState.internalEnergy_pos`, `totalEnergy_eq`, `pressure_pos`, `soundSpeed_pos`,
  `soundSpeed_sq_eq`, `temperature_pos`, `conservedOfPrimitives`, `velX_conservedOfPrimitives`,
  `velY_conservedOfPrimitives`, `internalEnergy_conservedOfPrimitives`,
  `pressure_conservedOfPrimitives`, `temperature_conservedOfPrimitives`,
  `soundSpeed_conservedOfPrimitives`, `isAdmissibleState_conservedOfPrimitives`,
  `conservedOfPrimitives_primitives`.
- **Sutherland viscosity law**: `sutherlandViscosity`, `sutherlandViscosity_pos`,
  `hasDerivAt_sutherlandViscosity`, `deriv_sutherlandViscosity_pos`,
  `contDiffAt_sutherlandViscosity`, `sutherlandViscosityState`, `sutherlandViscosityState_pos`,
  `contDiffAt_sutherlandViscosityState`, `hasDerivAt_sutherlandViscosityState_totalEnergy`,
  `deriv_sutherlandViscosityState_totalEnergy_pos`,
  `fderiv_sutherlandViscosityState_single_three_eq`,
  `fderiv_sutherlandViscosityState_single_three_pos`.
- **Non-vacuity witnesses**: `witnessState`, `witnessState_isAdmissible`,
  `witnessState_pressure_air`, `witnessState_soundSpeed_air_sq`, `witnessState_sutherland_pos`,
  `witnessState_sutherland_totalEnergy_deriv_pos`.

## Source correspondence

- `A_New_DDGIC_method_for_compressible_NS.tex` (lines 216–268):
  - ``, ``: `density`, `xMomentum`, `yMomentum`, `totalEnergy`,
    `velX`, `velY`, `velVec`, `internalEnergy`, `pressure`, `temperature`, `soundSpeed`,
    `airGamma`, `airPrandtl`, `sutherlandViscosity`, `sutherlandViscosityState`.

## Formalization Notes

None for state definitions, equation of state, or Sutherland's viscosity law.
-/

@[expose] public section

namespace Papers.arxiv_2104_09767

open Set
open scoped ContDiff Matrix

/-! ### 1. Conserved Variables, Constants, and Spatial Gradients -/

section ConservedVariables

/-- Density component `ρ = Q 0` of the 2D compressible Navier–Stokes conserved state. -/
def density (Q : Fin 4 → ℝ) : ℝ := Q 0

/-- `x`-momentum component `ρ u = Q 1` of the conserved state. -/
def xMomentum (Q : Fin 4 → ℝ) : ℝ := Q 1

/-- `y`-momentum component `ρ v = Q 2` of the conserved state. -/
def yMomentum (Q : Fin 4 → ℝ) : ℝ := Q 2

/-- Total energy component `E = Q 3` of the conserved state. -/
def totalEnergy (Q : Fin 4 → ℝ) : ℝ := Q 3

theorem density_def (Q : Fin 4 → ℝ) : density Q = Q 0 := rfl

theorem xMomentum_def (Q : Fin 4 → ℝ) : xMomentum Q = Q 1 := rfl

theorem yMomentum_def (Q : Fin 4 → ℝ) : yMomentum Q = Q 2 := rfl

theorem totalEnergy_def (Q : Fin 4 → ℝ) : totalEnergy Q = Q 3 := rfl

/-- Specific heat ratio `γ = 1.4` for air. -/
noncomputable def airGamma : ℝ := 7 / 5

theorem airGamma_def : airGamma = 7 / 5 := rfl

/-- Air specific heat ratio satisfies `1 < γ`. -/
theorem one_lt_airGamma : 1 < airGamma := by
  rw [airGamma_def]
  norm_num

/-- Prandtl number `Pr = 0.72` for air. -/
noncomputable def airPrandtl : ℝ := 18 / 25

theorem airPrandtl_def : airPrandtl = 18 / 25 := rfl

/-- Air Prandtl number is strictly positive. -/
theorem airPrandtl_pos : 0 < airPrandtl := by
  rw [airPrandtl_def]
  norm_num

/-- Spatial gradient matrix `DQ m i = ∂_{x_i} Q^(m)` extracted from a field
`Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ` via Fréchet derivatives along the coordinate basis. -/
noncomputable def spatialFieldGrad
    (Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Fin 4 → Fin 2 → ℝ :=
  fun m i ↦ fderiv ℝ (fun y ↦ Q y m) x (EuclideanSpace.single i 1)

theorem spatialFieldGrad_def (Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialFieldGrad Q x =
      fun m i ↦ fderiv ℝ (fun y ↦ Q y m) x (EuclideanSpace.single i 1) :=
  rfl

@[simp, grind =]
theorem spatialFieldGrad_apply (Q : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 4) (i : Fin 2) :
    spatialFieldGrad Q x m i = fderiv ℝ (fun y ↦ Q y m) x (EuclideanSpace.single i 1) :=
  rfl

end ConservedVariables

/-! ### 2. Primitive Variables and Equations of State -/

section PrimitiveVariables

/-- Horizontal velocity component `u = (ρ u) / ρ` recovered from `Q`. -/
noncomputable def velX (Q : Fin 4 → ℝ) : ℝ := Q 1 / Q 0

/-- Vertical velocity component `v = (ρ v) / ρ` recovered from `Q`. -/
noncomputable def velY (Q : Fin 4 → ℝ) : ℝ := Q 2 / Q 0

/-- Planar velocity vector `u = (u, v)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def velVec (Q : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![velX Q, velY Q]

theorem velX_def (Q : Fin 4 → ℝ) : velX Q = Q 1 / Q 0 := rfl

theorem velY_def (Q : Fin 4 → ℝ) : velY Q = Q 2 / Q 0 := rfl

theorem velVec_def (Q : Fin 4 → ℝ) : velVec Q = WithLp.toLp 2 ![velX Q, velY Q] := rfl

@[simp, grind =]
theorem velVec_zero (Q : Fin 4 → ℝ) : velVec Q 0 = velX Q := rfl

@[simp, grind =]
theorem velVec_one (Q : Fin 4 → ℝ) : velVec Q 1 = velY Q := rfl

/-- Squared Euclidean norm `‖velVec Q‖^2 = u^2 + v^2` of the velocity vector. -/
theorem norm_velVec_sq (Q : Fin 4 → ℝ) : ‖velVec Q‖ ^ 2 = velX Q ^ 2 + velY Q ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, velVec_zero, velVec_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]

/-- Specific internal energy `e = E / ρ - (u^2 + v^2) / 2` recovered from `Q`. -/
noncomputable def internalEnergy (Q : Fin 4 → ℝ) : ℝ :=
  Q 3 / Q 0 - (velX Q ^ 2 + velY Q ^ 2) / 2

theorem internalEnergy_def (Q : Fin 4 → ℝ) :
    internalEnergy Q = Q 3 / Q 0 - (velX Q ^ 2 + velY Q ^ 2) / 2 :=
  rfl

/-- Specific internal energy in terms of total energy and the squared Euclidean speed. -/
theorem internalEnergy_eq_norm_velVec_sq (Q : Fin 4 → ℝ) :
    internalEnergy Q = Q 3 / Q 0 - ‖velVec Q‖ ^ 2 / 2 := by
  rw [internalEnergy_def, norm_velVec_sq]

/-- Ideal-gas static pressure `p = (γ - 1) ρ e`. -/
noncomputable def pressure (γ : ℝ) (Q : Fin 4 → ℝ) : ℝ :=
  (γ - 1) * Q 0 * internalEnergy Q

theorem pressure_def (γ : ℝ) (Q : Fin 4 → ℝ) :
    pressure γ Q = (γ - 1) * Q 0 * internalEnergy Q :=
  rfl

/-- Algebraic form `p = (γ - 1) (E - ((ρ u)^2 + (ρ v)^2) / (2 ρ))` when `Q 0 ≠ 0`. -/
theorem pressure_eq_of_ne_zero (γ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    pressure γ Q = (γ - 1) * (Q 3 - (Q 1 ^ 2 + Q 2 ^ 2) / (2 * Q 0)) := by
  rw [pressure_def, internalEnergy_def, velX_def, velY_def]
  field_simp

/-- Pressure expressed as `(γ - 1) (E - ρ (u^2 + v^2) / 2)` when `Q 0 ≠ 0`. -/
theorem pressure_eq_totalEnergy_sub_kinetic (γ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    pressure γ Q = (γ - 1) * (Q 3 - Q 0 * (velX Q ^ 2 + velY Q ^ 2) / 2) := by
  rw [pressure_def, internalEnergy_def]
  field_simp

/-- Temperature `T = e / c_v` from the calorically perfect gas relation `e = c_v T`. -/
noncomputable def temperature (c_v : ℝ) (Q : Fin 4 → ℝ) : ℝ :=
  internalEnergy Q / c_v

theorem temperature_def (c_v : ℝ) (Q : Fin 4 → ℝ) :
    temperature c_v Q = internalEnergy Q / c_v :=
  rfl

/-- Recovery of specific internal energy from `e = c_v T` when `c_v ≠ 0`. -/
theorem internalEnergy_eq_cv_mul_temperature {c_v : ℝ} (hcv : c_v ≠ 0) (Q : Fin 4 → ℝ) :
    internalEnergy Q = c_v * temperature c_v Q := by
  rw [temperature_def]
  field_simp

/-- Speed of sound `a = √(γ p / ρ)`. -/
noncomputable def soundSpeed (γ : ℝ) (Q : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (γ * pressure γ Q / Q 0)

theorem soundSpeed_def (γ : ℝ) (Q : Fin 4 → ℝ) :
    soundSpeed γ Q = Real.sqrt (γ * pressure γ Q / Q 0) :=
  rfl

/-- Ideal-gas formula `a = √(γ (γ - 1) e)` when `Q 0 ≠ 0`. -/
theorem soundSpeed_eq_sqrt_gamma_mul_internalEnergy (γ : ℝ) {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    soundSpeed γ Q = Real.sqrt (γ * (γ - 1) * internalEnergy Q) := by
  rw [soundSpeed_def, pressure_def]
  congr 1
  field_simp

/-- The speed of sound is always nonnegative. -/
theorem soundSpeed_nonneg (γ : ℝ) (Q : Fin 4 → ℝ) : 0 ≤ soundSpeed γ Q :=
  Real.sqrt_nonneg _

end PrimitiveVariables

/-! ### 3. State Admissibility and Primitive-to-Conserved Reconstruction -/

section StateAdmissibility

/-- Physical admissibility of a conserved state `Q : Fin 4 → ℝ`: positive density `0 < ρ` and
positive specific internal energy `0 < e`. -/
def IsAdmissibleState (Q : Fin 4 → ℝ) : Prop :=
  0 < Q 0 ∧ 0 < internalEnergy Q

theorem isAdmissibleState_def (Q : Fin 4 → ℝ) :
    IsAdmissibleState Q ↔ 0 < Q 0 ∧ 0 < internalEnergy Q :=
  Iff.rfl

/-- Characterization of admissibility directly in conserved variables:
`0 < Q 0 ∧ ((Q 1)^2 + (Q 2)^2) / (2 * Q 0) < Q 3`. -/
@[simp, grind =]
theorem isAdmissibleState_iff (Q : Fin 4 → ℝ) :
    IsAdmissibleState Q ↔ 0 < Q 0 ∧ (Q 1 ^ 2 + Q 2 ^ 2) / (2 * Q 0) < Q 3 := by
  rw [isAdmissibleState_def, internalEnergy_def, velX_def, velY_def]
  constructor
  · rintro ⟨hρ, he⟩
    refine ⟨hρ, ?_⟩
    have hmul : 0 < (Q 3 / Q 0 - ((Q 1 / Q 0) ^ 2 + (Q 2 / Q 0) ^ 2) / 2) * Q 0 :=
      mul_pos he hρ
    have hsub : (Q 1 ^ 2 + Q 2 ^ 2) / (2 * Q 0) =
        ((Q 1 / Q 0) ^ 2 + (Q 2 / Q 0) ^ 2) / 2 * Q 0 := by
      field_simp [hρ.ne']
    have hq : Q 3 = Q 3 / Q 0 * Q 0 := by field_simp [hρ.ne']
    linarith
  · rintro ⟨hρ, hE⟩
    refine ⟨hρ, ?_⟩
    have hdiff : 0 < Q 3 - (Q 1 ^ 2 + Q 2 ^ 2) / (2 * Q 0) := sub_pos.mpr hE
    have hdiv : 0 < (Q 3 - (Q 1 ^ 2 + Q 2 ^ 2) / (2 * Q 0)) / Q 0 := div_pos hdiff hρ
    have heq : Q 3 / Q 0 - ((Q 1 / Q 0) ^ 2 + (Q 2 / Q 0) ^ 2) / 2 =
        (Q 3 - (Q 1 ^ 2 + Q 2 ^ 2) / (2 * Q 0)) / Q 0 := by
      field_simp [hρ.ne']
    linarith

theorem IsAdmissibleState.density_pos {Q : Fin 4 → ℝ} (hQ : IsAdmissibleState Q) : 0 < Q 0 :=
  hQ.1

theorem IsAdmissibleState.density_ne_zero {Q : Fin 4 → ℝ} (hQ : IsAdmissibleState Q) : Q 0 ≠ 0 :=
  hQ.1.ne'

theorem IsAdmissibleState.internalEnergy_pos {Q : Fin 4 → ℝ} (hQ : IsAdmissibleState Q) :
    0 < internalEnergy Q :=
  hQ.2

/-- Total energy identity `E = ρ e + (1 / 2) ρ (u^2 + v^2)` when `Q 0 ≠ 0`. -/
theorem totalEnergy_eq {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    Q 3 = Q 0 * internalEnergy Q + (1 / 2 : ℝ) * Q 0 * (velX Q ^ 2 + velY Q ^ 2) := by
  rw [internalEnergy_def]
  field_simp
  ring

/-- Static pressure is strictly positive for admissible states with `1 < γ`. -/
theorem pressure_pos {γ : ℝ} {Q : Fin 4 → ℝ} (hγ : 1 < γ) (hQ : IsAdmissibleState Q) :
    0 < pressure γ Q := by
  rw [pressure_def]
  exact mul_pos (mul_pos (sub_pos.mpr hγ) hQ.density_pos) hQ.internalEnergy_pos

/-- Speed of sound is strictly positive for admissible states with `1 < γ`. -/
theorem soundSpeed_pos {γ : ℝ} {Q : Fin 4 → ℝ} (hγ : 1 < γ) (hQ : IsAdmissibleState Q) :
    0 < soundSpeed γ Q := by
  rw [soundSpeed_def]
  apply Real.sqrt_pos.mpr
  exact div_pos (mul_pos (by linarith) (pressure_pos hγ hQ)) hQ.density_pos

/-- Squared speed of sound `a^2 = γ p / ρ` for admissible states with `1 < γ`. -/
theorem soundSpeed_sq_eq {γ : ℝ} {Q : Fin 4 → ℝ} (hγ : 1 < γ) (hQ : IsAdmissibleState Q) :
    soundSpeed γ Q ^ 2 = γ * pressure γ Q / Q 0 := by
  rw [soundSpeed_def]
  refine Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (pressure_pos hγ hQ).le)
    hQ.density_pos.le)

/-- Temperature is strictly positive for admissible states with `0 < c_v`. -/
theorem temperature_pos {c_v : ℝ} {Q : Fin 4 → ℝ} (hcv : 0 < c_v) (hQ : IsAdmissibleState Q) :
    0 < temperature c_v Q :=
  div_pos hQ.internalEnergy_pos hcv

/-- Reconstruct the conserved state vector `(ρ, ρ u, ρ v, ρ e + ρ (u^2 + v^2) / 2)` from
primitive variables `(ρ, u, v, e)`. -/
noncomputable def conservedOfPrimitives (ρ u v e : ℝ) : Fin 4 → ℝ :=
  ![ρ, ρ * u, ρ * v, ρ * e + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)]

theorem conservedOfPrimitives_def (ρ u v e : ℝ) :
    conservedOfPrimitives ρ u v e =
      ![ρ, ρ * u, ρ * v, ρ * e + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)] :=
  rfl

@[simp, grind =]
theorem conservedOfPrimitives_zero (ρ u v e : ℝ) :
    conservedOfPrimitives ρ u v e 0 = ρ :=
  rfl

@[simp, grind =]
theorem conservedOfPrimitives_one (ρ u v e : ℝ) :
    conservedOfPrimitives ρ u v e 1 = ρ * u :=
  rfl

@[simp, grind =]
theorem conservedOfPrimitives_two (ρ u v e : ℝ) :
    conservedOfPrimitives ρ u v e 2 = ρ * v :=
  rfl

@[simp, grind =]
theorem conservedOfPrimitives_three (ρ u v e : ℝ) :
    conservedOfPrimitives ρ u v e 3 = ρ * e + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) :=
  rfl

/-- Horizontal velocity round-trip identity for `conservedOfPrimitives` when `ρ ≠ 0`. -/
theorem velX_conservedOfPrimitives {ρ u v e : ℝ} (hρ : ρ ≠ 0) :
    velX (conservedOfPrimitives ρ u v e) = u := by
  rw [velX_def, conservedOfPrimitives_one, conservedOfPrimitives_zero]
  field_simp

/-- Vertical velocity round-trip identity for `conservedOfPrimitives` when `ρ ≠ 0`. -/
theorem velY_conservedOfPrimitives {ρ u v e : ℝ} (hρ : ρ ≠ 0) :
    velY (conservedOfPrimitives ρ u v e) = v := by
  rw [velY_def, conservedOfPrimitives_two, conservedOfPrimitives_zero]
  field_simp

/-- Specific internal energy round-trip identity for `conservedOfPrimitives` when `ρ ≠ 0`. -/
theorem internalEnergy_conservedOfPrimitives {ρ u v e : ℝ} (hρ : ρ ≠ 0) :
    internalEnergy (conservedOfPrimitives ρ u v e) = e := by
  rw [internalEnergy_def, velX_conservedOfPrimitives hρ, velY_conservedOfPrimitives hρ,
    conservedOfPrimitives_three, conservedOfPrimitives_zero]
  field_simp
  ring

/-- Static pressure of a reconstructed state `conservedOfPrimitives ρ u v e` when `ρ ≠ 0`. -/
theorem pressure_conservedOfPrimitives (γ : ℝ) {ρ u v e : ℝ} (hρ : ρ ≠ 0) :
    pressure γ (conservedOfPrimitives ρ u v e) = (γ - 1) * ρ * e := by
  rw [pressure_def, conservedOfPrimitives_zero, internalEnergy_conservedOfPrimitives hρ]

/-- Temperature of a reconstructed state `conservedOfPrimitives ρ u v e` when `ρ ≠ 0`. -/
theorem temperature_conservedOfPrimitives (c_v : ℝ) {ρ u v e : ℝ} (hρ : ρ ≠ 0) :
    temperature c_v (conservedOfPrimitives ρ u v e) = e / c_v := by
  rw [temperature_def, internalEnergy_conservedOfPrimitives hρ]

/-- Speed of sound of a reconstructed state `conservedOfPrimitives ρ u v e` when `ρ ≠ 0`. -/
theorem soundSpeed_conservedOfPrimitives (γ : ℝ) {ρ u v e : ℝ} (hρ : ρ ≠ 0) :
    soundSpeed γ (conservedOfPrimitives ρ u v e) = Real.sqrt (γ * (γ - 1) * e) := by
  rw [soundSpeed_eq_sqrt_gamma_mul_internalEnergy γ hρ, internalEnergy_conservedOfPrimitives hρ]

/-- Admissibility of `conservedOfPrimitives ρ u v e` for `0 < ρ` and `0 < e`. -/
theorem isAdmissibleState_conservedOfPrimitives {ρ u v e : ℝ} (hρ : 0 < ρ) (he : 0 < e) :
    IsAdmissibleState (conservedOfPrimitives ρ u v e) := by
  rw [isAdmissibleState_def, conservedOfPrimitives_zero,
    internalEnergy_conservedOfPrimitives hρ.ne']
  exact ⟨hρ, he⟩

/-- Full conserved-to-primitive-to-conserved inverse identity when `Q 0 ≠ 0`. -/
theorem conservedOfPrimitives_primitives {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    conservedOfPrimitives (Q 0) (velX Q) (velY Q) (internalEnergy Q) = Q := by
  ext m
  fin_cases m
  · rfl
  · change Q 0 * velX Q = Q 1
    rw [velX_def]
    field_simp
  · change Q 0 * velY Q = Q 2
    rw [velY_def]
    field_simp
  · change Q 0 * internalEnergy Q + (1 / 2 : ℝ) * Q 0 * (velX Q ^ 2 + velY Q ^ 2) = Q 3
    exact (totalEnergy_eq hρ).symm

end StateAdmissibility

/-! ### 4. Sutherland Viscosity Law -/

section SutherlandViscosity

/-- Sutherland dynamic viscosity law
`μ(T) = μ_ref * (T / T_ref)^(3/2) * (T_ref + C_s) / (T + C_s)`. -/
noncomputable def sutherlandViscosity (μ_ref T_ref C_s T : ℝ) : ℝ :=
  μ_ref * (T / T_ref) ^ (3 / 2 : ℝ) * ((T_ref + C_s) / (T + C_s))

theorem sutherlandViscosity_def (μ_ref T_ref C_s T : ℝ) :
    sutherlandViscosity μ_ref T_ref C_s T =
      μ_ref * (T / T_ref) ^ (3 / 2 : ℝ) * ((T_ref + C_s) / (T + C_s)) :=
  rfl

/-- Positivity of Sutherland viscosity for positive reference parameters and temperature. -/
theorem sutherlandViscosity_pos {μ_ref T_ref C_s T : ℝ}
    (hμ : 0 < μ_ref) (hTref : 0 < T_ref) (hCs : 0 < C_s) (hT : 0 < T) :
    0 < sutherlandViscosity μ_ref T_ref C_s T := by
  rw [sutherlandViscosity_def]
  have hrpow : 0 < (T / T_ref) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (div_pos hT hTref) _
  positivity

/-- Exact derivative of Sutherland viscosity with respect to temperature `T > 0`. -/
theorem hasDerivAt_sutherlandViscosity (μ_ref : ℝ) {T_ref C_s T : ℝ}
    (hTref : 0 < T_ref) (hCs : T + C_s ≠ 0) (hT : 0 < T) :
    HasDerivAt (sutherlandViscosity μ_ref T_ref C_s)
      (sutherlandViscosity μ_ref T_ref C_s T * ((T + 3 * C_s) / (2 * T * (T + C_s)))) T := by
  have hdiv_ne : T / T_ref ≠ 0 := div_ne_zero hT.ne' hTref.ne'
  have hrpow_deriv :
      HasDerivAt (fun t ↦ (t / T_ref) ^ (3 / 2 : ℝ))
        ((3 / 2 : ℝ) * (T / T_ref) ^ ((3 / 2 : ℝ) - 1) * (1 / T_ref)) T := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t / T_ref) (1 / T_ref) T := by
      simpa [one_div] using (hasDerivAt_id T).div_const T_ref
    exact (Real.hasDerivAt_rpow_const (Or.inl hdiv_ne)).comp T hlin
  have hfrac_deriv :
      HasDerivAt (fun t ↦ (T_ref + C_s) / (t + C_s))
        ((0 * (T + C_s) - (T_ref + C_s) * 1) / (T + C_s) ^ 2) T :=
    (hasDerivAt_const T (T_ref + C_s)).div ((hasDerivAt_id T).add_const C_s) hCs
  have hprod := (hrpow_deriv.const_mul μ_ref).mul hfrac_deriv
  have hrpow_split :
      (T / T_ref) ^ (3 / 2 : ℝ) = (T / T_ref) ^ ((3 / 2 : ℝ) - 1) * (T / T_ref) := by
    conv_lhs => rw [show (3 / 2 : ℝ) = ((3 / 2 : ℝ) - 1) + 1 by norm_num]
    rw [Real.rpow_add (div_pos hT hTref), Real.rpow_one]
  refine hprod.congr_deriv ?_
  rw [sutherlandViscosity_def, hrpow_split]
  field_simp [hT.ne', hTref.ne', hCs]
  ring

/-- Sutherland viscosity has strictly positive derivative for positive parameters and
temperature. -/
theorem deriv_sutherlandViscosity_pos {μ_ref T_ref C_s T : ℝ}
    (hμ : 0 < μ_ref) (hTref : 0 < T_ref) (hCs : 0 < C_s) (hT : 0 < T) :
    0 < deriv (sutherlandViscosity μ_ref T_ref C_s) T := by
  rw [(hasDerivAt_sutherlandViscosity μ_ref hTref (by linarith) hT).deriv]
  have hvisc := sutherlandViscosity_pos hμ hTref hCs hT
  positivity

/-- Sutherland viscosity is smooth (`ContDiffAt ℝ ⊤`) wherever `T ≠ 0` and `T + C_s ≠ 0`
(for `T_ref ≠ 0`). -/
theorem contDiffAt_sutherlandViscosity (μ_ref : ℝ) {T_ref C_s T : ℝ}
    (hTref : T_ref ≠ 0) (hCs : T + C_s ≠ 0) (hT : T ≠ 0) :
    ContDiffAt ℝ ⊤ (sutherlandViscosity μ_ref T_ref C_s) T := by
  have hpow : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ (t / T_ref) ^ (3 / 2 : ℝ)) T :=
    (contDiffAt_id.div_const T_ref).rpow_const_of_ne (div_ne_zero hT hTref)
  have hfrac : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ (T_ref + C_s) / (t + C_s)) T :=
    contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) hCs
  exact (contDiffAt_const.mul hpow).mul hfrac

/-- Sutherland viscosity evaluated on a conserved state `Q` via `T = temperature c_v Q`. -/
noncomputable def sutherlandViscosityState (μ_ref T_ref C_s c_v : ℝ) (Q : Fin 4 → ℝ) : ℝ :=
  sutherlandViscosity μ_ref T_ref C_s (temperature c_v Q)

theorem sutherlandViscosityState_def (μ_ref T_ref C_s c_v : ℝ) (Q : Fin 4 → ℝ) :
    sutherlandViscosityState μ_ref T_ref C_s c_v Q =
      sutherlandViscosity μ_ref T_ref C_s (temperature c_v Q) :=
  rfl

/-- Positivity of state-dependent Sutherland viscosity on admissible states. -/
theorem sutherlandViscosityState_pos {μ_ref T_ref C_s c_v : ℝ} {Q : Fin 4 → ℝ}
    (hμ : 0 < μ_ref) (hTref : 0 < T_ref) (hCs : 0 < C_s) (hcv : 0 < c_v)
    (hQ : IsAdmissibleState Q) :
    0 < sutherlandViscosityState μ_ref T_ref C_s c_v Q :=
  sutherlandViscosity_pos hμ hTref hCs (temperature_pos hcv hQ)

/-- Smoothness of `velX` away from vacuum `Q 0 ≠ 0`. -/
theorem contDiffAt_velX {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    ContDiffAt ℝ ⊤ velX Q :=
  (contDiffAt_apply ℝ _ 1 Q).div (contDiffAt_apply ℝ _ 0 Q) hρ

/-- Smoothness of `velY` away from vacuum `Q 0 ≠ 0`. -/
theorem contDiffAt_velY {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    ContDiffAt ℝ ⊤ velY Q :=
  (contDiffAt_apply ℝ _ 2 Q).div (contDiffAt_apply ℝ _ 0 Q) hρ

/-- Smoothness of `internalEnergy` away from vacuum `Q 0 ≠ 0`. -/
theorem contDiffAt_internalEnergy {Q : Fin 4 → ℝ} (hρ : Q 0 ≠ 0) :
    ContDiffAt ℝ ⊤ internalEnergy Q := by
  have hE : ContDiffAt ℝ ⊤ (fun q : Fin 4 → ℝ ↦ q 3 / q 0) Q :=
    (contDiffAt_apply ℝ _ 3 Q).div (contDiffAt_apply ℝ _ 0 Q) hρ
  have hu : ContDiffAt ℝ ⊤ velX Q := contDiffAt_velX hρ
  have hv : ContDiffAt ℝ ⊤ velY Q := contDiffAt_velY hρ
  have hkin : ContDiffAt ℝ ⊤ (fun q : Fin 4 → ℝ ↦ (velX q ^ 2 + velY q ^ 2) / 2) Q :=
    ((hu.pow 2).add (hv.pow 2)).div_const 2
  exact hE.sub hkin

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `sutherlandViscosityState` at any admissible state. -/
theorem contDiffAt_sutherlandViscosityState (μ_ref : ℝ) {T_ref C_s c_v : ℝ} {Q : Fin 4 → ℝ}
    (hTref : 0 < T_ref) (hCs : 0 < C_s) (hcv : 0 < c_v) (hQ : IsAdmissibleState Q) :
    ContDiffAt ℝ ⊤ (sutherlandViscosityState μ_ref T_ref C_s c_v) Q := by
  have hT : 0 < temperature c_v Q := temperature_pos hcv hQ
  have htemp : ContDiffAt ℝ ⊤ (temperature c_v) Q :=
    (contDiffAt_internalEnergy hQ.density_ne_zero).div_const c_v
  have hsuth : ContDiffAt ℝ ⊤ (sutherlandViscosity μ_ref T_ref C_s) (temperature c_v Q) :=
    contDiffAt_sutherlandViscosity μ_ref hTref.ne' (by linarith) hT.ne'
  exact hsuth.comp Q htemp

private lemma temperature_update_three (c_v : ℝ) (Q : Fin 4 → ℝ) (E : ℝ) :
    temperature c_v (Function.update Q 3 E) =
      (E / Q 0 - (velX Q ^ 2 + velY Q ^ 2) / 2) / c_v := by
  simp [temperature_def, internalEnergy_def, velX_def, velY_def]

/-- Exact partial derivative of `sutherlandViscosityState` with respect to total energy `Q 3`
along the coordinate slice `Function.update Q 3`. -/
theorem hasDerivAt_sutherlandViscosityState_totalEnergy (μ_ref : ℝ) {T_ref C_s c_v : ℝ}
    {Q : Fin 4 → ℝ} (hTref : 0 < T_ref) (hCs : 0 < C_s) (hcv : 0 < c_v)
    (hQ : IsAdmissibleState Q) :
    HasDerivAt (fun E ↦ sutherlandViscosityState μ_ref T_ref C_s c_v (Function.update Q 3 E))
      ((sutherlandViscosityState μ_ref T_ref C_s c_v Q *
        ((temperature c_v Q + 3 * C_s) / (2 * temperature c_v Q * (temperature c_v Q + C_s)))) /
        (c_v * Q 0))
      (Q 3) := by
  have hT_pos : 0 < temperature c_v Q := temperature_pos hcv hQ
  have hsuth := @hasDerivAt_sutherlandViscosity μ_ref T_ref C_s (temperature c_v Q)
    hTref (by linarith) hT_pos
  have htemp_deriv :
      HasDerivAt (fun E ↦ temperature c_v (Function.update Q 3 E)) (1 / (c_v * Q 0)) (Q 3) := by
    have hslice :
        HasDerivAt (fun E : ℝ ↦ (E / Q 0 - (velX Q ^ 2 + velY Q ^ 2) / 2) / c_v)
          ((1 / Q 0) / c_v) (Q 3) := by
      have hid_div : HasDerivAt (fun E : ℝ ↦ E / Q 0) (1 / Q 0) (Q 3) := by
        simpa [one_div] using (hasDerivAt_id (Q 3)).div_const (Q 0)
      exact (hid_div.sub_const _).div_const c_v
    refine hslice.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_) |>.congr_deriv ?_
    · intro E
      exact temperature_update_three c_v Q E
    · rw [div_div, mul_comm (Q 0) c_v]
  have hcomp := hsuth.comp (Q 3) htemp_deriv
  simp only [Function.comp_def] at hcomp
  refine hcomp.congr_deriv ?_
  rw [sutherlandViscosityState_def, mul_one_div]

/-- Strict positivity of `∂(sutherlandViscosityState)/∂(Q 3)` as a slice derivative at any
admissible state with positive constants. -/
theorem deriv_sutherlandViscosityState_totalEnergy_pos {μ_ref T_ref C_s c_v : ℝ}
    {Q : Fin 4 → ℝ} (hμ : 0 < μ_ref) (hTref : 0 < T_ref) (hCs : 0 < C_s) (hcv : 0 < c_v)
    (hQ : IsAdmissibleState Q) :
    0 < deriv (fun E ↦ sutherlandViscosityState μ_ref T_ref C_s c_v (Function.update Q 3 E))
      (Q 3) := by
  rw [(hasDerivAt_sutherlandViscosityState_totalEnergy μ_ref hTref hCs hcv hQ).deriv]
  have hvisc := sutherlandViscosityState_pos hμ hTref hCs hcv hQ
  have hT := temperature_pos hcv hQ
  have hρ := hQ.density_pos
  positivity

/-- Agreement of the Fréchet partial derivative `fderiv ... Q (Pi.single 3 1)` and the slice
derivative with respect to `Q 3` at any admissible state. -/
theorem fderiv_sutherlandViscosityState_single_three_eq (μ_ref : ℝ) {T_ref C_s c_v : ℝ}
    {Q : Fin 4 → ℝ} (hTref : 0 < T_ref) (hCs : 0 < C_s) (hcv : 0 < c_v)
    (hQ : IsAdmissibleState Q) :
    fderiv ℝ (sutherlandViscosityState μ_ref T_ref C_s c_v) Q (Pi.single 3 1) =
      deriv (fun E ↦ sutherlandViscosityState μ_ref T_ref C_s c_v (Function.update Q 3 E))
        (Q 3) := by
  have hdiff : DifferentiableAt ℝ (sutherlandViscosityState μ_ref T_ref C_s c_v) Q :=
    (contDiffAt_sutherlandViscosityState μ_ref hTref hCs hcv hQ).differentiableAt (by simp)
  have hupd : HasDerivAt (Function.update Q 3) (Pi.single 3 (1 : ℝ)) (Q 3) :=
    hasDerivAt_update Q 3 (Q 3)
  have hfd :
      HasFDerivAt (sutherlandViscosityState μ_ref T_ref C_s c_v)
        (fderiv ℝ (sutherlandViscosityState μ_ref T_ref C_s c_v) Q)
        (Function.update Q 3 (Q 3)) := by
    rw [Function.update_eq_self]
    exact hdiff.hasFDerivAt
  exact (hfd.comp_hasDerivAt (Q 3) hupd).deriv.symm

/-- Strict positivity of `∂(sutherlandViscosityState)/∂(Q 3)` in Fréchet derivative form
`fderiv ... Q (Pi.single 3 1) > 0`. -/
theorem fderiv_sutherlandViscosityState_single_three_pos {μ_ref T_ref C_s c_v : ℝ}
    {Q : Fin 4 → ℝ} (hμ : 0 < μ_ref) (hTref : 0 < T_ref) (hCs : 0 < C_s) (hcv : 0 < c_v)
    (hQ : IsAdmissibleState Q) :
    0 < fderiv ℝ (sutherlandViscosityState μ_ref T_ref C_s c_v) Q (Pi.single 3 1) := by
  rw [fderiv_sutherlandViscosityState_single_three_eq μ_ref hTref hCs hcv hQ]
  exact deriv_sutherlandViscosityState_totalEnergy_pos hμ hTref hCs hcv hQ

end SutherlandViscosity

/-! ### 5. Core State Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-vacuum compressible flow state with `ρ = 1`, `u = 2`, `v = -1`, `e = 5`. -/
noncomputable def witnessState : Fin 4 → ℝ :=
  conservedOfPrimitives 1 2 (-1) 5

theorem witnessState_def : witnessState = conservedOfPrimitives 1 2 (-1) 5 := rfl

/-- `witnessState` is physically admissible. -/
theorem witnessState_isAdmissible : IsAdmissibleState witnessState :=
  isAdmissibleState_conservedOfPrimitives (by norm_num) (by norm_num)

/-- Ideal-gas air pressure on `witnessState` equals `2`. -/
theorem witnessState_pressure_air : pressure airGamma witnessState = 2 := by
  rw [witnessState_def, pressure_conservedOfPrimitives airGamma (by norm_num), airGamma_def]
  norm_num

/-- Squared air speed of sound on `witnessState` equals `14 / 5`. -/
theorem witnessState_soundSpeed_air_sq : soundSpeed airGamma witnessState ^ 2 = 14 / 5 := by
  rw [soundSpeed_sq_eq one_lt_airGamma witnessState_isAdmissible, witnessState_pressure_air,
    witnessState_def, conservedOfPrimitives_zero, airGamma_def]
  norm_num

/-- State-dependent Sutherland viscosity is strictly positive on `witnessState`. -/
theorem witnessState_sutherland_pos :
    0 < sutherlandViscosityState 1 1 1 1 witnessState :=
  sutherlandViscosityState_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    witnessState_isAdmissible

/-- Total-energy derivative of state-dependent Sutherland viscosity is strictly positive on
`witnessState`. -/
theorem witnessState_sutherland_totalEnergy_deriv_pos :
    0 < fderiv ℝ (sutherlandViscosityState 1 1 1 1) witnessState (Pi.single 3 1) :=
  fderiv_sutherlandViscosityState_single_three_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) witnessState_isAdmissible

end NonVacuityWitnesses

end Papers.arxiv_2104_09767
