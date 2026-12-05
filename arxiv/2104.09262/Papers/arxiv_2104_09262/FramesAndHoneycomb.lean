module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirásek, Emma La Malfa Ribolla,
   Martin Horák, "Efficient formulation of a geometrically nonlinear beam element",
   arXiv:2104.09262v1, https://arxiv.org/abs/2104.09262. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2104_09262.CantileverAndInflexion
public import Papers.arxiv_2104_09262.ElementStiffness

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card

/-!
# Frame Symmetry Reductions and Honeycomb Lattice Homogenization

This module formalizes Sections 4.4 (quarter-symmetry kinematic, co-rotational, and equilibrium
reductions of the square frame and square-diamond frame) and 4.5 (periodic unit-cell cantilever
reduction, exact parametric tension/compression stress-strain curves, finite $n \times n$ lattice
geometry, and added-layer axial compliance strain correction for two-dimensional elastic honeycomb
lattices) from Jirásek, La Malfa Ribolla, and Horák (`arXiv:2104.09262v1`), under standard Lean
axioms.

## Main declarations

* **Square frame (Section 4.4)**: `SquareFrameKinematics`, `SquareFrameEndForces`,
  `squareFrameLocalDisp12`, `squareFrameLocalDisp23`, `squareFrameGlobalForces12`,
  `squareFrameGlobalForces23`, `squareFrameRightMoment12`, `squareFrameRightMoment23`,
  `squareFrame_corotational_bridge`, `squareFrame_deformedChordSq`,
  `squareFrame_equilibrium_reduction`.
* **Square-diamond frame (Section 4.4)**: `DiamondFrameKinematics`, `DiamondFrameEndForces`,
  `diamondFrameLocalDisp`, `diamondFrameRightMoment`, `diamondFrameGlobalForce`,
  `diamondFrame_corotational_bridge`, `diamondFrame_deformedChordSq`,
  `diamondFrame_equilibrium_reduction`, `diamondFrame_virtual_work`.
* **Honeycomb lattices (Section 4.5)**: `honeycombUnitCellWidth`, `honeycombUnitCellHeight`,
  `honeycombLatticeWidth`, `honeycombLatticeHeight`, `honeycombLattice_unitCell_at_one`,
  `honeycombPeriodicCantileverLength`, `honeycombProjectedDisp`,
  `honeycombProjectedDisp_cantilever_eq`, `honeycombPeriodicStrain`, `honeycombPeriodicStress`,
  `honeycombPeriodic_strain_stress_eq`, `honeycombPeriodicTensionStrain`,
  `honeycombPeriodicTensionStress`, `honeycombPeriodicCompressionStrain`,
  `honeycombPeriodicCompressionStress`, `honeycombPeriodicTension_closedForm`,
  `honeycombPeriodicCompression_closedForm`, `honeycombPeriodicTension_stress_pos`,
  `honeycombPeriodicCompression_stress_neg`, `honeycombPeriodic_cantilever_ode_bridge`,
  `honeycombFiniteAverageStress`, `honeycombFiniteAverageStrain`,
  `honeycomb_addedLayer_strainCorrection`, `honeycomb_addedLayer_slender_bound`,
  `honeycomb_addedLayer_at_one_exact`.

## Source correspondence (`wileyNJD-AMA.tex`)

* Section 4.4 (`\label{squareframe}`, `\label{mj215}`--`\label{e348}`):
  one-quarter symmetry co-rotational (`ElementStiffness` specialization), kinematic, and
  equilibrium reductions for the 5-DOF square frame and 3-DOF hinged square-diamond frame.
* Section 4.5 (`\label{sec:honeycomb}`, `\label{eq:epsz}`--`\label{eq:sigz}`,
  `\label{honey:sigma}`--`\label{honey:epscor2}`): periodic unit-cell cantilever reduction,
  exact parametric stress-strain curves in tension and compression, $n \times n$ honeycomb
  lattice dimensions, and bottom-layer axial compliance correction.

## Formalization Notes (`arXiv:2104.09262v1`)

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09262

open _root_.Real Finset Set TauCeti TauCeti.Real

noncomputable section

/-! ### Section 4.4: Quarter-Symmetry Reduction of Square and Diamond Frames -/

/-- Five global degrees of freedom $(u_1, u_2, w_2, \varphi_2, w_3)$ of the one-quarter
symmetry model of a square frame of half-side $L$ loaded at the midpoints of two opposite
sides. -/
structure SquareFrameKinematics where
  /-- Horizontal displacement $u_1$ at the horizontal-symmetry midpoint node 1. -/
  u₁ : ℝ
  /-- Horizontal displacement $u_2$ at the corner joint node 2. -/
  u₂ : ℝ
  /-- Vertical displacement $w_2$ at the corner joint node 2. -/
  w₂ : ℝ
  /-- Sectional rotation $\varphi_2$ at the corner joint node 2. -/
  φ₂ : ℝ
  /-- Vertical displacement $w_3$ at the loaded vertical-symmetry midpoint node 3. -/
  w₃ : ℝ

/-- Local end forces and left-end moments $(X_{12}, Z_{12}, M_{12})$ and
$(X_{23}, Z_{23}, M_{23})$ of the two elements in the quarter square frame model. -/
structure SquareFrameEndForces where
  /-- Local left-end axial force $X_{12}$ of vertical element 1--2. -/
  X₁₂ : ℝ
  /-- Local left-end transverse force $Z_{12}$ of vertical element 1--2. -/
  Z₁₂ : ℝ
  /-- Left-end bending moment $M_{12}$ of vertical element 1--2. -/
  M₁₂ : ℝ
  /-- Local left-end axial force $X_{23}$ of horizontal element 2--3. -/
  X₂₃ : ℝ
  /-- Local left-end transverse force $Z_{23}$ of horizontal element 2--3. -/
  Z₂₃ : ℝ
  /-- Left-end bending moment $M_{23}$ of horizontal element 2--3. -/
  M₂₃ : ℝ

/-- Phase B co-rotational right-end local displacements $(u_{b,12}, w_{b,12}, \varphi_{b,12})$ of
vertical element 1--2 (from $(-L, 0)$ to $(-L, L)$ with $\alpha_{0,12} = \pi/2$,
$\varphi_1^G = 0$). -/
def squareFrameLocalDisp12 (k : SquareFrameKinematics) : ℝ × ℝ × ℝ :=
  (k.w₂, k.u₁ - k.u₂, k.φ₂)

/-- Phase B co-rotational right-end local displacements $(u_{b,23}, w_{b,23}, \varphi_{b,23})$ of
horizontal element 2--3 (from $(-L, L)$ to $(0, L)$ with $\alpha_{0,23} = 0$ and
$\alpha_{23} = -\varphi_2$). -/
def squareFrameLocalDisp23 (L : ℝ) (k : SquareFrameKinematics) : ℝ × ℝ × ℝ :=
  let u₂₃ := -k.u₂ * Real.cos k.φ₂ - (k.w₃ - k.w₂) * Real.sin k.φ₂ + L * (Real.cos k.φ₂ - 1)
  let w₂₃ := -k.u₂ * Real.sin k.φ₂ + (k.w₃ - k.w₂) * Real.cos k.φ₂ + L * Real.sin k.φ₂
  (u₂₃, w₂₃, -k.φ₂)

/-- Global left-end force components $(X_{12}^G, Z_{12}^G)$ of vertical element 1--2
($\alpha_{12} = \pi/2$). -/
def squareFrameGlobalForces12 (f : SquareFrameEndForces) : ℝ × ℝ :=
  (-f.Z₁₂, f.X₁₂)

/-- Global left-end force components $(X_{23}^G, Z_{23}^G)$ of horizontal element 2--3
($\alpha_{23} = -\varphi_2$). -/
def squareFrameGlobalForces23 (k : SquareFrameKinematics)
    (f : SquareFrameEndForces) : ℝ × ℝ :=
  (f.X₂₃ * Real.cos k.φ₂ + f.Z₂₃ * Real.sin k.φ₂,
   -f.X₂₃ * Real.sin k.φ₂ + f.Z₂₃ * Real.cos k.φ₂)

/-- Right-end moment $M_{21} = -M_{12} + X_{12} w_{b,12} - Z_{12} (L + u_{b,12})$ of vertical
element 1--2 at corner node 2. -/
def squareFrameRightMoment12 (L : ℝ) (k : SquareFrameKinematics)
    (f : SquareFrameEndForces) : ℝ :=
  -f.M₁₂ + f.X₁₂ * (squareFrameLocalDisp12 k).2.1 -
    f.Z₁₂ * (L + (squareFrameLocalDisp12 k).1)

/-- Right-end moment $M_{32} = -M_{23} + X_{23} w_{b,23} - Z_{23} (L + u_{b,23})$ of horizontal
element 2--3 at midpoint node 3. -/
def squareFrameRightMoment23 (L : ℝ) (k : SquareFrameKinematics)
    (f : SquareFrameEndForces) : ℝ :=
  -f.M₂₃ + f.X₂₃ * (squareFrameLocalDisp23 L k).2.1 -
    f.Z₂₃ * (L + (squareFrameLocalDisp23 L k).1)

/-- Exact specialization of the general co-rotational Phase B displacement, global left-end force,
and right-end moment transformations (`localPhaseBDisp`, `globalLeftForces`, `localRightMoment`)
to both elements of the one-quarter symmetry square frame model (vertical element 1--2 with
$\alpha_{0,12} = \pi/2$ and horizontal element 2--3 with $\alpha_{0,23} = 0$). -/
theorem squareFrame_corotational_bridge (L : ℝ) (k : SquareFrameKinematics)
    (f : SquareFrameEndForces) :
    let u1G : Fin 3 → ℝ := fun r ↦ match r with | 0 => k.u₁ | 1 => 0 | 2 => 0
    let u2G : Fin 3 → ℝ := fun r ↦ match r with | 0 => k.u₂ | 1 => k.w₂ | 2 => k.φ₂
    let u3G : Fin 3 → ℝ := fun r ↦ match r with | 0 => 0 | 1 => k.w₃ | 2 => 0
    let f12 : Fin 3 → ℝ := fun r ↦ match r with | 0 => f.X₁₂ | 1 => f.Z₁₂ | 2 => f.M₁₂
    let f23 : Fin 3 → ℝ := fun r ↦ match r with | 0 => f.X₂₃ | 1 => f.Z₂₃ | 2 => f.M₂₃
    (localPhaseBDisp L (Real.pi / 2) u1G u2G 0, localPhaseBDisp L (Real.pi / 2) u1G u2G 1,
        localPhaseBDisp L (Real.pi / 2) u1G u2G 2) = squareFrameLocalDisp12 k ∧
      (localPhaseBDisp L 0 u2G u3G 0, localPhaseBDisp L 0 u2G u3G 1,
        localPhaseBDisp L 0 u2G u3G 2) = squareFrameLocalDisp23 L k ∧
      (globalLeftForces (Real.pi / 2) 0 f12 0, globalLeftForces (Real.pi / 2) 0 f12 1) =
        squareFrameGlobalForces12 f ∧
      (globalLeftForces 0 k.φ₂ f23 0, globalLeftForces 0 k.φ₂ f23 1) =
        squareFrameGlobalForces23 k f ∧
      localRightMoment L (localPhaseBDisp L (Real.pi / 2) u1G u2G) f12 =
        squareFrameRightMoment12 L k f ∧
      localRightMoment L (localPhaseBDisp L 0 u2G u3G) f23 =
        squareFrameRightMoment23 L k f := by
  intro u1G u2G u3G f12 f23
  have hd12 : (localPhaseBDisp L (Real.pi / 2) u1G u2G 0,
      localPhaseBDisp L (Real.pi / 2) u1G u2G 1,
      localPhaseBDisp L (Real.pi / 2) u1G u2G 2) = squareFrameLocalDisp12 k := by
    simp only [localPhaseBDisp_zero, localPhaseBDisp_one, localPhaseBDisp_two, u1G, u2G,
      squareFrameLocalDisp12, sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_zero, Real.sin_zero]
    exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
  have hd23 : (localPhaseBDisp L 0 u2G u3G 0,
      localPhaseBDisp L 0 u2G u3G 1,
      localPhaseBDisp L 0 u2G u3G 2) = squareFrameLocalDisp23 L k := by
    simp only [localPhaseBDisp_zero, localPhaseBDisp_one, localPhaseBDisp_two, u2G, u3G,
      squareFrameLocalDisp23, zero_sub, Real.cos_neg, Real.sin_neg]
    exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
  refine ⟨hd12, hd23, ?_, ?_,
    by rw [localRightMoment_def, squareFrameRightMoment12, ← hd12],
    by rw [localRightMoment_def, squareFrameRightMoment23, ← hd23]⟩
  · simp only [globalLeftForces_zero, globalLeftForces_one, f12, squareFrameGlobalForces12,
      sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    exact Prod.ext (by ring) (by ring)
  · simp only [globalLeftForces_zero, globalLeftForces_one, f23, squareFrameGlobalForces23,
      zero_sub, Real.cos_neg, Real.sin_neg]
    exact Prod.ext (by ring) (by ring)

/-- Exact deformed chord-length identities for both elements of the quarter square frame model. -/
theorem squareFrame_deformedChordSq (L : ℝ) (k : SquareFrameKinematics) :
    ((L + (squareFrameLocalDisp12 k).1) ^ 2 + (squareFrameLocalDisp12 k).2.1 ^ 2 =
        (k.u₂ - k.u₁) ^ 2 + (L + k.w₂) ^ 2) ∧
      ((L + (squareFrameLocalDisp23 L k).1) ^ 2 + (squareFrameLocalDisp23 L k).2.1 ^ 2 =
        (L - k.u₂) ^ 2 + (k.w₃ - k.w₂) ^ 2) := by
  dsimp [squareFrameLocalDisp12, squareFrameLocalDisp23]
  refine ⟨by ring, ?_⟩
  have hsc := Real.sin_sq_add_cos_sq k.φ₂
  calc
    (L + (-k.u₂ * Real.cos k.φ₂ - (k.w₃ - k.w₂) * Real.sin k.φ₂ + L * (Real.cos k.φ₂ - 1))) ^ 2 +
        (-k.u₂ * Real.sin k.φ₂ + (k.w₃ - k.w₂) * Real.cos k.φ₂ + L * Real.sin k.φ₂) ^ 2
        = ((L - k.u₂) * Real.cos k.φ₂ - (k.w₃ - k.w₂) * Real.sin k.φ₂) ^ 2 +
            ((L - k.u₂) * Real.sin k.φ₂ + (k.w₃ - k.w₂) * Real.cos k.φ₂) ^ 2 := by ring
    _ = ((L - k.u₂) ^ 2 + (k.w₃ - k.w₂) ^ 2) * (Real.sin k.φ₂ ^ 2 + Real.cos k.φ₂ ^ 2) := by
          ring
    _ = (L - k.u₂) ^ 2 + (k.w₃ - k.w₂) ^ 2 := by rw [hsc, mul_one]

/-- Quarter-symmetry equilibrium reduction for the square frame: joint equilibrium at nodes 1, 2,
and 3 under applied vertical quarter-load $F_3$ uniquely determines all global end forces in terms
of $F_3$ and expresses the corner moment $M_{21} = -M_{23}$ and midpoint moment $M_{32}$. -/
theorem squareFrame_equilibrium_reduction (L F₃ : ℝ) (k : SquareFrameKinematics)
    (f : SquareFrameEndForces)
    (h1X : (squareFrameGlobalForces12 f).1 = 0)
    (h2X : -(squareFrameGlobalForces12 f).1 + (squareFrameGlobalForces23 k f).1 = 0)
    (h2Z : -(squareFrameGlobalForces12 f).2 + (squareFrameGlobalForces23 k f).2 = 0)
    (h3Z : -(squareFrameGlobalForces23 k f).2 = F₃)
    (h2M : squareFrameRightMoment12 L k f + f.M₂₃ = 0) :
    f.Z₁₂ = 0 ∧ f.X₁₂ = -F₃ ∧
      (squareFrameGlobalForces23 k f).1 = 0 ∧
      (squareFrameGlobalForces23 k f).2 = -F₃ ∧
      squareFrameRightMoment12 L k f = -f.M₁₂ + F₃ * (k.u₂ - k.u₁) ∧
      f.M₂₃ = f.M₁₂ - F₃ * (k.u₂ - k.u₁) ∧
      squareFrameRightMoment23 L k f = -f.M₂₃ + F₃ * (L - k.u₂) := by
  dsimp [squareFrameGlobalForces12] at h1X h2X h2Z
  have hZ₁₂ : f.Z₁₂ = 0 := by linarith
  have hX₂₃G : (squareFrameGlobalForces23 k f).1 = 0 := by linarith
  have hZ₂₃G : (squareFrameGlobalForces23 k f).2 = -F₃ := by linarith
  have hX₁₂ : f.X₁₂ = -F₃ := by linarith
  have hM₂₁ : squareFrameRightMoment12 L k f = -f.M₁₂ + F₃ * (k.u₂ - k.u₁) := by
    dsimp [squareFrameRightMoment12, squareFrameLocalDisp12]
    rw [hX₁₂, hZ₁₂]
    ring
  have hM₂₃ : f.M₂₃ = f.M₁₂ - F₃ * (k.u₂ - k.u₁) := by linarith
  have hM₃₂ : squareFrameRightMoment23 L k f = -f.M₂₃ + F₃ * (L - k.u₂) := by
    dsimp [squareFrameRightMoment23, squareFrameLocalDisp23]
    have hX₂₃G' : f.X₂₃ * Real.cos k.φ₂ + f.Z₂₃ * Real.sin k.φ₂ = 0 := hX₂₃G
    have hZ₂₃G' : -f.X₂₃ * Real.sin k.φ₂ + f.Z₂₃ * Real.cos k.φ₂ = -F₃ := hZ₂₃G
    linear_combination (k.w₃ - k.w₂) * hX₂₃G' - (L - k.u₂) * hZ₂₃G'
  exact ⟨hZ₁₂, hX₁₂, hX₂₃G, hZ₂₃G, hM₂₁, hM₂₃, hM₃₂⟩

/-- Three global degrees of freedom $(u_1, w_2, \varphi_2)$ of the one-quarter symmetry model
of a hinged square-diamond frame of side length $L$ (undeformed diagonal half-length $L / \sqrt{2}$,
$\alpha_{0,12} = \pi/4$). -/
structure DiamondFrameKinematics where
  /-- Inward horizontal displacement $u_1$ at the horizontal-symmetry vertex node 1. -/
  u₁ : ℝ
  /-- Inward vertical displacement $w_2$ at the loaded hinged vertex node 2. -/
  w₂ : ℝ
  /-- Sectional rotation $\varphi_2$ at the hinged vertex node 2. -/
  φ₂ : ℝ

/-- Local end forces and left-end moment $(X_{12}, Z_{12}, M_{12})$ of the single beam element in
the one-quarter square-diamond frame model. -/
structure DiamondFrameEndForces where
  /-- Local left-end axial force $X_{12}$. -/
  X₁₂ : ℝ
  /-- Local left-end transverse force $Z_{12}$. -/
  Z₁₂ : ℝ
  /-- Left-end bending moment $M_{12}$. -/
  M₁₂ : ℝ

/-- Phase B co-rotational right-end local displacements $(u_b, w_b, \varphi_b)$ of the single
beam element in the quarter square-diamond frame ($\alpha_{12} = \pi/4$). -/
def diamondFrameLocalDisp (k : DiamondFrameKinematics) : ℝ × ℝ × ℝ :=
  (-(k.u₁ + k.w₂) / Real.sqrt 2, (k.u₁ - k.w₂) / Real.sqrt 2, k.φ₂)

/-- Right-end moment $M_{21} = -M_{12} + X_{12} w_b - Z_{12} (L + u_b)$ at the hinged vertex
node 2 of the quarter square-diamond frame. -/
def diamondFrameRightMoment (L : ℝ) (k : DiamondFrameKinematics)
    (f : DiamondFrameEndForces) : ℝ :=
  -f.M₁₂ + f.X₁₂ * (diamondFrameLocalDisp k).2.1 -
    f.Z₁₂ * (L + (diamondFrameLocalDisp k).1)

/-- Global left-end forces $(X_{12}^G, Z_{12}^G)$ of the quarter square-diamond frame element
($\cos(\pi/4) = \sin(\pi/4) = 1 / \sqrt{2}$). -/
def diamondFrameGlobalForce (f : DiamondFrameEndForces) : ℝ × ℝ :=
  ((f.X₁₂ - f.Z₁₂) / Real.sqrt 2, (f.X₁₂ + f.Z₁₂) / Real.sqrt 2)

/-- Exact specialization of the general co-rotational Phase B displacement, global left-end force,
and right-end moment transformations (`localPhaseBDisp`, `globalLeftForces`, `localRightMoment`)
to the single element ($\alpha_0 = \pi / 4$) of the one-quarter symmetry square-diamond frame. -/
theorem diamondFrame_corotational_bridge (L : ℝ) (k : DiamondFrameKinematics)
    (f : DiamondFrameEndForces) :
    let u1G : Fin 3 → ℝ := fun r ↦ match r with | 0 => k.u₁ | 1 => 0 | 2 => 0
    let u2G : Fin 3 → ℝ := fun r ↦ match r with | 0 => 0 | 1 => -k.w₂ | 2 => k.φ₂
    let f12 : Fin 3 → ℝ := fun r ↦ match r with | 0 => f.X₁₂ | 1 => f.Z₁₂ | 2 => f.M₁₂
    (localPhaseBDisp L (Real.pi / 4) u1G u2G 0, localPhaseBDisp L (Real.pi / 4) u1G u2G 1,
        localPhaseBDisp L (Real.pi / 4) u1G u2G 2) = diamondFrameLocalDisp k ∧
      (globalLeftForces (Real.pi / 4) 0 f12 0, globalLeftForces (Real.pi / 4) 0 f12 1) =
        diamondFrameGlobalForce f ∧
      localRightMoment L (localPhaseBDisp L (Real.pi / 4) u1G u2G) f12 =
        diamondFrameRightMoment L k f := by
  intro u1G u2G f12
  have hs2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hne]; linarith
  have hd : (localPhaseBDisp L (Real.pi / 4) u1G u2G 0,
      localPhaseBDisp L (Real.pi / 4) u1G u2G 1,
      localPhaseBDisp L (Real.pi / 4) u1G u2G 2) = diamondFrameLocalDisp k := by
    simp only [localPhaseBDisp_zero, localPhaseBDisp_one, localPhaseBDisp_two, u1G, u2G,
      diamondFrameLocalDisp, sub_zero, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_four,
      Real.sin_pi_div_four, hs2]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  refine ⟨hd, ?_, ?_⟩
  · simp only [globalLeftForces_zero, globalLeftForces_one, f12, diamondFrameGlobalForce,
      sub_zero, Real.cos_pi_div_four, Real.sin_pi_div_four, hs2]
    exact Prod.ext (by ring) (by ring)
  · rw [localRightMoment_def, diamondFrameRightMoment, ← hd]

/-- Exact deformed chord-length identity for the quarter square-diamond frame element:
$(L + u_b)^2 + w_b^2 = (L / \sqrt{2} - u_1)^2 + (L / \sqrt{2} - w_2)^2$. -/
theorem diamondFrame_deformedChordSq (L : ℝ) (k : DiamondFrameKinematics) :
    (L + (diamondFrameLocalDisp k).1) ^ 2 + (diamondFrameLocalDisp k).2.1 ^ 2 =
      (L / Real.sqrt 2 - k.u₁) ^ 2 + (L / Real.sqrt 2 - k.w₂) ^ 2 := by
  dsimp [diamondFrameLocalDisp]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [hsq]
  ring

/-- Quarter-symmetry equilibrium reduction for the hinged square-diamond frame: horizontal
symmetry at node 1 ($X_{12}^G = 0$), vertical load equilibrium at node 2 ($Z_{21}^G = -F_2$),
and zero hinge moment at node 2 ($M_{21} = 0$) uniquely yield $X_{12} = Z_{12} = F_2 / \sqrt{2}$
and $M_{12} = -F_2 (L / \sqrt{2} - u_1)$. -/
theorem diamondFrame_equilibrium_reduction (L F₂ : ℝ) (k : DiamondFrameKinematics)
    (f : DiamondFrameEndForces)
    (h1X : (diamondFrameGlobalForce f).1 = 0)
    (h2Z : -(diamondFrameGlobalForce f).2 = -F₂)
    (h2M : diamondFrameRightMoment L k f = 0) :
    f.X₁₂ = F₂ / Real.sqrt 2 ∧ f.Z₁₂ = F₂ / Real.sqrt 2 ∧
      f.M₁₂ = -F₂ * (L / Real.sqrt 2 - k.u₁) := by
  dsimp [diamondFrameGlobalForce] at h1X h2Z
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hXZ : f.X₁₂ = f.Z₁₂ := by
    have hnum : f.X₁₂ - f.Z₁₂ = 0 := (div_eq_zero_iff.mp h1X).resolve_right hs
    linarith
  have hX : f.X₁₂ = F₂ / Real.sqrt 2 := by
    have hsum : (f.X₁₂ + f.Z₁₂) / Real.sqrt 2 = F₂ := by linarith
    rw [← hXZ] at hsum
    have h1 : (2 * f.X₁₂) / Real.sqrt 2 = F₂ := by
      convert hsum using 1
      ring
    have hmul2 : 2 * f.X₁₂ = F₂ * Real.sqrt 2 := (div_eq_iff hs).mp h1
    calc
      f.X₁₂ = (2 * f.X₁₂) / 2 := by ring
      _ = (F₂ * Real.sqrt 2) / Real.sqrt 2 ^ 2 := by rw [hmul2, hsq]
      _ = F₂ / Real.sqrt 2 := by
        field_simp
  have hZ : f.Z₁₂ = F₂ / Real.sqrt 2 := hXZ.symm.trans hX
  have hM : f.M₁₂ = -F₂ * (L / Real.sqrt 2 - k.u₁) := by
    dsimp [diamondFrameRightMoment, diamondFrameLocalDisp] at h2M
    rw [hX, hZ] at h2M
    have hM' : f.M₁₂ = (F₂ / Real.sqrt 2) * ((k.u₁ - k.w₂) / Real.sqrt 2) -
        (F₂ / Real.sqrt 2) * (L + -(k.u₁ + k.w₂) / Real.sqrt 2) := by linarith
    rw [hM']
    field_simp
    ring_nf
    rw [hsq]
  exact ⟨hX, hZ, hM⟩

/-- Exact local-to-global virtual work identity for the quarter square-diamond frame element:
in the linearized regime, $X_{12} u_b + Z_{12} w_b = -F_2 w_2$ for any horizontal-symmetric
force ($X_{12} = Z_{12} = F_2 / \sqrt{2}$). -/
theorem diamondFrame_virtual_work (k : DiamondFrameKinematics) (f : DiamondFrameEndForces)
    (F₂ : ℝ) (hX : f.X₁₂ = F₂ / Real.sqrt 2) (hZ : f.Z₁₂ = F₂ / Real.sqrt 2) :
    f.X₁₂ * (diamondFrameLocalDisp k).1 + f.Z₁₂ * (diamondFrameLocalDisp k).2.1 =
      -F₂ * k.w₂ := by
  dsimp [diamondFrameLocalDisp]
  rw [hX, hZ]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [hsq]

/-! ### Section 4.5: Periodic and Finite Elastic Honeycomb Lattices -/

/-- Width $B_1 = a \sqrt{3}$ of a regular hexagonal unit cell of beam length $a$. -/
noncomputable def honeycombUnitCellWidth (a : ℝ) : ℝ :=
  a * Real.sqrt 3

/-- Height $H_1 = 2 a$ of a regular hexagonal unit cell of beam length $a$. -/
def honeycombUnitCellHeight (a : ℝ) : ℝ :=
  2 * a

/-- Width $B_n = n a \sqrt{3}$ of a finite $n \times n$ honeycomb lattice. -/
noncomputable def honeycombLatticeWidth (n : ℕ) (a : ℝ) : ℝ :=
  (n : ℝ) * a * Real.sqrt 3

/-- Height $H_n = (3 n + 1) a / 2$ of a finite $n \times n$ honeycomb lattice. -/
noncomputable def honeycombLatticeHeight (n : ℕ) (a : ℝ) : ℝ :=
  ((3 * (n : ℝ) + 1) * a) / 2

/-- For $n = 1$, the general $n \times n$ honeycomb lattice dimensions reduce exactly to the unit
cell dimensions $B_1 = a \sqrt{3}$ and $H_1 = 2 a$. -/
@[simp]
theorem honeycombLattice_unitCell_at_one (a : ℝ) :
    honeycombLatticeWidth 1 a = honeycombUnitCellWidth a ∧
      honeycombLatticeHeight 1 a = honeycombUnitCellHeight a := by
  simp only [honeycombLatticeWidth, honeycombUnitCellWidth, honeycombLatticeHeight,
    honeycombUnitCellHeight, Nat.cast_one, one_mul, true_and]
  ring

/-- Equivalent half-beam cantilever length $L = a / 2$ obtained from double symmetry and
periodicity of the hexagonal unit cell. -/
noncomputable def honeycombPeriodicCantileverLength (a : ℝ) : ℝ :=
  a / 2

/-- Force-direction displacement $u_F = u_a \cos\alpha + w_a \sin\alpha$ of the equivalent
cantilever in the periodic hexagonal unit cell. -/
noncomputable def honeycombProjectedDisp (α u_a w_a : ℝ) : ℝ :=
  u_a * Real.cos α + w_a * Real.sin α

/-- Exact identification of the periodic unit-cell force-direction projection
`honeycombProjectedDisp` on the inclined-force cantilever end displacements
`(cantileverUa, cantileverWa)` with `cantileverUF`. -/
theorem honeycombProjectedDisp_cantilever_eq (L α φ_a : ℝ) :
    honeycombProjectedDisp α (cantileverUa L α φ_a) (cantileverWa L α φ_a) =
      cantileverUF L α φ_a := by
  rw [honeycombProjectedDisp, cantileverUF_def]

/-- Macroscopic vertical normal strain $\varepsilon_z = 2 u_F / (3 H_1 / 4) = 4 u_F / (3 a)$
in the periodic hexagonal unit cell. -/
noncomputable def honeycombPeriodicStrain (a u_F : ℝ) : ℝ :=
  2 * u_F / (3 * honeycombUnitCellHeight a / 4)

/-- Macroscopic vertical normal stress $\sigma_z = F / (t B_1 / 2) = 2 F / (t a \sqrt{3})$
in the periodic hexagonal unit cell of out-of-plane thickness $t$. -/
noncomputable def honeycombPeriodicStress (a t F : ℝ) : ℝ :=
  F / (t * honeycombUnitCellWidth a / 2)

/-- Exact simplified expressions $\varepsilon_z = 4 u_F / (3 a)$ and
$\sigma_z = 2 F / (t a \sqrt{3})$ for periodic unit-cell macroscopic strain and stress. -/
theorem honeycombPeriodic_strain_stress_eq (a t F u_F : ℝ) :
    honeycombPeriodicStrain a u_F = 4 * u_F / (3 * a) ∧
      honeycombPeriodicStress a t F = 2 * F / (t * a * Real.sqrt 3) := by
  simp only [honeycombPeriodicStrain, honeycombUnitCellHeight, honeycombPeriodicStress,
    honeycombUnitCellWidth]
  constructor
  · ring
  · ring

/-- Parametric macroscopic vertical tensile strain $\varepsilon_z(\varphi_a)$ of the periodic
hexagonal unit cell ($\alpha = 2\pi / 3$, half-beam cantilever length $L = a / 2$). -/
noncomputable def honeycombPeriodicTensionStrain (a φ_a : ℝ) : ℝ :=
  honeycombPeriodicStrain a
    (cantileverUF (honeycombPeriodicCantileverLength a) (2 * Real.pi / 3) φ_a)

/-- Unfolding identity for `honeycombPeriodicTensionStrain`. -/
theorem honeycombPeriodicTensionStrain_def (a φ_a : ℝ) :
    honeycombPeriodicTensionStrain a φ_a =
      honeycombPeriodicStrain a
        (cantileverUF (honeycombPeriodicCantileverLength a) (2 * Real.pi / 3) φ_a) := rfl

/-- Parametric macroscopic vertical tensile stress $\sigma_z(\varphi_a)$ of the periodic
hexagonal unit cell ($\alpha = 2\pi / 3$, half-beam cantilever length $L = a / 2$). -/
noncomputable def honeycombPeriodicTensionStress (EI a t φ_a : ℝ) : ℝ :=
  honeycombPeriodicStress a t
    (cantileverForce EI (honeycombPeriodicCantileverLength a) (2 * Real.pi / 3) φ_a)

/-- Unfolding identity for `honeycombPeriodicTensionStress`. -/
theorem honeycombPeriodicTensionStress_def (EI a t φ_a : ℝ) :
    honeycombPeriodicTensionStress EI a t φ_a =
      honeycombPeriodicStress a t
        (cantileverForce EI (honeycombPeriodicCantileverLength a) (2 * Real.pi / 3) φ_a) := rfl

/-- Parametric macroscopic vertical compressive strain $\varepsilon_z(\varphi_a) < 0$ of the
periodic hexagonal unit cell ($\alpha = \pi / 3$, half-beam cantilever length $L = a / 2$, with
compression sign convention). -/
noncomputable def honeycombPeriodicCompressionStrain (a φ_a : ℝ) : ℝ :=
  -honeycombPeriodicStrain a
    (cantileverUF (honeycombPeriodicCantileverLength a) (Real.pi / 3) φ_a)

/-- Unfolding identity for `honeycombPeriodicCompressionStrain`. -/
theorem honeycombPeriodicCompressionStrain_def (a φ_a : ℝ) :
    honeycombPeriodicCompressionStrain a φ_a =
      -honeycombPeriodicStrain a
        (cantileverUF (honeycombPeriodicCantileverLength a) (Real.pi / 3) φ_a) := rfl

/-- Parametric macroscopic vertical compressive stress $\sigma_z(\varphi_a) < 0$ of the
periodic hexagonal unit cell ($\alpha = \pi / 3$, half-beam cantilever length $L = a / 2$, with
compression sign convention). -/
noncomputable def honeycombPeriodicCompressionStress (EI a t φ_a : ℝ) : ℝ :=
  -honeycombPeriodicStress a t
    (cantileverForce EI (honeycombPeriodicCantileverLength a) (Real.pi / 3) φ_a)

/-- Unfolding identity for `honeycombPeriodicCompressionStress`. -/
theorem honeycombPeriodicCompressionStress_def (EI a t φ_a : ℝ) :
    honeycombPeriodicCompressionStress EI a t φ_a =
      -honeycombPeriodicStress a t
        (cantileverForce EI (honeycombPeriodicCantileverLength a) (Real.pi / 3) φ_a) := rfl

private lemma cos_two_pi_div_three_eq : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

/-- Closed-form dimensionless macroscopic tensile strain and normalized stress
$\sigma_z t a^3 / EI = (8 / \sqrt{3}) B(\varphi_a)^2$ for the periodic hexagonal unit cell
($\alpha = 2\pi / 3$) on the admissible free-end rotation domain $\varphi_a \in (0, \pi / 3)$. -/
theorem honeycombPeriodicTension_closedForm (EI a t φ_a : ℝ)
    (hEI : EI ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0) (hφ : φ_a ∈ Set.Ioo 0 (Real.pi / 3)) :
    0 < cantileverB (2 * Real.pi / 3) φ_a ∧
    honeycombPeriodicTensionStrain a φ_a =
      (1 / 3) - (4 / (3 * cantileverB (2 * Real.pi / 3) φ_a)) *
        (legendreEc (Real.sin ((2 * Real.pi / 3 + φ_a) / 2)) -
          cantileverD (2 * Real.pi / 3) φ_a) ∧
    honeycombPeriodicTensionStress EI a t φ_a * (t * a ^ 3 / EI) =
      (8 / Real.sqrt 3) * cantileverB (2 * Real.pi / 3) φ_a ^ 2 := by
  set α : ℝ := 2 * Real.pi / 3
  set B : ℝ := cantileverB α φ_a
  set E_D : ℝ := legendreEc (Real.sin ((α + φ_a) / 2)) - cantileverD α φ_a
  have hB : 0 < B := cantileverB_pos (by dsimp only [α]; linarith [Real.pi_pos]) hφ.1
    (by dsimp only [α]; linarith [hφ.2])
  refine ⟨hB, ?_, ?_⟩
  · rw [honeycombPeriodicTensionStrain, (honeycombPeriodic_strain_stress_eq a 1 0 _).1,
      honeycombPeriodicCantileverLength, cantileverUF_eq]
    change 4 * (a / 2 * (1 + Real.cos (2 * Real.pi / 3)) - 2 * (a / 2) / B * E_D) / (3 * a) =
      1 / 3 - 4 / (3 * B) * E_D
    rw [cos_two_pi_div_three_eq]; field_simp [ha, hB.ne']; ring
  · have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [honeycombPeriodicTensionStress, (honeycombPeriodic_strain_stress_eq a t _ 0).2,
      honeycombPeriodicCantileverLength, cantileverForce_def]
    change 2 * (EI / (a / 2) ^ 2 * B ^ 2) / (t * a * Real.sqrt 3) * (t * a ^ 3 / EI) =
      8 / Real.sqrt 3 * B ^ 2
    field_simp [hEI, ha, ht, hs3]; ring

/-- Closed-form dimensionless macroscopic compressive strain and normalized stress
$\sigma_z t a^3 / EI = -(8 / \sqrt{3}) B(\varphi_a)^2$ for the periodic hexagonal unit cell
($\alpha = \pi / 3$) on the admissible free-end rotation domain $\varphi_a \in (0, 2\pi / 3)$. -/
theorem honeycombPeriodicCompression_closedForm (EI a t φ_a : ℝ)
    (hEI : EI ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0) (hφ : φ_a ∈ Set.Ioo 0 (2 * Real.pi / 3)) :
    0 < cantileverB (Real.pi / 3) φ_a ∧
    honeycombPeriodicCompressionStrain a φ_a =
      -1 + (4 / (3 * cantileverB (Real.pi / 3) φ_a)) *
        (legendreEc (Real.sin ((Real.pi / 3 + φ_a) / 2)) -
          cantileverD (Real.pi / 3) φ_a) ∧
    honeycombPeriodicCompressionStress EI a t φ_a * (t * a ^ 3 / EI) =
      -(8 / Real.sqrt 3) * cantileverB (Real.pi / 3) φ_a ^ 2 := by
  set α : ℝ := Real.pi / 3
  set B : ℝ := cantileverB α φ_a
  set E_D : ℝ := legendreEc (Real.sin ((α + φ_a) / 2)) - cantileverD α φ_a
  have hB : 0 < B := cantileverB_pos (by dsimp only [α]; linarith [Real.pi_pos]) hφ.1
    (by dsimp only [α]; linarith [hφ.2])
  refine ⟨hB, ?_, ?_⟩
  · rw [honeycombPeriodicCompressionStrain, (honeycombPeriodic_strain_stress_eq a 1 0 _).1,
      honeycombPeriodicCantileverLength, cantileverUF_eq]
    change -(4 * (a / 2 * (1 + Real.cos (Real.pi / 3)) - 2 * (a / 2) / B * E_D) / (3 * a)) =
      -1 + 4 / (3 * B) * E_D
    rw [Real.cos_pi_div_three]; field_simp [ha, hB.ne']; ring
  · have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [honeycombPeriodicCompressionStress, (honeycombPeriodic_strain_stress_eq a t _ 0).2,
      honeycombPeriodicCantileverLength, cantileverForce_def]
    change -(2 * (EI / (a / 2) ^ 2 * B ^ 2) / (t * a * Real.sqrt 3)) * (t * a ^ 3 / EI) =
      -(8 / Real.sqrt 3) * B ^ 2
    field_simp [hEI, ha, ht, hs3]; ring

/-- Strict positivity of the periodic unit-cell macroscopic tensile stress across the entire
admissible free-end rotation interval $\varphi_a \in (0, \pi / 3)$. -/
theorem honeycombPeriodicTension_stress_pos {EI a t φ_a : ℝ}
    (hEI : 0 < EI) (ha : 0 < a) (ht : 0 < t)
    (hφ : φ_a ∈ Set.Ioo 0 (Real.pi / 3)) :
    0 < honeycombPeriodicTensionStress EI a t φ_a := by
  have hB : 0 < cantileverB (2 * Real.pi / 3) φ_a :=
    cantileverB_pos (by linarith [Real.pi_pos]) hφ.1 (by linarith [hφ.2])
  rw [honeycombPeriodicTensionStress, (honeycombPeriodic_strain_stress_eq a t _ 0).2,
    honeycombPeriodicCantileverLength, cantileverForce_def]
  positivity

/-- Strict negativity of the periodic unit-cell macroscopic compressive stress across the entire
admissible free-end rotation interval $\varphi_a \in (0, 2\pi / 3)$. -/
theorem honeycombPeriodicCompression_stress_neg {EI a t φ_a : ℝ}
    (hEI : 0 < EI) (ha : 0 < a) (ht : 0 < t)
    (hφ : φ_a ∈ Set.Ioo 0 (2 * Real.pi / 3)) :
    honeycombPeriodicCompressionStress EI a t φ_a < 0 := by
  have hB : 0 < cantileverB (Real.pi / 3) φ_a :=
    cantileverB_pos (by linarith [Real.pi_pos]) hφ.1 (by linarith [hφ.2])
  rw [honeycombPeriodicCompressionStress, (honeycombPeriodic_strain_stress_eq a t _ 0).2,
    honeycombPeriodicCantileverLength, cantileverForce_def, neg_lt_zero]
  positivity

/-- Exact boundary-value and differential-equation bridge for the periodic hexagonal unit-cell
half-beam cantilever $L = a / 2$ in both tension ($\alpha = 2\pi / 3$,
$\varphi_a \in (0, \pi / 3)$) and compression ($\alpha = \pi / 3$,
$\varphi_a \in (0, 2\pi / 3)$): the reciprocal-modulus fields satisfy `IsInextensibleBeamODE`
with zero midspan moment $M_{ab} = 0$, clamped right end $\varphi(L) = u_s(L) = w_s(L) = 0$, and
free-end values $\varphi(0) = \varphi_a$, $u_s(0) = u_a$, $w_s(0) = w_a$. -/
theorem honeycombPeriodic_cantilever_ode_bridge {EI a α φ_a : ℝ}
    (hEI : 0 < EI) (ha : 0 < a)
    (hmode : (α = 2 * Real.pi / 3 ∧ φ_a ∈ Set.Ioo 0 (Real.pi / 3)) ∨
      (α = Real.pi / 3 ∧ φ_a ∈ Set.Ioo 0 (2 * Real.pi / 3))) :
    let L := honeycombPeriodicCantileverLength a
    let F := cantileverForce EI L α φ_a
    let k_tilde := Real.sin ((α + φ_a) / 2)
    let a_tilde := legendreK k_tilde
    let b_tilde := -Real.sqrt (F / EI)
    let C_u := -inextensibleDispUSuperunit k_tilde a_tilde b_tilde α 0 L
    let C_w := -inextensibleDispWSuperunit k_tilde a_tilde b_tilde α 0 L
    let u_s := inextensibleDispUSuperunit k_tilde a_tilde b_tilde α C_u
    let w_s := inextensibleDispWSuperunit k_tilde a_tilde b_tilde α C_w
    let φ := inextensibleRotationSuperunit k_tilde a_tilde b_tilde α
    IsInextensibleBeamODE EI (F * Real.cos α) (F * Real.sin α) 0
        (cantileverUa L α φ_a) (cantileverWa L α φ_a) L u_s w_s φ ∧
      φ 0 = φ_a ∧ φ L = 0 ∧
      u_s L = 0 ∧ w_s L = 0 ∧
      u_s 0 = cantileverUa L α φ_a ∧ w_s 0 = cantileverWa L α φ_a := by
  intro L F k_tilde a_tilde b_tilde C_u C_w u_s w_s φ
  have ⟨hα_pos, hα_le, hφ_pos, hsum⟩ :
      0 < α ∧ α ≤ Real.pi ∧ 0 < φ_a ∧ α + φ_a < Real.pi := by
    rcases hmode with ⟨rfl, hφ⟩ | ⟨rfl, hφ⟩ <;>
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], hφ.1, by linarith [hφ.2]⟩
  have hL : 0 < L := by dsimp [L, honeycombPeriodicCantileverLength]; linarith
  have hk_pos : 0 < k_tilde := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hk_lt : k_tilde < 1 := by
    have hmono := strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (show (α + φ_a) / 2 < Real.pi / 2 by linarith)
    rwa [Real.sin_pi_div_two] at hmono
  have hk_sq : k_tilde ^ 2 < 1 := by nlinarith
  have hB : 0 < cantileverB α φ_a := cantileverB_pos hα_pos.le hφ_pos hsum
  have hF : 0 < F := by dsimp [F]; rw [cantileverForce_def]; positivity
  have huL : u_s L = 0 := by
    dsimp [u_s, C_u]; rw [inextensibleDispUSuperunit_def, inextensibleDispUSuperunit_def]; ring
  have hwL : w_s L = 0 := by
    dsimp [w_s, C_w]; rw [inextensibleDispWSuperunit_def, inextensibleDispWSuperunit_def]; ring
  have hφL : φ L = 0 := cantilever_tip_rotation_zero hα_pos.le hφ_pos hsum hL hEI
  have huw0 := cantilever_end_displacements_eq hα_pos.le hφ_pos hsum hL hEI huL hwL
  have hu0 : u_s 0 = cantileverUa L α φ_a := huw0.1
  have hw0 : w_s 0 = cantileverWa L α φ_a := huw0.2
  have hφ0 : φ 0 = φ_a := by
    dsimp [φ, a_tilde]
    rw [inextensibleRotationSuperunit_def, mul_zero, add_zero,
      jacobiSnExt_of_sq_lt_one hk_sq, jacobiSn_def, jacobiAm_legendreK hk_sq,
      Real.sin_pi_div_two, mul_one, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
    ring
  have hF_res : forceResultant (F * Real.cos α) (F * Real.sin α) = F := by
    rw [forceResultant_def, show (F * Real.cos α) ^ 2 + (F * Real.sin α) ^ 2 =
      F ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) by ring,
      Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hF.le]
  have hb_ne : b_tilde ≠ 0 := by
    have hsqrt_pos : 0 < Real.sqrt (F / EI) := Real.sqrt_pos.mpr (div_pos hF hEI)
    dsimp [b_tilde]; linarith
  have hbt : b_tilde ^ 2 = forceResultant (F * Real.cos α) (F * Real.sin α) / EI := by
    rw [hF_res]; dsimp [b_tilde]; rw [neg_sq, Real.sq_sqrt (div_nonneg hF.le hEI.le)]
  have hM0 : -(0 : ℝ) = EI * (2 * b_tilde * k_tilde * jacobiCnExt k_tilde a_tilde) := by
    dsimp [a_tilde]
    rw [jacobiCnExt_of_sq_lt_one hk_sq, jacobiCn_def, jacobiAm_legendreK hk_sq, Real.cos_pi_div_two]
    ring
  have hode := isInextensibleBeamODE_superunit hEI hk_sq hb_ne
    (F * Real.cos α) (F * Real.sin α) 0 a_tilde C_u C_w L hbt hM0
  dsimp only at hode
  rw [forceAngle_polar hF (by linarith [Real.pi_pos]) hα_le] at hode
  change IsInextensibleBeamODE EI (F * Real.cos α) (F * Real.sin α) 0
    (u_s 0) (w_s 0) L u_s w_s φ at hode
  rw [hu0, hw0] at hode
  exact ⟨hode, hφ0, hφL, huL, hwL, hu0, hw0⟩

/-- Average macroscopic stress $\sigma = \left(\sum_{i=0}^{n-1} R_i\right) / (t B_n)$ of a
finite $n \times n$ honeycomb lattice from bottom nodal reactions $R_i$. -/
noncomputable def honeycombFiniteAverageStress (n : ℕ) (a t : ℝ) (R : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, R i) / (t * honeycombLatticeWidth n a)

/-- Average macroscopic strain $\varepsilon = \bar{w} / H_n$ of a finite $n \times n$
honeycomb lattice under prescribed bottom vertical displacement $\bar{w}$. -/
noncomputable def honeycombFiniteAverageStrain (n : ℕ) (a w_bar : ℝ) : ℝ :=
  w_bar / honeycombLatticeHeight n a

/-- Exact added-layer axial compliance strain correction for a finite $n \times n$ honeycomb
lattice: appending a bottom layer of vertical beams of length $a$ and axial stiffness $EA$ gives
$\varepsilon + \Delta\varepsilon = \frac{3 n + 1}{3(n + 1)}\,\varepsilon +
\frac{2 t a}{\sqrt{3}(n + 1) EA}\,\sigma$ and
$\Delta\varepsilon = -\frac{2}{3(n + 1)}\,\varepsilon +
\frac{2}{\sqrt{3}(n + 1)}\frac{EI}{EA\,a^2}\frac{\sigma t a^3}{EI}$. -/
theorem honeycomb_addedLayer_strainCorrection (n : ℕ) (a t EA EI w_bar : ℝ)
    (ha : a ≠ 0) (ht : t ≠ 0) (hEA : EA ≠ 0) (hEI : EI ≠ 0) (hn : n ≠ 0)
    (R : ℕ → ℝ) :
    let σ := honeycombFiniteAverageStress n a t R
    let ε := honeycombFiniteAverageStrain n a w_bar
    let R_bar := (∑ i ∈ Finset.range n, R i) / (n : ℝ)
    let Δw_bar := R_bar * a / EA
    let ΔH := a
    let ε_corr := (w_bar + Δw_bar) / (honeycombLatticeHeight n a + ΔH)
    let Δε := ε_corr - ε
    R_bar = σ * t * a * Real.sqrt 3 ∧
      ε_corr = ((3 * (n : ℝ) + 1) / (3 * ((n : ℝ) + 1))) * ε +
        (2 * t * a / (Real.sqrt 3 * ((n : ℝ) + 1) * EA)) * σ ∧
      Δε = -(2 / (3 * ((n : ℝ) + 1))) * ε +
        (2 / (Real.sqrt 3 * ((n : ℝ) + 1))) * (EI / (EA * a ^ 2)) * (σ * t * a ^ 3 / EI) := by
  intro σ ε R_bar Δw_bar ΔH ε_corr Δε
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h3n1 : 3 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR_eq : R_bar = σ * t * a * Real.sqrt 3 := by
    dsimp [R_bar, σ, honeycombFiniteAverageStress, honeycombLatticeWidth]
    field_simp
  have hw_eq : w_bar = ε * ((3 * (n : ℝ) + 1) * a) / 2 := by
    dsimp [ε, honeycombFiniteAverageStrain, honeycombLatticeHeight]
    field_simp
  have hcorr_eq : ε_corr = ((3 * (n : ℝ) + 1) / (3 * ((n : ℝ) + 1))) * ε +
      (2 * t * a / (Real.sqrt 3 * ((n : ℝ) + 1) * EA)) * σ := by
    dsimp [ε_corr, Δw_bar, ΔH]
    rw [hR_eq, hw_eq]
    dsimp [honeycombLatticeHeight]
    field_simp
    ring_nf
    rw [hsq3]
    ring
  refine ⟨hR_eq, hcorr_eq, ?_⟩
  dsimp [Δε]
  rw [hcorr_eq]
  field_simp
  ring

/-- Quantitative bound on the axial-compliance term in the added-layer strain correction: for the
slender honeycomb parameters ($EA a^2 / EI = 10000$, $|\sigma t a^3 / EI| \le 30$, and
$n \ge 1$), the second term of $\Delta\varepsilon$ is bounded in magnitude by $3 / 1000$. -/
theorem honeycomb_addedLayer_slender_bound (n : ℕ) (hn : 1 ≤ n) (s_norm : ℝ)
    (hs_norm : |s_norm| ≤ 30) :
    |(2 / (Real.sqrt 3 * ((n : ℝ) + 1))) * (1 / (10000 : ℝ)) * s_norm| ≤ 3 / 1000 := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hs3_gt : (1 : ℝ) < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hden_ge : (2 : ℝ) ≤ Real.sqrt 3 * ((n : ℝ) + 1) := by nlinarith
  have hcoeff_pos : 0 < 2 / (Real.sqrt 3 * ((n : ℝ) + 1)) * (1 / (10000 : ℝ)) := by positivity
  rw [abs_mul, abs_of_pos hcoeff_pos]
  calc
    2 / (Real.sqrt 3 * ((n : ℝ) + 1)) * (1 / (10000 : ℝ)) * |s_norm|
        ≤ (2 / 2) * (1 / (10000 : ℝ)) * 30 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge) (by norm_num))
            hs_norm (abs_nonneg _) (by positivity)
    _ = 3 / 1000 := by norm_num

/-- Exact evaluation and tight decimal enclosure for the $n = 1$ worst-case axial-compliance strain
correction term: for $EA a^2 / EI = 10000$ and $\sigma t a^3 / EI = 30$, the second term equals
$30 / (10000 \sqrt{3}) \in (0.00173, 0.00174)$. -/
theorem honeycomb_addedLayer_at_one_exact :
    (2 / (Real.sqrt 3 * ((1 : ℝ) + 1))) * (1 / (10000 : ℝ)) * 30 =
      30 / (10000 * Real.sqrt 3) ∧
    173 / 100000 < (30 : ℝ) / (10000 * Real.sqrt 3) ∧
    (30 : ℝ) / (10000 * Real.sqrt 3) < 174 / 100000 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by field_simp [hs3_pos.ne']; ring, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- Concrete non-degenerate configuration of the quarter square frame with half-side $L = 1$,
corner rotation $\varphi_2 = \pi / 6$, and non-trivial nodal displacements. -/
def squareFrameSampleKinematics : SquareFrameKinematics where
  u₁ := 1 / 10
  u₂ := -1 / 20
  w₂ := -1 / 5
  φ₂ := Real.pi / 6
  w₃ := -1 / 2

/-- Concrete non-degenerate end-force tuple for the quarter square frame under vertical load
$F_3 = 1$, corner rotation $\varphi_2 = \pi / 6$, and half-side $L = 1$. -/
def squareFrameSampleEndForces : SquareFrameEndForces where
  X₁₂ := -1
  Z₁₂ := 0
  M₁₂ := 1 / 4
  X₂₃ := 1 / 2
  Z₂₃ := -Real.sqrt 3 / 2
  M₂₃ := 2 / 5

/-- Concrete non-degenerate configuration of the quarter square-diamond frame with side $L = 1$
and vertex rotation $\varphi_2 = \pi / 6$. -/
def diamondFrameSampleKinematics : DiamondFrameKinematics where
  u₁ := 1 / 10
  w₂ := 1 / 5
  φ₂ := Real.pi / 6

/-- Concrete non-degenerate end-force tuple for the quarter square-diamond frame under vertical
load $F_2 = 1$ and side $L = 1$. -/
def diamondFrameSampleEndForces : DiamondFrameEndForces where
  X₁₂ := 1 / Real.sqrt 2
  Z₁₂ := 1 / Real.sqrt 2
  M₁₂ := -(1 / Real.sqrt 2 - 1 / 10)

/-- Joint satisfiability witness verifying that the equilibrium hypotheses of
`squareFrame_equilibrium_reduction` and `diamondFrame_equilibrium_reduction` hold simultaneously
on non-degenerate frame configurations with nonzero loads and rotations. -/
theorem frames_equilibrium_joint_satisfiability :
    ((squareFrameGlobalForces12 squareFrameSampleEndForces).1 = 0 ∧
      -(squareFrameGlobalForces12 squareFrameSampleEndForces).1 +
        (squareFrameGlobalForces23 squareFrameSampleKinematics squareFrameSampleEndForces).1 = 0 ∧
      -(squareFrameGlobalForces12 squareFrameSampleEndForces).2 +
        (squareFrameGlobalForces23 squareFrameSampleKinematics squareFrameSampleEndForces).2 = 0 ∧
      -(squareFrameGlobalForces23 squareFrameSampleKinematics squareFrameSampleEndForces).2 = 1 ∧
      squareFrameRightMoment12 1 squareFrameSampleKinematics squareFrameSampleEndForces +
        squareFrameSampleEndForces.M₂₃ = 0) ∧
    ((diamondFrameGlobalForce diamondFrameSampleEndForces).1 = 0 ∧
      -(diamondFrameGlobalForce diamondFrameSampleEndForces).2 = -1 ∧
      diamondFrameRightMoment 1 diamondFrameSampleKinematics diamondFrameSampleEndForces = 0) := by
  refine ⟨?_, ?_⟩
  · dsimp [squareFrameGlobalForces12, squareFrameGlobalForces23, squareFrameRightMoment12,
      squareFrameLocalDisp12, squareFrameSampleKinematics, squareFrameSampleEndForces]
    rw [Real.sin_pi_div_six, Real.cos_pi_div_six]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    refine ⟨by norm_num, ?_, ?_, ?_, by norm_num⟩
    · ring
    · calc
        -(-1 : ℝ) + (-(1 / 2) * (1 / 2) + -Real.sqrt 3 / 2 * (Real.sqrt 3 / 2))
            = 1 - 1 / 4 - Real.sqrt 3 ^ 2 / 4 := by ring
        _ = 0 := by rw [hsq3]; norm_num
    · calc
        -(-(1 / 2 : ℝ) * (1 / 2) + -Real.sqrt 3 / 2 * (Real.sqrt 3 / 2))
            = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
        _ = 1 := by rw [hsq3]; norm_num
  · dsimp [diamondFrameGlobalForce, diamondFrameRightMoment, diamondFrameLocalDisp,
      diamondFrameSampleKinematics, diamondFrameSampleEndForces]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨by ring, ?_, ?_⟩
    · field_simp
      rw [hsq2]
      norm_num
    · field_simp
      ring_nf
      rw [hsq2]
      ring

end

end Papers.arxiv_2104_09262
