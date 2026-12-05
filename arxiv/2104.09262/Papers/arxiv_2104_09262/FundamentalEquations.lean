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

public import Papers.arxiv_2104_09262.Kinematics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Fundamental Differential Equations of the Planar Beam Element

Formalization in Lean under standard Lean axioms of Section 2.3 of Jirásek, La Malfa Ribolla, and
Horák, *"Efficient formulation of a geometrically nonlinear beam element"* (`arXiv:2104.09262v1`).

## Main declarations

* `Papers.arxiv_2104_09262.IsFundamentalBeamODE`,
  `Papers.arxiv_2104_09262.isFundamentalBeamODE_iff`,
  `Papers.arxiv_2104_09262.fundamentalBeamODE_of_integratedEquilibrium`,
  `Papers.arxiv_2104_09262.integratedEquilibrium_of_fundamentalBeamODE`,
  `Papers.arxiv_2104_09262.secondOrderRotationODE_of_fundamentalBeamODE`: first-order three-field
  fundamental ODE system for the extensible large-rotation planar beam, its equivalence with
  Hookean integrated equilibrium, and reduction to the second-order rotation ODE.
* `Papers.arxiv_2104_09262.IsInextensibleBeamODE`,
  `Papers.arxiv_2104_09262.isInextensibleBeamODE_iff`,
  `Papers.arxiv_2104_09262.isInextensibleBeamODE_stretch_and_perp`,
  `Papers.arxiv_2104_09262.inextensibleSecondOrderRotationODE_of_inextensibleBeamODE`,
  `Papers.arxiv_2104_09262.tendsto_extensibleRotationODE_atTop`: axially inextensible
  specialization, unit centerline stretch and perpendicularity, second-order rotation ODE, and
  `EA → ∞` limit from the extensible rotation ODE.
* `Papers.arxiv_2104_09262.IsSmallRotationBeamODE`,
  `Papers.arxiv_2104_09262.isSmallRotationBeamODE_iff`,
  `Papers.arxiv_2104_09262.smallRotationSecondOrderODE_of_smallRotationBeamODE`: first-order
  and second-order small-rotation extensible beam approximations.
* `Papers.arxiv_2104_09262.IsModerateRotationInextensibleODE`,
  `Papers.arxiv_2104_09262.isModerateRotationInextensibleODE_iff`,
  `Papers.arxiv_2104_09262.moderateRotationSecondOrderODE_of_ode`,
  `Papers.arxiv_2104_09262.eulerBucklingFourthOrderODE_of_moderateRotation`,
  `Papers.arxiv_2104_09262.moderateRotation_axialShortening_eq`: moderate-rotation inextensible
  system, second-order rotation equation, fourth-order Euler buckling ODE, and quadratic axial
  shortening integral identity.
* `Papers.arxiv_2104_09262.fundamentalEquations_nondegenerate_witness`,
  `Papers.arxiv_2104_09262.compressedBucklingBeam_witness`,
  `Papers.arxiv_2104_09262.smallRotationBeam_witness`,
  `Papers.arxiv_2104_09262.extensibleAxialBeam_witness`: concrete non-degenerate witnesses
  for the curved circular-arc beam, the quadratic-deflection moderate-rotation beam, a compressed
  sinusoidal buckling beam, the small-rotation extensible beam ODE system, and an extensible
  purely axial beam.

## Source correspondence

Read against `wileyNJD-AMA.tex` (Section 2.3, lines 334--426):

* `\label{sec:fund1}`, `\label{e212}`--`\label{e214}` (lines 336--362): `IsFundamentalBeamODE`,
  `isFundamentalBeamODE_iff`, `fundamentalBeamODE_of_integratedEquilibrium`,
  `integratedEquilibrium_of_fundamentalBeamODE`.
* `\label{e221}` (lines 364--369): `secondOrderRotationODE_of_fundamentalBeamODE`.
* `\label{e215}`--`\label{e217}` (lines 378--386): `IsInextensibleBeamODE`,
  `isInextensibleBeamODE_iff`, `isInextensibleBeamODE_stretch_and_perp`.
* `\label{e221x}` (lines 387--391): `inextensibleSecondOrderRotationODE_of_inextensibleBeamODE`,
  `tendsto_extensibleRotationODE_atTop`.
* `\label{e213x}`--`\label{e214x}`, `\label{e221y}` (lines 394--406): `IsSmallRotationBeamODE`,
  `isSmallRotationBeamODE_iff`, `smallRotationSecondOrderODE_of_smallRotationBeamODE`.
* `\label{e213z}`--`\label{e214z}`, `\label{e221z}` (lines 408--417):
  `IsModerateRotationInextensibleODE`, `isModerateRotationInextensibleODE_iff`,
  `moderateRotationSecondOrderResidual_eq`, `moderateRotationSecondOrderODE_of_ode`.
* Unnumbered fourth-order buckling and axial shortening displays (lines 418--425):
  `eulerBucklingFourthOrderODE_of_secondOrderODE`,
  `eulerBucklingFourthOrderODE_of_moderateRotation`, `moderateRotation_axialShortening_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_09262

open Filter MeasureTheory Set
open scoped Topology

private lemma secondDeriv_eq_of_momentODE
    {EI X_ab Z_ab M_ab u_a w_a L : ℝ} {u_s w_s φ : ℝ → ℝ}
    (hL : 0 < L) (hEI : EI ≠ 0)
    (hM : ∀ t ∈ Icc 0 L,
      deriv φ t = (-M_ab + X_ab * (w_s t - w_a) - Z_ab * (t + u_s t - u_a)) / EI)
    (hu : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ u_s x)
    (hw : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ w_s x)
    (hφ' : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv φ) x) :
    ∀ x ∈ Icc 0 L,
      EI * deriv (deriv φ) x = X_ab * deriv w_s x - Z_ab * (1 + deriv u_s x) := by
  intro x hx
  let rhs : ℝ → ℝ := fun t ↦
    (-M_ab + X_ab * (w_s t - w_a) - Z_ab * (t + u_s t - u_a)) / EI
  have hrhs_deriv : HasDerivAt rhs
      ((X_ab * deriv w_s x - Z_ab * (1 + deriv u_s x)) / EI) x := by
    have hw_sub := ((hw x hx).hasDerivAt.sub_const w_a).const_mul X_ab
    have hu_sub := (((hasDerivAt_id x).add (hu x hx).hasDerivAt).sub_const u_a).const_mul Z_ab
    have hnum := (hw_sub.const_add (-M_ab)).sub hu_sub
    refine (hnum.div_const EI).congr_deriv ?_
    ring
  have hwithin : HasDerivWithinAt (deriv φ)
      ((X_ab * deriv w_s x - Z_ab * (1 + deriv u_s x)) / EI) (Icc 0 L) x :=
    hrhs_deriv.hasDerivWithinAt.congr (fun t ht ↦ hM t ht) (hM x hx)
  have hderiv_eq : deriv (deriv φ) x =
      (X_ab * deriv w_s x - Z_ab * (1 + deriv u_s x)) / EI :=
    (uniqueDiffOn_Icc hL x hx).eq_deriv (Icc 0 L) (hφ' x hx).hasDerivAt.hasDerivWithinAt hwithin
  rw [hderiv_eq]
  field_simp

/-! ### General extensible beam fundamental ODEs -/

section GeneralCase

/-- First-order fundamental ODE system for the geometrically nonlinear planar extensible beam
element on `[0, L]`, with nonvanishing stiffnesses `EI ≠ 0`, `EA ≠ 0` and pointwise
differentiability of `φ`, `u_s`, and `w_s`:
`φ'(x) = (-M_ab + X_ab * (w_s(x) - w_a) - Z_ab * (x + u_s(x) - u_a)) / EI`,
`u_s'(x) = (1 + (-X_ab * cos(φ(x)) + Z_ab * sin(φ(x))) / EA) * cos(φ(x)) - 1`,
`w_s'(x) = -(1 + (-X_ab * cos(φ(x)) + Z_ab * sin(φ(x))) / EA) * sin(φ(x))`. -/
def IsFundamentalBeamODE (EI EA X_ab Z_ab M_ab u_a w_a L : ℝ)
    (u_s w_s φ : ℝ → ℝ) : Prop :=
  EI ≠ 0 ∧ EA ≠ 0 ∧
    ∀ x ∈ Icc 0 L,
      DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ u_s x ∧ DifferentiableAt ℝ w_s x ∧
        deriv φ x = (-M_ab + X_ab * (w_s x - w_a) - Z_ab * (x + u_s x - u_a)) / EI ∧
        deriv u_s x =
          (1 + (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / EA) * Real.cos (φ x) - 1 ∧
        deriv w_s x =
          -(1 + (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / EA) * Real.sin (φ x)

/-- Defining equivalence for `IsFundamentalBeamODE`. -/
@[simp, grind =]
theorem isFundamentalBeamODE_iff (EI EA X_ab Z_ab M_ab u_a w_a L : ℝ)
    (u_s w_s φ : ℝ → ℝ) :
    IsFundamentalBeamODE EI EA X_ab Z_ab M_ab u_a w_a L u_s w_s φ ↔
      EI ≠ 0 ∧ EA ≠ 0 ∧
        ∀ x ∈ Icc 0 L,
          DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ u_s x ∧ DifferentiableAt ℝ w_s x ∧
            deriv φ x = (-M_ab + X_ab * (w_s x - w_a) - Z_ab * (x + u_s x - u_a)) / EI ∧
            deriv u_s x =
              (1 + (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / EA) * Real.cos (φ x) - 1 ∧
            deriv w_s x =
              -(1 + (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / EA) * Real.sin (φ x) :=
  Iff.rfl

/-- Derivation of the first-order fundamental ODE system `IsFundamentalBeamODE` from section
perpendicularity, Hookean constitutive equations `N = EA * ε_s` and `M = EI * φ'`, and the
integrated equilibrium equations on `[0, beam.length]`. -/
theorem fundamentalBeamODE_of_integratedEquilibrium (beam : PlanarBeam)
    (N M u_s w_s φ : ℝ → ℝ) (X_ab Z_ab M_ab u_a w_a : ℝ)
    (hdiff : ∀ x ∈ Icc 0 beam.length,
      DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ u_s x ∧ DifferentiableAt ℝ w_s x)
    (hperp : ∀ x ∈ Icc 0 beam.length, IsPerpendicularSection u_s w_s φ x)
    (hN_const : ∀ x ∈ Icc 0 beam.length,
      N x = beam.axialStiffness * biotStrain (centerlineStretch u_s w_s x))
    (hM_const : ∀ x ∈ Icc 0 beam.length, M x = beam.flexuralStiffness * deriv φ x)
    (hN_eq : ∀ x ∈ Icc 0 beam.length,
      N x = -X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x))
    (hM_eq : ∀ x ∈ Icc 0 beam.length,
      M x = -M_ab + X_ab * (w_s x - w_a) - Z_ab * (x + u_s x - u_a)) :
    IsFundamentalBeamODE beam.flexuralStiffness beam.axialStiffness
      X_ab Z_ab M_ab u_a w_a beam.length u_s w_s φ := by
  have hEI : beam.flexuralStiffness ≠ 0 := beam.flexuralStiffness_ne_zero
  have hEA : beam.axialStiffness ≠ 0 := beam.axialStiffness_ne_zero
  rw [isFundamentalBeamODE_iff]
  refine ⟨hEI, hEA, fun x hx ↦ ?_⟩
  obtain ⟨hdφ, hdu, hdw⟩ := hdiff x hx
  have hφ_eq : deriv φ x =
      (-M_ab + X_ab * (w_s x - w_a) - Z_ab * (x + u_s x - u_a)) / beam.flexuralStiffness := by
    have hM := (hM_const x hx).symm.trans (hM_eq x hx)
    exact (eq_div_iff hEI).2 (by rw [mul_comm]; exact hM)
  have hlam_eq : centerlineStretch u_s w_s x =
      1 + (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / beam.axialStiffness := by
    have hN := (hN_const x hx).symm.trans (hN_eq x hx)
    rw [biotStrain_def] at hN
    have hsub : centerlineStretch u_s w_s x - 1 =
        (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / beam.axialStiffness :=
      (eq_div_iff hEA).2 (by rw [mul_comm]; exact hN)
    linarith
  obtain ⟨hpu, hpw⟩ := (isPerpendicularSection_iff u_s w_s φ x).1 (hperp x hx)
  refine ⟨hdφ, hdu, hdw, hφ_eq, ?_, ?_⟩
  · rw [hlam_eq] at hpu
    linarith
  · rw [hlam_eq] at hpw
    exact hpw

/-- Converse of `fundamentalBeamODE_of_integratedEquilibrium`: any solution of
`IsFundamentalBeamODE` with nonnegative axial stretch factor
`0 ≤ 1 + (-X_ab * cos(φ(x)) + Z_ab * sin(φ(x))) / EA` satisfies section perpendicularity and
the Hookean integrated equilibrium equations on `[0, beam.length]`. -/
theorem integratedEquilibrium_of_fundamentalBeamODE (beam : PlanarBeam)
    (u_s w_s φ : ℝ → ℝ) (X_ab Z_ab M_ab u_a w_a : ℝ)
    (hode : IsFundamentalBeamODE beam.flexuralStiffness beam.axialStiffness
      X_ab Z_ab M_ab u_a w_a beam.length u_s w_s φ)
    (hlam : ∀ x ∈ Icc 0 beam.length,
      0 ≤ 1 + (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / beam.axialStiffness) :
    ∀ x ∈ Icc 0 beam.length,
      IsPerpendicularSection u_s w_s φ x ∧
        beam.axialStiffness * biotStrain (centerlineStretch u_s w_s x) =
          -X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x) ∧
        beam.flexuralStiffness * deriv φ x =
          -M_ab + X_ab * (w_s x - w_a) - Z_ab * (x + u_s x - u_a) := by
  intro x hx
  obtain ⟨hEI, hEA, hpts⟩ := (isFundamentalBeamODE_iff _ _ _ _ _ _ _ _ _ _ _).1 hode
  obtain ⟨_, _, _, hφ, hu, hw⟩ := hpts x hx
  set lam : ℝ := 1 + (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / beam.axialStiffness
  have hstretch : centerlineStretch u_s w_s x = lam := by
    rw [centerlineStretch_def]
    have hsq : (1 + deriv u_s x) ^ 2 + deriv w_s x ^ 2 = lam ^ 2 := by
      rw [hu, hw]
      linear_combination lam ^ 2 * Real.sin_sq_add_cos_sq (φ x)
    rw [hsq, Real.sqrt_sq (hlam x hx)]
  refine ⟨?_, ?_, ?_⟩
  · rw [isPerpendicularSection_iff, hstretch, hu, hw]
    constructor <;> ring
  · rw [hstretch, biotStrain_def]
    dsimp only [lam]
    field_simp
    ring
  · rw [hφ]
    field_simp

/-- Reduction of the first-order extensible beam ODE system to the second-order rotation
equation `EI * φ''(x) + (1 + (-X_ab * cos(φ(x)) + Z_ab * sin(φ(x))) / EA) *
(X_ab * sin(φ(x)) + Z_ab * cos(φ(x))) = 0` on `[0, L]`. -/
theorem secondOrderRotationODE_of_fundamentalBeamODE
    {EI EA X_ab Z_ab M_ab u_a w_a L : ℝ} {u_s w_s φ : ℝ → ℝ}
    (hL : 0 < L)
    (hode : IsFundamentalBeamODE EI EA X_ab Z_ab M_ab u_a w_a L u_s w_s φ)
    (hφ' : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv φ) x) :
    ∀ x ∈ Icc 0 L,
      EI * deriv (deriv φ) x +
        (1 + (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / EA) *
          (X_ab * Real.sin (φ x) + Z_ab * Real.cos (φ x)) = 0 := by
  obtain ⟨hEI, _, hpts⟩ := (isFundamentalBeamODE_iff _ _ _ _ _ _ _ _ _ _ _).1 hode
  have h2 := secondDeriv_eq_of_momentODE hL hEI
    (fun t ht ↦ (hpts t ht).2.2.2.1) (fun t ht ↦ (hpts t ht).2.1) (fun t ht ↦ (hpts t ht).2.2.1) hφ'
  intro x hx
  obtain ⟨_, _, _, _, hu_eq, hw_eq⟩ := hpts x hx
  rw [h2 x hx, hu_eq, hw_eq]
  ring

end GeneralCase

/-! ### Axially inextensible beam equations and `EA → ∞` limit -/

section InextensibleCase

/-- First-order fundamental ODE system for the axially inextensible geometrically nonlinear
planar beam element on `[0, L]`, with `EI ≠ 0` and pointwise differentiability of `φ`, `u_s`,
and `w_s`:
`φ'(x) = (-M_ab + X_ab * (w_s(x) - w_a) - Z_ab * (x + u_s(x) - u_a)) / EI`,
`u_s'(x) = cos(φ(x)) - 1`, `w_s'(x) = -sin(φ(x))`. -/
def IsInextensibleBeamODE (EI X_ab Z_ab M_ab u_a w_a L : ℝ)
    (u_s w_s φ : ℝ → ℝ) : Prop :=
  EI ≠ 0 ∧
    ∀ x ∈ Icc 0 L,
      DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ u_s x ∧ DifferentiableAt ℝ w_s x ∧
        deriv φ x = (-M_ab + X_ab * (w_s x - w_a) - Z_ab * (x + u_s x - u_a)) / EI ∧
        deriv u_s x = Real.cos (φ x) - 1 ∧
        deriv w_s x = -Real.sin (φ x)

/-- Defining equivalence for `IsInextensibleBeamODE`. -/
@[simp, grind =]
theorem isInextensibleBeamODE_iff (EI X_ab Z_ab M_ab u_a w_a L : ℝ)
    (u_s w_s φ : ℝ → ℝ) :
    IsInextensibleBeamODE EI X_ab Z_ab M_ab u_a w_a L u_s w_s φ ↔
      EI ≠ 0 ∧
        ∀ x ∈ Icc 0 L,
          DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ u_s x ∧ DifferentiableAt ℝ w_s x ∧
            deriv φ x = (-M_ab + X_ab * (w_s x - w_a) - Z_ab * (x + u_s x - u_a)) / EI ∧
            deriv u_s x = Real.cos (φ x) - 1 ∧
            deriv w_s x = -Real.sin (φ x) :=
  Iff.rfl

/-- Every solution of `IsInextensibleBeamODE` has unit centerline stretch `λ_s(x) = 1` and
satisfies the cross-sectional perpendicularity constraint on `[0, L]`. -/
theorem isInextensibleBeamODE_stretch_and_perp
    {EI X_ab Z_ab M_ab u_a w_a L : ℝ} {u_s w_s φ : ℝ → ℝ}
    (hode : IsInextensibleBeamODE EI X_ab Z_ab M_ab u_a w_a L u_s w_s φ) :
    ∀ x ∈ Icc 0 L,
      centerlineStretch u_s w_s x = 1 ∧ IsPerpendicularSection u_s w_s φ x := by
  intro x hx
  obtain ⟨_, _, _, _, hu, hw⟩ := ((isInextensibleBeamODE_iff _ _ _ _ _ _ _ _ _ _).1 hode).2 x hx
  have hstretch : centerlineStretch u_s w_s x = 1 := by
    rw [centerlineStretch_def]
    have hsq : (1 + deriv u_s x) ^ 2 + deriv w_s x ^ 2 = 1 := by
      rw [hu, hw]
      linear_combination Real.sin_sq_add_cos_sq (φ x)
    rw [hsq, Real.sqrt_one]
  refine ⟨hstretch, ?_⟩
  rw [isPerpendicularSection_iff, hstretch, hu, hw]
  constructor <;> ring

/-- Reduction of the first-order axially inextensible beam ODE system to the second-order
rotation equation `EI * φ''(x) + X_ab * sin(φ(x)) + Z_ab * cos(φ(x)) = 0` on `[0, L]`. -/
theorem inextensibleSecondOrderRotationODE_of_inextensibleBeamODE
    {EI X_ab Z_ab M_ab u_a w_a L : ℝ} {u_s w_s φ : ℝ → ℝ}
    (hL : 0 < L)
    (hode : IsInextensibleBeamODE EI X_ab Z_ab M_ab u_a w_a L u_s w_s φ)
    (hφ' : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv φ) x) :
    ∀ x ∈ Icc 0 L,
      EI * deriv (deriv φ) x + X_ab * Real.sin (φ x) + Z_ab * Real.cos (φ x) = 0 := by
  obtain ⟨hEI, hpts⟩ := (isInextensibleBeamODE_iff _ _ _ _ _ _ _ _ _ _).1 hode
  have h2 := secondDeriv_eq_of_momentODE hL hEI
    (fun t ht ↦ (hpts t ht).2.2.2.1) (fun t ht ↦ (hpts t ht).2.1) (fun t ht ↦ (hpts t ht).2.2.1) hφ'
  intro x hx
  obtain ⟨_, _, _, _, hu_eq, hw_eq⟩ := hpts x hx
  rw [h2 x hx, hu_eq, hw_eq]
  ring

/-- As axial stiffness `EA → ∞`, the extensible second-order rotation ODE operator converges
to the axially inextensible second-order rotation ODE operator. -/
theorem tendsto_extensibleRotationODE_atTop (EI X_ab Z_ab : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    Tendsto
      (fun EA : ℝ ↦
        EI * deriv (deriv φ) x +
          (1 + (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / EA) *
            (X_ab * Real.sin (φ x) + Z_ab * Real.cos (φ x)))
      atTop
      (𝓝 (EI * deriv (deriv φ) x + X_ab * Real.sin (φ x) + Z_ab * Real.cos (φ x))) := by
  have hdiv : Tendsto
      (fun EA : ℝ ↦ (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / EA)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto
      (fun EA : ℝ ↦
        EI * deriv (deriv φ) x +
          (1 + (-X_ab * Real.cos (φ x) + Z_ab * Real.sin (φ x)) / EA) *
            (X_ab * Real.sin (φ x) + Z_ab * Real.cos (φ x)))
      atTop
      (𝓝 (EI * deriv (deriv φ) x +
        (1 + 0) * (X_ab * Real.sin (φ x) + Z_ab * Real.cos (φ x)))) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.add hdiv).mul tendsto_const_nhds)
  have htarget : EI * deriv (deriv φ) x +
      (1 + 0) * (X_ab * Real.sin (φ x) + Z_ab * Real.cos (φ x)) =
      EI * deriv (deriv φ) x + X_ab * Real.sin (φ x) + Z_ab * Real.cos (φ x) := by
    ring
  rwa [htarget] at hlim

end InextensibleCase

/-! ### Small-rotation extensible approximation -/

section SmallRotationCase

/-- First-order small-rotation extensible beam ODE system on `[0, L]`, with `EI ≠ 0`, `EA ≠ 0`
and pointwise differentiability of `φ`, `u_s`, and `w_s`:
`φ'(x) = (-M_ab + X_ab * (w_s(x) - w_a) - Z_ab * (x + u_s(x) - u_a)) / EI`,
`u_s'(x) = (-X_ab + Z_ab * φ(x)) / EA`, `w_s'(x) = -(1 - X_ab / EA) * φ(x)`. -/
def IsSmallRotationBeamODE (EI EA X_ab Z_ab M_ab u_a w_a L : ℝ)
    (u_s w_s φ : ℝ → ℝ) : Prop :=
  EI ≠ 0 ∧ EA ≠ 0 ∧
    ∀ x ∈ Icc 0 L,
      DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ u_s x ∧ DifferentiableAt ℝ w_s x ∧
        deriv φ x = (-M_ab + X_ab * (w_s x - w_a) - Z_ab * (x + u_s x - u_a)) / EI ∧
        deriv u_s x = (-X_ab + Z_ab * φ x) / EA ∧
        deriv w_s x = -(1 - X_ab / EA) * φ x

/-- Defining equivalence for `IsSmallRotationBeamODE`. -/
@[simp, grind =]
theorem isSmallRotationBeamODE_iff (EI EA X_ab Z_ab M_ab u_a w_a L : ℝ)
    (u_s w_s φ : ℝ → ℝ) :
    IsSmallRotationBeamODE EI EA X_ab Z_ab M_ab u_a w_a L u_s w_s φ ↔
      EI ≠ 0 ∧ EA ≠ 0 ∧
        ∀ x ∈ Icc 0 L,
          DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ u_s x ∧ DifferentiableAt ℝ w_s x ∧
            deriv φ x = (-M_ab + X_ab * (w_s x - w_a) - Z_ab * (x + u_s x - u_a)) / EI ∧
            deriv u_s x = (-X_ab + Z_ab * φ x) / EA ∧
            deriv w_s x = -(1 - X_ab / EA) * φ x :=
  Iff.rfl

/-- Reduction of the first-order small-rotation extensible ODE system to the second-order
linearized rotation equation
`EI * φ''(x) + (1 - X_ab / EA) * Z_ab + (X_ab - (X_ab ^ 2 - Z_ab ^ 2) / EA) * φ(x) = 0`. -/
theorem smallRotationSecondOrderODE_of_smallRotationBeamODE
    {EI EA X_ab Z_ab M_ab u_a w_a L : ℝ} {u_s w_s φ : ℝ → ℝ}
    (hL : 0 < L)
    (hode : IsSmallRotationBeamODE EI EA X_ab Z_ab M_ab u_a w_a L u_s w_s φ)
    (hφ' : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv φ) x) :
    ∀ x ∈ Icc 0 L,
      EI * deriv (deriv φ) x + (1 - X_ab / EA) * Z_ab +
        (X_ab - (X_ab ^ 2 - Z_ab ^ 2) / EA) * φ x = 0 := by
  obtain ⟨hEI, _, hpts⟩ := (isSmallRotationBeamODE_iff _ _ _ _ _ _ _ _ _ _ _).1 hode
  have h2 := secondDeriv_eq_of_momentODE hL hEI
    (fun t ht ↦ (hpts t ht).2.2.2.1) (fun t ht ↦ (hpts t ht).2.1) (fun t ht ↦ (hpts t ht).2.2.1) hφ'
  intro x hx
  obtain ⟨_, _, _, _, hu_eq, hw_eq⟩ := hpts x hx
  rw [h2 x hx, hu_eq, hw_eq]
  ring

end SmallRotationCase

/-! ### Moderate-rotation inextensible approximation and Euler buckling -/

section ModerateRotationCase

/-- First-order moderate-rotation inextensible beam ODE system on `[0, L]`, with `EI ≠ 0` and
pointwise differentiability of `φ`, `u_s`, and `w_s`:
`φ'(x) = (-M_ab + X_ab * (w_s(x) - w_a) - Z_ab * (x + u_s(x) - u_a)) / EI`,
`u_s'(x) = -(1 / 2) * φ(x) ^ 2`, `w_s'(x) = -φ(x)`. -/
def IsModerateRotationInextensibleODE (EI X_ab Z_ab M_ab u_a w_a L : ℝ)
    (u_s w_s φ : ℝ → ℝ) : Prop :=
  EI ≠ 0 ∧
    ∀ x ∈ Icc 0 L,
      DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ u_s x ∧ DifferentiableAt ℝ w_s x ∧
        deriv φ x = (-M_ab + X_ab * (w_s x - w_a) - Z_ab * (x + u_s x - u_a)) / EI ∧
        deriv u_s x = -(1 / 2 : ℝ) * φ x ^ 2 ∧
        deriv w_s x = -φ x

/-- Defining equivalence for `IsModerateRotationInextensibleODE`. -/
@[simp, grind =]
theorem isModerateRotationInextensibleODE_iff (EI X_ab Z_ab M_ab u_a w_a L : ℝ)
    (u_s w_s φ : ℝ → ℝ) :
    IsModerateRotationInextensibleODE EI X_ab Z_ab M_ab u_a w_a L u_s w_s φ ↔
      EI ≠ 0 ∧
        ∀ x ∈ Icc 0 L,
          DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ u_s x ∧ DifferentiableAt ℝ w_s x ∧
            deriv φ x = (-M_ab + X_ab * (w_s x - w_a) - Z_ab * (x + u_s x - u_a)) / EI ∧
            deriv u_s x = -(1 / 2 : ℝ) * φ x ^ 2 ∧
            deriv w_s x = -φ x :=
  Iff.rfl

/-- Exact second-order rotation residual obtained by differentiating the moment-curvature ODE
and substituting `u_s' = -(1 / 2) * φ ^ 2` and `w_s' = -φ`:
`EI * φ''(x) + Z_ab + X_ab * φ(x) = (1 / 2) * Z_ab * φ(x) ^ 2`. -/
theorem moderateRotationSecondOrderResidual_eq
    {EI X_ab Z_ab M_ab u_a w_a L : ℝ} {u_s w_s φ : ℝ → ℝ}
    (hL : 0 < L)
    (hode : IsModerateRotationInextensibleODE EI X_ab Z_ab M_ab u_a w_a L u_s w_s φ)
    (hφ' : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv φ) x) :
    ∀ x ∈ Icc 0 L,
      EI * deriv (deriv φ) x + Z_ab + X_ab * φ x = (1 / 2 : ℝ) * Z_ab * φ x ^ 2 := by
  obtain ⟨hEI, hpts⟩ := (isModerateRotationInextensibleODE_iff _ _ _ _ _ _ _ _ _ _).1 hode
  have h2 := secondDeriv_eq_of_momentODE hL hEI
    (fun t ht ↦ (hpts t ht).2.2.2.1) (fun t ht ↦ (hpts t ht).2.1) (fun t ht ↦ (hpts t ht).2.2.1) hφ'
  intro x hx
  obtain ⟨_, _, _, _, hu_eq, hw_eq⟩ := hpts x hx
  rw [h2 x hx, hu_eq, hw_eq]
  ring

/-- Second-order rotation differential equation `EI * φ''(x) + Z_ab + X_ab * φ(x) = 0` for the
moderate-rotation inextensible beam under pure axial force and end moment (`Z_ab = 0`). -/
theorem moderateRotationSecondOrderODE_of_ode
    {EI X_ab Z_ab M_ab u_a w_a L : ℝ} {u_s w_s φ : ℝ → ℝ}
    (hL : 0 < L) (hZ : Z_ab = 0)
    (hode : IsModerateRotationInextensibleODE EI X_ab Z_ab M_ab u_a w_a L u_s w_s φ)
    (hφ' : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv φ) x) :
    ∀ x ∈ Icc 0 L,
      EI * deriv (deriv φ) x + Z_ab + X_ab * φ x = 0 := by
  intro x hx
  rw [moderateRotationSecondOrderResidual_eq hL hode hφ' x hx, hZ]
  ring

/-- Fourth-order Euler buckling differential equation `EI * w_s^(4)(x) + X_ab * w_s''(x) = 0` on
`(0, L)` derived from `HasDerivAt (deriv φ) ((-Z_ab - X_ab * φ(x)) / EI) x` and
`HasDerivAt w_s (-φ(x)) x`. -/
theorem eulerBucklingFourthOrderODE_of_secondOrderODE
    {EI X_ab Z_ab L : ℝ} {w_s φ : ℝ → ℝ}
    (hEI : EI ≠ 0)
    (hrot : ∀ x ∈ Ioo 0 L, HasDerivAt (deriv φ) ((-Z_ab - X_ab * φ x) / EI) x)
    (hw : ∀ x ∈ Ioo 0 L, HasDerivAt w_s (-φ x) x)
    (hφ : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ φ x) :
    ∀ x ∈ Ioo 0 L,
      EI * (deriv^[4] w_s x) + X_ab * (deriv^[2] w_s x) = 0 := by
  intro x hx
  have hd2_eq : ∀ t ∈ Ioo 0 L, deriv^[2] w_s t = -deriv φ t := by
    intro t ht
    have hev : deriv w_s =ᶠ[𝓝 t] fun s ↦ -φ s :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hw s hs).deriv
    change deriv (deriv w_s) t = -deriv φ t
    rw [hev.deriv_eq]
    exact deriv.neg
  have hd3_eq : ∀ t ∈ Ioo 0 L, deriv^[3] w_s t = (Z_ab + X_ab * φ t) / EI := by
    intro t ht
    have hev : deriv^[2] w_s =ᶠ[𝓝 t] (-deriv φ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hd2_eq
    change deriv (deriv^[2] w_s) t = (Z_ab + X_ab * φ t) / EI
    rw [hev.deriv_eq, deriv.neg, (hrot t ht).deriv]
    ring
  have hev3 : deriv^[3] w_s =ᶠ[𝓝 x] fun t ↦ (Z_ab + X_ab * φ t) / EI :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hd3_eq
  have hd4_deriv : HasDerivAt (fun t ↦ (Z_ab + X_ab * φ t) / EI)
      ((X_ab * deriv φ x) / EI) x := by
    refine ((((hφ x hx).hasDerivAt.const_mul X_ab).const_add Z_ab).div_const EI).congr_deriv ?_
    ring
  have hd4_eq : deriv^[4] w_s x = (X_ab * deriv φ x) / EI := by
    change deriv (deriv^[3] w_s) x = (X_ab * deriv φ x) / EI
    exact (hd4_deriv.congr_of_eventuallyEq hev3).deriv
  rw [hd4_eq, hd2_eq x hx]
  field_simp
  ring

/-- Fourth-order Euler buckling differential equation `EI * w_s^(4)(x) + X_ab * w_s''(x) = 0` on
`(0, L)` for a moderate-rotation inextensible beam with `Z_ab = 0`. -/
theorem eulerBucklingFourthOrderODE_of_moderateRotation
    {EI X_ab Z_ab M_ab u_a w_a L : ℝ} {u_s w_s φ : ℝ → ℝ}
    (hZ : Z_ab = 0)
    (hode : IsModerateRotationInextensibleODE EI X_ab Z_ab M_ab u_a w_a L u_s w_s φ) :
    ∀ x ∈ Ioo 0 L,
      EI * (deriv^[4] w_s x) + X_ab * (deriv^[2] w_s x) = 0 := by
  obtain ⟨hEI, hpts⟩ := (isModerateRotationInextensibleODE_iff _ _ _ _ _ _ _ _ _ _).1 hode
  have hrot : ∀ t ∈ Ioo 0 L, HasDerivAt (deriv φ) ((-Z_ab - X_ab * φ t) / EI) t := by
    intro t ht
    have hev : deriv φ =ᶠ[𝓝 t] fun s ↦ (-M_ab + X_ab * (w_s s - w_a)) / EI := by
      refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ?_
      have hs_ode := (hpts s (Ioo_subset_Icc_self hs)).2.2.2.1
      rw [hs_ode, hZ]
      ring
    have hw_t := (hpts t (Ioo_subset_Icc_self ht)).2.2.2.2.2
    have hd_rhs : HasDerivAt (fun s ↦ (-M_ab + X_ab * (w_s s - w_a)) / EI)
        ((-Z_ab - X_ab * φ t) / EI) t := by
      refine (((((hpts t (Ioo_subset_Icc_self ht)).2.2.1).hasDerivAt.sub_const w_a).const_mul
        X_ab).const_add (-M_ab)).div_const EI |>.congr_deriv ?_
      rw [hw_t, hZ]
      ring
    exact hd_rhs.congr_of_eventuallyEq hev
  exact eulerBucklingFourthOrderODE_of_secondOrderODE hEI hrot
    (fun t ht ↦ by
      have hw_d := ((hpts t (Ioo_subset_Icc_self ht)).2.2.1).hasDerivAt
      rwa [(hpts t (Ioo_subset_Icc_self ht)).2.2.2.2.2] at hw_d)
    (fun t ht ↦ (hpts t (Ioo_subset_Icc_self ht)).1)

/-- Second-order axial shortening identity for a moderate-rotation inextensible beam on `[0, L]`:
`u_s(L) - u_s(0) = ∫ x in 0..L, u_s'(x) dx = -(1 / 2) * ∫ x in 0..L, w_s'(x) ^ 2 dx`. -/
theorem moderateRotation_axialShortening_eq
    {EI X_ab Z_ab M_ab u_a w_a L : ℝ} {u_s w_s φ : ℝ → ℝ}
    (hL : 0 ≤ L)
    (hode : IsModerateRotationInextensibleODE EI X_ab Z_ab M_ab u_a w_a L u_s w_s φ) :
    (u_s L - u_s 0 = ∫ x in (0 : ℝ)..L, deriv u_s x) ∧
      (u_s L - u_s 0 = -(1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, deriv w_s x ^ 2) := by
  obtain ⟨_, hpts⟩ := (isModerateRotationInextensibleODE_iff _ _ _ _ _ _ _ _ _ _).1 hode
  have hu_cont : ContinuousOn u_s (Icc 0 L) :=
    fun x hx ↦ ((hpts x hx).2.1).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    fun x hx ↦ ((hpts x hx).1).continuousAt.continuousWithinAt
  have hu'_int : IntervalIntegrable (deriv u_s) volume 0 L := by
    have hcont : ContinuousOn (fun x : ℝ ↦ -(1 / 2 : ℝ) * φ x ^ 2) (Icc 0 L) :=
      continuousOn_const.mul (hφ_cont.pow 2)
    refine (hcont.intervalIntegrable_of_Icc hL).congr fun x hx ↦ ?_
    rw [uIoc_of_le hL] at hx
    exact ((hpts x (Ioc_subset_Icc_self hx)).2.2.2.2.1).symm
  have hftc : u_s L - u_s 0 = ∫ x in (0 : ℝ)..L, deriv u_s x :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hu_cont
      (fun x hx ↦ ((hpts x (Ioo_subset_Icc_self hx)).2.1).hasDerivAt) hu'_int).symm
  refine ⟨hftc, ?_⟩
  rw [hftc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hL] at hx
  obtain ⟨_, _, _, _, hu_eq, hw_eq⟩ := hpts x hx
  rw [hu_eq, hw_eq]
  ring

end ModerateRotationCase

/-! ### Non-degenerate concrete witnesses -/

section NondegenerateWitnesses

/-- Concrete non-degenerate curved circular-arc beam and quadratic-deflection moderate-rotation
beam satisfying the fundamental ODE systems, second-order rotation equations, fourth-order
Euler buckling equation, and second-order axial shortening identity. -/
theorem fundamentalEquations_nondegenerate_witness :
    ∃ (beam : PlanarBeam) (u_arc w_arc φ_arc u_quad w_quad φ_quad : ℝ → ℝ),
      beam.length = 1 ∧
      IsFundamentalBeamODE beam.flexuralStiffness beam.axialStiffness
        0 0 (-1) 0 0 beam.length u_arc w_arc φ_arc ∧
      IsInextensibleBeamODE beam.flexuralStiffness
        0 0 (-1) 0 0 beam.length u_arc w_arc φ_arc ∧
      (∀ x ∈ Icc 0 beam.length,
        centerlineStretch u_arc w_arc x = 1 ∧
          IsPerpendicularSection u_arc w_arc φ_arc x) ∧
      (∀ x ∈ Icc 0 beam.length,
        beam.flexuralStiffness * deriv (deriv φ_arc) x +
          (1 + (-0 * Real.cos (φ_arc x) + 0 * Real.sin (φ_arc x)) / beam.axialStiffness) *
            (0 * Real.sin (φ_arc x) + 0 * Real.cos (φ_arc x)) = 0) ∧
      w_arc beam.length ≠ 0 ∧
      u_arc beam.length ≠ 0 ∧
      IsModerateRotationInextensibleODE beam.flexuralStiffness
        0 0 (-1) 0 0 beam.length u_quad w_quad φ_quad ∧
      (∀ x ∈ Icc 0 beam.length,
        beam.flexuralStiffness * deriv (deriv φ_quad) x + 0 + 0 * φ_quad x = 0) ∧
      (∀ x ∈ Ioo 0 beam.length,
        beam.flexuralStiffness * (deriv^[4] w_quad x) + 0 * (deriv^[2] w_quad x) = 0) ∧
      (u_quad beam.length - u_quad 0 = ∫ x in (0 : ℝ)..beam.length, deriv u_quad x) ∧
      (u_quad beam.length - u_quad 0 =
        -(1 / 2 : ℝ) * ∫ x in (0 : ℝ)..beam.length, deriv w_quad x ^ 2) ∧
      w_quad beam.length ≠ 0 ∧
      u_quad beam.length - u_quad 0 = -(1 / 6 : ℝ) := by
  let beam := rectangularPlanarBeam 1 1 12 1 zero_lt_one zero_lt_one (by norm_num) zero_lt_one
  let u_arc : ℝ → ℝ := fun x ↦ Real.sin x - x
  let w_arc : ℝ → ℝ := fun x ↦ Real.cos x - 1
  let φ_arc : ℝ → ℝ := fun x ↦ x
  let u_quad : ℝ → ℝ := fun x ↦ -(1 / 6 : ℝ) * x ^ 3
  let w_quad : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x ^ 2
  let φ_quad : ℝ → ℝ := fun x ↦ x
  have hstiff := rectangularPlanarBeam_stiffnesses 1 1 12 1
    zero_lt_one zero_lt_one (by norm_num) zero_lt_one
  have hEI : beam.flexuralStiffness = 1 := by linarith [hstiff.2]
  have hL : beam.length = 1 := rfl
  have hu_arc_d : ∀ x : ℝ, HasDerivAt u_arc (Real.cos x - 1) x :=
    fun x ↦ (Real.hasDerivAt_sin x).sub (hasDerivAt_id x)
  have hw_arc_d : ∀ x : ℝ, HasDerivAt w_arc (-Real.sin x) x :=
    fun x ↦ (Real.hasDerivAt_cos x).sub_const 1
  have hφ_arc_d : ∀ x : ℝ, HasDerivAt φ_arc 1 x := fun x ↦ hasDerivAt_id x
  have hinext : IsInextensibleBeamODE beam.flexuralStiffness
      0 0 (-1) 0 0 beam.length u_arc w_arc φ_arc := by
    rw [isInextensibleBeamODE_iff]
    refine ⟨beam.flexuralStiffness_ne_zero, fun x _ ↦ ?_⟩
    rw [(hφ_arc_d x).deriv, (hu_arc_d x).deriv, (hw_arc_d x).deriv, hEI]
    exact ⟨(hφ_arc_d x).differentiableAt, (hu_arc_d x).differentiableAt,
      (hw_arc_d x).differentiableAt, by norm_num, rfl, rfl⟩
  have hfund : IsFundamentalBeamODE beam.flexuralStiffness beam.axialStiffness
      0 0 (-1) 0 0 beam.length u_arc w_arc φ_arc := by
    rw [isFundamentalBeamODE_iff]
    refine ⟨beam.flexuralStiffness_ne_zero, beam.axialStiffness_ne_zero, fun x hx ↦ ?_⟩
    obtain ⟨hdφ, hdu, hdw, h1, h2, h3⟩ :=
      ((isInextensibleBeamODE_iff _ _ _ _ _ _ _ _ _ _).1 hinext).2 x hx
    refine ⟨hdφ, hdu, hdw, h1, ?_, ?_⟩
    · rw [h2]; ring
    · rw [h3]; ring
  have h2_arc := secondOrderRotationODE_of_fundamentalBeamODE beam.length_pos hfund
    (fun x _ ↦ by
      have hconst : deriv φ_arc = fun _ : ℝ ↦ (1 : ℝ) := funext fun t ↦ (hφ_arc_d t).deriv
      rw [hconst]
      exact differentiableAt_const 1)
  have hw_arc_ne : w_arc beam.length ≠ 0 := by
    dsimp only [w_arc]
    rw [hL]
    have hcos_eq : Real.cos 1 = 1 - 2 * Real.sin (1 / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (1 / 2)
      have h2 := Real.sin_sq_add_cos_sq (1 / 2)
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h1
      linarith
    have hsin_pos : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    nlinarith [sq_pos_of_pos hsin_pos]
  have hu_arc_ne : u_arc beam.length ≠ 0 := by
    dsimp only [u_arc]
    rw [hL]
    exact sub_ne_zero.2 (Real.sin_lt zero_lt_one).ne
  have hu_quad_d : ∀ x : ℝ, HasDerivAt u_quad (-(1 / 2 : ℝ) * x ^ 2) x := by
    intro x
    refine ((hasDerivAt_pow 3 x).const_mul (-(1 / 6 : ℝ))).congr_deriv ?_
    ring
  have hw_quad_d : ∀ x : ℝ, HasDerivAt w_quad (-x) x := by
    intro x
    refine ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    ring
  have hmod : IsModerateRotationInextensibleODE beam.flexuralStiffness
      0 0 (-1) 0 0 beam.length u_quad w_quad φ_quad := by
    rw [isModerateRotationInextensibleODE_iff]
    refine ⟨beam.flexuralStiffness_ne_zero, fun x _ ↦ ?_⟩
    rw [(hφ_arc_d x).deriv, (hu_quad_d x).deriv, (hw_quad_d x).deriv, hEI]
    exact ⟨(hφ_arc_d x).differentiableAt, (hu_quad_d x).differentiableAt,
      (hw_quad_d x).differentiableAt, by norm_num, rfl, rfl⟩
  have h2_quad := moderateRotationSecondOrderODE_of_ode beam.length_pos rfl hmod
    (fun x _ ↦ by
      have hconst : deriv φ_quad = fun _ : ℝ ↦ (1 : ℝ) := funext fun t ↦ (hφ_arc_d t).deriv
      rw [hconst]
      exact differentiableAt_const 1)
  have h4_quad := eulerBucklingFourthOrderODE_of_moderateRotation rfl hmod
  have hshort := moderateRotation_axialShortening_eq beam.length_pos.le hmod
  have hw_quad_ne : w_quad beam.length ≠ 0 := by
    dsimp only [w_quad]
    rw [hL]
    norm_num
  have hshort_val : u_quad beam.length - u_quad 0 = -(1 / 6 : ℝ) := by
    dsimp only [u_quad]
    rw [hL]
    norm_num
  exact ⟨beam, u_arc, w_arc, φ_arc, u_quad, w_quad, φ_quad,
    hL, hfund, hinext, isInextensibleBeamODE_stretch_and_perp hinext, h2_arc,
    hw_arc_ne, hu_arc_ne, hmod, h2_quad, h4_quad, hshort.1, hshort.2,
    hw_quad_ne, hshort_val⟩

/-- Concrete non-degenerate compressed moderate-rotation beam with nonzero axial load `X_ab = 1`
satisfying `IsModerateRotationInextensibleODE`, the second-order rotation ODE, the fourth-order
Euler buckling ODE `EI * w_s^(4) + X_ab * w_s'' = 0`, and the axial shortening identity. -/
theorem compressedBucklingBeam_witness :
    ∃ (EI X_ab M_ab L : ℝ) (u_s w_s φ : ℝ → ℝ),
      0 < EI ∧ X_ab ≠ 0 ∧ 0 < L ∧
      IsModerateRotationInextensibleODE EI X_ab 0 M_ab 0 0 L u_s w_s φ ∧
      (∀ x ∈ Icc 0 L, EI * deriv (deriv φ) x + 0 + X_ab * φ x = 0) ∧
      (∀ x ∈ Ioo 0 L, EI * (deriv^[4] w_s x) + X_ab * (deriv^[2] w_s x) = 0) ∧
      (u_s L - u_s 0 = ∫ x in (0 : ℝ)..L, deriv u_s x) ∧
      (u_s L - u_s 0 = -(1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, deriv w_s x ^ 2) ∧
      w_s L ≠ 0 ∧ u_s L - u_s 0 ≠ 0 := by
  let u_s : ℝ → ℝ := fun x ↦ -(1 / 4 : ℝ) * (x - Real.sin x * Real.cos x)
  let w_s : ℝ → ℝ := fun x ↦ Real.cos x - 1
  let φ : ℝ → ℝ := fun x ↦ Real.sin x
  have hu_d : ∀ x : ℝ, HasDerivAt u_s (-(1 / 2 : ℝ) * φ x ^ 2) x := by
    intro x
    have hsc := (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)
    refine (((hasDerivAt_id x).sub hsc).const_mul (-(1 / 4 : ℝ))).congr_deriv ?_
    dsimp only [φ]
    linear_combination (1 / 4 : ℝ) * Real.sin_sq_add_cos_sq x
  have hw_d : ∀ x : ℝ, HasDerivAt w_s (-φ x) x :=
    fun x ↦ (Real.hasDerivAt_cos x).sub_const 1
  have hφ_d : ∀ x : ℝ, HasDerivAt φ (Real.cos x) x := fun x ↦ Real.hasDerivAt_sin x
  have hφ'_d : ∀ x : ℝ, HasDerivAt (deriv φ) (-Real.sin x) x := by
    have hcos : deriv φ = Real.cos := funext fun t ↦ (hφ_d t).deriv
    rw [hcos]
    exact Real.hasDerivAt_cos
  have hmod : IsModerateRotationInextensibleODE 1 1 0 (-1) 0 0 1 u_s w_s φ := by
    rw [isModerateRotationInextensibleODE_iff]
    refine ⟨one_ne_zero, fun x _ ↦ ?_⟩
    rw [(hφ_d x).deriv, (hu_d x).deriv, (hw_d x).deriv]
    refine ⟨(hφ_d x).differentiableAt, (hu_d x).differentiableAt, (hw_d x).differentiableAt,
      ?_, rfl, rfl⟩
    dsimp only [w_s]
    ring
  have h2 := moderateRotationSecondOrderODE_of_ode zero_lt_one rfl hmod
    (fun x _ ↦ (hφ'_d x).differentiableAt)
  have h4 := eulerBucklingFourthOrderODE_of_moderateRotation rfl hmod
  have hshort := moderateRotation_axialShortening_eq zero_le_one hmod
  have hw_ne : w_s 1 ≠ 0 := by
    dsimp only [w_s]
    have hcos_eq : Real.cos 1 = 1 - 2 * Real.sin (1 / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (1 / 2)
      have h2 := Real.sin_sq_add_cos_sq (1 / 2)
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h1
      linarith
    have hsin_pos : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    nlinarith [sq_pos_of_pos hsin_pos]
  have hu_ne : u_s 1 - u_s 0 ≠ 0 := by
    have hu0 : u_s 0 = 0 := by simp [u_s]
    rw [hu0, sub_zero]
    dsimp only [u_s]
    have hsin_pos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    have hsin_lt : Real.sin 1 < 1 := Real.sin_lt zero_lt_one
    have hcos_pos : 0 < Real.cos 1 :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hcos_le : Real.cos 1 ≤ 1 := Real.cos_le_one 1
    have hprod_lt : Real.sin 1 * Real.cos 1 < 1 := by nlinarith
    nlinarith
  exact ⟨1, 1, -1, 1, u_s, w_s, φ, zero_lt_one, one_ne_zero, zero_lt_one,
    hmod, h2, h4, hshort.1, hshort.2, hw_ne, hu_ne⟩

/-- Concrete non-degenerate small-rotation extensible beam with strictly positive `EI`, `EA`, `L`
and nonzero `X_ab`, `Z_ab` satisfying `IsSmallRotationBeamODE` and the second-order linearized
rotation equation `EI * φ'' + (1 - X_ab / EA) * Z_ab + (X_ab - (X_ab^2 - Z_ab^2) / EA) * φ = 0`
with nontrivial displacement and rotation profiles (`φ L ≠ 0`, `u_s L ≠ 0`, `w_s L ≠ 0`). -/
theorem smallRotationBeam_witness :
    ∃ (EI EA X_ab Z_ab M_ab u_a w_a L : ℝ) (u_s w_s φ : ℝ → ℝ),
      0 < EI ∧ 0 < EA ∧ 0 < L ∧ X_ab ≠ 0 ∧ Z_ab ≠ 0 ∧
      IsSmallRotationBeamODE EI EA X_ab Z_ab M_ab u_a w_a L u_s w_s φ ∧
      (∀ x ∈ Icc 0 L,
        EI * deriv (deriv φ) x + (1 - X_ab / EA) * Z_ab +
          (X_ab - (X_ab ^ 2 - Z_ab ^ 2) / EA) * φ x = 0) ∧
      φ L ≠ 0 ∧ u_s L ≠ 0 ∧ w_s L ≠ 0 := by
  let L : ℝ := Real.pi / 2
  let u_s : ℝ → ℝ := fun x ↦ (1 / 3 : ℝ) * (1 - Real.cos x) - (7 / 9 : ℝ) * x
  let w_s : ℝ → ℝ := fun x ↦ (1 / 3 : ℝ) * (Real.cos x - 1) + (1 / 9 : ℝ) * x
  let φ : ℝ → ℝ := fun x ↦ Real.sin x - 1 / 3
  have hu_d : ∀ x : ℝ, HasDerivAt u_s ((1 / 3 : ℝ) * Real.sin x - 7 / 9) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * (1 - Real.cos t))
        ((1 / 3 : ℝ) * Real.sin x) x := by
      refine (((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).const_mul
        (1 / 3 : ℝ)).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (7 / 9 : ℝ) * t) (7 / 9 : ℝ) x :=
      ((hasDerivAt_id x).const_mul (7 / 9 : ℝ)).congr_deriv (by ring)
    exact h1.sub h2
  have hw_d : ∀ x : ℝ, HasDerivAt w_s (-(1 / 3 : ℝ) * Real.sin x + 1 / 9) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * (Real.cos t - 1))
        (-(1 / 3 : ℝ) * Real.sin x) x := by
      refine (((Real.hasDerivAt_cos x).sub_const (1 : ℝ)).const_mul
        (1 / 3 : ℝ)).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 9 : ℝ) * t) (1 / 9 : ℝ) x :=
      ((hasDerivAt_id x).const_mul (1 / 9 : ℝ)).congr_deriv (by ring)
    exact h1.add h2
  have hφ_d : ∀ x : ℝ, HasDerivAt φ (Real.cos x) x :=
    fun x ↦ (Real.hasDerivAt_sin x).sub_const (1 / 3 : ℝ)
  have hφ'_d : ∀ x : ℝ, HasDerivAt (deriv φ) (-Real.sin x) x := by
    have hcos : deriv φ = Real.cos := funext fun t ↦ (hφ_d t).deriv
    rw [hcos]
    exact Real.hasDerivAt_cos
  have hsmall : IsSmallRotationBeamODE 1 3 2 1 (-1) 0 0 L u_s w_s φ := by
    rw [isSmallRotationBeamODE_iff]
    refine ⟨one_ne_zero, by norm_num, fun x _ ↦ ?_⟩
    rw [(hφ_d x).deriv, (hu_d x).deriv, (hw_d x).deriv]
    refine ⟨(hφ_d x).differentiableAt, (hu_d x).differentiableAt, (hw_d x).differentiableAt,
      ?_, ?_, ?_⟩
    · dsimp only [u_s, w_s]; ring
    · dsimp only [φ]; ring
    · dsimp only [φ]; ring
  have h2 := smallRotationSecondOrderODE_of_smallRotationBeamODE Real.pi_div_two_pos hsmall
    (fun x _ ↦ (hφ'_d x).differentiableAt)
  have hφ_ne : φ L ≠ 0 := by
    dsimp only [φ, L]
    rw [Real.sin_pi_div_two]
    norm_num
  have hu_ne : u_s L ≠ 0 := by
    dsimp only [u_s, L]
    rw [Real.cos_pi_div_two]
    linarith [Real.pi_gt_three]
  have hw_ne : w_s L ≠ 0 := by
    dsimp only [w_s, L]
    rw [Real.cos_pi_div_two]
    linarith [Real.pi_lt_four]
  exact ⟨1, 3, 2, 1, (-1), 0, 0, L, u_s, w_s, φ,
    one_pos, by norm_num, Real.pi_div_two_pos, two_ne_zero, one_ne_zero,
    hsmall, h2, hφ_ne, hu_ne, hw_ne⟩

/-- Concrete non-degenerate extensible purely axial beam with rectangular cross section, strictly
positive `EI`, `EA`, `L`, nonzero axial force `X_ab = -1`, `φ = 0`, `w_s = 0`,
`u_s(x) = (-X_ab / EA) * x`, and nonzero centerline Biot strain `ε_s(x) ≠ 0`, exercising
`IsFundamentalBeamODE`, `fundamentalBeamODE_of_integratedEquilibrium`, and
`integratedEquilibrium_of_fundamentalBeamODE`. -/
theorem extensibleAxialBeam_witness :
    ∃ (beam : PlanarBeam) (N M u_s w_s φ : ℝ → ℝ) (X_ab : ℝ),
      0 < beam.flexuralStiffness ∧ 0 < beam.axialStiffness ∧ 0 < beam.length ∧
      X_ab ≠ 0 ∧
      (∀ x ∈ Icc 0 beam.length,
        IsPerpendicularSection u_s w_s φ x ∧
        biotStrain (centerlineStretch u_s w_s x) ≠ 0 ∧
        N x = beam.axialStiffness * biotStrain (centerlineStretch u_s w_s x) ∧
        M x = beam.flexuralStiffness * deriv φ x ∧
        N x = -X_ab * Real.cos (φ x) + 0 * Real.sin (φ x) ∧
        M x = -0 + X_ab * (w_s x - 0) - 0 * (x + u_s x - 0)) ∧
      IsFundamentalBeamODE beam.flexuralStiffness beam.axialStiffness
        X_ab 0 0 0 0 beam.length u_s w_s φ ∧
      (∀ x ∈ Icc 0 beam.length,
        IsPerpendicularSection u_s w_s φ x ∧
        beam.axialStiffness * biotStrain (centerlineStretch u_s w_s x) =
          -X_ab * Real.cos (φ x) + 0 * Real.sin (φ x) ∧
        beam.flexuralStiffness * deriv φ x =
          -0 + X_ab * (w_s x - 0) - 0 * (x + u_s x - 0)) := by
  let beam := rectangularPlanarBeam 1 2 1 1 zero_lt_one (by norm_num) zero_lt_one zero_lt_one
  have hstiff := rectangularPlanarBeam_stiffnesses 1 2 1 1
    zero_lt_one (by norm_num) zero_lt_one zero_lt_one
  have hEA : beam.axialStiffness = 2 := by linarith [hstiff.1]
  let X_ab : ℝ := -1
  let N : ℝ → ℝ := fun _ ↦ 1
  let M : ℝ → ℝ := fun _ ↦ 0
  let u_s : ℝ → ℝ := fun x ↦ (-X_ab / beam.axialStiffness) * x
  let w_s : ℝ → ℝ := fun _ ↦ 0
  let φ : ℝ → ℝ := fun _ ↦ 0
  have hu_d : ∀ x : ℝ, HasDerivAt u_s (1 / 2 : ℝ) x := by
    intro x
    have hcoeff : (-X_ab / beam.axialStiffness) = (1 / 2 : ℝ) := by
      rw [hEA]; norm_num [X_ab]
    simpa [u_s, hcoeff] using ((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hstretch : ∀ x : ℝ, centerlineStretch u_s w_s x = (3 / 2 : ℝ) := by
    intro x
    rw [centerlineStretch_def, (hu_d x).deriv]
    simp only [w_s, deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    have hsq : (1 + (1 / 2 : ℝ)) ^ 2 = (3 / 2 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hhyp : ∀ x ∈ Icc 0 beam.length,
      IsPerpendicularSection u_s w_s φ x ∧
      biotStrain (centerlineStretch u_s w_s x) ≠ 0 ∧
      N x = beam.axialStiffness * biotStrain (centerlineStretch u_s w_s x) ∧
      M x = beam.flexuralStiffness * deriv φ x ∧
      N x = -X_ab * Real.cos (φ x) + 0 * Real.sin (φ x) ∧
      M x = -0 + X_ab * (w_s x - 0) - 0 * (x + u_s x - 0) := by
    intro x _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isPerpendicularSection_iff, hstretch x, (hu_d x).deriv]
      simp only [w_s, deriv_const', φ, Real.cos_zero, Real.sin_zero]
      constructor <;> norm_num
    · rw [hstretch x, biotStrain_def]
      norm_num
    · rw [hstretch x, biotStrain_def, hEA]
      norm_num [N]
    · simp [M, φ]
    · simp [N, X_ab, φ]
    · simp [M, w_s]
  have hode : IsFundamentalBeamODE beam.flexuralStiffness beam.axialStiffness
      X_ab 0 0 0 0 beam.length u_s w_s φ :=
    fundamentalBeamODE_of_integratedEquilibrium beam N M u_s w_s φ X_ab 0 0 0 0
      (fun x _ ↦ ⟨differentiableAt_const _, (hu_d x).differentiableAt, differentiableAt_const _⟩)
      (fun x hx ↦ (hhyp x hx).1)
      (fun x hx ↦ (hhyp x hx).2.2.1)
      (fun x hx ↦ (hhyp x hx).2.2.2.1)
      (fun x hx ↦ (hhyp x hx).2.2.2.2.1)
      (fun x hx ↦ (hhyp x hx).2.2.2.2.2)
  have hconv := integratedEquilibrium_of_fundamentalBeamODE beam u_s w_s φ X_ab 0 0 0 0 hode
    (fun x _ ↦ by rw [hEA]; norm_num [X_ab, φ])
  exact ⟨beam, N, M, u_s, w_s, φ, X_ab,
    beam.flexuralStiffness_pos, beam.axialStiffness_pos, beam.length_pos,
    by norm_num [X_ab], hhyp, hode, hconv⟩

end NondegenerateWitnesses

end Papers.arxiv_2104_09262
