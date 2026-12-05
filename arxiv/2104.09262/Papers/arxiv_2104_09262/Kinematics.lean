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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Beam Kinematics, Cross-Sectional Resultants, and Strain Energy

Formalization in Lean under standard Lean axioms of Section 2.1 and the constitutive stress
resultants and strain energy of Section 2.2 of Jirásek, La Malfa Ribolla, and Horák,
*"Efficient formulation of a geometrically nonlinear beam element"* (`arXiv:2104.09262v1`).

## Main declarations

* `Papers.arxiv_2104_09262.CrossSection`,
  `Papers.arxiv_2104_09262.CrossSection.area`,
  `Papers.arxiv_2104_09262.CrossSection.inertia`,
  `Papers.arxiv_2104_09262.CrossSection.radiusOfInertia`,
  `Papers.arxiv_2104_09262.rectangularCrossSection`: centroidal cross-section measure carrier,
  geometric moments, radius of inertia, and rectangular cross-section instantiation.
* `Papers.arxiv_2104_09262.PlanarBeam`,
  `Papers.arxiv_2104_09262.PlanarBeam.axialStiffness`,
  `Papers.arxiv_2104_09262.PlanarBeam.flexuralStiffness`,
  `Papers.arxiv_2104_09262.rectangularPlanarBeam`: planar elastic beam carrier and axial and
  flexural sectional stiffnesses.
* `Papers.arxiv_2104_09262.fiberDispU`, `Papers.arxiv_2104_09262.fiberDispW`,
  `Papers.arxiv_2104_09262.centerlineStretch`,
  `Papers.arxiv_2104_09262.IsPerpendicularSection`,
  `Papers.arxiv_2104_09262.fiberStretch`,
  `Papers.arxiv_2104_09262.fiberStretch_eq_centerlineStretch_add_mul_curv`,
  `Papers.arxiv_2104_09262.biotStrain`,
  `Papers.arxiv_2104_09262.biotStrainEnergyDensity`,
  `Papers.arxiv_2104_09262.piolaKirchhoffStress`: large-rotation planar beam kinematics,
  perpendicularity constraints, fiber stretch linearity, Biot strain, and conjugate stress.
* `Papers.arxiv_2104_09262.normalForce`, `Papers.arxiv_2104_09262.bendingMoment`,
  `Papers.arxiv_2104_09262.normalForce_eq_mul_strain`,
  `Papers.arxiv_2104_09262.bendingMoment_eq_mul_curv`,
  `Papers.arxiv_2104_09262.beamStrainEnergy`,
  `Papers.arxiv_2104_09262.beamStrainEnergy_eq_double_integral`: cross-sectional stress
  resultants and double-integral reduction of beam strain energy.

## Source correspondence

Read against `wileyNJD-AMA.tex` (Section 2.1, lines 127–187;
Section 2.2, lines 188–244; and Section 4.3, line 964):

* `\label{eqn_aa}`–`\label{eqn_ab}` (lines 141–144): `fiberDispU`, `fiberDispW`.
* `\label{eqn_bb}`–`\label{eqn_cc}` (lines 152–157): `IsPerpendicularSection`,
  `isPerpendicularSection_iff_div`, `div_eq_iff_pos_and_isPerpendicularSection`.
* `\label{eqn_lams}` (lines 160–162): `centerlineStretch`.
* `\label{eq6}` (lines 165–170): `fiberStretch`, `fiberStretch_eq_centerlineStretch_add_mul_curv`.
* Unnumbered displays (lines 174–186, 211–213, 225–226): `biotStrain`,
  `biotStrainEnergyDensity`, `piolaKirchhoffStress`, `hasDerivAt_biotStrainEnergyDensity`.
* Unnumbered display (lines 196–198): `beamStrainEnergy`.
* `\label{eee1}`–`\label{eee2}` (lines 216–221): `normalForce`, `bendingMoment`.
* `\label{eq:epss}`–`\label{e2a}` (lines 229–243): `normalForce_eq_mul_strain`,
  `bendingMoment_eq_mul_curv`, `sectionStrainEnergy_eq`, `beamStrainEnergy_eq_double_integral`.
* Line 964: `CrossSection.radiusOfInertia`, `PlanarBeam.slendernessRatio_sq`,
  `rectangularCrossSection_radiusOfInertia`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09262

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Cross-section geometry and rectangular cross section -/

section CrossSectionGeometry

/-- Centroidal cross section of a planar beam parameterized by signed depth coordinate `z : ℝ`,
equipped with a finite cross-sectional area measure `measure : Measure ℝ`. -/
structure CrossSection where
  /-- Cross-sectional area measure along the signed depth coordinate `z`. -/
  measure : Measure ℝ
  /-- Finiteness of the cross-sectional area measure. -/
  isFiniteMeasure : IsFiniteMeasure measure
  /-- Positivity of the cross-sectional area `∫ z, 1 ∂measure`. -/
  areaPos : 0 < ∫ _ : ℝ, (1 : ℝ) ∂measure
  /-- Centroidal origin condition: the first area moment `∫ z, z ∂measure` vanishes. -/
  firstMomentZero : ∫ z : ℝ, z ∂measure = 0
  /-- Positivity of the second moment of area `∫ z, z ^ 2 ∂measure`. -/
  inertiaPos : 0 < ∫ z : ℝ, z ^ 2 ∂measure
  /-- Integrability of the depth coordinate `z` with respect to `measure`. -/
  integrableId : Integrable (fun z : ℝ ↦ z) measure
  /-- Integrability of `z ^ 2` with respect to `measure`. -/
  integrableSq : Integrable (fun z : ℝ ↦ z ^ 2) measure

namespace CrossSection

instance instIsFiniteMeasure (cs : CrossSection) : IsFiniteMeasure cs.measure :=
  cs.isFiniteMeasure

/-- Cross-sectional area `A = ∫ z, 1 ∂cs.measure`. -/
noncomputable def area (cs : CrossSection) : ℝ := ∫ _ : ℝ, (1 : ℝ) ∂cs.measure

/-- Defining integral formula for `CrossSection.area`. -/
theorem area_def (cs : CrossSection) : cs.area = ∫ _ : ℝ, (1 : ℝ) ∂cs.measure := rfl

/-- Positivity of the cross-sectional area `cs.area`. -/
theorem area_pos (cs : CrossSection) : 0 < cs.area := cs.areaPos

/-- Non-vanishing of the cross-sectional area `cs.area`. -/
theorem area_ne_zero (cs : CrossSection) : cs.area ≠ 0 := cs.area_pos.ne'

/-- Centroidal first-moment identity `∫ z, z ∂cs.measure = 0`. -/
@[simp, grind =]
theorem firstMoment_eq_zero (cs : CrossSection) : ∫ z : ℝ, z ∂cs.measure = 0 :=
  cs.firstMomentZero

/-- Cross-sectional second moment of area `I = ∫ z, z ^ 2 ∂cs.measure`. -/
noncomputable def inertia (cs : CrossSection) : ℝ := ∫ z : ℝ, z ^ 2 ∂cs.measure

/-- Defining integral formula for `CrossSection.inertia`. -/
theorem inertia_def (cs : CrossSection) : cs.inertia = ∫ z : ℝ, z ^ 2 ∂cs.measure := rfl

/-- Positivity of the cross-sectional moment of inertia `cs.inertia`. -/
theorem inertia_pos (cs : CrossSection) : 0 < cs.inertia := cs.inertiaPos

/-- Non-vanishing of the cross-sectional moment of inertia `cs.inertia`. -/
theorem inertia_ne_zero (cs : CrossSection) : cs.inertia ≠ 0 := cs.inertia_pos.ne'

/-- Integrability of `z` with respect to `cs.measure`. -/
theorem integrable_id (cs : CrossSection) : Integrable (fun z : ℝ ↦ z) cs.measure :=
  cs.integrableId

/-- Integrability of `z ^ 2` with respect to `cs.measure`. -/
theorem integrable_sq (cs : CrossSection) : Integrable (fun z : ℝ ↦ z ^ 2) cs.measure :=
  cs.integrableSq

/-- Sectional radius of inertia `i = √(I / A)`. -/
noncomputable def radiusOfInertia (cs : CrossSection) : ℝ := √(cs.inertia / cs.area)

/-- Defining formula for `CrossSection.radiusOfInertia`. -/
theorem radiusOfInertia_def (cs : CrossSection) :
    cs.radiusOfInertia = √(cs.inertia / cs.area) := rfl

/-- Positivity of the sectional radius of inertia `cs.radiusOfInertia`. -/
theorem radiusOfInertia_pos (cs : CrossSection) : 0 < cs.radiusOfInertia :=
  Real.sqrt_pos.2 (div_pos cs.inertia_pos cs.area_pos)

/-- Square of the sectional radius of inertia equals `cs.inertia / cs.area`. -/
@[simp, grind =]
theorem radiusOfInertia_sq (cs : CrossSection) :
    cs.radiusOfInertia ^ 2 = cs.inertia / cs.area :=
  Real.sq_sqrt (div_nonneg cs.inertia_pos.le cs.area_pos.le)

end CrossSection

private theorem rectMeasure_integral_eq (b h : ℝ) (hb : 0 < b) (hh : 0 < h) (f : ℝ → ℝ) :
    (∫ z : ℝ, f z ∂(ENNReal.ofReal b • volume.restrict (Icc (-h / 2) (h / 2)))) =
      b * ∫ z in (-h / 2)..(h / 2), f z := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal hb.le, smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

private theorem rectMeasure_area_eq (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    (∫ _ : ℝ, (1 : ℝ) ∂(ENNReal.ofReal b • volume.restrict (Icc (-h / 2) (h / 2)))) = b * h := by
  rw [rectMeasure_integral_eq b h hb hh, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem rectMeasure_firstMoment_eq (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    (∫ z : ℝ, z ∂(ENNReal.ofReal b • volume.restrict (Icc (-h / 2) (h / 2)))) = 0 := by
  rw [rectMeasure_integral_eq b h hb hh]
  have hi : (∫ z in (-h / 2)..(h / 2), z) = (h / 2) ^ 2 / 2 - (-h / 2) ^ 2 / 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2 / 2)
      (fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
      (continuous_id.intervalIntegrable _ _)
  rw [hi]
  ring

private theorem rectMeasure_inertia_eq (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    (∫ z : ℝ, z ^ 2 ∂(ENNReal.ofReal b • volume.restrict (Icc (-h / 2) (h / 2)))) =
      b * h ^ 3 / 12 := by
  rw [rectMeasure_integral_eq b h hb hh]
  have hi : (∫ z in (-h / 2)..(h / 2), z ^ 2) = (h / 2) ^ 3 / 3 - (-h / 2) ^ 3 / 3 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 3 / 3)
      (fun t _ ↦ ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring))
      ((continuous_pow 2).intervalIntegrable _ _)
  rw [hi]
  ring

/-- Centroidal rectangular cross section of width `b > 0` and depth `h > 0`, represented by
`b`-scaled Lebesgue measure on `[-h / 2, h / 2]`. -/
noncomputable def rectangularCrossSection (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    CrossSection where
  measure := ENNReal.ofReal b • volume.restrict (Icc (-h / 2) (h / 2))
  isFiniteMeasure := ⟨by
    simp only [smul_apply, MeasurableSet.univ, Measure.restrict_apply, univ_inter, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top⟩
  areaPos := by
    rw [rectMeasure_area_eq b h hb hh]
    exact mul_pos hb hh
  firstMomentZero := by exact rectMeasure_firstMoment_eq b h hb hh
  inertiaPos := by
    rw [rectMeasure_inertia_eq b h hb hh]
    positivity
  integrableId :=
    continuous_id.continuousOn.integrableOn_Icc.smul_measure ENNReal.ofReal_ne_top
  integrableSq :=
    (continuous_pow 2).continuousOn.integrableOn_Icc.smul_measure ENNReal.ofReal_ne_top

/-- Area of a rectangular cross section of width `b` and depth `h` equals `b * h`. -/
@[simp, grind =]
theorem rectangularCrossSection_area (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    (rectangularCrossSection b h hb hh).area = b * h :=
  rectMeasure_area_eq b h hb hh

/-- Moment of inertia of a rectangular cross section of width `b` and depth `h` equals
`b * h ^ 3 / 12`. -/
@[simp, grind =]
theorem rectangularCrossSection_inertia (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    (rectangularCrossSection b h hb hh).inertia = b * h ^ 3 / 12 :=
  rectMeasure_inertia_eq b h hb hh

/-- Radius of inertia of a rectangular cross section of width `b` and depth `h` equals
`h / √12`. -/
@[simp, grind =]
theorem rectangularCrossSection_radiusOfInertia (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    (rectangularCrossSection b h hb hh).radiusOfInertia = h / √12 := by
  rw [CrossSection.radiusOfInertia_def, rectangularCrossSection_inertia,
    rectangularCrossSection_area]
  have hdiv : (b * h ^ 3 / 12) / (b * h) = h ^ 2 / 12 := by field_simp
  rw [hdiv, Real.sqrt_div (sq_nonneg h), Real.sqrt_sq hh.le]

end CrossSectionGeometry

/-! ### Planar beam carrier and sectional stiffnesses -/

section PlanarBeamModel

/-- Initially straight planar elastic beam of positive length `length`, positive Young modulus
`youngModulus`, and centroidal cross section `section`. -/
structure PlanarBeam where
  /-- Reference length `L` of the initially straight beam. -/
  length : ℝ
  /-- Young modulus `E` of the linearly elastic fiber material. -/
  youngModulus : ℝ
  /-- Centroidal cross section of the beam. -/
  «section» : CrossSection
  /-- Positivity of the reference length `L`. -/
  length_pos : 0 < length
  /-- Positivity of the Young modulus `E`. -/
  youngModulus_pos : 0 < youngModulus

namespace PlanarBeam

/-- Axial sectional stiffness `E * A` of a planar beam. -/
noncomputable def axialStiffness (beam : PlanarBeam) : ℝ :=
  beam.youngModulus * beam.section.area

/-- Defining formula for `PlanarBeam.axialStiffness`. -/
theorem axialStiffness_def (beam : PlanarBeam) :
    beam.axialStiffness = beam.youngModulus * beam.section.area := rfl

/-- Positivity of `PlanarBeam.axialStiffness`. -/
theorem axialStiffness_pos (beam : PlanarBeam) : 0 < beam.axialStiffness :=
  mul_pos beam.youngModulus_pos beam.section.area_pos

/-- Non-vanishing of `PlanarBeam.axialStiffness`. -/
theorem axialStiffness_ne_zero (beam : PlanarBeam) : beam.axialStiffness ≠ 0 :=
  beam.axialStiffness_pos.ne'

/-- Flexural sectional stiffness `E * I` of a planar beam. -/
noncomputable def flexuralStiffness (beam : PlanarBeam) : ℝ :=
  beam.youngModulus * beam.section.inertia

/-- Defining formula for `PlanarBeam.flexuralStiffness`. -/
theorem flexuralStiffness_def (beam : PlanarBeam) :
    beam.flexuralStiffness = beam.youngModulus * beam.section.inertia := rfl

/-- Positivity of `PlanarBeam.flexuralStiffness`. -/
theorem flexuralStiffness_pos (beam : PlanarBeam) : 0 < beam.flexuralStiffness :=
  mul_pos beam.youngModulus_pos beam.section.inertia_pos

/-- Non-vanishing of `PlanarBeam.flexuralStiffness`. -/
theorem flexuralStiffness_ne_zero (beam : PlanarBeam) : beam.flexuralStiffness ≠ 0 :=
  beam.flexuralStiffness_pos.ne'

/-- Dimensionless slenderness ratio `(E * A * L ^ 2) / (E * I) = (L / i) ^ 2`. -/
theorem slendernessRatio_sq (beam : PlanarBeam) :
    beam.axialStiffness * beam.length ^ 2 / beam.flexuralStiffness =
      (beam.length / beam.section.radiusOfInertia) ^ 2 := by
  rw [axialStiffness_def, flexuralStiffness_def, div_pow, CrossSection.radiusOfInertia_sq]
  have hE : beam.youngModulus ≠ 0 := beam.youngModulus_pos.ne'
  have hA : beam.section.area ≠ 0 := beam.section.area_ne_zero
  have hI : beam.section.inertia ≠ 0 := beam.section.inertia_ne_zero
  field_simp

end PlanarBeam

/-- Concrete planar elastic beam with rectangular cross section of width `b > 0` and depth
`h > 0`, length `L > 0`, and Young modulus `E > 0`. -/
noncomputable def rectangularPlanarBeam (L E b h : ℝ) (hL : 0 < L) (hE : 0 < E)
    (hb : 0 < b) (hh : 0 < h) : PlanarBeam where
  length := L
  youngModulus := E
  «section» := rectangularCrossSection b h hb hh
  length_pos := hL
  youngModulus_pos := hE

/-- Axial and flexural stiffnesses `E * b * h` and `E * b * h ^ 3 / 12` of a rectangular
planar beam. -/
theorem rectangularPlanarBeam_stiffnesses (L E b h : ℝ) (hL : 0 < L) (hE : 0 < E)
    (hb : 0 < b) (hh : 0 < h) :
    (rectangularPlanarBeam L E b h hL hE hb hh).axialStiffness = E * (b * h) ∧
      (rectangularPlanarBeam L E b h hL hE hb hh).flexuralStiffness = E * (b * h ^ 3 / 12) := by
  simp [rectangularPlanarBeam, PlanarBeam.axialStiffness_def, PlanarBeam.flexuralStiffness_def]

end PlanarBeamModel

/-! ### Large-rotation planar kinematics and Biot constitutive law -/

section PlanarKinematics

/-- Axial displacement `u(x, z) = u_s(x) + z * sin(φ(x))` of a generic fiber at axial coordinate
`x` and signed section depth `z`. -/
noncomputable def fiberDispU (u_s φ : ℝ → ℝ) (x z : ℝ) : ℝ := u_s x + z * Real.sin (φ x)

/-- Defining formula for `fiberDispU`. -/
theorem fiberDispU_def (u_s φ : ℝ → ℝ) (x z : ℝ) :
    fiberDispU u_s φ x z = u_s x + z * Real.sin (φ x) := rfl

/-- Along the centerline `z = 0`, `fiberDispU` reduces to `u_s x`. -/
@[simp, grind =]
theorem fiberDispU_zero (u_s φ : ℝ → ℝ) (x : ℝ) : fiberDispU u_s φ x 0 = u_s x := by
  simp [fiberDispU_def]

/-- Transverse displacement `w(x, z) = w_s(x) - z * (1 - cos(φ(x)))` of a generic fiber at axial
coordinate `x` and signed section depth `z`. -/
noncomputable def fiberDispW (w_s φ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  w_s x - z * (1 - Real.cos (φ x))

/-- Defining formula for `fiberDispW`. -/
theorem fiberDispW_def (w_s φ : ℝ → ℝ) (x z : ℝ) :
    fiberDispW w_s φ x z = w_s x - z * (1 - Real.cos (φ x)) := rfl

/-- Along the centerline `z = 0`, `fiberDispW` reduces to `w_s x`. -/
@[simp, grind =]
theorem fiberDispW_zero (w_s φ : ℝ → ℝ) (x : ℝ) : fiberDispW w_s φ x 0 = w_s x := by
  simp [fiberDispW_def]

/-- Centerline stretch `λ_s(x) = √((1 + u_s'(x)) ^ 2 + w_s'(x) ^ 2)`. -/
noncomputable def centerlineStretch (u_s w_s : ℝ → ℝ) (x : ℝ) : ℝ :=
  √((1 + deriv u_s x) ^ 2 + deriv w_s x ^ 2)

/-- Defining formula for `centerlineStretch`. -/
theorem centerlineStretch_def (u_s w_s : ℝ → ℝ) (x : ℝ) :
    centerlineStretch u_s w_s x = √((1 + deriv u_s x) ^ 2 + deriv w_s x ^ 2) := rfl

/-- Nonnegativity of `centerlineStretch`. -/
theorem centerlineStretch_nonneg (u_s w_s : ℝ → ℝ) (x : ℝ) :
    0 ≤ centerlineStretch u_s w_s x := Real.sqrt_nonneg _

/-- Square of `centerlineStretch` equals `(1 + deriv u_s x) ^ 2 + deriv w_s x ^ 2`. -/
@[simp, grind =]
theorem centerlineStretch_sq (u_s w_s : ℝ → ℝ) (x : ℝ) :
    centerlineStretch u_s w_s x ^ 2 = (1 + deriv u_s x) ^ 2 + deriv w_s x ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Kinematic perpendicularity condition at axial coordinate `x`: cross sections remain
perpendicular to the deformed centerline, `1 + u_s' = λ_s cos φ` and `w_s' = -λ_s sin φ`. -/
def IsPerpendicularSection (u_s w_s φ : ℝ → ℝ) (x : ℝ) : Prop :=
  1 + deriv u_s x = centerlineStretch u_s w_s x * Real.cos (φ x) ∧
    deriv w_s x = -centerlineStretch u_s w_s x * Real.sin (φ x)

/-- Defining equivalence for `IsPerpendicularSection`. -/
theorem isPerpendicularSection_iff (u_s w_s φ : ℝ → ℝ) (x : ℝ) :
    IsPerpendicularSection u_s w_s φ x ↔
      1 + deriv u_s x = centerlineStretch u_s w_s x * Real.cos (φ x) ∧
        deriv w_s x = -centerlineStretch u_s w_s x * Real.sin (φ x) := Iff.rfl

/-- Equivalent division form of `IsPerpendicularSection` when `0 < centerlineStretch u_s w_s x`. -/
theorem isPerpendicularSection_iff_div {u_s w_s φ : ℝ → ℝ} {x : ℝ}
    (hlam : 0 < centerlineStretch u_s w_s x) :
    IsPerpendicularSection u_s w_s φ x ↔
      Real.sin (φ x) = -deriv w_s x / centerlineStretch u_s w_s x ∧
        Real.cos (φ x) = (1 + deriv u_s x) / centerlineStretch u_s w_s x := by
  have hne : centerlineStretch u_s w_s x ≠ 0 := hlam.ne'
  rw [isPerpendicularSection_iff]
  constructor
  · rintro ⟨hc, hs⟩
    exact ⟨by rw [hs]; field_simp, by rw [hc]; field_simp⟩
  · rintro ⟨hs, hc⟩
    exact ⟨by rw [hc]; field_simp, by rw [hs]; field_simp⟩

/-- Unconditional equivalence between the division form of perpendicularity and the conjunction
of positive centerline stretch `0 < centerlineStretch u_s w_s x` with `IsPerpendicularSection`. -/
theorem div_eq_iff_pos_and_isPerpendicularSection (u_s w_s φ : ℝ → ℝ) (x : ℝ) :
    (Real.sin (φ x) = -deriv w_s x / centerlineStretch u_s w_s x ∧
        Real.cos (φ x) = (1 + deriv u_s x) / centerlineStretch u_s w_s x) ↔
      0 < centerlineStretch u_s w_s x ∧ IsPerpendicularSection u_s w_s φ x := by
  constructor
  · rintro ⟨hs, hc⟩
    have hne : centerlineStretch u_s w_s x ≠ 0 := by
      intro hzero
      have hsc := Real.sin_sq_add_cos_sq (φ x)
      rw [hs, hc, hzero, div_zero, div_zero] at hsc
      norm_num at hsc
    have hpos : 0 < centerlineStretch u_s w_s x :=
      lt_of_le_of_ne (centerlineStretch_nonneg u_s w_s x) hne.symm
    exact ⟨hpos, (isPerpendicularSection_iff_div hpos).2 ⟨hs, hc⟩⟩
  · rintro ⟨hpos, hperp⟩
    exact (isPerpendicularSection_iff_div hpos).1 hperp

/-- Stretch `λ(x, z) = √((1 + u'(x, z)) ^ 2 + w'(x, z) ^ 2)` of a generic beam fiber at axial
coordinate `x` and signed section depth `z`. -/
noncomputable def fiberStretch (u_s w_s φ : ℝ → ℝ) (x z : ℝ) : ℝ :=
  √((1 + deriv (fun t ↦ fiberDispU u_s φ t z) x) ^ 2 +
    deriv (fun t ↦ fiberDispW w_s φ t z) x ^ 2)

/-- Defining formula for `fiberStretch`. -/
theorem fiberStretch_def (u_s w_s φ : ℝ → ℝ) (x z : ℝ) :
    fiberStretch u_s w_s φ x z =
      √((1 + deriv (fun t ↦ fiberDispU u_s φ t z) x) ^ 2 +
        deriv (fun t ↦ fiberDispW w_s φ t z) x ^ 2) := rfl

/-- Nonnegativity of `fiberStretch`. -/
theorem fiberStretch_nonneg (u_s w_s φ : ℝ → ℝ) (x z : ℝ) :
    0 ≤ fiberStretch u_s w_s φ x z := Real.sqrt_nonneg _

/-- Along the centerline `z = 0`, `fiberStretch` reduces to `centerlineStretch`. -/
@[simp, grind =]
theorem fiberStretch_zero (u_s w_s φ : ℝ → ℝ) (x : ℝ) :
    fiberStretch u_s w_s φ x 0 = centerlineStretch u_s w_s x := by
  simp [fiberStretch_def, centerlineStretch_def]

/-- Linear distribution of fiber stretch `λ(x, z) = λ_s(x) + z * φ'(x)` across the section
depth when `0 ≤ λ_s(x) + z * φ'(x)`. -/
theorem fiberStretch_eq_centerlineStretch_add_mul_curv {u_s w_s φ : ℝ → ℝ} {x z : ℝ}
    (hu : DifferentiableAt ℝ u_s x) (hw : DifferentiableAt ℝ w_s x)
    (hφ : DifferentiableAt ℝ φ x) (hperp : IsPerpendicularSection u_s w_s φ x)
    (hnonneg : 0 ≤ centerlineStretch u_s w_s x + z * deriv φ x) :
    fiberStretch u_s w_s φ x z = centerlineStretch u_s w_s x + z * deriv φ x := by
  have hu_fib : HasDerivAt (fun t ↦ fiberDispU u_s φ t z)
      (deriv u_s x + z * Real.cos (φ x) * deriv φ x) x :=
    (hu.hasDerivAt.add (hφ.hasDerivAt.sin.const_mul z)).congr_deriv (by ring)
  have hw_fib : HasDerivAt (fun t ↦ fiberDispW w_s φ t z)
      (deriv w_s x - z * Real.sin (φ x) * deriv φ x) x :=
    (hw.hasDerivAt.sub (((hasDerivAt_const x (1 : ℝ)).sub hφ.hasDerivAt.cos).const_mul
      z)).congr_deriv (by ring)
  rw [fiberStretch_def, hu_fib.deriv, hw_fib.deriv]
  have h1 : 1 + (deriv u_s x + z * Real.cos (φ x) * deriv φ x) =
      (centerlineStretch u_s w_s x + z * deriv φ x) * Real.cos (φ x) := by
    linarith [hperp.1]
  have h2 : deriv w_s x - z * Real.sin (φ x) * deriv φ x =
      -(centerlineStretch u_s w_s x + z * deriv φ x) * Real.sin (φ x) := by
    linarith [hperp.2]
  have hsq : ((centerlineStretch u_s w_s x + z * deriv φ x) * Real.cos (φ x)) ^ 2 +
      (-(centerlineStretch u_s w_s x + z * deriv φ x) * Real.sin (φ x)) ^ 2 =
      (centerlineStretch u_s w_s x + z * deriv φ x) ^ 2 := by
    calc
      ((centerlineStretch u_s w_s x + z * deriv φ x) * Real.cos (φ x)) ^ 2 +
          (-(centerlineStretch u_s w_s x + z * deriv φ x) * Real.sin (φ x)) ^ 2
        = (centerlineStretch u_s w_s x + z * deriv φ x) ^ 2 *
            (Real.sin (φ x) ^ 2 + Real.cos (φ x) ^ 2) := by ring
      _ = (centerlineStretch u_s w_s x + z * deriv φ x) ^ 2 := by
        rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [h1, h2, hsq, Real.sqrt_sq hnonneg]

/-- Biot strain `ε = λ - 1` associated with fiber stretch `lam`. -/
def biotStrain (lam : ℝ) : ℝ := lam - 1

/-- Defining formula for `biotStrain`. -/
theorem biotStrain_def (lam : ℝ) : biotStrain lam = lam - 1 := rfl

/-- Biot strain vanishes at unit stretch `lam = 1`. -/
@[simp, grind =]
theorem biotStrain_one : biotStrain 1 = 0 := by simp [biotStrain_def]

/-- Linear variation of Biot strain across the section depth. -/
theorem biotStrain_linear (lam_s z κ : ℝ) :
    biotStrain (lam_s + z * κ) = biotStrain lam_s + z * κ := by
  simp only [biotStrain_def]
  ring

/-- Quadratic Biot strain energy density `(1 / 2) * E * (λ - 1) ^ 2`. -/
noncomputable def biotStrainEnergyDensity (E lam : ℝ) : ℝ := (1 / 2 : ℝ) * E * (lam - 1) ^ 2

/-- Defining formula for `biotStrainEnergyDensity`. -/
theorem biotStrainEnergyDensity_def (E lam : ℝ) :
    biotStrainEnergyDensity E lam = (1 / 2 : ℝ) * E * (lam - 1) ^ 2 := rfl

/-- Strain energy density vanishes at unit stretch `lam = 1`. -/
@[simp, grind =]
theorem biotStrainEnergyDensity_one (E : ℝ) : biotStrainEnergyDensity E 1 = 0 := by
  simp [biotStrainEnergyDensity_def]

/-- Nonnegativity of `biotStrainEnergyDensity` for nonnegative Young modulus `E`. -/
theorem biotStrainEnergyDensity_nonneg {E : ℝ} (hE : 0 ≤ E) (lam : ℝ) :
    0 ≤ biotStrainEnergyDensity E lam := by
  rw [biotStrainEnergyDensity_def]
  positivity

/-- First Piola-Kirchhoff stress `σ = E * (λ - 1)` work-conjugate to the Biot strain. -/
def piolaKirchhoffStress (E lam : ℝ) : ℝ := E * (lam - 1)

/-- Defining formula for `piolaKirchhoffStress`. -/
theorem piolaKirchhoffStress_def (E lam : ℝ) :
    piolaKirchhoffStress E lam = E * (lam - 1) := rfl

/-- First Piola-Kirchhoff stress vanishes at unit stretch `lam = 1`. -/
@[simp, grind =]
theorem piolaKirchhoffStress_one (E : ℝ) : piolaKirchhoffStress E 1 = 0 := by
  simp [piolaKirchhoffStress_def]

/-- Derivative of `biotStrainEnergyDensity E` with respect to fiber stretch `lam` equals
`piolaKirchhoffStress E lam`. -/
theorem hasDerivAt_biotStrainEnergyDensity (E lam : ℝ) :
    HasDerivAt (biotStrainEnergyDensity E) (piolaKirchhoffStress E lam) lam := by
  have h : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * E * (x - 1) ^ 2)
      ((1 / 2 : ℝ) * E * (2 * (lam - 1) ^ (2 - 1) * 1)) lam :=
    ((hasDerivAt_id lam).sub_const 1).pow 2 |>.const_mul ((1 / 2 : ℝ) * E)
  refine h.congr_deriv ?_
  rw [piolaKirchhoffStress_def]
  ring

/-- `deriv` form of the stress-energy conjugacy relation. -/
@[simp, grind =]
theorem deriv_biotStrainEnergyDensity (E lam : ℝ) :
    deriv (biotStrainEnergyDensity E) lam = piolaKirchhoffStress E lam :=
  (hasDerivAt_biotStrainEnergyDensity E lam).deriv

/-- Hookean expression `σ = E * ε` for the first Piola-Kirchhoff stress. -/
theorem piolaKirchhoffStress_eq_mul_biotStrain (E lam : ℝ) :
    piolaKirchhoffStress E lam = E * biotStrain lam := rfl

/-- Linear stress distribution `σ = E * ε_s + z * E * κ` across the section depth. -/
theorem piolaKirchhoffStress_linear (E lam_s z κ : ℝ) :
    piolaKirchhoffStress E (lam_s + z * κ) = E * biotStrain lam_s + z * E * κ := by
  simp only [piolaKirchhoffStress_def, biotStrain_def]
  ring

end PlanarKinematics

/-! ### Cross-sectional stress resultants and beam strain energy -/

section StressResultantsAndEnergy

/-- Cross-sectional normal force resultant `N = ∫ z, σ z ∂cs.measure`. -/
noncomputable def normalForce (cs : CrossSection) (σ : ℝ → ℝ) : ℝ := ∫ z : ℝ, σ z ∂cs.measure

/-- Defining integral formula for `normalForce`. -/
theorem normalForce_def (cs : CrossSection) (σ : ℝ → ℝ) :
    normalForce cs σ = ∫ z : ℝ, σ z ∂cs.measure := rfl

/-- Cross-sectional bending moment resultant `M = ∫ z, z * σ z ∂cs.measure`. -/
noncomputable def bendingMoment (cs : CrossSection) (σ : ℝ → ℝ) : ℝ :=
  ∫ z : ℝ, z * σ z ∂cs.measure

/-- Defining integral formula for `bendingMoment`. -/
theorem bendingMoment_def (cs : CrossSection) (σ : ℝ → ℝ) :
    bendingMoment cs σ = ∫ z : ℝ, z * σ z ∂cs.measure := rfl

/-- Constitutive relation `N = E * A * ε_s` for the normal force resultant under linear fiber
stretch distribution `lam_s + z * κ`. -/
theorem normalForce_eq_mul_strain (beam : PlanarBeam) (lam_s κ : ℝ) :
    normalForce beam.section
        (fun z ↦ piolaKirchhoffStress beam.youngModulus (lam_s + z * κ)) =
      beam.axialStiffness * biotStrain lam_s := by
  rw [normalForce_def, PlanarBeam.axialStiffness_def, CrossSection.area_def]
  have heq : (fun z : ℝ ↦ piolaKirchhoffStress beam.youngModulus (lam_s + z * κ)) =
      fun z : ℝ ↦ (beam.youngModulus * biotStrain lam_s) * (1 : ℝ) +
        (beam.youngModulus * κ) * z := by
    ext z
    rw [piolaKirchhoffStress_linear]
    ring
  rw [heq, integral_add ((integrable_const _).const_mul _) (beam.section.integrable_id.const_mul _),
    integral_const_mul, integral_const_mul, beam.section.firstMoment_eq_zero]
  ring

/-- Constitutive relation `M = E * I * κ` for the bending moment resultant under linear fiber
stretch distribution `lam_s + z * κ`. -/
theorem bendingMoment_eq_mul_curv (beam : PlanarBeam) (lam_s κ : ℝ) :
    bendingMoment beam.section
        (fun z ↦ piolaKirchhoffStress beam.youngModulus (lam_s + z * κ)) =
      beam.flexuralStiffness * κ := by
  rw [bendingMoment_def, PlanarBeam.flexuralStiffness_def, CrossSection.inertia_def]
  have heq : (fun z : ℝ ↦ z * piolaKirchhoffStress beam.youngModulus (lam_s + z * κ)) =
      fun z : ℝ ↦ (beam.youngModulus * biotStrain lam_s) * z +
        (beam.youngModulus * κ) * z ^ 2 := by
    ext z
    rw [piolaKirchhoffStress_linear]
    ring
  rw [heq, integral_add (beam.section.integrable_id.const_mul _)
      (beam.section.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, beam.section.firstMoment_eq_zero]
  ring

/-- Cross-sectional strain energy integral `(1 / 2) * E * A * ε_s ^ 2 + (1 / 2) * E * I * κ ^ 2`
for linear fiber stretch `lam_s + z * κ`. -/
theorem sectionStrainEnergy_eq (beam : PlanarBeam) (lam_s κ : ℝ) :
    (∫ z : ℝ, biotStrainEnergyDensity beam.youngModulus (lam_s + z * κ) ∂beam.section.measure) =
      (1 / 2 : ℝ) * beam.axialStiffness * biotStrain lam_s ^ 2 +
        (1 / 2 : ℝ) * beam.flexuralStiffness * κ ^ 2 := by
  rw [PlanarBeam.axialStiffness_def, PlanarBeam.flexuralStiffness_def,
    CrossSection.area_def, CrossSection.inertia_def]
  set c0 : ℝ := (1 / 2 : ℝ) * beam.youngModulus * biotStrain lam_s ^ 2
  set c1 : ℝ := beam.youngModulus * biotStrain lam_s * κ
  set c2 : ℝ := (1 / 2 : ℝ) * beam.youngModulus * κ ^ 2
  have hi0 : Integrable (fun _ : ℝ ↦ c0 * (1 : ℝ)) beam.section.measure := integrable_const _
  have hi1 : Integrable (fun z : ℝ ↦ c1 * z) beam.section.measure :=
    beam.section.integrable_id.const_mul _
  have hi2 : Integrable (fun z : ℝ ↦ c2 * z ^ 2) beam.section.measure :=
    beam.section.integrable_sq.const_mul _
  have hi01 : Integrable (fun z : ℝ ↦ c0 * (1 : ℝ) + c1 * z) beam.section.measure := hi0.add hi1
  have heq : (fun z : ℝ ↦ biotStrainEnergyDensity beam.youngModulus (lam_s + z * κ)) =
      fun z : ℝ ↦ (c0 * (1 : ℝ) + c1 * z) + c2 * z ^ 2 := by
    ext z
    simp only [c0, c1, c2, biotStrainEnergyDensity_def, biotStrain_def]
    ring
  rw [heq, integral_add hi01 hi2, integral_add hi0 hi1,
    integral_const_mul, integral_const_mul, integral_const_mul, beam.section.firstMoment_eq_zero]
  simp only [c0, c2]
  ring

/-- Total internal elastic strain energy
`E_int = ∫ x in 0..L, ∫ z, (1 / 2) * E * (λ(x, z) - 1) ^ 2 dμ(z) dx` of a deformed beam. -/
noncomputable def beamStrainEnergy (beam : PlanarBeam) (u_s w_s φ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..beam.length,
    ∫ z : ℝ, biotStrainEnergyDensity beam.youngModulus (fiberStretch u_s w_s φ x z)
      ∂beam.section.measure

/-- Defining double-integral formula for `beamStrainEnergy`. -/
theorem beamStrainEnergy_def (beam : PlanarBeam) (u_s w_s φ : ℝ → ℝ) :
    beamStrainEnergy beam u_s w_s φ =
      ∫ x in (0 : ℝ)..beam.length,
        ∫ z : ℝ, biotStrainEnergyDensity beam.youngModulus (fiberStretch u_s w_s φ x z)
          ∂beam.section.measure := rfl

/-- Reduction of the double-integral beam strain energy `beamStrainEnergy` to the 1D centerline
integral `∫ x in 0..L, ((1 / 2) * E * A * ε_s(x) ^ 2 + (1 / 2) * E * I * κ(x) ^ 2) dx`. -/
theorem beamStrainEnergy_eq_double_integral (beam : PlanarBeam) (u_s w_s φ : ℝ → ℝ)
    (hu : ∀ x ∈ Icc 0 beam.length, DifferentiableAt ℝ u_s x)
    (hw : ∀ x ∈ Icc 0 beam.length, DifferentiableAt ℝ w_s x)
    (hφ : ∀ x ∈ Icc 0 beam.length, DifferentiableAt ℝ φ x)
    (hperp : ∀ x ∈ Icc 0 beam.length, IsPerpendicularSection u_s w_s φ x)
    (hnonneg : ∀ x ∈ Icc 0 beam.length, ∀ᵐ z ∂beam.section.measure,
      0 ≤ centerlineStretch u_s w_s x + z * deriv φ x) :
    beamStrainEnergy beam u_s w_s φ =
      ∫ x in (0 : ℝ)..beam.length,
        ((1 / 2 : ℝ) * beam.axialStiffness * biotStrain (centerlineStretch u_s w_s x) ^ 2 +
          (1 / 2 : ℝ) * beam.flexuralStiffness * deriv φ x ^ 2) := by
  rw [beamStrainEnergy_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le beam.length_pos.le] at hx
  have hae : (fun z : ℝ ↦
        biotStrainEnergyDensity beam.youngModulus (fiberStretch u_s w_s φ x z)) =ᵐ[
      beam.section.measure]
      fun z : ℝ ↦ biotStrainEnergyDensity beam.youngModulus
        (centerlineStretch u_s w_s x + z * deriv φ x) := by
    filter_upwards [hnonneg x hx] with z hz
    rw [fiberStretch_eq_centerlineStretch_add_mul_curv (hu x hx) (hw x hx) (hφ x hx)
      (hperp x hx) hz]
  rw [integral_congr_ae hae, sectionStrainEnergy_eq]

/-- Unconditional non-degenerate joint-hypothesis witness for planar beam kinematics on a
rectangular beam (`L = 1`, `E = 1`, `b = 1`, `h = 1 / 2`) deformed along the circular arc
`u_s(x) = sin x - x`, `w_s(x) = 1 - cos x`, `φ(x) = -x`, with `λ_s = 1`, `κ = φ' = -1 ≠ 0`,
positive fiber stretch across `[-1 / 4, 1 / 4]`, linear fiber stretch identity, double-integral
strain energy reduction, and strictly positive strain energy. -/
theorem kinematics_nondegenerate_witness :
    ∃ (beam : PlanarBeam) (u_s w_s φ : ℝ → ℝ),
      beam = rectangularPlanarBeam 1 1 1 (1 / 2)
        zero_lt_one zero_lt_one zero_lt_one (by norm_num) ∧
      (∀ x ∈ Icc 0 beam.length,
        centerlineStretch u_s w_s x = 1 ∧
        deriv φ x = -1 ∧
        IsPerpendicularSection u_s w_s φ x) ∧
      (∀ x ∈ Icc 0 beam.length, ∀ᵐ z ∂beam.section.measure,
        0 ≤ centerlineStretch u_s w_s x + z * deriv φ x) ∧
      (∀ x ∈ Icc 0 beam.length, ∀ z ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
        fiberStretch u_s w_s φ x z = centerlineStretch u_s w_s x + z * deriv φ x) ∧
      beamStrainEnergy beam u_s w_s φ =
        ∫ x in (0 : ℝ)..beam.length,
          ((1 / 2 : ℝ) * beam.axialStiffness * biotStrain (centerlineStretch u_s w_s x) ^ 2 +
            (1 / 2 : ℝ) * beam.flexuralStiffness * deriv φ x ^ 2) ∧
      0 < beamStrainEnergy beam u_s w_s φ := by
  let beam := rectangularPlanarBeam 1 1 1 (1 / 2)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num)
  let u_s : ℝ → ℝ := fun x ↦ Real.sin x - x
  let w_s : ℝ → ℝ := fun x ↦ 1 - Real.cos x
  let φ : ℝ → ℝ := fun x ↦ -x
  have hu_d : ∀ x : ℝ, HasDerivAt u_s (Real.cos x - 1) x :=
    fun x ↦ (Real.hasDerivAt_sin x).sub (hasDerivAt_id x)
  have hw_d : ∀ x : ℝ, HasDerivAt w_s (Real.sin x) x := fun x ↦
    ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hφ_d : ∀ x : ℝ, HasDerivAt φ (-1) x := fun x ↦ (hasDerivAt_id x).neg
  have hlam : ∀ x : ℝ, centerlineStretch u_s w_s x = 1 := fun x ↦ by
    rw [centerlineStretch_def, (hu_d x).deriv, (hw_d x).deriv]
    have hsq : (1 + (Real.cos x - 1)) ^ 2 + Real.sin x ^ 2 = 1 := by
      have hsc := Real.sin_sq_add_cos_sq x
      linarith
    rw [hsq, Real.sqrt_one]
  have hperp : ∀ x ∈ Icc 0 beam.length, IsPerpendicularSection u_s w_s φ x := fun x _ ↦ by
    rw [isPerpendicularSection_iff, hlam x, (hu_d x).deriv, (hw_d x).deriv]
    simp only [φ, Real.cos_neg, Real.sin_neg]
    constructor <;> ring
  have hnonneg_pt : ∀ x ∈ Icc 0 beam.length, ∀ z ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
      0 ≤ centerlineStretch u_s w_s x + z * deriv φ x := by
    intro x _ z hz
    rw [hlam x, (hφ_d x).deriv]
    linarith [hz.1, hz.2]
  have hnonneg_ae : ∀ x ∈ Icc 0 beam.length, ∀ᵐ z ∂beam.section.measure,
      0 ≤ centerlineStretch u_s w_s x + z * deriv φ x := by
    intro x hx
    have hmeas_eq : beam.section.measure =
        ENNReal.ofReal 1 • volume.restrict (Icc (-(1 / 2 : ℝ) / 2) ((1 / 2 : ℝ) / 2)) := rfl
    rw [hmeas_eq, ae_iff, smul_apply, smul_eq_mul]
    have hnull : (volume.restrict (Icc (-(1 / 2 : ℝ) / 2) ((1 / 2 : ℝ) / 2)))
        {z | ¬0 ≤ centerlineStretch u_s w_s x + z * deriv φ x} = 0 := by
      rw [← ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      exact hnonneg_pt x hx z ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [hnull, mul_zero]
  have hfib : ∀ x ∈ Icc 0 beam.length, ∀ z ∈ Icc (-(1 / 4 : ℝ)) (1 / 4),
      fiberStretch u_s w_s φ x z = centerlineStretch u_s w_s x + z * deriv φ x :=
    fun x hx z hz ↦ fiberStretch_eq_centerlineStretch_add_mul_curv
      (hu_d x).differentiableAt (hw_d x).differentiableAt (hφ_d x).differentiableAt
      (hperp x hx) (hnonneg_pt x hx z hz)
  have henergy := beamStrainEnergy_eq_double_integral beam u_s w_s φ
    (fun x _ ↦ (hu_d x).differentiableAt) (fun x _ ↦ (hw_d x).differentiableAt)
    (fun x _ ↦ (hφ_d x).differentiableAt) hperp hnonneg_ae
  have henergy_pos : 0 < beamStrainEnergy beam u_s w_s φ := by
    rw [henergy]
    have hconst : (∫ x in (0 : ℝ)..beam.length,
          ((1 / 2 : ℝ) * beam.axialStiffness * biotStrain (centerlineStretch u_s w_s x) ^ 2 +
            (1 / 2 : ℝ) * beam.flexuralStiffness * deriv φ x ^ 2)) =
        ∫ _ in (0 : ℝ)..beam.length, ((1 / 2 : ℝ) * beam.flexuralStiffness) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [hlam x, biotStrain_one, (hφ_d x).deriv]
      ring
    rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_pos beam.length_pos (mul_pos (by norm_num) beam.flexuralStiffness_pos)
  exact ⟨beam, u_s, w_s, φ, rfl, fun x hx ↦ ⟨hlam x, (hφ_d x).deriv, hperp x hx⟩,
    hnonneg_ae, hfib, henergy, henergy_pos⟩

end StressResultantsAndEnergy

end Papers.arxiv_2104_09262
