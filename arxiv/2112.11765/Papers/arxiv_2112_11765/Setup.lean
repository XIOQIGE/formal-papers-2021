module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mazen Bou Khuzam, "A Degree Six Inequality
   on Convex Quadrilaterals", arXiv:2112.11765, https://arxiv.org/abs/2112.11765. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import PaperLib.Geometry.Polygon.Quadrilateral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Geometric Setup for Convex Quadrilaterals (`arXiv:2112.11765`, Section 1)

Defines the six pairwise distances, four sub-triangle areas, six degree-six terms $E_{ij}$, and
interior/exterior angle quantities of a planar quadrilateral `poly : Polygon P 4` with vertices
`poly 0, poly 1, poly 2, poly 3` ($z_1, z_2, z_3, z_4$), together with area-sine identities,
area conservation, and angle sum/difference identities.

## Main declarations

* `sideA`, `sideB`, `sideC`, `sideD`, `sideE`, `sideF`: the six pairwise vertex distances
  $a = |z_2 z_3|$, $b = |z_1 z_3|$, $c = |z_1 z_2|$, $d = |z_4 z_1|$, $e = |z_4 z_2|$,
  $f = |z_4 z_3|$.
* `area123`, `area124`, `area134`, `area234`: oriented areas of the four sub-triangles
  $\triangle z_1 z_2 z_3$, $\triangle z_1 z_2 z_4$, $\triangle z_1 z_3 z_4$, and
  $\triangle z_2 z_3 z_4$.
* `exprE12`, `exprE23`, `exprE34`, `exprE41`, `exprE13`, `exprE24`, `quadSixSum`: the six
  degree-six expressions and the target difference
  $E_{12} + E_{23} + E_{34} + E_{41} - E_{13} - E_{24}$.
* `angleAlpha1`, `angleAlpha2`, `angleAlpha3`, `angleAlpha4`, `angleBeta1`, `angleBeta2`,
  `angleBeta3`, `angleBeta4`, `angleGamma1`, `angleGamma2`, `angleGamma3`, `angleGamma4`,
  `angleW`, `angleWPrime`, `angleX`, `angleY`: interior corner/diagonal angles and exterior
  opposite-side angles.

## Source correspondence

* `main.tex` (`arXiv:2112.11765`):
  - Figure 1 (`\label{fig1}`, lines 58--125) and Section 1 (lines 134--148): `sideA`--`sideF`,
    `area123`--`area234`, `exprE12`--`exprE24`, `quadSixSum`, `angleAlpha1`--`angleY`.
  - Section 2 (lines 185--220), Section 3 (lines 263--349), and Section 4 (lines 415--441):
    sub-triangle area-sine formulas, area-difference identities, and linear angle relations.

## Formalization Notes

None.
-/

@[expose] public section

open Module
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2112_11765

/-! ### Pairwise Vertex Distances -/

section Distances

variable {P : Type*} [PseudoMetricSpace P]

/-- Side length $a = |z_2 z_3|$ facing $z_1$ in $\triangle z_1 z_2 z_3$. -/
noncomputable def sideA (poly : Polygon P 4) : ℝ := dist (poly 1) (poly 2)

/-- Diagonal length $b = |z_1 z_3|$ facing $z_2$ in $\triangle z_1 z_2 z_3$. -/
noncomputable def sideB (poly : Polygon P 4) : ℝ := dist (poly 0) (poly 2)

/-- Side length $c = |z_1 z_2|$ facing $z_3$ in $\triangle z_1 z_2 z_3$. -/
noncomputable def sideC (poly : Polygon P 4) : ℝ := dist (poly 0) (poly 1)

/-- Side length $d = |z_4 z_1|$. -/
noncomputable def sideD (poly : Polygon P 4) : ℝ := dist (poly 3) (poly 0)

/-- Diagonal length $e = |z_4 z_2|$. -/
noncomputable def sideE (poly : Polygon P 4) : ℝ := dist (poly 3) (poly 1)

/-- Side length $f = |z_4 z_3|$. -/
noncomputable def sideF (poly : Polygon P 4) : ℝ := dist (poly 3) (poly 2)

theorem sideA_def (poly : Polygon P 4) : sideA poly = dist (poly 1) (poly 2) := rfl
theorem sideB_def (poly : Polygon P 4) : sideB poly = dist (poly 0) (poly 2) := rfl
theorem sideC_def (poly : Polygon P 4) : sideC poly = dist (poly 0) (poly 1) := rfl
theorem sideD_def (poly : Polygon P 4) : sideD poly = dist (poly 3) (poly 0) := rfl
theorem sideE_def (poly : Polygon P 4) : sideE poly = dist (poly 3) (poly 1) := rfl
theorem sideF_def (poly : Polygon P 4) : sideF poly = dist (poly 3) (poly 2) := rfl

theorem sideA_nonneg (poly : Polygon P 4) : 0 ≤ sideA poly := dist_nonneg
theorem sideB_nonneg (poly : Polygon P 4) : 0 ≤ sideB poly := dist_nonneg
theorem sideC_nonneg (poly : Polygon P 4) : 0 ≤ sideC poly := dist_nonneg
theorem sideD_nonneg (poly : Polygon P 4) : 0 ≤ sideD poly := dist_nonneg
theorem sideE_nonneg (poly : Polygon P 4) : 0 ≤ sideE poly := dist_nonneg
theorem sideF_nonneg (poly : Polygon P 4) : 0 ≤ sideF poly := dist_nonneg

@[simp]
theorem sideA_rotate (poly : Polygon P 4) : sideA poly.rotate = sideF poly := by
  simp only [sideA_def, sideF_def, Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd, dist_comm]

@[simp]
theorem sideB_rotate (poly : Polygon P 4) : sideB poly.rotate = sideE poly := by
  simp only [sideB_def, sideE_def, Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd, dist_comm]

@[simp]
theorem sideC_rotate (poly : Polygon P 4) : sideC poly.rotate = sideA poly := by
  simp only [sideC_def, sideA_def, Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd]

@[simp]
theorem sideD_rotate (poly : Polygon P 4) : sideD poly.rotate = sideC poly := by
  simp only [sideD_def, sideC_def, Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd]

@[simp]
theorem sideE_rotate (poly : Polygon P 4) : sideE poly.rotate = sideB poly := by
  simp only [sideE_def, sideB_def, Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd]

@[simp]
theorem sideF_rotate (poly : Polygon P 4) : sideF poly.rotate = sideD poly := by
  simp only [sideF_def, sideD_def, Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd, dist_comm]

end Distances

/-! ### Sub-Triangle Areas and Degree-Six Terms -/

section AreasAndTerms

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- Oriented area $A_{123}$ of triangle $z_1 z_2 z_3$. -/
noncomputable def area123 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  (⟨![poly 0, poly 1, poly 2]⟩ : Polygon P 3).signedArea o

/-- Oriented area $A_{124}$ of triangle $z_1 z_2 z_4$. -/
noncomputable def area124 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  (⟨![poly 0, poly 1, poly 3]⟩ : Polygon P 3).signedArea o

/-- Oriented area $A_{134}$ of triangle $z_1 z_3 z_4$. -/
noncomputable def area134 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  (⟨![poly 0, poly 2, poly 3]⟩ : Polygon P 3).signedArea o

/-- Oriented area $A_{234}$ of triangle $z_2 z_3 z_4$. -/
noncomputable def area234 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  (⟨![poly 1, poly 2, poly 3]⟩ : Polygon P 3).signedArea o

theorem area123_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area123 o poly = (⟨![poly 0, poly 1, poly 2]⟩ : Polygon P 3).signedArea o := rfl

theorem area124_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area124 o poly = (⟨![poly 0, poly 1, poly 3]⟩ : Polygon P 3).signedArea o := rfl

theorem area134_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area134 o poly = (⟨![poly 0, poly 2, poly 3]⟩ : Polygon P 3).signedArea o := rfl

theorem area234_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area234 o poly = (⟨![poly 1, poly 2, poly 3]⟩ : Polygon P 3).signedArea o := rfl

theorem area123_eq_areaForm (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area123 o poly = 2⁻¹ * o.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0) := by
  rw [area123_def, Polygon.signedArea_three]; rfl

theorem area124_eq_areaForm (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area124 o poly = 2⁻¹ * o.areaForm (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 0) := by
  rw [area124_def, Polygon.signedArea_three]; rfl

theorem area134_eq_areaForm (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area134 o poly = 2⁻¹ * o.areaForm (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 0) := by
  rw [area134_def, Polygon.signedArea_three]; rfl

theorem area234_eq_areaForm (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area234 o poly = 2⁻¹ * o.areaForm (poly 2 -ᵥ poly 1) (poly 3 -ᵥ poly 1) := by
  rw [area234_def, Polygon.signedArea_three]; rfl

private lemma areaForm_vsub_shift (o : Orientation ℝ E (Fin 2)) (p₀ p₁ p₂ : P) :
    o.areaForm (p₂ -ᵥ p₁) (p₀ -ᵥ p₁) = o.areaForm (p₁ -ᵥ p₀) (p₂ -ᵥ p₀) := by
  have h1 : p₂ -ᵥ p₁ = (p₂ -ᵥ p₀) - (p₁ -ᵥ p₀) := (vsub_sub_vsub_cancel_right _ _ _).symm
  have h2 : p₀ -ᵥ p₁ = -(p₁ -ᵥ p₀) := (neg_vsub_eq_vsub_rev _ _).symm
  rw [h1, h2, map_sub, LinearMap.sub_apply, map_neg, map_neg, o.areaForm_apply_self, neg_zero,
    sub_zero, o.areaForm_swap (p₂ -ᵥ p₀), neg_neg]

@[simp]
theorem area123_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area123 o poly.rotate = area234 o poly := by
  rw [area123_def, area234_def]; simp [Polygon.rotate_apply, finRotate_apply]

@[simp]
theorem area124_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area124 o poly.rotate = area123 o poly := by
  rw [area124_eq_areaForm, area123_eq_areaForm]
  simp only [Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd]
  rw [areaForm_vsub_shift]

@[simp]
theorem area134_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area134 o poly.rotate = area124 o poly := by
  rw [area134_eq_areaForm, area124_eq_areaForm]
  simp only [Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd]
  rw [areaForm_vsub_shift]

@[simp]
theorem area234_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area234 o poly.rotate = area134 o poly := by
  rw [area234_eq_areaForm, area134_eq_areaForm]
  simp only [Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd]
  rw [areaForm_vsub_shift]

/-- Diagonal area conservation $A_{123} + A_{134} = \mathrm{signedArea}(z_1 z_2 z_3 z_4)$. -/
theorem area123_add_area134 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area123 o poly + area134 o poly = poly.signedArea o := by
  rw [area123_eq_areaForm, area134_eq_areaForm, poly.signedArea_eq_sum_vertex o 0,
    Fin.sum_univ_four]
  simp only [finRotate_apply, Fin.reduceAdd, vsub_self, map_zero, LinearMap.zero_apply,
    zero_add, add_zero]
  ring

/-- Dual diagonal area conservation $A_{124} + A_{234} = \mathrm{signedArea}(z_1 z_2 z_3 z_4)$. -/
theorem area124_add_area234 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    area124 o poly + area234 o poly = poly.signedArea o := by
  have h := area123_add_area134 o poly.rotate
  rwa [area123_rotate, area134_rotate, poly.signedArea_rotate, add_comm] at h

/-- Cross-diagonal area difference identity $A_{134} - A_{124} = A_{234} - A_{123}$. -/
theorem area134_sub_area124_eq_area234_sub_area123 (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P 4) :
    area134 o poly - area124 o poly = area234 o poly - area123 o poly := by
  linarith [area123_add_area134 o poly, area124_add_area234 o poly]

/-- Degree-six expression $E_{12} = f A_{123} A_{124} (a + b + e + d - 2c)$ associated to side
$z_1 z_2$. -/
noncomputable def exprE12 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  sideF poly * area123 o poly * area124 o poly *
    (sideA poly + sideB poly + sideE poly + sideD poly - 2 * sideC poly)

/-- Degree-six expression $E_{23} = d A_{123} A_{234} (c + b + e + f - 2a)$ associated to side
$z_2 z_3$. -/
noncomputable def exprE23 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  sideD poly * area123 o poly * area234 o poly *
    (sideC poly + sideB poly + sideE poly + sideF poly - 2 * sideA poly)

/-- Degree-six expression $E_{34} = c A_{134} A_{234} (d + b + e + a - 2f)$ associated to side
$z_3 z_4$. -/
noncomputable def exprE34 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  sideC poly * area134 o poly * area234 o poly *
    (sideD poly + sideB poly + sideE poly + sideA poly - 2 * sideF poly)

/-- Degree-six expression $E_{41} = a A_{124} A_{134} (c + e + b + f - 2d)$ associated to side
$z_4 z_1$. -/
noncomputable def exprE41 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  sideA poly * area124 o poly * area134 o poly *
    (sideC poly + sideE poly + sideB poly + sideF poly - 2 * sideD poly)

/-- Degree-six expression $E_{13} = e A_{123} A_{134} (c + a + d + f - 2b)$ associated to diagonal
$z_1 z_3$. -/
noncomputable def exprE13 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  sideE poly * area123 o poly * area134 o poly *
    (sideC poly + sideA poly + sideD poly + sideF poly - 2 * sideB poly)

/-- Degree-six expression $E_{24} = b A_{124} A_{234} (c + d + a + f - 2e)$ associated to diagonal
$z_2 z_4$. -/
noncomputable def exprE24 (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  sideB poly * area124 o poly * area234 o poly *
    (sideC poly + sideD poly + sideA poly + sideF poly - 2 * sideE poly)

theorem exprE12_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE12 o poly = sideF poly * area123 o poly * area124 o poly *
      (sideA poly + sideB poly + sideE poly + sideD poly - 2 * sideC poly) := rfl

theorem exprE23_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE23 o poly = sideD poly * area123 o poly * area234 o poly *
      (sideC poly + sideB poly + sideE poly + sideF poly - 2 * sideA poly) := rfl

theorem exprE34_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE34 o poly = sideC poly * area134 o poly * area234 o poly *
      (sideD poly + sideB poly + sideE poly + sideA poly - 2 * sideF poly) := rfl

theorem exprE41_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE41 o poly = sideA poly * area124 o poly * area134 o poly *
      (sideC poly + sideE poly + sideB poly + sideF poly - 2 * sideD poly) := rfl

theorem exprE13_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE13 o poly = sideE poly * area123 o poly * area134 o poly *
      (sideC poly + sideA poly + sideD poly + sideF poly - 2 * sideB poly) := rfl

theorem exprE24_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE24 o poly = sideB poly * area124 o poly * area234 o poly *
      (sideC poly + sideD poly + sideA poly + sideF poly - 2 * sideE poly) := rfl

/-- The target degree-six combination $(E_{12} + E_{23} + E_{34} + E_{41}) - (E_{13} + E_{24})$. -/
noncomputable def quadSixSum (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) : ℝ :=
  exprE12 o poly + exprE23 o poly + exprE34 o poly + exprE41 o poly -
    exprE13 o poly - exprE24 o poly

theorem quadSixSum_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    quadSixSum o poly = exprE12 o poly + exprE23 o poly + exprE34 o poly + exprE41 o poly -
      exprE13 o poly - exprE24 o poly := rfl

@[simp]
theorem exprE12_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE12 o poly.rotate = exprE23 o poly := by
  simp only [exprE12_def, exprE23_def, sideF_rotate, area123_rotate, area124_rotate,
    sideA_rotate, sideB_rotate, sideE_rotate, sideD_rotate, sideC_rotate]
  ring

@[simp]
theorem exprE23_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE23 o poly.rotate = exprE34 o poly := by
  simp only [exprE23_def, exprE34_def, sideD_rotate, area123_rotate, area234_rotate,
    sideC_rotate, sideB_rotate, sideE_rotate, sideF_rotate, sideA_rotate]
  ring

@[simp]
theorem exprE34_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE34 o poly.rotate = exprE41 o poly := by
  simp only [exprE34_def, exprE41_def, sideC_rotate, area134_rotate, area234_rotate,
    sideD_rotate, sideB_rotate, sideE_rotate, sideA_rotate, sideF_rotate]

@[simp]
theorem exprE41_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE41 o poly.rotate = exprE12 o poly := by
  simp only [exprE41_def, exprE12_def, sideA_rotate, area124_rotate, area134_rotate,
    sideC_rotate, sideE_rotate, sideB_rotate, sideF_rotate, sideD_rotate]

@[simp]
theorem exprE13_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE13 o poly.rotate = exprE24 o poly := by
  simp only [exprE13_def, exprE24_def, sideE_rotate, area123_rotate, area134_rotate,
    sideC_rotate, sideA_rotate, sideD_rotate, sideF_rotate, sideB_rotate]
  ring

@[simp]
theorem exprE24_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    exprE24 o poly.rotate = exprE13 o poly := by
  simp only [exprE24_def, exprE13_def, sideB_rotate, area124_rotate, area234_rotate,
    sideC_rotate, sideD_rotate, sideA_rotate, sideF_rotate, sideE_rotate]
  ring

/-- Cyclic relabelling invariance of $(E_{12} + E_{23} + E_{34} + E_{41}) - (E_{13} + E_{24})$. -/
@[simp]
theorem quadSixSum_rotate (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 4) :
    quadSixSum o poly.rotate = quadSixSum o poly := by
  simp only [quadSixSum_def, exprE12_rotate, exprE23_rotate, exprE34_rotate, exprE41_rotate,
    exprE13_rotate, exprE24_rotate]
  ring

end AreasAndTerms

/-! ### Positivity on Strictly Positively Convex Quadrilaterals -/

section ConvexPositivity

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

theorem sideA_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) : 0 < sideA poly :=
  dist_pos.mpr (hconv.injective.ne (by decide))

theorem sideB_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) : 0 < sideB poly :=
  dist_pos.mpr (hconv.injective.ne (by decide))

theorem sideC_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) : 0 < sideC poly :=
  dist_pos.mpr (hconv.injective.ne (by decide))

theorem sideD_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) : 0 < sideD poly :=
  dist_pos.mpr (hconv.injective.ne (by decide))

theorem sideE_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) : 0 < sideE poly :=
  dist_pos.mpr (hconv.injective.ne (by decide))

theorem sideF_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) : 0 < sideF poly :=
  dist_pos.mpr (hconv.injective.ne (by decide))

theorem area123_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) : 0 < area123 o poly := by
  rw [area123_eq_areaForm]
  have hmem := hconv.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide)
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at hmem
  simp only [finRotate_apply, Fin.reduceAdd] at hmem
  exact mul_pos (by positivity) hmem

theorem area124_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) : 0 < area124 o poly := by
  rw [area124_eq_areaForm]
  have hmem := hconv.vertex_mem_openEdgeHalfPlane 0 3 (by decide) (by decide)
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at hmem
  simp only [finRotate_apply, Fin.reduceAdd] at hmem
  exact mul_pos (by positivity) hmem

theorem area134_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) : 0 < area134 o poly := by
  rw [area134_eq_areaForm]
  have hmem := hconv.vertex_mem_openEdgeHalfPlane 3 2 (by decide) (by decide)
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, ← areaForm_vsub_shift] at hmem
  simp only [finRotate_apply, Fin.reduceAdd] at hmem
  exact mul_pos (by positivity) hmem

theorem area234_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) : 0 < area234 o poly := by
  rw [area234_eq_areaForm]
  have hmem := hconv.vertex_mem_openEdgeHalfPlane 1 3 (by decide) (by decide)
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at hmem
  have hrot : finRotate 4 1 = 2 := by decide
  rw [hrot] at hmem
  exact mul_pos (by positivity) hmem

/-- The product $abcdef$ of all six pairwise vertex distances is strictly positive for a
strictly positively convex quadrilateral. -/
theorem prod_sides_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < sideA poly * sideB poly * sideC poly * sideD poly * sideE poly * sideF poly := by
  have ha := sideA_pos hconv; have hb := sideB_pos hconv; have hc := sideC_pos hconv
  have hd := sideD_pos hconv; have he := sideE_pos hconv; have hf := sideF_pos hconv
  positivity

end ConvexPositivity

/-! ### Interior and Exterior Angles -/

section Angles

variable {E P : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable [MetricSpace P] [NormedAddTorsor E P]

/-- Interior corner angle $\alpha_1 = \angle z_2 z_1 z_3$ at $z_1$. -/
noncomputable def angleAlpha1 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0)

/-- Interior corner angle $\beta_1 = \angle z_3 z_1 z_4$ at $z_1$. -/
noncomputable def angleBeta1 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 0)

/-- Full interior vertex angle $\gamma_1 = \angle z_2 z_1 z_4$ at $z_1$. -/
noncomputable def angleGamma1 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 0)

/-- Interior corner angle $\beta_2 = \angle z_1 z_2 z_4$ at $z_2$. -/
noncomputable def angleBeta2 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 3 -ᵥ poly 1) (poly 0 -ᵥ poly 1)

/-- Interior corner angle $\alpha_2 = \angle z_3 z_2 z_4$ at $z_2$. -/
noncomputable def angleAlpha2 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 2 -ᵥ poly 1) (poly 3 -ᵥ poly 1)

/-- Full interior vertex angle $\gamma_2 = \angle z_1 z_2 z_3$ at $z_2$. -/
noncomputable def angleGamma2 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 2 -ᵥ poly 1) (poly 0 -ᵥ poly 1)

/-- Interior corner angle $\alpha_4 = \angle z_1 z_3 z_2$ at $z_3$. -/
noncomputable def angleAlpha4 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 0 -ᵥ poly 2) (poly 1 -ᵥ poly 2)

/-- Interior corner angle $\alpha_3 = \angle z_4 z_3 z_1$ at $z_3$. -/
noncomputable def angleAlpha3 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 3 -ᵥ poly 2) (poly 0 -ᵥ poly 2)

/-- Full interior vertex angle $\gamma_3 = \angle z_2 z_3 z_4$ at $z_3$. -/
noncomputable def angleGamma3 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 3 -ᵥ poly 2) (poly 1 -ᵥ poly 2)

/-- Interior corner angle $\beta_3 = \angle z_2 z_4 z_1$ at $z_4$. -/
noncomputable def angleBeta3 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 1 -ᵥ poly 3) (poly 0 -ᵥ poly 3)

/-- Interior corner angle $\beta_4 = \angle z_3 z_4 z_2$ at $z_4$. -/
noncomputable def angleBeta4 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 2 -ᵥ poly 3) (poly 1 -ᵥ poly 3)

/-- Full interior vertex angle $\gamma_4 = \angle z_1 z_4 z_3$ at $z_4$. -/
noncomputable def angleGamma4 (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 2 -ᵥ poly 3) (poly 0 -ᵥ poly 3)

/-- Diagonal intersection angle $W = \angle(z_3 - z_1, z_4 - z_2)$. -/
noncomputable def angleW (poly : Polygon P 4) : ℝ :=
  InnerProductGeometry.angle (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 1)

/-- Supplementary diagonal intersection angle $W' = \pi - W$. -/
noncomputable def angleWPrime (poly : Polygon P 4) : ℝ :=
  π - angleW poly

/-- Exterior opposite-side angle $X = \pi - (\gamma_3 + \gamma_4)$ formed by extending sides
$z_3 z_2$ and $z_4 z_1$. -/
noncomputable def angleX (poly : Polygon P 4) : ℝ :=
  π - (angleGamma3 poly + angleGamma4 poly)

/-- Exterior opposite-side angle $Y = \pi - (\gamma_2 + \gamma_3)$ formed by extending sides
$z_2 z_1$ and $z_3 z_4$. -/
noncomputable def angleY (poly : Polygon P 4) : ℝ :=
  π - (angleGamma2 poly + angleGamma3 poly)

omit [Fact (finrank ℝ E = 2)] in
theorem angleWPrime_def (poly : Polygon P 4) : angleWPrime poly = π - angleW poly := rfl
omit [Fact (finrank ℝ E = 2)] in
theorem angleX_def (poly : Polygon P 4) :
    angleX poly = π - (angleGamma3 poly + angleGamma4 poly) := rfl
omit [Fact (finrank ℝ E = 2)] in
theorem angleY_def (poly : Polygon P 4) :
    angleY poly = π - (angleGamma2 poly + angleGamma3 poly) := rfl

omit [Fact (finrank ℝ E = 2)] in
@[simp]
theorem angleGamma1_rotate (poly : Polygon P 4) :
    angleGamma1 poly.rotate = angleGamma2 poly := by
  rw [angleGamma1, angleGamma2]
  simp only [Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd]

omit [Fact (finrank ℝ E = 2)] in
@[simp]
theorem angleGamma2_rotate (poly : Polygon P 4) :
    angleGamma2 poly.rotate = angleGamma3 poly := by
  rw [angleGamma2, angleGamma3]
  simp only [Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd]

omit [Fact (finrank ℝ E = 2)] in
@[simp]
theorem angleGamma3_rotate (poly : Polygon P 4) :
    angleGamma3 poly.rotate = angleGamma4 poly := by
  rw [angleGamma3, angleGamma4]
  simp only [Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd]
  exact InnerProductGeometry.angle_comm (poly 0 -ᵥ poly 3) (poly 2 -ᵥ poly 3)

omit [Fact (finrank ℝ E = 2)] in
@[simp]
theorem angleGamma4_rotate (poly : Polygon P 4) :
    angleGamma4 poly.rotate = angleGamma1 poly := by
  rw [angleGamma4, angleGamma1]
  simp only [Polygon.rotate_apply, finRotate_apply, Fin.reduceAdd]
  exact InnerProductGeometry.angle_comm (poly 3 -ᵥ poly 0) (poly 1 -ᵥ poly 0)

private lemma areaForm_eq_norm_mul_sin (o : Orientation ℝ E (Fin 2)) {u v : E}
    (hpos : 0 ≤ o.areaForm u v) :
    o.areaForm u v = ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) := by
  rw [← abs_of_nonneg hpos]
  exact o.abs_areaForm_eq_norm_mul_norm_mul_sin_angle u v

private lemma areaForm_vsub_eq_dist_mul_sin (o : Orientation ℝ E (Fin 2)) {p q r : P}
    (hpos : 0 ≤ o.areaForm (q -ᵥ p) (r -ᵥ p)) :
    o.areaForm (q -ᵥ p) (r -ᵥ p) =
      dist p q * dist p r * Real.sin (InnerProductGeometry.angle (q -ᵥ p) (r -ᵥ p)) := by
  rw [areaForm_eq_norm_mul_sin o hpos, dist_comm p q, dist_comm p r,
    dist_eq_norm_vsub E, dist_eq_norm_vsub E]

private lemma angle_mem_Ioo_of_areaForm_pos (o : Orientation ℝ E (Fin 2)) {u v : E}
    (hpos : 0 < o.areaForm u v) :
    0 < InnerProductGeometry.angle u v ∧ InnerProductGeometry.angle u v < π := by
  have heq := areaForm_eq_norm_mul_sin o hpos.le
  have hsin_pos : 0 < Real.sin (InnerProductGeometry.angle u v) := by
    by_contra hle
    push Not at hle
    have hnonpos : ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hle
    linarith
  refine ⟨?_, ?_⟩
  · exact (InnerProductGeometry.angle_nonneg u v).lt_of_ne' fun h0 ↦ by
      rw [h0, Real.sin_zero] at hsin_pos; exact lt_irrefl 0 hsin_pos
  · exact (InnerProductGeometry.angle_le_pi u v).lt_of_ne fun hpi ↦ by
      rw [hpi, Real.sin_pi] at hsin_pos; exact lt_irrefl 0 hsin_pos

private lemma oangle_eq_coe_angle_of_areaForm_pos (o : Orientation ℝ E (Fin 2)) {u v : E}
    (hpos : 0 < o.areaForm u v) :
    o.oangle u v = (InnerProductGeometry.angle u v : Real.Angle) := by
  have hu : u ≠ 0 := fun h ↦ by simp [h] at hpos
  have hv : v ≠ 0 := fun h ↦ by simp [h] at hpos
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsin_eq : Real.sin (o.oangle u v).toReal = Real.sin (InnerProductGeometry.angle u v) := by
    rw [← Real.Angle.sin_coe, Real.Angle.coe_toReal]
    have h1 := o.areaForm_eq_norm_mul_norm_mul_sin_oangle u v
    have h2 := areaForm_eq_norm_mul_sin o hpos.le
    nlinarith [mul_pos hnu_pos hnv_pos]
  have hcos_eq : Real.cos (o.oangle u v).toReal = Real.cos (InnerProductGeometry.angle u v) := by
    rw [← Real.Angle.cos_coe, Real.Angle.coe_toReal, InnerProductGeometry.cos_angle]
    have h1 := o.inner_eq_norm_mul_norm_mul_cos_oangle u v
    have hprod : ‖u‖ * ‖v‖ ≠ 0 := (mul_pos hnu_pos hnv_pos).ne'
    field_simp [hprod]
    linarith
  have hsin_pos : 0 < Real.sin (o.oangle u v).toReal := by
    rw [hsin_eq]
    have h1 := areaForm_eq_norm_mul_sin o hpos.le
    by_contra hle; push Not at hle
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg u) (norm_nonneg v)) hle
    linarith
  have hto_nonneg : 0 ≤ (o.oangle u v).toReal := by
    by_contra hlt; push Not at hlt
    have hle0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hlt.le
      (Real.Angle.neg_pi_lt_toReal (o.oangle u v)).le
    linarith
  have heq_real : (o.oangle u v).toReal = InnerProductGeometry.angle u v :=
    Real.injOn_cos ⟨hto_nonneg, Real.Angle.toReal_le_pi (o.oangle u v)⟩
      ⟨InnerProductGeometry.angle_nonneg u v, InnerProductGeometry.angle_le_pi u v⟩ hcos_eq
  rw [← heq_real, Real.Angle.coe_toReal]

private lemma angle_add_angle_of_areaForm_pos (o : Orientation ℝ E (Fin 2)) {u w v : E}
    (huw : 0 < o.areaForm u w) (hwv : 0 < o.areaForm w v) (huv : 0 < o.areaForm u v) :
    InnerProductGeometry.angle u w + InnerProductGeometry.angle w v =
      InnerProductGeometry.angle u v := by
  have hu : u ≠ 0 := fun h ↦ by simp [h] at huw
  have hw : w ≠ 0 := fun h ↦ by simp [h] at huw
  have hv : v ≠ 0 := fun h ↦ by simp [h] at hwv
  have h1 := oangle_eq_coe_angle_of_areaForm_pos o huw
  have h2 := oangle_eq_coe_angle_of_areaForm_pos o hwv
  have h3 := oangle_eq_coe_angle_of_areaForm_pos o huv
  have h1_lt : InnerProductGeometry.angle u w < π := (angle_mem_Ioo_of_areaForm_pos o huw).2
  have h2_lt : InnerProductGeometry.angle w v < π := (angle_mem_Ioo_of_areaForm_pos o hwv).2
  have hsum_ang :
      ((InnerProductGeometry.angle u w + InnerProductGeometry.angle w v : ℝ) : Real.Angle) =
        (InnerProductGeometry.angle u v : Real.Angle) := by
    rw [Real.Angle.coe_add, ← h1, ← h2, ← h3, o.oangle_add hu hw hv]
  have hsum_toReal := congrArg Real.Angle.toReal hsum_ang
  set a : ℝ := InnerProductGeometry.angle u w + InnerProductGeometry.angle w v
  have ha_nonneg : 0 ≤ a :=
    add_nonneg (InnerProductGeometry.angle_nonneg u w) (InnerProductGeometry.angle_nonneg w v)
  have hhi : a ≤ π := by
    have h3_le : InnerProductGeometry.angle u v ≤ π := InnerProductGeometry.angle_le_pi u v
    by_contra hgt
    push Not at hgt
    have hcoe : (a : Real.Angle) = ((a - 2 * π : ℝ) : Real.Angle) := by
      conv_lhs => rw [show a = (a - 2 * π) + 2 * π by ring]
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    have htr : (a : Real.Angle).toReal = a - 2 * π := by
      rw [hcoe]
      exact Real.Angle.toReal_coe_eq_self_iff.mpr
        ⟨by linarith [Real.pi_pos, hgt], by linarith [h1_lt, h2_lt]⟩
    rw [htr, Real.Angle.toReal_coe_eq_self_iff.mpr
      ⟨by linarith [InnerProductGeometry.angle_nonneg u v, Real.pi_pos], h3_le⟩] at hsum_toReal
    linarith [InnerProductGeometry.angle_nonneg u v]
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], hhi⟩,
    Real.Angle.toReal_coe_eq_self_iff.mpr
      ⟨by linarith [InnerProductGeometry.angle_nonneg u v, Real.pi_pos],
        InnerProductGeometry.angle_le_pi u v⟩] at hsum_toReal
  exact hsum_toReal

/-! #### Positive AreaForm Witnesses for All Twelve Corner Angles -/

private lemma areaForm_pos_123 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0) := by
  have h := area123_pos hconv; rw [area123_eq_areaForm] at h; linarith

private lemma areaForm_pos_124 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 0) := by
  have h := area124_pos hconv; rw [area124_eq_areaForm] at h; linarith

private lemma areaForm_pos_134 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 0) := by
  have h := area134_pos hconv; rw [area134_eq_areaForm] at h; linarith

private lemma areaForm_pos_234 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 2 -ᵥ poly 1) (poly 3 -ᵥ poly 1) := by
  have h := area234_pos hconv; rw [area234_eq_areaForm] at h; linarith

private lemma areaForm_pos_241 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 3 -ᵥ poly 1) (poly 0 -ᵥ poly 1) := by
  rw [areaForm_vsub_shift]; exact areaForm_pos_124 hconv

private lemma areaForm_pos_231 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 2 -ᵥ poly 1) (poly 0 -ᵥ poly 1) := by
  rw [areaForm_vsub_shift]; exact areaForm_pos_123 hconv

private lemma areaForm_pos_312 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 0 -ᵥ poly 2) (poly 1 -ᵥ poly 2) := by
  rw [areaForm_vsub_shift]; exact areaForm_pos_231 hconv

private lemma areaForm_pos_341 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 3 -ᵥ poly 2) (poly 0 -ᵥ poly 2) := by
  rw [areaForm_vsub_shift]; exact areaForm_pos_134 hconv

private lemma areaForm_pos_342 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 3 -ᵥ poly 2) (poly 1 -ᵥ poly 2) := by
  rw [areaForm_vsub_shift]; exact areaForm_pos_234 hconv

private lemma areaForm_pos_412 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 0 -ᵥ poly 3) (poly 1 -ᵥ poly 3) := by
  rw [areaForm_vsub_shift]; exact areaForm_pos_241 hconv

private lemma areaForm_pos_423 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 1 -ᵥ poly 3) (poly 2 -ᵥ poly 3) := by
  rw [areaForm_vsub_shift]; exact areaForm_pos_342 hconv

private lemma areaForm_pos_413 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 0 -ᵥ poly 3) (poly 2 -ᵥ poly 3) := by
  rw [areaForm_vsub_shift]; exact areaForm_pos_341 hconv

/-! #### Sub-Triangle Area-Sine Formulas (`main.tex:196, 263`) -/

theorem two_mul_area123_alpha1 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area123 o poly = sideB poly * sideC poly * Real.sin (angleAlpha1 poly) := by
  rw [area123_eq_areaForm, areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_123 hconv).le]
  rw [sideB_def, sideC_def, angleAlpha1]; ring

theorem two_mul_area123_alpha4 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area123 o poly = sideA poly * sideB poly * Real.sin (angleAlpha4 poly) := by
  rw [area123_eq_areaForm, ← areaForm_vsub_shift, ← areaForm_vsub_shift,
    areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_312 hconv).le]
  rw [sideA_def, sideB_def, angleAlpha4, dist_comm (poly 2) (poly 0),
    dist_comm (poly 2) (poly 1)]; ring

theorem two_mul_area123_gamma2 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area123 o poly = sideA poly * sideC poly * Real.sin (angleGamma2 poly) := by
  rw [area123_eq_areaForm, ← areaForm_vsub_shift,
    areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_231 hconv).le]
  rw [sideA_def, sideC_def, angleGamma2, dist_comm (poly 1) (poly 0)]; ring

theorem two_mul_area124_beta2 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area124 o poly = sideC poly * sideE poly * Real.sin (angleBeta2 poly) := by
  rw [area124_eq_areaForm, ← areaForm_vsub_shift,
    areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_241 hconv).le]
  rw [sideC_def, sideE_def, angleBeta2, dist_comm (poly 1) (poly 3),
    dist_comm (poly 1) (poly 0)]; ring

theorem two_mul_area124_beta3 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area124 o poly = sideD poly * sideE poly * Real.sin (angleBeta3 poly) := by
  rw [area124_eq_areaForm, ← areaForm_vsub_shift, ← areaForm_vsub_shift,
    areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_412 hconv).le]
  rw [sideD_def, sideE_def, angleBeta3,
    InnerProductGeometry.angle_comm (poly 0 -ᵥ poly 3) (poly 1 -ᵥ poly 3)]; ring

theorem two_mul_area124_gamma1 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area124 o poly = sideC poly * sideD poly * Real.sin (angleGamma1 poly) := by
  rw [area124_eq_areaForm, areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_124 hconv).le]
  rw [sideC_def, sideD_def, angleGamma1, dist_comm (poly 0) (poly 3)]; ring

theorem two_mul_area134_alpha3 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area134 o poly = sideB poly * sideF poly * Real.sin (angleAlpha3 poly) := by
  rw [area134_eq_areaForm, ← areaForm_vsub_shift,
    areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_341 hconv).le]
  rw [sideB_def, sideF_def, angleAlpha3, dist_comm (poly 2) (poly 3),
    dist_comm (poly 2) (poly 0)]; ring

theorem two_mul_area134_beta1 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area134 o poly = sideB poly * sideD poly * Real.sin (angleBeta1 poly) := by
  rw [area134_eq_areaForm, areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_134 hconv).le]
  rw [sideB_def, sideD_def, angleBeta1, dist_comm (poly 0) (poly 3)]; ring

theorem two_mul_area134_gamma4 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area134 o poly = sideD poly * sideF poly * Real.sin (angleGamma4 poly) := by
  rw [area134_eq_areaForm, ← areaForm_vsub_shift, ← areaForm_vsub_shift,
    areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_413 hconv).le]
  rw [sideD_def, sideF_def, angleGamma4,
    InnerProductGeometry.angle_comm (poly 0 -ᵥ poly 3) (poly 2 -ᵥ poly 3)]; ring

theorem two_mul_area234_beta4 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area234 o poly = sideE poly * sideF poly * Real.sin (angleBeta4 poly) := by
  rw [area234_eq_areaForm, ← areaForm_vsub_shift, ← areaForm_vsub_shift,
    areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_423 hconv).le]
  rw [sideE_def, sideF_def, angleBeta4,
    InnerProductGeometry.angle_comm (poly 1 -ᵥ poly 3) (poly 2 -ᵥ poly 3)]; ring

theorem two_mul_area234_alpha2 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area234 o poly = sideA poly * sideE poly * Real.sin (angleAlpha2 poly) := by
  rw [area234_eq_areaForm, areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_234 hconv).le]
  rw [sideA_def, sideE_def, angleAlpha2, dist_comm (poly 1) (poly 3)]; ring

theorem two_mul_area234_gamma3 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    2 * area234 o poly = sideA poly * sideF poly * Real.sin (angleGamma3 poly) := by
  rw [area234_eq_areaForm, ← areaForm_vsub_shift,
    areaForm_vsub_eq_dist_mul_sin o (areaForm_pos_342 hconv).le]
  rw [sideA_def, sideF_def, angleGamma3, dist_comm (poly 2) (poly 3),
    dist_comm (poly 2) (poly 1)]; ring

/-! #### Angle Range Bounds and Linear Angle Relations -/

theorem angleAlpha1_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleAlpha1 poly ∧ angleAlpha1 poly < π :=
  angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_123 hconv)

theorem angleBeta1_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleBeta1 poly ∧ angleBeta1 poly < π :=
  angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_134 hconv)

theorem angleGamma1_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleGamma1 poly ∧ angleGamma1 poly < π :=
  angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_124 hconv)

theorem angleBeta2_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleBeta2 poly ∧ angleBeta2 poly < π :=
  angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_241 hconv)

theorem angleAlpha2_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleAlpha2 poly ∧ angleAlpha2 poly < π :=
  angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_234 hconv)

theorem angleGamma2_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleGamma2 poly ∧ angleGamma2 poly < π :=
  angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_231 hconv)

theorem angleAlpha4_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleAlpha4 poly ∧ angleAlpha4 poly < π :=
  angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_312 hconv)

theorem angleAlpha3_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleAlpha3 poly ∧ angleAlpha3 poly < π :=
  angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_341 hconv)

theorem angleGamma3_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleGamma3 poly ∧ angleGamma3 poly < π :=
  angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_342 hconv)

theorem angleBeta3_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleBeta3 poly ∧ angleBeta3 poly < π := by
  rw [angleBeta3, InnerProductGeometry.angle_comm]
  exact angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_412 hconv)

theorem angleBeta4_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleBeta4 poly ∧ angleBeta4 poly < π := by
  rw [angleBeta4, InnerProductGeometry.angle_comm]
  exact angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_423 hconv)

theorem angleGamma4_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleGamma4 poly ∧ angleGamma4 poly < π := by
  rw [angleGamma4, InnerProductGeometry.angle_comm]
  exact angle_mem_Ioo_of_areaForm_pos o (areaForm_pos_413 hconv)

theorem angleAlpha1_add_angleBeta1 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha1 poly + angleBeta1 poly = angleGamma1 poly :=
  angle_add_angle_of_areaForm_pos o (areaForm_pos_123 hconv) (areaForm_pos_134 hconv)
    (areaForm_pos_124 hconv)

theorem angleAlpha2_add_angleBeta2 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha2 poly + angleBeta2 poly = angleGamma2 poly :=
  angle_add_angle_of_areaForm_pos o (areaForm_pos_234 hconv) (areaForm_pos_241 hconv)
    (areaForm_pos_231 hconv)

theorem angleAlpha3_add_angleAlpha4 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha3 poly + angleAlpha4 poly = angleGamma3 poly :=
  angle_add_angle_of_areaForm_pos o (areaForm_pos_341 hconv) (areaForm_pos_312 hconv)
    (areaForm_pos_342 hconv)

theorem angleBeta3_add_angleBeta4 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleBeta3 poly + angleBeta4 poly = angleGamma4 poly := by
  have h1 : angleBeta3 poly =
      InnerProductGeometry.angle (poly 0 -ᵥ poly 3) (poly 1 -ᵥ poly 3) := by
    rw [angleBeta3, InnerProductGeometry.angle_comm]
  have h2 : angleBeta4 poly =
      InnerProductGeometry.angle (poly 1 -ᵥ poly 3) (poly 2 -ᵥ poly 3) := by
    rw [angleBeta4, InnerProductGeometry.angle_comm]
  have h3 : angleGamma4 poly =
      InnerProductGeometry.angle (poly 0 -ᵥ poly 3) (poly 2 -ᵥ poly 3) := by
    rw [angleGamma4, InnerProductGeometry.angle_comm]
  rw [h1, h2, h3]
  exact @angle_add_angle_of_areaForm_pos E _ _ _ o
    (poly 0 -ᵥ poly 3) (poly 1 -ᵥ poly 3) (poly 2 -ᵥ poly 3)
    (areaForm_pos_412 hconv) (areaForm_pos_423 hconv) (areaForm_pos_413 hconv)

private lemma triangle_angle_sum_of_areaForm_pos (o : Orientation ℝ E (Fin 2)) {p q r : P}
    (hpos : 0 < o.areaForm (q -ᵥ p) (r -ᵥ p)) :
    InnerProductGeometry.angle (q -ᵥ p) (r -ᵥ p) +
      InnerProductGeometry.angle (r -ᵥ q) (p -ᵥ q) +
      InnerProductGeometry.angle (p -ᵥ r) (q -ᵥ r) = π := by
  have hpos_q : 0 < o.areaForm (r -ᵥ q) (p -ᵥ q) := by
    rw [areaForm_vsub_shift]; exact hpos
  have hpos_r : 0 < o.areaForm (p -ᵥ r) (q -ᵥ r) := by
    rw [areaForm_vsub_shift]; exact hpos_q
  have hpq : q -ᵥ p ≠ 0 := fun h ↦ by simp [h] at hpos
  have hpr : r -ᵥ p ≠ 0 := fun h ↦ by simp [h] at hpos
  have hqr : r -ᵥ q ≠ 0 := fun h ↦ by simp [h] at hpos_q
  have hqp : p -ᵥ q ≠ 0 := fun h ↦ by simp [h] at hpos_q
  have hrp : p -ᵥ r ≠ 0 := fun h ↦ by simp [h] at hpos_r
  have hrq : q -ᵥ r ≠ 0 := fun h ↦ by simp [h] at hpos_r
  have h1 := oangle_eq_coe_angle_of_areaForm_pos o hpos
  have h2 := oangle_eq_coe_angle_of_areaForm_pos o hpos_q
  have h3 := oangle_eq_coe_angle_of_areaForm_pos o hpos_r
  have hsum_ang :
      ((InnerProductGeometry.angle (q -ᵥ p) (r -ᵥ p) +
        InnerProductGeometry.angle (r -ᵥ q) (p -ᵥ q) +
        InnerProductGeometry.angle (p -ᵥ r) (q -ᵥ r) : ℝ) : Real.Angle) =
        (π : Real.Angle) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_add, ← h1, ← h2, ← h3,
      show r -ᵥ q = -(q -ᵥ r) from (neg_vsub_eq_vsub_rev _ _).symm,
      show p -ᵥ q = -(q -ᵥ p) from (neg_vsub_eq_vsub_rev _ _).symm,
      o.oangle_neg_neg,
      show p -ᵥ r = -(r -ᵥ p) from (neg_vsub_eq_vsub_rev _ _).symm,
      o.oangle_neg_left hpr hrq]
    have h4 : o.oangle (r -ᵥ p) (q -ᵥ r) + o.oangle (q -ᵥ r) (q -ᵥ p) =
        o.oangle (r -ᵥ p) (q -ᵥ p) := o.oangle_add hpr hrq hpq
    have h5 : o.oangle (q -ᵥ p) (r -ᵥ p) + o.oangle (r -ᵥ p) (q -ᵥ p) = 0 := by
      rw [o.oangle_add hpq hpr hpq, o.oangle_self (q -ᵥ p)]
    calc
      o.oangle (q -ᵥ p) (r -ᵥ p) + o.oangle (q -ᵥ r) (q -ᵥ p) +
          (o.oangle (r -ᵥ p) (q -ᵥ r) + ↑π) =
        (o.oangle (q -ᵥ p) (r -ᵥ p) +
          (o.oangle (r -ᵥ p) (q -ᵥ r) + o.oangle (q -ᵥ r) (q -ᵥ p))) + ↑π := by abel
      _ = (o.oangle (q -ᵥ p) (r -ᵥ p) + o.oangle (r -ᵥ p) (q -ᵥ p)) + ↑π := by rw [h4]
      _ = ↑π := by rw [h5, zero_add]
  have h1_bounds := angle_mem_Ioo_of_areaForm_pos o hpos
  have h2_bounds := angle_mem_Ioo_of_areaForm_pos o hpos_q
  have h3_bounds := angle_mem_Ioo_of_areaForm_pos o hpos_r
  set S : ℝ := InnerProductGeometry.angle (q -ᵥ p) (r -ᵥ p) +
    InnerProductGeometry.angle (r -ᵥ q) (p -ᵥ q) +
    InnerProductGeometry.angle (p -ᵥ r) (q -ᵥ r)
  rcases lt_trichotomy S π with hlt | heq | hgt
  · have htr := congrArg Real.Angle.toReal hsum_ang
    rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], hlt.le⟩,
      Real.Angle.toReal_pi] at htr
    linarith
  · exact heq
  · exfalso
    have htr := congrArg Real.Angle.toReal hsum_ang
    have hcoe : (S : Real.Angle) = ((S - 2 * π : ℝ) : Real.Angle) := by
      conv_lhs => rw [show S = (S - 2 * π) + 2 * π by ring]
      rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
    rw [hcoe, Real.Angle.toReal_coe_eq_self_iff.mpr
        ⟨by linarith [Real.pi_pos, hgt],
         by linarith [h1_bounds.2, h2_bounds.2, h3_bounds.2]⟩,
      Real.Angle.toReal_pi] at htr
    linarith

theorem triangle123_angle_sum {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha1 poly + angleGamma2 poly + angleAlpha4 poly = π :=
  triangle_angle_sum_of_areaForm_pos o (areaForm_pos_123 hconv)

theorem triangle124_angle_sum {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleGamma1 poly + angleBeta2 poly + angleBeta3 poly = π := by
  have h := triangle_angle_sum_of_areaForm_pos o (areaForm_pos_124 hconv)
  rwa [InnerProductGeometry.angle_comm (poly 0 -ᵥ poly 3) (poly 1 -ᵥ poly 3)] at h

theorem triangle134_angle_sum {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleBeta1 poly + angleAlpha3 poly + angleGamma4 poly = π := by
  have h := triangle_angle_sum_of_areaForm_pos o (areaForm_pos_134 hconv)
  rwa [InnerProductGeometry.angle_comm (poly 0 -ᵥ poly 3) (poly 2 -ᵥ poly 3)] at h

theorem triangle234_angle_sum {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha2 poly + angleGamma3 poly + angleBeta4 poly = π := by
  have h := triangle_angle_sum_of_areaForm_pos o (areaForm_pos_234 hconv)
  rwa [InnerProductGeometry.angle_comm (poly 1 -ᵥ poly 3) (poly 2 -ᵥ poly 3)] at h

/-- Sum of the four interior vertex angles of a strictly convex quadrilateral equals $2\pi$. -/
theorem sum_angleGamma_eq_two_pi {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleGamma1 poly + angleGamma2 poly + angleGamma3 poly + angleGamma4 poly = 2 * π := by
  linarith [angleAlpha1_add_angleBeta1 hconv, angleAlpha3_add_angleAlpha4 hconv,
    triangle123_angle_sum hconv, triangle134_angle_sum hconv]

private lemma areaForm_diag_pos {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < o.areaForm (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 1) := by
  have h := hconv.signedArea_pos
  rw [poly.signedArea_four_eq_diag o] at h
  linarith

theorem angleW_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleW poly ∧ angleW poly < π :=
  angle_mem_Ioo_of_areaForm_pos o (areaForm_diag_pos hconv)

omit [Fact (finrank ℝ E = 2)] in
theorem angleW_add_angleWPrime (poly : Polygon P 4) :
    angleW poly + angleWPrime poly = π := by
  rw [angleWPrime_def]; ring

theorem angleWPrime_mem_Ioo {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    0 < angleWPrime poly ∧ angleWPrime poly < π := by
  obtain ⟨h1, h2⟩ := angleW_mem_Ioo hconv
  rw [angleWPrime_def]; constructor <;> linarith

/-- Diagonal angle identity $\alpha_1 + \beta_2 = W'$. -/
theorem angleAlpha1_add_angleBeta2 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha1 poly + angleBeta2 poly = angleWPrime poly := by
  have hu02 : poly 2 -ᵥ poly 0 ≠ 0 := vsub_ne_zero.mpr (hconv.injective.ne (by decide))
  have hu01 : poly 1 -ᵥ poly 0 ≠ 0 := vsub_ne_zero.mpr (hconv.injective.ne (by decide))
  have hu13 : poly 3 -ᵥ poly 1 ≠ 0 := vsub_ne_zero.mpr (hconv.injective.ne (by decide))
  have hu10 : poly 0 -ᵥ poly 1 ≠ 0 := vsub_ne_zero.mpr (hconv.injective.ne (by decide))
  have ho_w : o.oangle (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 1) = (angleW poly : Real.Angle) :=
    oangle_eq_coe_angle_of_areaForm_pos o (areaForm_diag_pos hconv)
  have ho_a1 : o.oangle (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0) = (angleAlpha1 poly : Real.Angle) :=
    oangle_eq_coe_angle_of_areaForm_pos o (areaForm_pos_123 hconv)
  have ho_b2 : o.oangle (poly 3 -ᵥ poly 1) (poly 0 -ᵥ poly 1) = (angleBeta2 poly : Real.Angle) :=
    oangle_eq_coe_angle_of_areaForm_pos o (areaForm_pos_241 hconv)
  have h1 : o.oangle (poly 2 -ᵥ poly 0) (poly 1 -ᵥ poly 0) = -(angleAlpha1 poly : Real.Angle) := by
    rw [o.oangle_rev, ho_a1]
  have h2 : o.oangle (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 1) =
      (π : Real.Angle) - (angleBeta2 poly : Real.Angle) := by
    rw [show poly 1 -ᵥ poly 0 = -(poly 0 -ᵥ poly 1) from (neg_vsub_eq_vsub_rev _ _).symm,
      o.oangle_neg_left hu10 hu13, ← ho_b2, o.oangle_rev (poly 3 -ᵥ poly 1) (poly 0 -ᵥ poly 1)]
    abel
  have hcomb : (angleW poly : Real.Angle) =
      ((π - (angleAlpha1 poly + angleBeta2 poly) : ℝ) : Real.Angle) := by
    rw [← ho_w, ← o.oangle_add hu02 hu01 hu13, h1, h2, Real.Angle.coe_sub, Real.Angle.coe_add]
    abel
  have htoReal := congrArg Real.Angle.toReal hcomb
  have hlo : 0 < π - (angleAlpha1 poly + angleBeta2 poly) := by
    linarith [triangle123_angle_sum hconv, angleAlpha2_add_angleBeta2 hconv,
      (angleAlpha2_mem_Ioo hconv).1, (angleAlpha4_mem_Ioo hconv).1]
  have hhi : π - (angleAlpha1 poly + angleBeta2 poly) ≤ π := by
    linarith [(angleAlpha1_mem_Ioo hconv).1, (angleBeta2_mem_Ioo hconv).1]
  rw [Real.Angle.toReal_coe_eq_self_iff.mpr
      ⟨by linarith [(angleW_mem_Ioo hconv).1, Real.pi_pos], (angleW_mem_Ioo hconv).2.le⟩,
    Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], hhi⟩] at htoReal
  rw [angleWPrime_def]; linarith

/-- Diagonal angle identity $\alpha_3 + \beta_4 = W'$. -/
theorem angleAlpha3_add_angleBeta4 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha3 poly + angleBeta4 poly = angleWPrime poly := by
  linarith [angleAlpha1_add_angleBeta2 hconv, angleAlpha1_add_angleBeta1 hconv,
    angleAlpha2_add_angleBeta2 hconv, angleAlpha3_add_angleAlpha4 hconv,
    angleBeta3_add_angleBeta4 hconv, triangle123_angle_sum hconv, triangle124_angle_sum hconv,
    sum_angleGamma_eq_two_pi hconv]

/-- Diagonal angle identity $\alpha_2 + \alpha_4 = W$. -/
theorem angleAlpha2_add_angleAlpha4 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha2 poly + angleAlpha4 poly = angleW poly := by
  linarith [angleAlpha1_add_angleBeta2 hconv, angleAlpha2_add_angleBeta2 hconv,
    triangle123_angle_sum hconv, angleW_add_angleWPrime poly]

/-- Diagonal angle identity $\beta_1 + \beta_3 = W$. -/
theorem angleBeta1_add_angleBeta3 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleBeta1 poly + angleBeta3 poly = angleW poly := by
  linarith [angleAlpha1_add_angleBeta2 hconv, angleAlpha1_add_angleBeta1 hconv,
    triangle124_angle_sum hconv, angleW_add_angleWPrime poly]

theorem angleAlpha3_sub_angleBeta2 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha3 poly - angleBeta2 poly = angleAlpha1 poly - angleBeta4 poly := by
  linarith [angleAlpha1_add_angleBeta2 hconv, angleAlpha3_add_angleBeta4 hconv]

theorem angleAlpha3_sub_angleAlpha1 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha3 poly - angleAlpha1 poly = -angleY poly := by
  rw [angleY_def]
  linarith [angleAlpha1_add_angleBeta2 hconv, angleAlpha2_add_angleBeta2 hconv,
    angleAlpha3_add_angleAlpha4 hconv, angleAlpha2_add_angleAlpha4 hconv,
    angleW_add_angleWPrime poly]

theorem angleBeta2_sub_angleBeta4 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleBeta2 poly - angleBeta4 poly = -angleY poly := by
  linarith [angleAlpha3_sub_angleBeta2 hconv, angleAlpha3_sub_angleAlpha1 hconv]

theorem angleAlpha1_add_angleBeta4 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha1 poly + angleBeta4 poly = angleWPrime poly + angleY poly := by
  linarith [angleAlpha1_add_angleBeta2 hconv, angleBeta2_sub_angleBeta4 hconv]

theorem angleAlpha3_add_angleBeta2 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha3 poly + angleBeta2 poly = angleWPrime poly - angleY poly := by
  linarith [angleAlpha3_add_angleBeta4 hconv, angleBeta2_sub_angleBeta4 hconv]

theorem angleAlpha2_add_angleBeta1 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha2 poly + angleBeta1 poly = angleW poly + angleX poly := by
  rw [angleX_def]
  linarith [angleAlpha2_add_angleAlpha4 hconv, angleBeta1_add_angleBeta3 hconv,
    angleAlpha3_add_angleAlpha4 hconv, angleBeta3_add_angleBeta4 hconv,
    angleAlpha3_add_angleBeta4 hconv, angleW_add_angleWPrime poly]

theorem angleAlpha4_add_angleBeta3 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha4 poly + angleBeta3 poly = angleW poly - angleX poly := by
  linarith [angleAlpha2_add_angleBeta1 hconv, angleAlpha2_add_angleAlpha4 hconv,
    angleBeta1_add_angleBeta3 hconv]

theorem angleGamma1_sub_angleGamma3 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleGamma1 poly - angleGamma3 poly = angleX poly + angleY poly := by
  rw [angleX_def, angleY_def]
  linarith [sum_angleGamma_eq_two_pi hconv]

omit [Fact (finrank ℝ E = 2)] in
theorem angleGamma2_sub_angleGamma4 (poly : Polygon P 4) :
    angleGamma2 poly - angleGamma4 poly = angleX poly - angleY poly := by
  rw [angleX_def, angleY_def]; ring

theorem angleBeta1_sub_angleAlpha4 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleBeta1 poly - angleAlpha4 poly = angleX poly := by
  rw [angleX_def]
  linarith [angleAlpha3_add_angleAlpha4 hconv, triangle134_angle_sum hconv]

theorem angleAlpha2_sub_angleBeta3 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha2 poly - angleBeta3 poly = angleX poly := by
  linarith [angleBeta1_sub_angleAlpha4 hconv, angleAlpha2_add_angleAlpha4 hconv,
    angleBeta1_add_angleBeta3 hconv]

theorem angleAlpha4_sub_angleBeta3 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    angleAlpha4 poly - angleBeta3 poly = angleBeta1 poly - angleAlpha2 poly := by
  linarith [angleAlpha2_add_angleAlpha4 hconv, angleBeta1_add_angleBeta3 hconv]

theorem angle_sum_eq_pi_for_P2 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    (angleBeta4 poly - angleAlpha1 poly) + (angleAlpha2 poly - angleBeta1 poly) +
      (angleGamma3 poly + angleGamma1 poly) = π := by
  linarith [angleAlpha1_add_angleBeta1 hconv, angleAlpha3_add_angleAlpha4 hconv,
    angleAlpha3_add_angleBeta4 hconv, angleAlpha2_add_angleAlpha4 hconv,
    angleW_add_angleWPrime poly]

/-! #### Area-Difference and Diagonal-Area Identities (`main.tex:191, 224, 239`) -/

omit [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] in
private lemma norm_vsub_symm (p q : P) : ‖p -ᵥ q‖ = ‖q -ᵥ p‖ := by
  rw [← neg_vsub_eq_vsub_rev q p, norm_neg]

/-- Opposite-side area-difference identity $A_{134} - A_{124} = \frac{1}{2} a d \sin X$. -/
theorem area134_sub_area124 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    area134 o poly - area124 o poly =
      2⁻¹ * sideA poly * sideD poly * Real.sin (angleX poly) := by
  have hu21 : poly 1 -ᵥ poly 2 ≠ 0 := vsub_ne_zero.mpr (hconv.injective.ne (by decide))
  have hu20 : poly 0 -ᵥ poly 2 ≠ 0 := vsub_ne_zero.mpr (hconv.injective.ne (by decide))
  have hu30 : poly 0 -ᵥ poly 3 ≠ 0 := vsub_ne_zero.mpr (hconv.injective.ne (by decide))
  have ho_a4 : o.oangle (poly 0 -ᵥ poly 2) (poly 1 -ᵥ poly 2) = (angleAlpha4 poly : Real.Angle) :=
    oangle_eq_coe_angle_of_areaForm_pos o (areaForm_pos_312 hconv)
  have ho_b1 : o.oangle (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 0) = (angleBeta1 poly : Real.Angle) :=
    oangle_eq_coe_angle_of_areaForm_pos o (areaForm_pos_134 hconv)
  have h1 : o.oangle (poly 1 -ᵥ poly 2) (poly 0 -ᵥ poly 2) = -(angleAlpha4 poly : Real.Angle) := by
    rw [o.oangle_rev, ho_a4]
  have h2 : o.oangle (poly 0 -ᵥ poly 2) (poly 0 -ᵥ poly 3) = (angleBeta1 poly : Real.Angle) := by
    rw [show poly 0 -ᵥ poly 2 = -(poly 2 -ᵥ poly 0) from (neg_vsub_eq_vsub_rev _ _).symm,
      show poly 0 -ᵥ poly 3 = -(poly 3 -ᵥ poly 0) from (neg_vsub_eq_vsub_rev _ _).symm,
      o.oangle_neg_neg, ho_b1]
  have hang : o.oangle (poly 1 -ᵥ poly 2) (poly 0 -ᵥ poly 3) = (angleX poly : Real.Angle) := by
    rw [← o.oangle_add hu21 hu20 hu30, h1, h2, ← angleBeta1_sub_angleAlpha4 hconv,
      Real.Angle.coe_sub]
    abel
  have haf : o.areaForm (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 0) -
      o.areaForm (poly 1 -ᵥ poly 0) (poly 3 -ᵥ poly 0) =
      o.areaForm (poly 1 -ᵥ poly 2) (poly 0 -ᵥ poly 3) := by
    have hv1 : poly 2 -ᵥ poly 0 - (poly 1 -ᵥ poly 0) = -(poly 1 -ᵥ poly 2) := by
      rw [vsub_sub_vsub_cancel_right, neg_vsub_eq_vsub_rev]
    have hv2 : poly 3 -ᵥ poly 0 = -(poly 0 -ᵥ poly 3) := (neg_vsub_eq_vsub_rev _ _).symm
    rw [← LinearMap.sub_apply, ← map_sub, hv1, hv2, o.areaForm_swap (poly 1 -ᵥ poly 2)]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    rw [o.areaForm_swap]
  rw [area134_eq_areaForm, area124_eq_areaForm, ← mul_sub, haf,
    o.areaForm_eq_norm_mul_norm_mul_sin_oangle, hang, Real.Angle.sin_coe,
    sideA_def, sideD_def, dist_comm (poly 1) (poly 2), dist_comm (poly 3) (poly 0),
    dist_eq_norm_vsub E, dist_eq_norm_vsub E, norm_vsub_symm (poly 2) (poly 1),
    norm_vsub_symm (poly 0) (poly 3)]
  ring

/-- Dual opposite-side area-difference identity $A_{234} - A_{134} = \frac{1}{2} c f \sin Y$. -/
theorem area234_sub_area134 {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    area234 o poly - area134 o poly =
      2⁻¹ * sideC poly * sideF poly * Real.sin (angleY poly) := by
  have hu10 : poly 0 -ᵥ poly 1 ≠ 0 := vsub_ne_zero.mpr (hconv.injective.ne (by decide))
  have hu12 : poly 2 -ᵥ poly 1 ≠ 0 := vsub_ne_zero.mpr (hconv.injective.ne (by decide))
  have hu23 : poly 3 -ᵥ poly 2 ≠ 0 := vsub_ne_zero.mpr (hconv.injective.ne (by decide))
  have hu21 : poly 1 -ᵥ poly 2 ≠ 0 := vsub_ne_zero.mpr (hconv.injective.ne (by decide))
  have ho_g2 : o.oangle (poly 2 -ᵥ poly 1) (poly 0 -ᵥ poly 1) = (angleGamma2 poly : Real.Angle) :=
    oangle_eq_coe_angle_of_areaForm_pos o (areaForm_pos_231 hconv)
  have ho_g3 : o.oangle (poly 3 -ᵥ poly 2) (poly 1 -ᵥ poly 2) = (angleGamma3 poly : Real.Angle) :=
    oangle_eq_coe_angle_of_areaForm_pos o (areaForm_pos_342 hconv)
  have h1 : o.oangle (poly 0 -ᵥ poly 1) (poly 2 -ᵥ poly 1) = -(angleGamma2 poly : Real.Angle) := by
    rw [o.oangle_rev, ho_g2]
  have h2 : o.oangle (poly 2 -ᵥ poly 1) (poly 3 -ᵥ poly 2) =
      (π : Real.Angle) - (angleGamma3 poly : Real.Angle) := by
    rw [show poly 2 -ᵥ poly 1 = -(poly 1 -ᵥ poly 2) from (neg_vsub_eq_vsub_rev _ _).symm,
      o.oangle_neg_left hu21 hu23, ← ho_g3,
      o.oangle_rev (poly 3 -ᵥ poly 2) (poly 1 -ᵥ poly 2)]
    abel
  have hang : o.oangle (poly 0 -ᵥ poly 1) (poly 3 -ᵥ poly 2) = (angleY poly : Real.Angle) := by
    rw [← o.oangle_add hu10 hu12 hu23, h1, h2, angleY_def, Real.Angle.coe_sub, Real.Angle.coe_add]
    abel
  have haf : o.areaForm (poly 2 -ᵥ poly 1) (poly 3 -ᵥ poly 1) -
      o.areaForm (poly 2 -ᵥ poly 0) (poly 3 -ᵥ poly 0) =
      o.areaForm (poly 0 -ᵥ poly 1) (poly 3 -ᵥ poly 2) := by
    have hv1 : poly 2 -ᵥ poly 0 = (poly 2 -ᵥ poly 1) - (poly 0 -ᵥ poly 1) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    have hv2 : poly 3 -ᵥ poly 0 = (poly 3 -ᵥ poly 1) - (poly 0 -ᵥ poly 1) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    have hv3 : poly 3 -ᵥ poly 2 = (poly 3 -ᵥ poly 1) - (poly 2 -ᵥ poly 1) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    rw [hv1, hv2, hv3, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      o.areaForm_apply_self, o.areaForm_swap (poly 2 -ᵥ poly 1) (poly 0 -ᵥ poly 1),
      map_sub]
    abel
  rw [area234_eq_areaForm, area134_eq_areaForm, ← mul_sub, haf,
    o.areaForm_eq_norm_mul_norm_mul_sin_oangle, hang, Real.Angle.sin_coe,
    sideC_def, sideF_def, dist_comm (poly 0) (poly 1), dist_comm (poly 3) (poly 2),
    dist_eq_norm_vsub E, dist_eq_norm_vsub E, norm_vsub_symm (poly 1) (poly 0),
    norm_vsub_symm (poly 2) (poly 3)]
  ring

/-- Quadrilateral diagonal area formula $A_{123} + A_{134} = \frac{1}{2} b e \sin W$. -/
theorem area123_add_area134_eq_sin_angleW {o : Orientation ℝ E (Fin 2)} {poly : Polygon P 4}
    (hconv : poly.IsStrictlyPosConvex o) :
    area123 o poly + area134 o poly =
      2⁻¹ * sideB poly * sideE poly * Real.sin (angleW poly) := by
  rw [area123_add_area134, poly.signedArea_four_eq_diag o,
    areaForm_eq_norm_mul_sin o (areaForm_diag_pos hconv).le,
    sideB_def, sideE_def, angleW, dist_comm (poly 0) (poly 2), dist_comm (poly 3) (poly 1),
    dist_eq_norm_vsub E, dist_eq_norm_vsub E, norm_vsub_symm (poly 1) (poly 3)]
  ring

end Angles

end Papers.arxiv_2112_11765
