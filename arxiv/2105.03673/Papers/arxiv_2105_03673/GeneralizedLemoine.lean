module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Avcı, Ömer Talip Akalın, Faruk Avcı,
   Halil Salih Orhan, "Generalization of Apollonius Circle", arXiv:2105.03673,
   https://arxiv.org/abs/2105.03673. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_03673.GeneralizedApolloniusCircle
public import Papers.arxiv_2105_03673.Preliminaries
public import Mathlib.Analysis.Normed.Affine.Simplex

import PaperLib.Geometry.Euclidean.BarycentricLine

/-!
# Generalized Lemoine Collinearity and Point-Sphere Specialization

Coordinate-free formalization under standard Lean axioms of the zero-radius point-sphere bridge,
Theorem 2.4, and Corollary 2.3 of Ömer Avcı, Ömer Talip Akalın, Faruk Avcı, and Halil Salih Orhan,
*Generalization of Apollonius Circle* (`arXiv:2105.03673v1`):

* **Section 1 — Zero-radius point-sphere specialization**: `genApolloniusCenter_point_spheres`,
  `genApolloniusRadius_point_spheres`, `genApolloniusCircle_point_spheres`, and
  `genApolloniusLocus_point_spheres` recover `apolloniusCenterPt`, `apolloniusRadiusPt`, and
  `apolloniusCirclePt` on zero-radius spheres $\langle B, 0 \rangle$ and $\langle C, 0 \rangle$.
* **Section 2 — Generalized Lemoine collinearity (Theorem 2.4)**: cyclic polynomials
  `genLemoineLHS` and `genLemoineRHS` (`Fin 3` sum forms `genLemoineLHS_eq_fin_sum`,
  `genLemoineRHS_eq_fin_sum`, cyclic invariance `genLemoineLHS_rot`, `genLemoineRHS_rot`), exact
  polynomial identity `power_prod_sub_eq_genLemoine`, and collinearity equivalences
  `collinear_genApolloniusCenters_iff_power_prod`,
  `collinear_genApolloniusCenters_iff_power_ratio_prod`, and `collinear_genApolloniusCenters_iff`.
* **Section 3 — Equilateral and equal-radius specializations (Corollary 2.3)**:
  `genLemoine_eq_zero_of_equilateral`, `genLemoine_eq_zero_of_radii_sq_eq`,
  `collinear_genApolloniusCenters_of_equilateral`, `collinear_genApolloniusCenters_of_radii_eq`,
  `collinear_genApolloniusCenters_of_equilateral_or_radii_eq`,
  `collinear_genApolloniusCenters_of_equilateral_of_radii_sq_ne`, and
  `collinear_genApolloniusCenters_of_isScalene_of_radii_eq`.

## Main declarations

* `Papers.arxiv_2105_03673.genApolloniusCenter_point_spheres`,
  `Papers.arxiv_2105_03673.genApolloniusRadius_point_spheres`,
  `Papers.arxiv_2105_03673.genApolloniusCircle_point_spheres`.
* `Papers.arxiv_2105_03673.genLemoineLHS`, `Papers.arxiv_2105_03673.genLemoineRHS`,
  `Papers.arxiv_2105_03673.power_prod_sub_eq_genLemoine`,
  `Papers.arxiv_2105_03673.collinear_genApolloniusCenters_iff`,
  `Papers.arxiv_2105_03673.collinear_genApolloniusCenters_of_equilateral_or_radii_eq`,
  `Papers.arxiv_2105_03673.collinear_genApolloniusCenters_of_isScalene_of_radii_eq`.

## Source correspondence

* `Apollonius.tex`, `\section{Results }`, lines 396–434:
  - Zero-radius bridge (Definition 2.1 to `` / ``):
    `genApolloniusCenter_point_spheres`, `genApolloniusRadius_point_spheres`,
    `genApolloniusCircle_point_spheres`, `genApolloniusLocus_point_spheres`.
  - Theorem 2.4 (``, ``, ``, lines 396–423): `genLemoineLHS`,
    `genLemoineRHS`, `genLemoineLHS_eq_fin_sum`, `genLemoineRHS_eq_fin_sum`,
    `power_prod_sub_eq_genLemoine`, `collinear_genApolloniusCenters_iff_power_prod`,
    `collinear_genApolloniusCenters_iff_power_ratio_prod`, `collinear_genApolloniusCenters_iff`.
  - Corollary 2.3 (lines 425–434): `collinear_genApolloniusCenters_of_equilateral`,
    `collinear_genApolloniusCenters_of_radii_eq`,
    `collinear_genApolloniusCenters_of_equilateral_or_radii_eq`,
    `collinear_genApolloniusCenters_of_equilateral_of_radii_sq_ne`,
    `collinear_genApolloniusCenters_of_isScalene_of_radii_eq`.

## Source notes

* Theorem 2.4 (``, lines 396–402, `arXiv:2105.03673v1`) omits non-collinearity of
  $(O_1, O_2, O_3)$ and non-equality of cross-powers
  $P_{\Gamma_{i+1}}(O_i) \ne P_{\Gamma_{i+2}}(O_i)$. See `Papers/arxiv_2105_03673/README.md`
  `## Formalization Notes` and the planar counterexamples
  `exists_collinear_centers_genLemoine_ne` and `exists_equilateral_equal_radii_not_collinear_junk`
  in `Papers/arxiv_2105_03673/GeneralizedLemoineWitnesses.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_03673

open Real EuclideanGeometry
open scoped Affine EuclideanGeometry RealInnerProductSpace

/-! ### 1. Zero-Radius Point-Sphere Specialization Bridge -/

section PointSphereBridge

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem power_point_sphere (B X : P) :
    (⟨B, 0⟩ : Sphere P).power X = dist X B ^ 2 := by
  change dist X B ^ 2 - (0 : ℝ) ^ 2 = dist X B ^ 2
  ring

private theorem power_point_spheres_ne_iff (A B C : P) :
    (⟨B, 0⟩ : Sphere P).power A ≠ (⟨C, 0⟩ : Sphere P).power A ↔
      A ∉ AffineSubspace.perpBisector B C := by
  rw [power_point_sphere, power_point_sphere, AffineSubspace.mem_perpBisector_iff_dist_eq]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).not

/-- Specializing `genApolloniusCenter A Γ₁ Γ₂` to zero-radius spheres `⟨B, 0⟩` and `⟨C, 0⟩` when
`A ≠ C` and `A ∉ AffineSubspace.perpBisector B C` recovers `apolloniusCenterPt A B C`. -/
theorem genApolloniusCenter_point_spheres {A B C : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) :
    genApolloniusCenter (V := V) A ⟨B, 0⟩ ⟨C, 0⟩ = apolloniusCenterPt A B C := by
  rw [genApolloniusCenter_def, apolloniusCenterPt_vsub_eq hAC hperp,
    power_point_sphere, power_point_sphere]

/-- Specializing `genApolloniusRadius A Γ₁ Γ₂` to zero-radius spheres `⟨B, 0⟩` and `⟨C, 0⟩` when
`A ≠ C` and `A ∉ AffineSubspace.perpBisector B C` recovers `apolloniusRadiusPt A B C`. -/
theorem genApolloniusRadius_point_spheres {A B C : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) :
    genApolloniusRadius A ⟨B, 0⟩ ⟨C, 0⟩ = apolloniusRadiusPt A B C := by
  rw [genApolloniusRadius_def, genApolloniusSqRadius_def, apolloniusRadiusPt_eq hAC hperp,
    power_point_sphere, power_point_sphere]
  have hsq : (dist A B ^ 2 * (0 : ℝ) ^ 2 - dist A C ^ 2 * 0 ^ 2) /
      (dist A B ^ 2 - dist A C ^ 2) +
      dist A B ^ 2 * dist A C ^ 2 / (dist A B ^ 2 - dist A C ^ 2) ^ 2 * dist B C ^ 2 =
      (dist A B * dist A C * dist B C / |dist A B ^ 2 - dist A C ^ 2|) ^ 2 := by
    rw [div_pow, sq_abs]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Specializing `genApolloniusCircle A Γ₁ Γ₂` to zero-radius spheres `⟨B, 0⟩` and `⟨C, 0⟩` when
`A ≠ C` and `A ∉ AffineSubspace.perpBisector B C` recovers `apolloniusCirclePt A B C`. -/
theorem genApolloniusCircle_point_spheres {A B C : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) :
    genApolloniusCircle (V := V) A ⟨B, 0⟩ ⟨C, 0⟩ = apolloniusCirclePt A B C := by
  rw [genApolloniusCircle_def, apolloniusCirclePt_def, genApolloniusCenter_point_spheres hAC hperp,
    genApolloniusRadius_point_spheres hAC hperp]

/-- Specializing `genApolloniusLocus A Γ₁ Γ₂` to zero-radius spheres `⟨B, 0⟩` and `⟨C, 0⟩` when
`A ≠ C` and `A ∉ AffineSubspace.perpBisector B C` recovers the carrier of
`apolloniusCirclePt A B C`. -/
theorem genApolloniusLocus_point_spheres {A B C : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) :
    genApolloniusLocus A ⟨B, 0⟩ ⟨C, 0⟩ = (apolloniusCirclePt A B C : Set P) := by
  have hp : (⟨B, 0⟩ : Sphere P).power A ≠ (⟨C, 0⟩ : Sphere P).power A :=
    (power_point_spheres_ne_iff A B C).mpr hperp
  rw [← coe_genApolloniusCircle_eq_locus (V := V) hp,
    genApolloniusCircle_point_spheres (V := V) hAC hperp]

end PointSphereBridge

/-! ### 2. Generalized Lemoine Collinearity Criterion -/

section GeneralizedLemoine

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Left-hand cyclic polynomial sum
$\sum_{i=1}^3 |O_i O_{i+1}|^2 |O_i O_{i+2}|^2 (r_{i+1}^2 - r_{i+2}^2)$
in the generalized Lemoine collinearity criterion for three spheres $\Gamma_1, \Gamma_2, \Gamma_3$.
-/
def genLemoineLHS (Γ₁ Γ₂ Γ₃ : Sphere P) : ℝ :=
  dist Γ₁.center Γ₂.center ^ 2 * dist Γ₁.center Γ₃.center ^ 2 *
      (Γ₂.radius ^ 2 - Γ₃.radius ^ 2) +
    dist Γ₂.center Γ₃.center ^ 2 * dist Γ₂.center Γ₁.center ^ 2 *
      (Γ₃.radius ^ 2 - Γ₁.radius ^ 2) +
    dist Γ₃.center Γ₁.center ^ 2 * dist Γ₃.center Γ₂.center ^ 2 *
      (Γ₁.radius ^ 2 - Γ₂.radius ^ 2)

/-- Definitional unfolding of `genLemoineLHS`. -/
theorem genLemoineLHS_def (Γ₁ Γ₂ Γ₃ : Sphere P) :
    genLemoineLHS Γ₁ Γ₂ Γ₃ =
      dist Γ₁.center Γ₂.center ^ 2 * dist Γ₁.center Γ₃.center ^ 2 *
          (Γ₂.radius ^ 2 - Γ₃.radius ^ 2) +
        dist Γ₂.center Γ₃.center ^ 2 * dist Γ₂.center Γ₁.center ^ 2 *
          (Γ₃.radius ^ 2 - Γ₁.radius ^ 2) +
        dist Γ₃.center Γ₁.center ^ 2 * dist Γ₃.center Γ₂.center ^ 2 *
          (Γ₁.radius ^ 2 - Γ₂.radius ^ 2) := by rfl

/-- Right-hand cyclic polynomial sum
$\sum_{i=1}^3 r_{i+1}^2 r_{i+2}^2 (|O_i O_{i+1}|^2 - |O_i O_{i+2}|^2)$
in the generalized Lemoine collinearity criterion for three spheres $\Gamma_1, \Gamma_2, \Gamma_3$.
-/
def genLemoineRHS (Γ₁ Γ₂ Γ₃ : Sphere P) : ℝ :=
  Γ₂.radius ^ 2 * Γ₃.radius ^ 2 *
      (dist Γ₁.center Γ₂.center ^ 2 - dist Γ₁.center Γ₃.center ^ 2) +
    Γ₃.radius ^ 2 * Γ₁.radius ^ 2 *
      (dist Γ₂.center Γ₃.center ^ 2 - dist Γ₂.center Γ₁.center ^ 2) +
    Γ₁.radius ^ 2 * Γ₂.radius ^ 2 *
      (dist Γ₃.center Γ₁.center ^ 2 - dist Γ₃.center Γ₂.center ^ 2)

/-- Definitional unfolding of `genLemoineRHS`. -/
theorem genLemoineRHS_def (Γ₁ Γ₂ Γ₃ : Sphere P) :
    genLemoineRHS Γ₁ Γ₂ Γ₃ =
      Γ₂.radius ^ 2 * Γ₃.radius ^ 2 *
          (dist Γ₁.center Γ₂.center ^ 2 - dist Γ₁.center Γ₃.center ^ 2) +
        Γ₃.radius ^ 2 * Γ₁.radius ^ 2 *
          (dist Γ₂.center Γ₃.center ^ 2 - dist Γ₂.center Γ₁.center ^ 2) +
        Γ₁.radius ^ 2 * Γ₂.radius ^ 2 *
          (dist Γ₃.center Γ₁.center ^ 2 - dist Γ₃.center Γ₂.center ^ 2) := by rfl

/-- Cyclic `Fin 3` summation representation of `genLemoineLHS Γ₁ Γ₂ Γ₃` with indices reduced
modulo `3`. -/
theorem genLemoineLHS_eq_fin_sum (Γ₁ Γ₂ Γ₃ : Sphere P) :
    genLemoineLHS Γ₁ Γ₂ Γ₃ =
      let Γ : Fin 3 → Sphere P := ![Γ₁, Γ₂, Γ₃]
      ∑ i : Fin 3,
        dist (Γ i).center (Γ (i + 1)).center ^ 2 *
          dist (Γ i).center (Γ (i + 2)).center ^ 2 *
          ((Γ (i + 1)).radius ^ 2 - (Γ (i + 2)).radius ^ 2) := by
  rw [genLemoineLHS_def, Fin.sum_univ_three]
  rfl

/-- Cyclic `Fin 3` summation representation of `genLemoineRHS Γ₁ Γ₂ Γ₃` with indices reduced
modulo `3`. -/
theorem genLemoineRHS_eq_fin_sum (Γ₁ Γ₂ Γ₃ : Sphere P) :
    genLemoineRHS Γ₁ Γ₂ Γ₃ =
      let Γ : Fin 3 → Sphere P := ![Γ₁, Γ₂, Γ₃]
      ∑ i : Fin 3,
        (Γ (i + 1)).radius ^ 2 * (Γ (i + 2)).radius ^ 2 *
          (dist (Γ i).center (Γ (i + 1)).center ^ 2 -
            dist (Γ i).center (Γ (i + 2)).center ^ 2) := by
  rw [genLemoineRHS_def, Fin.sum_univ_three]
  rfl

/-- Cyclic permutation invariance of `genLemoineLHS`. -/
theorem genLemoineLHS_rot (Γ₁ Γ₂ Γ₃ : Sphere P) :
    genLemoineLHS Γ₂ Γ₃ Γ₁ = genLemoineLHS Γ₁ Γ₂ Γ₃ := by
  rw [genLemoineLHS_def, genLemoineLHS_def]
  ring

/-- Cyclic permutation invariance of `genLemoineRHS`. -/
theorem genLemoineRHS_rot (Γ₁ Γ₂ Γ₃ : Sphere P) :
    genLemoineRHS Γ₂ Γ₃ Γ₁ = genLemoineRHS Γ₁ Γ₂ Γ₃ := by
  rw [genLemoineRHS_def, genLemoineRHS_def]
  ring

/-- Polynomial identity equating the alternating cross-power product difference
$P_{\Gamma_2}(O_1) P_{\Gamma_3}(O_2) P_{\Gamma_1}(O_3) -
P_{\Gamma_3}(O_1) P_{\Gamma_1}(O_2) P_{\Gamma_2}(O_3)$ to
`genLemoineLHS Γ₁ Γ₂ Γ₃ - genLemoineRHS Γ₁ Γ₂ Γ₃`. -/
theorem power_prod_sub_eq_genLemoine (Γ₁ Γ₂ Γ₃ : Sphere P) :
    Γ₂.power Γ₁.center * Γ₃.power Γ₂.center * Γ₁.power Γ₃.center -
        Γ₃.power Γ₁.center * Γ₁.power Γ₂.center * Γ₂.power Γ₃.center =
      genLemoineLHS Γ₁ Γ₂ Γ₃ - genLemoineRHS Γ₁ Γ₂ Γ₃ := by
  have hp₁₂ : Γ₂.power Γ₁.center = dist Γ₁.center Γ₂.center ^ 2 - Γ₂.radius ^ 2 := rfl
  have hp₂₃ : Γ₃.power Γ₂.center = dist Γ₂.center Γ₃.center ^ 2 - Γ₃.radius ^ 2 := rfl
  have hp₃₁ : Γ₁.power Γ₃.center = dist Γ₃.center Γ₁.center ^ 2 - Γ₁.radius ^ 2 := rfl
  have hp₁₃ : Γ₃.power Γ₁.center = dist Γ₁.center Γ₃.center ^ 2 - Γ₃.radius ^ 2 := rfl
  have hp₂₁ : Γ₁.power Γ₂.center = dist Γ₂.center Γ₁.center ^ 2 - Γ₁.radius ^ 2 := rfl
  have hp₃₂ : Γ₂.power Γ₃.center = dist Γ₃.center Γ₂.center ^ 2 - Γ₂.radius ^ 2 := rfl
  rw [hp₁₂, hp₂₃, hp₃₁, hp₁₃, hp₂₁, hp₃₂, genLemoineLHS_def, genLemoineRHS_def,
    dist_comm Γ₁.center Γ₃.center, dist_comm Γ₂.center Γ₁.center, dist_comm Γ₃.center Γ₂.center]
  ring

/-- Menelaus cross-power product criterion for collinearity of the three generalized Apollonius
centers $M_{O_1}(\Gamma_2, \Gamma_3)$, $M_{O_2}(\Gamma_3, \Gamma_1)$, and
$M_{O_3}(\Gamma_1, \Gamma_2)$ when $(O_1, O_2, O_3)$ is affinely independent and each center has
distinct cross-powers. -/
theorem collinear_genApolloniusCenters_iff_power_prod {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center) :
    Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
        genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
        genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P) ↔
      Γ₂.power Γ₁.center * Γ₃.power Γ₂.center * Γ₁.power Γ₃.center =
        Γ₃.power Γ₁.center * Γ₁.power Γ₂.center * Γ₂.power Γ₃.center := by
  have hs₁ : (0 : ℝ) + -Γ₃.power Γ₁.center + Γ₂.power Γ₁.center ≠ 0 := by
    intro h0; exact hp₁ (by linarith)
  have hs₂ : Γ₃.power Γ₂.center + 0 + -Γ₁.power Γ₂.center ≠ 0 := by
    intro h0; exact hp₂ (by linarith)
  have hs₃ : -Γ₂.power Γ₃.center + Γ₁.power Γ₃.center + 0 ≠ 0 := by
    intro h0; exact hp₃ (by linarith)
  rw [genApolloniusCenter_eq_baryPoint (V := V) Γ₁.center hp₁,
    genApolloniusCenter_eq_baryPoint_middle (V := V) Γ₂.center hp₂,
    genApolloniusCenter_eq_baryPoint_right (V := V) Γ₃.center hp₃,
    EuclideanGeometry.collinear_baryPoint_iff_baryDet3_eq_zero hTri hs₁ hs₂ hs₃,
    EuclideanGeometry.baryDet3_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Ratio-of-powers product criterion
$\frac{P_{\Gamma_2}(O_1)}{P_{\Gamma_3}(O_1)} \frac{P_{\Gamma_3}(O_2)}{P_{\Gamma_1}(O_2)}
\frac{P_{\Gamma_1}(O_3)}{P_{\Gamma_2}(O_3)} = 1$ for collinearity of the three generalized
Apollonius centers when the denominator cross-powers are nonzero. -/
theorem collinear_genApolloniusCenters_iff_power_ratio_prod {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center)
    (hden₁ : Γ₃.power Γ₁.center ≠ 0) (hden₂ : Γ₁.power Γ₂.center ≠ 0)
    (hden₃ : Γ₂.power Γ₃.center ≠ 0) :
    Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
        genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
        genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P) ↔
      (Γ₂.power Γ₁.center / Γ₃.power Γ₁.center) *
        (Γ₃.power Γ₂.center / Γ₁.power Γ₂.center) *
        (Γ₁.power Γ₃.center / Γ₂.power Γ₃.center) = 1 := by
  rw [collinear_genApolloniusCenters_iff_power_prod (V := V) hTri hp₁ hp₂ hp₃]
  have hmul : (Γ₂.power Γ₁.center / Γ₃.power Γ₁.center) *
      (Γ₃.power Γ₂.center / Γ₁.power Γ₂.center) *
      (Γ₁.power Γ₃.center / Γ₂.power Γ₃.center) =
      (Γ₂.power Γ₁.center * Γ₃.power Γ₂.center * Γ₁.power Γ₃.center) /
        (Γ₃.power Γ₁.center * Γ₁.power Γ₂.center * Γ₂.power Γ₃.center) := by ring
  rw [hmul, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hden₁ hden₂) hden₃)]

/-- Generalized Lemoine collinearity theorem: for three spheres $\Gamma_1, \Gamma_2, \Gamma_3$ whose
centers form an affinely independent triangle and satisfy $P_{\Gamma_{i+1}}(O_i) \ne
P_{\Gamma_{i+2}}(O_i)$, the centers $M_{O_1}(\Gamma_2, \Gamma_3)$, $M_{O_2}(\Gamma_3, \Gamma_1)$,
and $M_{O_3}(\Gamma_1, \Gamma_2)$ are collinear if and only if
`genLemoineLHS Γ₁ Γ₂ Γ₃ = genLemoineRHS Γ₁ Γ₂ Γ₃`. -/
theorem collinear_genApolloniusCenters_iff {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center) :
    Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
        genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
        genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P) ↔
      genLemoineLHS Γ₁ Γ₂ Γ₃ = genLemoineRHS Γ₁ Γ₂ Γ₃ := by
  rw [collinear_genApolloniusCenters_iff_power_prod (V := V) hTri hp₁ hp₂ hp₃,
    ← sub_eq_zero, power_prod_sub_eq_genLemoine, sub_eq_zero]

/-! ### 3. Equilateral-Center and Equal-Radius Specializations -/

/-- When the centers of $\Gamma_1, \Gamma_2, \Gamma_3$ form an equilateral triangle, both
`genLemoineLHS Γ₁ Γ₂ Γ₃` and `genLemoineRHS Γ₁ Γ₂ Γ₃` vanish identically. -/
theorem genLemoine_eq_zero_of_equilateral {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hd₁₂ : dist Γ₁.center Γ₂.center = dist Γ₂.center Γ₃.center)
    (hd₂₃ : dist Γ₂.center Γ₃.center = dist Γ₃.center Γ₁.center) :
    genLemoineLHS Γ₁ Γ₂ Γ₃ = 0 ∧ genLemoineRHS Γ₁ Γ₂ Γ₃ = 0 := by
  rw [genLemoineLHS_def, genLemoineRHS_def,
    dist_comm Γ₁.center Γ₃.center, dist_comm Γ₂.center Γ₁.center, dist_comm Γ₃.center Γ₂.center,
    hd₁₂, hd₂₃]
  exact ⟨by ring, by ring⟩

/-- When the squared radii of $\Gamma_1, \Gamma_2, \Gamma_3$ are equal, both
`genLemoineLHS Γ₁ Γ₂ Γ₃` and `genLemoineRHS Γ₁ Γ₂ Γ₃` vanish identically. -/
theorem genLemoine_eq_zero_of_radii_sq_eq {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hr₁₂ : Γ₁.radius ^ 2 = Γ₂.radius ^ 2) (hr₂₃ : Γ₂.radius ^ 2 = Γ₃.radius ^ 2) :
    genLemoineLHS Γ₁ Γ₂ Γ₃ = 0 ∧ genLemoineRHS Γ₁ Γ₂ Γ₃ = 0 := by
  rw [genLemoineLHS_def, genLemoineRHS_def,
    dist_comm Γ₁.center Γ₃.center, dist_comm Γ₂.center Γ₁.center, dist_comm Γ₃.center Γ₂.center,
    hr₁₂, hr₂₃]
  exact ⟨by ring, by ring⟩

/-- Equilateral-centers specialization of generalized Lemoine collinearity: if the centers of
$\Gamma_1, \Gamma_2, \Gamma_3$ are affinely independent with equal pairwise distances and distinct
cross-powers, then the three generalized Apollonius centers are collinear. -/
theorem collinear_genApolloniusCenters_of_equilateral {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center)
    (hd₁₂ : dist Γ₁.center Γ₂.center = dist Γ₂.center Γ₃.center)
    (hd₂₃ : dist Γ₂.center Γ₃.center = dist Γ₃.center Γ₁.center) :
    Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P) := by
  rcases genLemoine_eq_zero_of_equilateral hd₁₂ hd₂₃ with ⟨hL, hR⟩
  exact (collinear_genApolloniusCenters_iff (V := V) hTri hp₁ hp₂ hp₃).mpr (hL.trans hR.symm)

/-- Equal-radii specialization of generalized Lemoine collinearity: if the centers of
$\Gamma_1, \Gamma_2, \Gamma_3$ are affinely independent with distinct cross-powers and
$r_1 = r_2 = r_3$, then the three generalized Apollonius centers are collinear. -/
theorem collinear_genApolloniusCenters_of_radii_eq {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center)
    (hr₁₂ : Γ₁.radius = Γ₂.radius) (hr₂₃ : Γ₂.radius = Γ₃.radius) :
    Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P) := by
  rcases genLemoine_eq_zero_of_radii_sq_eq (congrArg (· ^ 2) hr₁₂) (congrArg (· ^ 2) hr₂₃) with
    ⟨hL, hR⟩
  exact (collinear_genApolloniusCenters_iff (V := V) hTri hp₁ hp₂ hp₃).mpr (hL.trans hR.symm)

/-- Combined equilateral-centers or equal-radii criterion for collinearity of the three generalized
Apollonius centers. -/
theorem collinear_genApolloniusCenters_of_equilateral_or_radii_eq {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center)
    (hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center)
    (hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center)
    (h : (dist Γ₁.center Γ₂.center = dist Γ₂.center Γ₃.center ∧
        dist Γ₂.center Γ₃.center = dist Γ₃.center Γ₁.center) ∨
      (Γ₁.radius = Γ₂.radius ∧ Γ₂.radius = Γ₃.radius)) :
    Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P) := by
  rcases h with ⟨hd₁₂, hd₂₃⟩ | ⟨hr₁₂, hr₂₃⟩
  · exact collinear_genApolloniusCenters_of_equilateral (V := V) hTri hp₁ hp₂ hp₃ hd₁₂ hd₂₃
  · exact collinear_genApolloniusCenters_of_radii_eq (V := V) hTri hp₁ hp₂ hp₃ hr₁₂ hr₂₃

/-- Self-contained equilateral specialization: when $\triangle O_1 O_2 O_3$ is equilateral and
$r_1^2, r_2^2, r_3^2$ are pairwise distinct, the cross-power non-degeneracy conditions hold
automatically and the three generalized Apollonius centers are collinear. -/
theorem collinear_genApolloniusCenters_of_equilateral_of_radii_sq_ne {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hd₁₂ : dist Γ₁.center Γ₂.center = dist Γ₂.center Γ₃.center)
    (hd₂₃ : dist Γ₂.center Γ₃.center = dist Γ₃.center Γ₁.center)
    (hr₁₂ : Γ₁.radius ^ 2 ≠ Γ₂.radius ^ 2) (hr₂₃ : Γ₂.radius ^ 2 ≠ Γ₃.radius ^ 2)
    (hr₃₁ : Γ₃.radius ^ 2 ≠ Γ₁.radius ^ 2) :
    Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P) := by
  have hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center := by
    change dist Γ₁.center Γ₂.center ^ 2 - Γ₂.radius ^ 2 ≠
      dist Γ₁.center Γ₃.center ^ 2 - Γ₃.radius ^ 2
    rw [dist_comm Γ₁.center Γ₃.center, hd₁₂, hd₂₃]
    exact fun h ↦ hr₂₃ (by linarith)
  have hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center := by
    change dist Γ₂.center Γ₃.center ^ 2 - Γ₃.radius ^ 2 ≠
      dist Γ₂.center Γ₁.center ^ 2 - Γ₁.radius ^ 2
    rw [dist_comm Γ₂.center Γ₁.center, hd₁₂, hd₂₃]
    exact fun h ↦ hr₃₁ (by linarith)
  have hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center := by
    change dist Γ₃.center Γ₁.center ^ 2 - Γ₁.radius ^ 2 ≠
      dist Γ₃.center Γ₂.center ^ 2 - Γ₂.radius ^ 2
    rw [dist_comm Γ₃.center Γ₂.center, hd₂₃]
    exact fun h ↦ hr₁₂ (by linarith)
  exact collinear_genApolloniusCenters_of_equilateral (V := V) hTri hp₁ hp₂ hp₃ hd₁₂ hd₂₃

/-- Self-contained equal-radii specialization: when $\triangle O_1 O_2 O_3$ is scalene and
$r_1 = r_2 = r_3$, the cross-power non-degeneracy conditions hold automatically and the three
generalized Apollonius centers are collinear. -/
theorem collinear_genApolloniusCenters_of_isScalene_of_radii_eq {Γ₁ Γ₂ Γ₃ : Sphere P}
    (hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center])
    (hScal : (⟨![Γ₁.center, Γ₂.center, Γ₃.center], hTri⟩ : Affine.Triangle ℝ P).Scalene)
    (hr₁₂ : Γ₁.radius = Γ₂.radius) (hr₂₃ : Γ₂.radius = Γ₃.radius) :
    Collinear ℝ ({genApolloniusCenter (V := V) Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter (V := V) Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter (V := V) Γ₃.center Γ₁ Γ₂} : Set P) := by
  rcases Affine.Triangle.scalene_iff_dist_ne_and_dist_ne_and_dist_ne.mp hScal with
    ⟨h01_02, h01_12, h02_12⟩
  change dist Γ₁.center Γ₂.center ≠ dist Γ₁.center Γ₃.center at h01_02
  change dist Γ₁.center Γ₂.center ≠ dist Γ₂.center Γ₃.center at h01_12
  change dist Γ₁.center Γ₃.center ≠ dist Γ₂.center Γ₃.center at h02_12
  have hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center := by
    change dist Γ₁.center Γ₂.center ^ 2 - Γ₂.radius ^ 2 ≠
      dist Γ₁.center Γ₃.center ^ 2 - Γ₃.radius ^ 2
    rw [hr₂₃]
    exact fun h ↦ h01_02 ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith))
  have hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center := by
    change dist Γ₂.center Γ₃.center ^ 2 - Γ₃.radius ^ 2 ≠
      dist Γ₂.center Γ₁.center ^ 2 - Γ₁.radius ^ 2
    rw [dist_comm Γ₂.center Γ₁.center, ← hr₂₃, ← hr₁₂]
    exact fun h ↦ h01_12.symm ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith))
  have hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center := by
    change dist Γ₃.center Γ₁.center ^ 2 - Γ₁.radius ^ 2 ≠
      dist Γ₃.center Γ₂.center ^ 2 - Γ₂.radius ^ 2
    rw [dist_comm Γ₃.center Γ₁.center, dist_comm Γ₃.center Γ₂.center, hr₁₂]
    exact fun h ↦ h02_12 ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith))
  exact collinear_genApolloniusCenters_of_radii_eq (V := V) hTri hp₁ hp₂ hp₃ hr₁₂ hr₂₃

end GeneralizedLemoine

end Papers.arxiv_2105_03673
