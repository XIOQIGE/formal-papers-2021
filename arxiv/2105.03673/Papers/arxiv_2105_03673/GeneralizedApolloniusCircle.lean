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

public import Papers.arxiv_2105_03673.PowerRatioLocus
public import PaperLib.Geometry.Euclidean.Barycentric
public import Mathlib.Geometry.Euclidean.Circumcenter

/-!
# Generalized Apollonius Circle of a Point and Two Circles

Coordinate-free and planar formalization under standard Lean axioms of Definition 2.1 and
Corollaries 2.1–2.2 of Ömer Avcı, Ömer Talip Akalın, Faruk Avcı, and Halil Salih Orhan,
*Generalization of Apollonius Circle* (`arXiv:2105.03673v1`):

* **Generalized Apollonius circle (Definition 2.1)**: homogeneous locus `genApolloniusLocus`,
  center `genApolloniusCenter` (with barycentric bridges `genApolloniusCenter_eq_baryPoint`),
  squared radius `genApolloniusSqRadius`, radius `genApolloniusRadius`, bundled sphere
  `genApolloniusCircle`, and the pencil-of-circles power identity `power_genApolloniusCircle`.
* **Common-point incidence (Corollary 2.1)**: every common point of `Γ₁` and `Γ₂` lies on
  `genApolloniusLocus A Γ₁ Γ₂` and `genApolloniusCircle A Γ₁ Γ₂`.
* **Circumcircle identification (Corollary 2.2)**: for intersecting circles in a Euclidean plane
  meeting at `S₁ ≠ S₂` and a point `A` forming a non-degenerate triangle `Δ S₁ A S₂`,
  `genApolloniusCircle_eq_circumsphere` identifies `genApolloniusCircle A Γ₁ Γ₂` with the
  circumsphere of `Δ S₁ A S₂`, illustrated by the concrete planar witness
  `exists_intersecting_circles_genApolloniusCircle_eq_circumsphere`.

## Source correspondence

* `Apollonius.tex`, `\section{Results }`, lines 376–394:
  - Definition 2.1 (lines 376–386): `genApolloniusLocus`, `genApolloniusCenter`,
    `genApolloniusSqRadius`, `genApolloniusRadius`, `genApolloniusCircle`,
    `genApolloniusCenter_eq_baryPoint`, `power_genApolloniusCircle`.
  - Corollary 2.1 (lines 388–390): `mem_genApolloniusLocus_of_mem_of_mem`,
    `mem_genApolloniusCircle_of_mem_of_mem`.
  - Corollary 2.2 (lines 392–394): `genApolloniusCircle_eq_circumsphere` and planar witness
    `exists_intersecting_circles_genApolloniusCircle_eq_circumsphere`.
-/

public section

namespace Papers.arxiv_2105_03673

noncomputable section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

section GenApollonius

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem power_eq_zero_of_mem {Γ : EuclideanGeometry.Sphere P} {X : P} (h : X ∈ Γ) :
    Γ.power X = 0 := by
  rw [EuclideanGeometry.Sphere.power, EuclideanGeometry.mem_sphere.mp h, sub_self]

/-- Homogeneous generalized Apollonius locus of a point `A` with respect to spheres `Γ₁` and `Γ₂`:
`{X | P_{Γ₂}(A) P_{Γ₁}(X) = P_{Γ₁}(A) P_{Γ₂}(X)}`. -/
def genApolloniusLocus (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) : Set P :=
  {X : P | Γ₂.power A * Γ₁.power X = Γ₁.power A * Γ₂.power X}

/-- Definitional unfolding of `genApolloniusLocus`. -/
theorem genApolloniusLocus_def (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    genApolloniusLocus A Γ₁ Γ₂ =
      {X : P | Γ₂.power A * Γ₁.power X = Γ₁.power A * Γ₂.power X} := by rfl

/-- Membership in `genApolloniusLocus A Γ₁ Γ₂` holds iff
`Γ₂.power A * Γ₁.power X = Γ₁.power A * Γ₂.power X`. -/
@[simp, grind =]
theorem mem_genApolloniusLocus_iff {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {X : P} :
    X ∈ genApolloniusLocus A Γ₁ Γ₂ ↔
      Γ₂.power A * Γ₁.power X = Γ₁.power A * Γ₂.power X := Iff.rfl

/-- Symmetry of `genApolloniusLocus A Γ₁ Γ₂` in `Γ₁` and `Γ₂`. -/
theorem genApolloniusLocus_comm (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    genApolloniusLocus A Γ₁ Γ₂ = genApolloniusLocus A Γ₂ Γ₁ := by
  ext X; rw [mem_genApolloniusLocus_iff, mem_genApolloniusLocus_iff, eq_comm]

/-- Ratio characterization of `genApolloniusLocus A Γ₁ Γ₂` when `Γ₂.power A ≠ 0` and
`Γ₂.power X ≠ 0`. -/
theorem mem_genApolloniusLocus_iff_div_eq {A X : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hA : Γ₂.power A ≠ 0) (hX : Γ₂.power X ≠ 0) :
    X ∈ genApolloniusLocus A Γ₁ Γ₂ ↔
      Γ₁.power X / Γ₂.power X = Γ₁.power A / Γ₂.power A := by
  rw [mem_genApolloniusLocus_iff, div_eq_div_iff hX hA]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When `Γ₂.power A ≠ 0`, `genApolloniusLocus A Γ₁ Γ₂` coincides with
`powerRatioLocus Γ₁ Γ₂ (Γ₁.power A / Γ₂.power A)`. -/
theorem genApolloniusLocus_eq_powerRatioLocus {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hA : Γ₂.power A ≠ 0) :
    genApolloniusLocus A Γ₁ Γ₂ = powerRatioLocus Γ₁ Γ₂ (Γ₁.power A / Γ₂.power A) := by
  ext X; rw [mem_genApolloniusLocus_iff, mem_powerRatioLocus_iff]; field_simp [hA]

/-- Any common point `S` of `Γ₁` and `Γ₂` belongs to `genApolloniusLocus A Γ₁ Γ₂`. -/
theorem mem_genApolloniusLocus_of_mem_of_mem (A : P) {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {S : P}
    (h₁ : S ∈ Γ₁) (h₂ : S ∈ Γ₂) : S ∈ genApolloniusLocus A Γ₁ Γ₂ := by
  rw [mem_genApolloniusLocus_iff, power_eq_zero_of_mem h₁, power_eq_zero_of_mem h₂,
    mul_zero, mul_zero]

/-- Center $M_A(\Gamma_1, \Gamma_2) =
\frac{P_{\Gamma_1}(A)}{P_{\Gamma_1}(A) - P_{\Gamma_2}(A)} (O_2 -_{\mathrm{v}} O_1) +_{\mathrm{v}}
O_1$ of the generalized Apollonius circle of `A` with respect to `Γ₁` and `Γ₂`. -/
def genApolloniusCenter (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) : P :=
  (Γ₁.power A / (Γ₁.power A - Γ₂.power A)) • (Γ₂.center -ᵥ Γ₁.center) +ᵥ Γ₁.center

/-- Definitional unfolding of `genApolloniusCenter`. -/
theorem genApolloniusCenter_def (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    genApolloniusCenter A Γ₁ Γ₂ =
      (Γ₁.power A / (Γ₁.power A - Γ₂.power A)) • (Γ₂.center -ᵥ Γ₁.center) +ᵥ Γ₁.center := by rfl

/-- Displacement of `genApolloniusCenter A Γ₁ Γ₂` from `Γ₁.center`. -/
theorem genApolloniusCenter_vsub_left (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    genApolloniusCenter A Γ₁ Γ₂ -ᵥ Γ₁.center =
      (Γ₁.power A / (Γ₁.power A - Γ₂.power A)) • (Γ₂.center -ᵥ Γ₁.center) :=
  vadd_vsub _ _

/-- Displacement of `genApolloniusCenter A Γ₁ Γ₂` from `Γ₂.center` when
`Γ₁.power A ≠ Γ₂.power A`. -/
theorem genApolloniusCenter_vsub_right {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) :
    genApolloniusCenter A Γ₁ Γ₂ -ᵥ Γ₂.center =
      (Γ₂.power A / (Γ₁.power A - Γ₂.power A)) • (Γ₂.center -ᵥ Γ₁.center) := by
  have hsub : Γ₁.power A - Γ₂.power A ≠ 0 := sub_ne_zero.mpr hp
  have hs (a : ℝ) (v : V) : a • v - v = (a - 1) • v := by rw [sub_smul, one_smul]
  rw [← vsub_sub_vsub_cancel_right (genApolloniusCenter A Γ₁ Γ₂) Γ₂.center Γ₁.center,
    genApolloniusCenter_vsub_left, hs]
  congr 1; field_simp [hsub]; ring

/-- Homogeneous directed vector ratio identity
$P_{\Gamma_2}(A) \, \overrightarrow{O_1 M_A} = P_{\Gamma_1}(A) \, \overrightarrow{O_2 M_A}$ when
`Γ₁.power A ≠ Γ₂.power A`. -/
theorem genApolloniusCenter_vsub_eq_smul {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) :
    Γ₂.power A • (genApolloniusCenter A Γ₁ Γ₂ -ᵥ Γ₁.center) =
      Γ₁.power A • (genApolloniusCenter A Γ₁ Γ₂ -ᵥ Γ₂.center) := by
  rw [genApolloniusCenter_vsub_left, genApolloniusCenter_vsub_right hp, smul_smul, smul_smul]
  congr 1; ring

/-- Symmetry of `genApolloniusCenter A Γ₁ Γ₂` in `Γ₁` and `Γ₂` when `Γ₁.power A ≠ Γ₂.power A`. -/
theorem genApolloniusCenter_comm {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) :
    genApolloniusCenter A Γ₁ Γ₂ = genApolloniusCenter A Γ₂ Γ₁ := by
  apply vsub_left_injective (p := Γ₁.center); dsimp only
  have hsub : Γ₁.power A - Γ₂.power A ≠ 0 := sub_ne_zero.mpr hp
  have hsub' : Γ₂.power A - Γ₁.power A ≠ 0 := sub_ne_zero.mpr hp.symm
  have hadd (a : ℝ) (v : V) : a • v + v = (a + 1) • v := by rw [add_smul, one_smul]
  rw [genApolloniusCenter_vsub_left,
    ← vsub_add_vsub_cancel (genApolloniusCenter A Γ₂ Γ₁) Γ₂.center Γ₁.center,
    genApolloniusCenter_vsub_left, ← neg_vsub_eq_vsub_rev Γ₂.center Γ₁.center, smul_neg,
    ← neg_smul, hadd]
  congr 1; field_simp [hsub, hsub']; ring

/-- The center `genApolloniusCenter A Γ₁ Γ₂` lies on the affine line of centers
`line[ℝ, Γ₁.center, Γ₂.center]`. -/
theorem genApolloniusCenter_mem_affineSpan (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    genApolloniusCenter A Γ₁ Γ₂ ∈ line[ℝ, Γ₁.center, Γ₂.center] :=
  AffineSubspace.smul_vsub_vadd_mem _ _ (right_mem_affineSpan_pair ℝ _ _)
    (left_mem_affineSpan_pair ℝ _ _) (left_mem_affineSpan_pair ℝ _ _)

/-- When `Γ₂.power A ≠ 0`, `genApolloniusCenter A Γ₁ Γ₂` coincides with
`powerRatioCenter Γ₁ Γ₂ (Γ₁.power A / Γ₂.power A)`. -/
theorem genApolloniusCenter_eq_powerRatioCenter {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hA : Γ₂.power A ≠ 0) :
    genApolloniusCenter (V := V) A Γ₁ Γ₂ =
      powerRatioCenter (V := V) Γ₁ Γ₂ (Γ₁.power A / Γ₂.power A) := by
  rw [genApolloniusCenter_def, powerRatioCenter_def]; congr 2
  rcases eq_or_ne (Γ₁.power A) (Γ₂.power A) with hp | hp
  · rw [hp, div_self hA]; norm_num
  · have hsub : Γ₁.power A - Γ₂.power A ≠ 0 := sub_ne_zero.mpr hp
    have hk1 : Γ₁.power A / Γ₂.power A - 1 ≠ 0 := (div_sub_one hA).symm ▸ div_ne_zero hsub hA
    field_simp [hA, hsub, hk1]

/-- Homogeneous barycentric coordinate representation of `genApolloniusCenter A Γ₁ Γ₂` with
respect to `(O, Γ₁.center, Γ₂.center)` for any reference point `O : P` when
`Γ₁.power A ≠ Γ₂.power A`. -/
theorem genApolloniusCenter_eq_baryPoint (O : P) {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) :
    genApolloniusCenter (V := V) A Γ₁ Γ₂ =
      EuclideanGeometry.baryPoint O Γ₁.center Γ₂.center 0 (-Γ₂.power A) (Γ₁.power A) := by
  have hsum : (0 : ℝ) + (-Γ₂.power A) + Γ₁.power A ≠ 0 := by
    simpa [sub_eq_neg_add] using sub_ne_zero.mpr hp
  apply vsub_left_injective (p := Γ₁.center); dsimp only
  rw [genApolloniusCenter_vsub_left,
    EuclideanGeometry.baryPoint_vsub_right O Γ₁.center Γ₂.center Γ₁.center hsum]
  simp only [mul_zero, zero_smul, vsub_self, smul_zero, add_zero, zero_add]
  congr 1; rw [div_eq_inv_mul]; congr 2; ring

/-- Homogeneous barycentric coordinate representation of `genApolloniusCenter A Γ₁ Γ₂` with
reference point `O` placed in the middle slot `(Γ₂.center, O, Γ₁.center)`. -/
theorem genApolloniusCenter_eq_baryPoint_middle (O : P) {A : P}
    {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} (hp : Γ₁.power A ≠ Γ₂.power A) :
    genApolloniusCenter (V := V) A Γ₁ Γ₂ =
      EuclideanGeometry.baryPoint Γ₂.center O Γ₁.center (Γ₁.power A) 0 (-Γ₂.power A) := by
  have hsum : Γ₁.power A + 0 + (-Γ₂.power A) ≠ 0 := by
    simpa [sub_eq_add_neg] using sub_ne_zero.mpr hp
  apply vsub_left_injective (p := Γ₁.center); dsimp only
  rw [genApolloniusCenter_vsub_left,
    EuclideanGeometry.baryPoint_vsub_right Γ₂.center O Γ₁.center Γ₁.center hsum]
  simp only [mul_zero, zero_smul, vsub_self, smul_zero, add_zero]
  congr 1; rw [div_eq_inv_mul, sub_eq_add_neg]

/-- Homogeneous barycentric coordinate representation of `genApolloniusCenter A Γ₁ Γ₂` with
reference point `O` placed in the final slot `(Γ₁.center, Γ₂.center, O)`. -/
theorem genApolloniusCenter_eq_baryPoint_right (O : P) {A : P}
    {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} (hp : Γ₁.power A ≠ Γ₂.power A) :
    genApolloniusCenter (V := V) A Γ₁ Γ₂ =
      EuclideanGeometry.baryPoint Γ₁.center Γ₂.center O (-Γ₂.power A) (Γ₁.power A) 0 := by
  have hsum : -Γ₂.power A + Γ₁.power A + 0 ≠ 0 := by
    simpa [sub_eq_neg_add] using sub_ne_zero.mpr hp
  apply vsub_left_injective (p := Γ₁.center); dsimp only
  rw [genApolloniusCenter_vsub_left,
    EuclideanGeometry.baryPoint_vsub_right Γ₁.center Γ₂.center O Γ₁.center hsum]
  simp only [mul_zero, zero_smul, vsub_self, smul_zero, add_zero, zero_add]
  congr 1; rw [div_eq_inv_mul]; congr 2; ring

/-- Homogeneous squared radius $r_A(\Gamma_1, \Gamma_2)^2$ of the generalized Apollonius circle of
`A` with respect to `Γ₁` and `Γ₂`. -/
def genApolloniusSqRadius (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) : ℝ :=
  (Γ₁.power A * Γ₂.radius ^ 2 - Γ₂.power A * Γ₁.radius ^ 2) / (Γ₁.power A - Γ₂.power A) +
    (Γ₁.power A * Γ₂.power A / (Γ₁.power A - Γ₂.power A) ^ 2) * dist Γ₁.center Γ₂.center ^ 2

/-- Definitional unfolding of `genApolloniusSqRadius`. -/
theorem genApolloniusSqRadius_def (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    genApolloniusSqRadius A Γ₁ Γ₂ =
      (Γ₁.power A * Γ₂.radius ^ 2 - Γ₂.power A * Γ₁.radius ^ 2) / (Γ₁.power A - Γ₂.power A) +
        (Γ₁.power A * Γ₂.power A / (Γ₁.power A - Γ₂.power A) ^ 2) *
          dist Γ₁.center Γ₂.center ^ 2 := by rfl

/-- Symmetry of `genApolloniusSqRadius A Γ₁ Γ₂` in `Γ₁` and `Γ₂`. -/
theorem genApolloniusSqRadius_comm (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    genApolloniusSqRadius A Γ₁ Γ₂ = genApolloniusSqRadius A Γ₂ Γ₁ := by
  rw [genApolloniusSqRadius_def, genApolloniusSqRadius_def, dist_comm,
    (by ring : Γ₂.power A * Γ₁.radius ^ 2 - Γ₁.power A * Γ₂.radius ^ 2 =
      -(Γ₁.power A * Γ₂.radius ^ 2 - Γ₂.power A * Γ₁.radius ^ 2)),
    (by ring : Γ₂.power A - Γ₁.power A = -(Γ₁.power A - Γ₂.power A)), neg_div_neg_eq,
    mul_comm (Γ₂.power A) (Γ₁.power A), neg_sq]

/-- When `Γ₂.power A ≠ 0`, `genApolloniusSqRadius A Γ₁ Γ₂` equals
`powerRatioSqRadius Γ₁ Γ₂ (Γ₁.power A / Γ₂.power A)`. -/
theorem genApolloniusSqRadius_eq_powerRatioSqRadius {A : P}
    {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} (hA : Γ₂.power A ≠ 0) :
    genApolloniusSqRadius A Γ₁ Γ₂ =
      powerRatioSqRadius Γ₁ Γ₂ (Γ₁.power A / Γ₂.power A) := by
  rcases eq_or_ne (Γ₁.power A) (Γ₂.power A) with hp | hp
  · rw [genApolloniusSqRadius_def, powerRatioSqRadius_def, hp, div_self hA]; norm_num
  · have hsub : Γ₁.power A - Γ₂.power A ≠ 0 := sub_ne_zero.mpr hp
    have hk1 : Γ₁.power A / Γ₂.power A - 1 ≠ 0 := (div_sub_one hA).symm ▸ div_ne_zero hsub hA
    rw [genApolloniusSqRadius_def, powerRatioSqRadius_def]; field_simp [hA, hsub, hk1]

/-- Radius $r_A(\Gamma_1, \Gamma_2) = \sqrt{\mathrm{genApolloniusSqRadius}(A, \Gamma_1, \Gamma_2)}$
of the generalized Apollonius circle of `A` with respect to `Γ₁` and `Γ₂`. -/
def genApolloniusRadius (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) : ℝ :=
  √(genApolloniusSqRadius A Γ₁ Γ₂)

/-- Definitional unfolding of `genApolloniusRadius`. -/
theorem genApolloniusRadius_def (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    genApolloniusRadius A Γ₁ Γ₂ = √(genApolloniusSqRadius A Γ₁ Γ₂) := by rfl

/-- Symmetry of `genApolloniusRadius A Γ₁ Γ₂` in `Γ₁` and `Γ₂`. -/
theorem genApolloniusRadius_comm (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    genApolloniusRadius A Γ₁ Γ₂ = genApolloniusRadius A Γ₂ Γ₁ := by
  rw [genApolloniusRadius_def, genApolloniusRadius_def, genApolloniusSqRadius_comm]

/-- Nonnegativity of `genApolloniusRadius A Γ₁ Γ₂`. -/
theorem genApolloniusRadius_nonneg (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    0 ≤ genApolloniusRadius A Γ₁ Γ₂ :=
  Real.sqrt_nonneg _

/-- Generalized Apollonius circle $K_A(\Gamma_1, \Gamma_2)$ of a point `A` with respect to spheres
`Γ₁` and `Γ₂`, bundled with center `genApolloniusCenter A Γ₁ Γ₂` and radius
`genApolloniusRadius A Γ₁ Γ₂`. -/
def genApolloniusCircle (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    EuclideanGeometry.Sphere P :=
  ⟨genApolloniusCenter (V := V) A Γ₁ Γ₂, genApolloniusRadius A Γ₁ Γ₂⟩

/-- Definitional unfolding of `genApolloniusCircle`. -/
theorem genApolloniusCircle_def (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    genApolloniusCircle (V := V) A Γ₁ Γ₂ =
      ⟨genApolloniusCenter (V := V) A Γ₁ Γ₂, genApolloniusRadius A Γ₁ Γ₂⟩ := by rfl

/-- The center of `genApolloniusCircle A Γ₁ Γ₂` is `genApolloniusCenter A Γ₁ Γ₂`. -/
@[simp, grind =]
theorem genApolloniusCircle_center (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    (genApolloniusCircle (V := V) A Γ₁ Γ₂).center = genApolloniusCenter (V := V) A Γ₁ Γ₂ := by rfl

/-- The radius of `genApolloniusCircle A Γ₁ Γ₂` is `genApolloniusRadius A Γ₁ Γ₂`. -/
@[simp, grind =]
theorem genApolloniusCircle_radius (A : P) (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    (genApolloniusCircle (V := V) A Γ₁ Γ₂).radius = genApolloniusRadius A Γ₁ Γ₂ := by rfl

/-- Symmetry of `genApolloniusCircle A Γ₁ Γ₂` in `Γ₁` and `Γ₂` when `Γ₁.power A ≠ Γ₂.power A`. -/
theorem genApolloniusCircle_comm {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) :
    genApolloniusCircle (V := V) A Γ₁ Γ₂ = genApolloniusCircle (V := V) A Γ₂ Γ₁ :=
  EuclideanGeometry.Sphere.ext (genApolloniusCenter_comm hp) (genApolloniusRadius_comm A Γ₁ Γ₂)

/-- Homogeneous quadratic difference identity for `genApolloniusCenter` and `genApolloniusSqRadius`
when `Γ₁.power A ≠ Γ₂.power A`. -/
theorem dist_genApolloniusCenter_sq_sub_sqRadius {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) (X : P) :
    dist X (genApolloniusCenter (V := V) A Γ₁ Γ₂) ^ 2 - genApolloniusSqRadius A Γ₁ Γ₂ =
      (Γ₁.power A * Γ₂.power X - Γ₂.power A * Γ₁.power X) /
        (Γ₁.power A - Γ₂.power A) := by
  have hsub : Γ₁.power A - Γ₂.power A ≠ 0 := sub_ne_zero.mpr hp
  let u : V := X -ᵥ Γ₁.center
  let d : V := Γ₂.center -ᵥ Γ₁.center
  let t : ℝ := Γ₁.power A / (Γ₁.power A - Γ₂.power A)
  have hXO₁ : dist X Γ₁.center ^ 2 = ‖u‖ ^ 2 := by rw [dist_eq_norm_vsub V X Γ₁.center]
  have hXO₂ : dist X Γ₂.center ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, d⟫ + ‖d‖ ^ 2 := by
    rw [dist_eq_norm_vsub V X Γ₂.center,
      ← vsub_sub_vsub_cancel_right X Γ₂.center Γ₁.center, norm_sub_sq_real]
  have hXM : dist X (genApolloniusCenter (V := V) A Γ₁ Γ₂) ^ 2 =
      ‖u‖ ^ 2 - 2 * t * ⟪u, d⟫ + t ^ 2 * ‖d‖ ^ 2 := by
    rw [dist_eq_norm_vsub V X (genApolloniusCenter (V := V) A Γ₁ Γ₂),
      ← vsub_sub_vsub_cancel_right X (genApolloniusCenter (V := V) A Γ₁ Γ₂) Γ₁.center,
      genApolloniusCenter_vsub_left, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [t]; ring
  have hpX₁ : Γ₁.power X = dist X Γ₁.center ^ 2 - Γ₁.radius ^ 2 := rfl
  have hpX₂ : Γ₂.power X = dist X Γ₂.center ^ 2 - Γ₂.radius ^ 2 := rfl
  rw [hXM, genApolloniusSqRadius_def, dist_eq_norm_vsub' V Γ₁.center Γ₂.center,
    hpX₁, hpX₂, hXO₁, hXO₂]
  dsimp [t]; field_simp [hsub]; ring

/-- Whenever `Γ₁.power A ≠ Γ₂.power A`, `genApolloniusSqRadius A Γ₁ Γ₂` equals the squared
distance from `A` to `genApolloniusCenter A Γ₁ Γ₂`. -/
theorem genApolloniusSqRadius_eq_dist_sq {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) :
    genApolloniusSqRadius A Γ₁ Γ₂ = dist A (genApolloniusCenter (V := V) A Γ₁ Γ₂) ^ 2 := by
  have h := dist_genApolloniusCenter_sq_sub_sqRadius (V := V) hp A
  rw [mul_comm (Γ₁.power A) (Γ₂.power A), sub_self, zero_div, sub_eq_zero] at h
  exact h.symm

include V in
/-- Whenever `Γ₁.power A ≠ Γ₂.power A`, `genApolloniusSqRadius A Γ₁ Γ₂` is nonnegative. -/
theorem genApolloniusSqRadius_nonneg {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) :
    0 ≤ genApolloniusSqRadius A Γ₁ Γ₂ := by
  rw [genApolloniusSqRadius_eq_dist_sq (V := V) hp]; exact sq_nonneg _

/-- Whenever `Γ₁.power A ≠ Γ₂.power A`, `genApolloniusRadius A Γ₁ Γ₂` equals
`dist A (genApolloniusCenter A Γ₁ Γ₂)`. -/
theorem genApolloniusRadius_eq_dist {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) :
    genApolloniusRadius A Γ₁ Γ₂ = dist A (genApolloniusCenter (V := V) A Γ₁ Γ₂) := by
  rw [genApolloniusRadius_def, genApolloniusSqRadius_eq_dist_sq (V := V) hp,
    Real.sqrt_sq dist_nonneg]

/-- Pencil-of-circles power identity: whenever `Γ₁.power A ≠ Γ₂.power A`, the power of any point
`X` with respect to `genApolloniusCircle A Γ₁ Γ₂` is the affine combination
`(Γ₁.power A * Γ₂.power X - Γ₂.power A * Γ₁.power X) / (Γ₁.power A - Γ₂.power A)`. -/
theorem power_genApolloniusCircle {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) (X : P) :
    (genApolloniusCircle (V := V) A Γ₁ Γ₂).power X =
      (Γ₁.power A * Γ₂.power X - Γ₂.power A * Γ₁.power X) /
        (Γ₁.power A - Γ₂.power A) := by
  rw [EuclideanGeometry.Sphere.power, genApolloniusCircle_center, genApolloniusCircle_radius,
    genApolloniusRadius_def, Real.sq_sqrt (genApolloniusSqRadius_nonneg (V := V) hp),
    dist_genApolloniusCenter_sq_sub_sqRadius (V := V) hp X]

/-- Whenever `Γ₁.power A ≠ Γ₂.power A`, the carrier of `genApolloniusCircle A Γ₁ Γ₂` coincides
with `genApolloniusLocus A Γ₁ Γ₂`. -/
theorem coe_genApolloniusCircle_eq_locus {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) :
    (genApolloniusCircle (V := V) A Γ₁ Γ₂ : Set P) = genApolloniusLocus A Γ₁ Γ₂ := by
  ext X
  rw [EuclideanGeometry.Sphere.mem_coe,
    ← EuclideanGeometry.Sphere.power_eq_zero_iff_mem_sphere (genApolloniusRadius_nonneg A Γ₁ Γ₂),
    power_genApolloniusCircle (V := V) hp X, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hp),
    sub_eq_zero, eq_comm, mem_genApolloniusLocus_iff]

/-- Pointwise membership characterization for `genApolloniusCircle A Γ₁ Γ₂` when
`Γ₁.power A ≠ Γ₂.power A`. -/
theorem mem_genApolloniusCircle_iff {A X : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) :
    X ∈ genApolloniusCircle (V := V) A Γ₁ Γ₂ ↔
      Γ₂.power A * Γ₁.power X = Γ₁.power A * Γ₂.power X := by
  rw [← EuclideanGeometry.Sphere.mem_coe, coe_genApolloniusCircle_eq_locus (V := V) hp,
    mem_genApolloniusLocus_iff]

/-- Whenever `Γ₁.power A ≠ Γ₂.power A`, the base point `A` lies on `genApolloniusCircle A Γ₁ Γ₂`.
-/
theorem mem_genApolloniusCircle_self {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) :
    A ∈ genApolloniusCircle (V := V) A Γ₁ Γ₂ :=
  (mem_genApolloniusCircle_iff (V := V) hp).mpr (mul_comm _ _)

/-- Whenever `Γ₁.power A ≠ Γ₂.power A`, every common point `S` of `Γ₁` and `Γ₂` lies on
`genApolloniusCircle A Γ₁ Γ₂`. -/
theorem mem_genApolloniusCircle_of_mem_of_mem {A : P} {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hp : Γ₁.power A ≠ Γ₂.power A) {S : P} (h₁ : S ∈ Γ₁) (h₂ : S ∈ Γ₂) :
    S ∈ genApolloniusCircle (V := V) A Γ₁ Γ₂ := by
  rw [← EuclideanGeometry.Sphere.mem_coe, coe_genApolloniusCircle_eq_locus (V := V) hp]
  exact mem_genApolloniusLocus_of_mem_of_mem A h₁ h₂

end GenApollonius

section GenApolloniusPlanar

variable (V : Type*) {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- In a Euclidean plane, if two distinct circles `Γ₁ ≠ Γ₂` meet at `S₁` and `S₂`, and `A` forms
an affinely independent triangle `![S₁, A, S₂]`, then `Γ₁.power A ≠ Γ₂.power A` and
`genApolloniusCircle A Γ₁ Γ₂` equals the circumsphere of triangle `S₁ A S₂`. -/
theorem genApolloniusCircle_eq_circumsphere [Fact (Module.finrank ℝ V = 2)]
    {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} (hne : Γ₁ ≠ Γ₂)
    {S₁ S₂ A : P} (hS₁₁ : S₁ ∈ Γ₁) (hS₁₂ : S₁ ∈ Γ₂) (hS₂₁ : S₂ ∈ Γ₁) (hS₂₂ : S₂ ∈ Γ₂)
    (hTri : AffineIndependent ℝ ![S₁, A, S₂]) :
    Γ₁.power A ≠ Γ₂.power A ∧
      genApolloniusCircle (V := V) A Γ₁ Γ₂ =
        (⟨![S₁, A, S₂], hTri⟩ : Affine.Triangle ℝ P).circumsphere := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  have hS₁₂_ne : S₁ ≠ S₂ := fun h ↦
    (by decide : (0 : Fin 3) ≠ 2) (hTri.injective (by simpa using h))
  have hc : Γ₁.center ≠ Γ₂.center :=
    (EuclideanGeometry.Sphere.center_ne_iff_ne_of_mem hS₁₁ hS₁₂).mpr hne
  have hrad : Γ₁.radicalAxis (V := V) Γ₂ = line[ℝ, S₁, S₂] :=
    EuclideanGeometry.Sphere.radicalAxis_eq_affineSpan_of_mem_of_mem_of_ne
      hc hS₁₁ hS₁₂ hS₂₁ hS₂₂ hS₁₂_ne
  have hA_notMem : A ∉ line[ℝ, S₁, S₂] := by
    have hnot := hTri.notMem_affineSpan_sdiff (1 : Fin 3) Set.univ
    have himg : ![S₁, A, S₂] '' (Set.univ \ {(1 : Fin 3)}) = ({S₁, S₂} : Set P) := by
      ext x
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
        Set.mem_insert_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact False.elim (hi rfl)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, himg] using hnot
  have hp : Γ₁.power A ≠ Γ₂.power A := fun heq ↦
    hA_notMem (hrad ▸ EuclideanGeometry.Sphere.mem_radicalAxis_iff.mpr heq)
  let T : Affine.Triangle ℝ P := ⟨![S₁, A, S₂], hTri⟩
  have hspan_top : affineSpan ℝ (Set.range T.points) = ⊤ := by
    have hfact : Fact (Module.finrank ℝ (affineSpan ℝ (Set.range T.points)).direction = 2) :=
      Affine.Simplex.fact_finrank_direction_affineSpan_eq
    have hdir : (affineSpan ℝ (Set.range T.points)).direction = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (hfact.out.trans (Fact.out : Module.finrank ℝ V = 2).symm)
    refine eq_top_iff.mpr fun p _ ↦ ?_
    have hS₁_mem : S₁ ∈ affineSpan ℝ (Set.range T.points) :=
      subset_affineSpan ℝ _ ⟨0, rfl⟩
    have hv : p -ᵥ S₁ ∈ (affineSpan ℝ (Set.range T.points)).direction :=
      hdir.symm ▸ Submodule.mem_top
    simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv hS₁_mem
  have hcenter :
      (genApolloniusCircle (V := V) A Γ₁ Γ₂).center ∈ affineSpan ℝ (Set.range T.points) :=
    hspan_top.symm ▸ AffineSubspace.mem_top _ _ _
  have hsub : Set.range T.points ⊆ (genApolloniusCircle (V := V) A Γ₁ Γ₂ : Set P) := by
    rintro X ⟨i, rfl⟩
    fin_cases i
    · exact mem_genApolloniusCircle_of_mem_of_mem (V := V) hp hS₁₁ hS₁₂
    · exact mem_genApolloniusCircle_self (V := V) hp
    · exact mem_genApolloniusCircle_of_mem_of_mem (V := V) hp hS₂₁ hS₂₂
  exact ⟨hp,
    T.circumsphere_unique_dist_eq.2 (genApolloniusCircle (V := V) A Γ₁ Γ₂) ⟨hcenter, hsub⟩⟩

end GenApolloniusPlanar

section PlanarCircumcircleWitness

private theorem dist_sq_toLp_two (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![x₂, y₂]) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]

private theorem mem_sphere_toLp_two {x y cx cy r : ℝ} (hr : 0 ≤ r)
    (h : (x - cx) ^ 2 + (y - cy) ^ 2 = r ^ 2) :
    (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) ∈
      (⟨WithLp.toLp 2 ![cx, cy], r⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) := by
  rw [EuclideanGeometry.mem_sphere, ← sq_eq_sq₀ dist_nonneg hr, dist_sq_toLp_two]
  exact h

private theorem power_toLp_two (x y cx cy r : ℝ) :
    (⟨WithLp.toLp 2 ![cx, cy], r⟩ :
      EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).power (WithLp.toLp 2 ![x, y]) =
      (x - cx) ^ 2 + (y - cy) ^ 2 - r ^ 2 := by
  rw [EuclideanGeometry.Sphere.power, dist_sq_toLp_two]

/-- Concrete planar benchmark witness on `EuclideanSpace ℝ (Fin 2)`: the circles centered at
`(-3, 0)` and `(3, 0)` of radius `5` meet at `S₁ = (0, 4)` and `S₂ = (0, -4)`, and for
`A = (4, 0)` the generalized Apollonius circle `genApolloniusCircle A Γ₁ Γ₂` equals both the
circumcircle of `Δ S₁ A S₂` and the circle centered at `(0, 0)` of radius `4`. -/
theorem exists_intersecting_circles_genApolloniusCircle_eq_circumsphere :
    ∃ (Γ₁ Γ₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
      (S₁ S₂ A : EuclideanSpace ℝ (Fin 2))
      (hTri : AffineIndependent ℝ ![S₁, A, S₂]),
      Γ₁ ≠ Γ₂ ∧ S₁ ≠ S₂ ∧ S₁ ∈ Γ₁ ∧ S₁ ∈ Γ₂ ∧ S₂ ∈ Γ₁ ∧ S₂ ∈ Γ₂ ∧
        Γ₁.power A ≠ Γ₂.power A ∧
        genApolloniusCircle A Γ₁ Γ₂ =
          (⟨![S₁, A, S₂], hTri⟩ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))).circumsphere ∧
        genApolloniusCircle A Γ₁ Γ₂ = ⟨WithLp.toLp 2 ![0, 0], 4⟩ := by
  let Γ₁ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![-3, 0], 5⟩
  let Γ₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![3, 0], 5⟩
  let S₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 4]
  let S₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -4]
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  have hne : Γ₁ ≠ Γ₂ := fun h ↦ by
    have h0 := congrArg (fun s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) ↦
      s.center 0) h
    simp only [Γ₁, Γ₂, Matrix.cons_val_zero] at h0; norm_num at h0
  have hS_ne : S₁ ≠ S₂ := fun h ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp only [S₁, S₂, Matrix.cons_val_one, Matrix.cons_val_zero] at h1; norm_num at h1
  have hS₁₁ : S₁ ∈ Γ₁ := mem_sphere_toLp_two (by norm_num) (by norm_num)
  have hS₁₂ : S₁ ∈ Γ₂ := mem_sphere_toLp_two (by norm_num) (by norm_num)
  have hS₂₁ : S₂ ∈ Γ₁ := mem_sphere_toLp_two (by norm_num) (by norm_num)
  have hS₂₂ : S₂ ∈ Γ₂ := mem_sphere_toLp_two (by norm_num) (by norm_num)
  have hTri : AffineIndependent ℝ ![S₁, A, S₂] := by
    rw [EuclideanGeometry.affineIndependent_fin_three_iff_linearIndependent_vsub,
      Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hg
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hg
    simp only [Fin.sum_univ_two, S₁, S₂, A, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul] at h0 h1
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcirc :=
    genApolloniusCircle_eq_circumsphere (EuclideanSpace ℝ (Fin 2)) hne hS₁₁ hS₁₂ hS₂₁ hS₂₂ hTri
  have hp₁ : Γ₁.power A = 24 := by
    change Γ₁.power (WithLp.toLp 2 ![4, 0]) = 24; rw [power_toLp_two]; norm_num
  have hp₂ : Γ₂.power A = -24 := by
    change Γ₂.power (WithLp.toLp 2 ![4, 0]) = -24; rw [power_toLp_two]; norm_num
  have hcenter :
      genApolloniusCenter (V := EuclideanSpace ℝ (Fin 2)) A Γ₁ Γ₂ = WithLp.toLp 2 ![0, 0] := by
    ext i; fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, genApolloniusCenter_def, hp₁, hp₂, Γ₁, Γ₂,
          vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        norm_num
  have hrad : genApolloniusRadius A Γ₁ Γ₂ = 4 := by
    rw [genApolloniusRadius_eq_dist (V := EuclideanSpace ℝ (Fin 2)) hcirc.1, hcenter,
      ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    change dist (WithLp.toLp 2 ![4, 0]) (WithLp.toLp 2 ![0, 0]) ^ 2 = 4 ^ 2
    rw [dist_sq_toLp_two]; norm_num
  exact ⟨Γ₁, Γ₂, S₁, S₂, A, hTri, hne, hS_ne, hS₁₁, hS₁₂, hS₂₁, hS₂₂, hcirc.1, hcirc.2,
    EuclideanGeometry.Sphere.ext hcenter hrad⟩

end PlanarCircumcircleWitness

end

end Papers.arxiv_2105_03673
