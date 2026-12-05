module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Dong Hong, Chun-Yen Shen, "The Group
   Action Method and Radial Projection", arXiv:2111.12327, https://arxiv.org/abs/2111.12327.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import PaperLib.MeasureTheory.RadialProjection.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Radial Projection, Unit Vector Sets, Angle Sets, and Salem Sets

Foundational definitions and geometric lemmas for Guo-Dong Hong and Chun-Yen Shen,
*The Group Action Method and Radial Projection* (`arXiv:2111.12327`, Sections 1 and 2.1),
built on canonical `EuclideanSpace.radialProj` (`PaperLib.MeasureTheory.RadialProjection.Basic`)
and `MeasureTheory.fourierMeasure` (`PaperLib.Analysis.Fourier.SpectralMeasure.Basic`).

## Main declarations

- `Papers.arxiv_2111_12327.radialProj_eq_iff_exists_translate_dilate`: equivalence of radial
  directions under positive dilations and translations in `ℝ^d`.
- `Papers.arxiv_2111_12327.lipschitzWith_radialProj_on_separated`: uniform Lipschitz bound for the
  radial projection map on positively separated subsets `E, F ⊆ ℝ^d`.
- `Papers.arxiv_2111_12327.unitVectorSet`: the set $\mathcal{S}(E) \subseteq \mathbb{S}^{d-1}$ of
  unit vectors spanned by distinct pairs of points in $E \subseteq \mathbb{R}^d$.
- `Papers.arxiv_2111_12327.triangleAngle`, `Papers.arxiv_2111_12327.angleSet`: interior
  triangle angles $\theta(x^1, x^2, x^3)$ at $x^1$ and the angle set $\mathcal{A}(E)$.
- `Papers.arxiv_2111_12327.IsSalemSet`: Fourier-decay characterization of Salem sets in
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2111_12327.le_dimH_closedBall`, `Papers.arxiv_2111_12327.isSalemSet_closedBall`:
  non-degenerate Salem set witness on closed Euclidean balls of positive radius.

## Source correspondence

- `main.tex` (Section 1, lines 175–222):
  - Radial projection $\pi_x(y)$ and spanned unit vector set $\mathcal{S}(E)$:
    `EuclideanSpace.radialProj`, `unitVectorSet`, `dimH_unitVectorSet_le_of_subset_subspace`.
  - Angle set $\mathcal{A}(E)$ and angle-direction representation:
    `triangleAngle`, `angleSet`, `mem_angleSet_imp_exists_mem_unitVectorSet`.
  - Salem set definition: `IsSalemSet`.
- `main.tex` (Section 2.1, lines 245–261, Remark 2.2):
  - Translation-dilation invariance of $\Phi(x, y)$:
    `radialProj_translate_dilate`, `radialProj_eq_iff_exists_translate_dilate`.
  - Lipschitz continuity on positively separated sets:
    `norm_radialProj_sub_radialProj_le`, `lipschitzWith_radialProj_on_separated`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2111_12327

section RadialProjection

variable {d : ℕ}

/-- Swapping the basepoint and target negates the radial projection direction. -/
theorem radialProj_neg_swap (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.radialProj x y = -EuclideanSpace.radialProj y x := by
  rw [EuclideanSpace.radialProj_def, EuclideanSpace.radialProj_def, ← neg_sub x y,
    norm_neg, smul_neg]

/-- Radial projection is invariant under positive dilations and translations:
`π_{t • x + z}(t • y + z) = π_x(y)` for `t > 0`. -/
theorem radialProj_translate_dilate {t : ℝ} (ht : 0 < t)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.radialProj (t • x + z) (t • y + z) = EuclideanSpace.radialProj x y := by
  have hsub : (t • y + z) - (t • x + z) = t • (y - x) := by
    rw [add_sub_add_right_eq_sub, ← smul_sub]
  rw [EuclideanSpace.radialProj_def, EuclideanSpace.radialProj_def, hsub, norm_smul,
    Real.norm_of_nonneg ht.le, mul_inv, smul_smul]
  congr 1
  field_simp

/-- Two nondegenerate pairs `(x, y)` and `(x', y')` in `ℝ^d` determine the same radial direction
if and only if one is obtained from the other by a positive dilation and a translation. -/
theorem radialProj_eq_iff_exists_translate_dilate {x y x' y' : EuclideanSpace ℝ (Fin d)}
    (hxy : x ≠ y) (hxy' : x' ≠ y') :
    EuclideanSpace.radialProj x y = EuclideanSpace.radialProj x' y' ↔
      ∃ (t : ℝ) (z : EuclideanSpace ℝ (Fin d)), 0 < t ∧ x = t • x' + z ∧ y = t • y' + z := by
  constructor
  · intro h
    have h1 : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)
    have h2 : ‖y' - x'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy'.symm)
    refine ⟨‖y - x‖ / ‖y' - x'‖, x - (‖y - x‖ / ‖y' - x'‖) • x',
      div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hxy'.symm)), ?_, ?_⟩
    · simp
    · have hvec : y - x = (‖y - x‖ / ‖y' - x'‖) • (y' - x') := by
        have h' : ‖y - x‖ • EuclideanSpace.radialProj x y =
            ‖y - x‖ • EuclideanSpace.radialProj x' y' := by rw [h]
        rw [EuclideanSpace.radialProj_def, EuclideanSpace.radialProj_def, smul_smul,
          mul_inv_cancel₀ h1, one_smul, smul_smul, ← div_eq_mul_inv] at h'
        exact h'
      calc
        y = x + (y - x) := (add_sub_cancel x y).symm
        _ = x + (‖y - x‖ / ‖y' - x'‖) • (y' - x') := by conv_lhs => rw [hvec]
        _ = (‖y - x‖ / ‖y' - x'‖) • y' + (x - (‖y - x‖ / ‖y' - x'‖) • x') := by
          rw [smul_sub]; abel
  · rintro ⟨t, z, ht, rfl, rfl⟩
    exact radialProj_translate_dilate ht x' y' z

/-- Pointwise Lipschitz bound for `u ↦ ‖u‖⁻¹ • u` on vectors of norm at least `δ > 0`. -/
theorem norm_radialProj_sub_radialProj_le {x y x' y' : EuclideanSpace ℝ (Fin d)}
    {δ : ℝ} (hδ : 0 < δ) (hxy : δ ≤ ‖y - x‖) (hxy' : δ ≤ ‖y' - x'‖) :
    ‖EuclideanSpace.radialProj x y - EuclideanSpace.radialProj x' y'‖ ≤
      (2 / δ) * (‖x - x'‖ + ‖y - y'‖) := by
  set u := y - x
  set v := y' - x'
  have hu : 0 < ‖u‖ := lt_of_lt_of_le hδ hxy
  have hv : 0 < ‖v‖ := lt_of_lt_of_le hδ hxy'
  have hdecomp : EuclideanSpace.radialProj x y - EuclideanSpace.radialProj x' y' =
      ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    simp only [EuclideanSpace.radialProj_def, smul_sub, sub_smul, u, v]
    abel_nf
  have h1 : ‖‖u‖⁻¹ • (u - v)‖ ≤ δ⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hxy) (norm_nonneg _)
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ δ⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv : |‖u‖⁻¹ - ‖v‖⁻¹| = |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) := by
      rw [inv_sub_inv hu.ne' hv.ne', abs_div, abs_of_pos (mul_pos hu hv)]
    rw [hinv, div_mul_eq_mul_div, mul_div_mul_right _ _ hv.ne']
    calc
      |‖v‖ - ‖u‖| / ‖u‖ ≤ ‖v - u‖ / ‖u‖ :=
        div_le_div_of_nonneg_right (abs_norm_sub_norm_le v u) hu.le
      _ = ‖u‖⁻¹ * ‖u - v‖ := by rw [div_eq_inv_mul, norm_sub_rev v u]
      _ ≤ δ⁻¹ * ‖u - v‖ := mul_le_mul_of_nonneg_right (inv_anti₀ hδ hxy) (norm_nonneg _)
  have huv : ‖u - v‖ ≤ ‖x - x'‖ + ‖y - y'‖ := by
    have : u - v = (y - y') - (x - x') := by simp only [u, v]; abel
    rw [this]
    calc
      ‖(y - y') - (x - x')‖ ≤ ‖y - y'‖ + ‖x - x'‖ := norm_sub_le _ _
      _ = ‖x - x'‖ + ‖y - y'‖ := add_comm _ _
  calc
    ‖EuclideanSpace.radialProj x y - EuclideanSpace.radialProj x' y'‖
        ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := by
          rw [hdecomp]; exact norm_add_le _ _
    _ ≤ δ⁻¹ * ‖u - v‖ + δ⁻¹ * ‖u - v‖ := add_le_add h1 h2
    _ = (2 / δ) * ‖u - v‖ := by ring
    _ ≤ (2 / δ) * (‖x - x'‖ + ‖y - y'‖) :=
        mul_le_mul_of_nonneg_left huv (by positivity)

/-- On positively separated subsets `E, F ⊆ ℝ^d` (`δ ≤ dist x y` for all `x ∈ E, y ∈ F`),
the radial projection map `(x, y) ↦ EuclideanSpace.radialProj x y` is Lipschitz on `E ×ˢ F`. -/
theorem lipschitzWith_radialProj_on_separated {E F : Set (EuclideanSpace ℝ (Fin d))}
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ E, ∀ y ∈ F, δ ≤ dist x y) :
    LipschitzOnWith (Real.toNNReal (4 / δ))
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        EuclideanSpace.radialProj p.1 p.2)
      (E ×ˢ F) := by
  intro p hp q hq
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have hp_norm : δ ≤ ‖p.2 - p.1‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact hsep p.1 hp.1 p.2 hp.2
  have hq_norm : δ ≤ ‖q.2 - q.1‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact hsep q.1 hq.1 q.2 hq.2
  rw [dist_eq_norm]
  calc
    ‖EuclideanSpace.radialProj p.1 p.2 - EuclideanSpace.radialProj q.1 q.2‖
        ≤ (2 / δ) * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) :=
          norm_radialProj_sub_radialProj_le hδ hp_norm hq_norm
    _ ≤ (2 / δ) * (dist p q + dist p q) := by
          gcongr
          · rw [← dist_eq_norm]; exact le_max_left _ _
          · rw [← dist_eq_norm]; exact le_max_right _ _
    _ = 4 / δ * dist p q := by ring

/-- The set `𝒮(E) ⊆ 𝕊^{d-1}` of unit vectors spanned by distinct pairs of points in `E ⊆ ℝ^d`. -/
def unitVectorSet (E : Set (EuclideanSpace ℝ (Fin d))) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {u | ∃ x ∈ E, ∃ y ∈ E, ∃ hxy : x ≠ y,
    (⟨EuclideanSpace.radialProj x y, EuclideanSpace.radialProj_mem_sphere_of_ne hxy.symm⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = u}

lemma mem_unitVectorSet_iff {E : Set (EuclideanSpace ℝ (Fin d))}
    {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    u ∈ unitVectorSet E ↔
      ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧
        EuclideanSpace.radialProj x y = (u : EuclideanSpace ℝ (Fin d)) := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro ⟨x, hx, y, hy, hxy, hu⟩
    exact ⟨x, hx, y, hy, hxy, Subtype.ext hu⟩

/-- Monotonicity of `unitVectorSet` with respect to set inclusion. -/
theorem unitVectorSet_mono {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    unitVectorSet E ⊆ unitVectorSet F := by
  rintro u ⟨x, hx, y, hy, hxy, rfl⟩
  exact ⟨x, hEF hx, y, hEF hy, hxy, rfl⟩

/-- Every radial projection from a basepoint `x ∈ E` maps `E \ {x}` into `unitVectorSet E`. -/
theorem radialProj_mem_unitVectorSet {E : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ E) (hy : y ∈ E) (hxy : x ≠ y) :
    (⟨EuclideanSpace.radialProj x y, EuclideanSpace.radialProj_mem_sphere_of_ne hxy.symm⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈ unitVectorSet E :=
  ⟨x, hx, y, hy, hxy, rfl⟩

/-- If `E` is contained in a linear subspace `W` of `ℝ^d`, then the ambient image of
`unitVectorSet E` lies in `W` and has Hausdorff dimension at most `finrank ℝ W`. -/
theorem dimH_unitVectorSet_le_of_subset_subspace
    {E : Set (EuclideanSpace ℝ (Fin d))} {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hEW : E ⊆ (W : Set (EuclideanSpace ℝ (Fin d)))) :
    dimH ((↑) '' unitVectorSet E : Set (EuclideanSpace ℝ (Fin d))) ≤
      (Module.finrank ℝ W : ℝ≥0∞) := by
  have hsub : ((↑) '' unitVectorSet E : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W : Set _) := by
    rintro _ ⟨u, hu, rfl⟩
    rcases mem_unitVectorSet_iff.mp hu with ⟨x, hx, y, hy, _, hxyu⟩
    rw [← hxyu, EuclideanSpace.radialProj_def]
    exact W.smul_mem _ (W.sub_mem (hEW hy) (hEW hx))
  have hW_eq : (W : Set (EuclideanSpace ℝ (Fin d))) = Subtype.val '' (univ : Set W) := by
    ext z
    simp
  calc
    dimH ((↑) '' unitVectorSet E : Set (EuclideanSpace ℝ (Fin d)))
        ≤ dimH (W : Set (EuclideanSpace ℝ (Fin d))) := dimH_mono hsub
    _ = dimH (univ : Set W) := by
        rw [hW_eq, isometry_subtype_coe.dimH_image]
    _ = (Module.finrank ℝ W : ℝ≥0∞) := Real.dimH_univ_eq_finrank W

/-- The interior angle `θ(x¹, x², x³)` at vertex `x¹` of the triangle `x¹ x² x³` in `ℝ^d`. -/
noncomputable def triangleAngle (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  EuclideanGeometry.angle x₂ x₁ x₃

lemma triangleAngle_def (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) :
    triangleAngle x₁ x₂ x₃ = EuclideanGeometry.angle x₂ x₁ x₃ :=
  rfl

/-- The angle set `𝒜(E) ⊆ ℝ` determined by triples of distinct points in `E ⊆ ℝ^d`. -/
def angleSet (E : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {θ | ∃ x₁ ∈ E, ∃ x₂ ∈ E, ∃ x₃ ∈ E,
    x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ triangleAngle x₁ x₂ x₃ = θ}

lemma mem_angleSet_iff {E : Set (EuclideanSpace ℝ (Fin d))} {θ : ℝ} :
    θ ∈ angleSet E ↔
      ∃ x₁ ∈ E, ∃ x₂ ∈ E, ∃ x₃ ∈ E,
        x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ triangleAngle x₁ x₂ x₃ = θ :=
  Iff.rfl

/-- Monotonicity of `angleSet` with respect to set inclusion. -/
theorem angleSet_mono {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    angleSet E ⊆ angleSet F := by
  rintro θ ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23, rfl⟩
  exact ⟨x₁, hEF hx₁, x₂, hEF hx₂, x₃, hEF hx₃, h12, h13, h23, rfl⟩

/-- Every angle in `angleSet E` is realized as the unoriented angle between two unit vectors in
`unitVectorSet E`. -/
theorem mem_angleSet_imp_exists_mem_unitVectorSet {E : Set (EuclideanSpace ℝ (Fin d))}
    {θ : ℝ} (hθ : θ ∈ angleSet E) :
    ∃ u ∈ unitVectorSet E, ∃ v ∈ unitVectorSet E,
      InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin d))
        (v : EuclideanSpace ℝ (Fin d)) = θ := by
  rcases hθ with ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, _, rfl⟩
  refine ⟨⟨EuclideanSpace.radialProj x₁ x₂, EuclideanSpace.radialProj_mem_sphere_of_ne h12.symm⟩,
    radialProj_mem_unitVectorSet hx₁ hx₂ h12,
    ⟨EuclideanSpace.radialProj x₁ x₃, EuclideanSpace.radialProj_mem_sphere_of_ne h13.symm⟩,
    radialProj_mem_unitVectorSet hx₁ hx₃ h13, ?_⟩
  change InnerProductGeometry.angle
      (EuclideanSpace.radialProj x₁ x₂) (EuclideanSpace.radialProj x₁ x₃) =
    InnerProductGeometry.angle (x₂ -ᵥ x₁) (x₃ -ᵥ x₁)
  rw [vsub_eq_sub, vsub_eq_sub, EuclideanSpace.radialProj_def, EuclideanSpace.radialProj_def,
    InnerProductGeometry.angle_smul_left_of_pos _ _
      (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h12.symm))),
    InnerProductGeometry.angle_smul_right_of_pos _ _
      (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h13.symm)))]

/-- Pointwise identification between `MeasureTheory.expChar ξ x` and `𝐞 (-⟪x, ξ⟫)`. -/
lemma expChar_eq_fourierChar (ξ x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.expChar ξ x = (𝐞 (-⟪x, ξ⟫) : ℂ) := by
  rw [MeasureTheory.expChar_def, Real.fourierChar_apply, real_inner_comm]
  congr 1
  push_cast
  ring

/-- A set `E ⊆ ℝ^d` is a Salem set if for every exponent `0 ≤ s` with `ENNReal.ofReal s < dimH E`,
there exists a finite nonzero Borel measure `μ` supported on `E` whose Fourier transform satisfies
the power-law decay `‖MeasureTheory.fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-s / 2)` for all nonzero
`ξ ∈ ℝ^d`. -/
def IsSalemSet (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < dimH E →
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))) (C : ℝ),
      IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Eᶜ = 0 ∧ 0 < C ∧
        ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
          ‖MeasureTheory.fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-s / 2)

lemma isSalemSet_def (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsSalemSet E =
      (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal s < dimH E →
        ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))) (C : ℝ),
          IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Eᶜ = 0 ∧ 0 < C ∧
            ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
              ‖MeasureTheory.fourierMeasure μ ξ‖ ≤ C * ‖ξ‖ ^ (-s / 2)) :=
  rfl

/-- Every singleton in `ℝ^d` is trivially a Salem set because `dimH {x} = 0` admits no `s`
with `ENNReal.ofReal s < 0`. -/
theorem isSalemSet_singleton (x : EuclideanSpace ℝ (Fin d)) : IsSalemSet ({x} : Set _) := by
  intro s _ hs
  simp at hs

/-- Every closed Euclidean ball `closedBall c r` of positive radius `r > 0` in `ℝ^d` has
Hausdorff dimension at least `d`. -/
theorem le_dimH_closedBall (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (d : ℝ≥0∞) ≤ dimH (closedBall c r) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := (volume : Measure E).restrict (closedBall c r)
  let C : ℝ≥0∞ := (volume (ball (0 : E) 1) / 2 ^ d) * 2 ^ d
  have hC_top : C ≠ ⊤ :=
    ENNReal.mul_ne_top (EuclideanSpace.volume_ball_div_two_pow_ne_top d)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hFrost : IsFrostmanMeasure μ (d : ℝ) C 1 := by
    refine isFrostmanMeasure_of_closedBall_le (r₀ := 1) zero_lt_one hC_top fun x ρ _ ↦ ?_
    calc μ (closedBall x (ρ : ℝ))
        ≤ volume (closedBall x (ρ : ℝ)) := Measure.restrict_apply_le _ _
      _ = (volume (ball (0 : E) 1) / 2 ^ d) * ENNReal.ofReal (2 * (ρ : ℝ)) ^ (d : ℝ) :=
          EuclideanSpace.volume_closedBall_eq_div_mul x ρ.coe_nonneg
      _ = (volume (ball (0 : E) 1) / 2 ^ d) * (2 * (ρ : ℝ≥0∞)) ^ (d : ℝ) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
      _ = C * (ρ : ℝ≥0∞) ^ (d : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg d), ENNReal.rpow_natCast,
            mul_assoc]
  have hμ_pos : μ (closedBall c r) ≠ 0 := by
    rw [Measure.restrict_apply_self, EuclideanSpace.volume_closedBall_eq_div_mul c hr.le]
    refine mul_ne_zero (EuclideanSpace.volume_ball_div_two_pow_ne_zero d) ?_
    have h2r_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * r) := ENNReal.ofReal_pos.mpr (by linarith)
    exact (ENNReal.rpow_pos h2r_pos ENNReal.ofReal_ne_top).ne'
  simpa [ENNReal.ofReal_natCast] using hFrost.ofReal_le_dimH hμ_pos

open scoped SchwartzMap in
/-- Every closed Euclidean ball `closedBall c r` of positive radius `r > 0` in `ℝ^d` is a Salem
set. -/
theorem isSalemSet_closedBall (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsSalemSet (closedBall c r) := by
  intro s hs0 _
  let E := EuclideanSpace ℝ (Fin d)
  let b : ContDiffBump c := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ : 𝓢(E, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  let μ : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (b x))
  have hμ_le : μ univ ≤ volume (closedBall c r) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_indicator_one measurableSet_closedBall]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ closedBall c r
    · rw [indicator_of_mem hx]
      simp only [Pi.one_apply, ENNReal.ofReal_le_one]
      exact b.le_one
    · have hdist : b.rOut ≤ dist x c := by
        simpa [b, mem_closedBall] using le_of_not_ge hx
      rw [indicator_of_notMem hx, b.zero_of_le_dist hdist, ENNReal.ofReal_zero]
  have hμ_fin : IsFiniteMeasure μ := ⟨hμ_le.trans_lt measure_closedBall_lt_top⟩
  have hμ_supp : μ (closedBall c r)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_closedBall.compl]
    have hzero : ∀ x ∈ (closedBall c r)ᶜ, ENNReal.ofReal (b x) = 0 := fun x hx ↦ by
      have hdist : b.rOut ≤ dist x c := by simpa [b, mem_closedBall] using (le_of_not_ge hx)
      rw [b.zero_of_le_dist hdist, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_closedBall.compl hzero]
    simp
  have hμ_ne : μ ≠ 0 := by
    have hvol_pos : volume (closedBall c (r / 2)) ≠ 0 := by
      rw [EuclideanSpace.volume_closedBall_eq_div_mul c (half_pos hr).le]
      refine mul_ne_zero (EuclideanSpace.volume_ball_div_two_pow_ne_zero d) ?_
      have hr_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * (r / 2)) :=
        ENNReal.ofReal_pos.mpr (by linarith)
      exact (ENNReal.rpow_pos hr_pos ENNReal.ofReal_ne_top).ne'
    have hvol_le : volume (closedBall c (r / 2)) ≤ μ univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← lintegral_indicator_one measurableSet_closedBall]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ closedBall c (r / 2)
      · rw [indicator_of_mem hx]
        simp only [Pi.one_apply]
        rw [b.one_of_mem_closedBall (by simpa [b] using hx), ENNReal.ofReal_one]
      · rw [indicator_of_notMem hx]
        exact zero_le
    intro h0
    have hμu : μ univ = 0 := by simp [h0]
    exact hvol_pos (le_antisymm (hvol_le.trans_eq hμu) zero_le)
  let ψℂ : 𝓢(E, ℂ) := ψ.postcompCLM Complex.ofRealCLM
  let Fψ : 𝓢(E, ℂ) := 𝓕 ψℂ
  let k : ℕ := Nat.ceil (s / 2)
  obtain ⟨Ck, _, hCk⟩ := Fψ.decay k 0
  let C : ℝ := max 1 (max Ck (μ.real univ))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfour_eq : ∀ ξ : E, MeasureTheory.fourierMeasure μ ξ = Fψ ξ := fun ξ ↦ by
    have h1 : MeasureTheory.fourierMeasure μ ξ =
        ∫ x : E, (ENNReal.ofReal (b x)).toReal • (𝐞 (-⟪x, ξ⟫) : ℂ) := by
      rw [MeasureTheory.fourierMeasure_def]
      simp_rw [expChar_eq_fourierChar]
      exact integral_withDensity_eq_integral_toReal_smul
        (f := fun x : E ↦ ENNReal.ofReal (b x))
        (g := fun x : E ↦ (𝐞 (-⟪x, ξ⟫) : ℂ))
        (ENNReal.measurable_ofReal.comp b.continuous.measurable)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
    have h2 : Fψ ξ = ∫ x : E, 𝐞 (-⟪x, ξ⟫) • ψℂ x := by
      change (𝓕 ψℂ) ξ = _
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    rw [h1, h2]
    congr 1 with x
    rw [ENNReal.toReal_ofReal b.nonneg, Complex.real_smul, Circle.smul_def, mul_comm]
    rfl
  refine ⟨μ, C, hμ_fin, hμ_ne, hμ_supp, hC_pos, fun ξ hξ ↦ ?_⟩
  rcases lt_or_ge ‖ξ‖ 1 with hξ_lt | hξ_ge
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hrpow : 1 ≤ ‖ξ‖ ^ (-s / 2) := by
      have h0 : (‖ξ‖ : ℝ) ^ (-s / 2) ≥ ‖ξ‖ ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hξ_pos hξ_lt.le (by linarith)
      simpa using h0
    calc ‖MeasureTheory.fourierMeasure μ ξ‖
        ≤ μ.real univ := MeasureTheory.norm_fourierMeasure_le μ ξ
      _ ≤ C * 1 := by
          rw [mul_one]
          exact (le_max_right Ck (μ.real univ)).trans (le_max_right 1 _)
      _ ≤ C * ‖ξ‖ ^ (-s / 2) := mul_le_mul_of_nonneg_left hrpow hC_pos.le
  · have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hξ_ge
    have hpow_pos : 0 < ‖ξ‖ ^ k := pow_pos hξ_pos k
    have hdec := hCk ξ
    rw [norm_iteratedFDeriv_zero] at hdec
    have hF_le : ‖Fψ ξ‖ ≤ Ck * ‖ξ‖ ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg hξ_pos.le, Real.rpow_natCast,
        ← div_eq_mul_inv, le_div_iff₀ hpow_pos, mul_comm]
      exact hdec
    have hk_ge : s / 2 ≤ (k : ℝ) := Nat.le_ceil (s / 2)
    have hrpow_le : ‖ξ‖ ^ (-(k : ℝ)) ≤ ‖ξ‖ ^ (-s / 2) :=
      Real.rpow_le_rpow_of_exponent_le hξ_ge (by linarith)
    calc ‖MeasureTheory.fourierMeasure μ ξ‖
        = ‖Fψ ξ‖ := by rw [hfour_eq ξ]
      _ ≤ Ck * ‖ξ‖ ^ (-(k : ℝ)) := hF_le
      _ ≤ C * ‖ξ‖ ^ (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_right ((le_max_left Ck _).trans (le_max_right 1 _))
            (Real.rpow_nonneg hξ_pos.le _)
      _ ≤ C * ‖ξ‖ ^ (-s / 2) := mul_le_mul_of_nonneg_left hrpow_le hC_pos.le

end RadialProjection

end Papers.arxiv_2111_12327
