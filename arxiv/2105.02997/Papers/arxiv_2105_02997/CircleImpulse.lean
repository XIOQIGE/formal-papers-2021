module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brad Osgood, "A Note on the Convolution of
   Circle Impulses", arXiv:2105.02997 (v1), https://arxiv.org/abs/2105.02997. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Analysis.Distribution.SphereSingleLayer
public import PaperLib.Analysis.Fourier.SphereFourier.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2105_02997.DeltaZeros
public import Papers.arxiv_2105_02997.NeumannBessel
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Circle Measures, Circle Impulses, Pullbacks, and Shifted Convolutions

This module formalizes Section II ("Definitions and Background") and Section II.A ("Use of
Pullbacks") of Brad Osgood, *A Note on the Convolution of Circle Impulses* (`arXiv:2105.02997v1`).

We define the arclength measure `circleMeasure b R` on $C = \{x \in \mathbb{R}^2 : \|x - b\| = R\}$
via `1`-dimensional Hausdorff measure, its real distribution `circleImpulse b R`
(``), and its complex tempered distribution `circleImpulseTempered b R`.
We establish the uniform sphere-measure, polar-angle, translation, central-symmetry, and orthogonal
isometry properties of `circleMeasure`, prove the approximate-identity pullback characterization
$\delta_C = g^\pullback \delta$ along $g(x) = \|x - b\| - R$ (together with the $(2R)^{-1}$ scaling
remark for $\|x - b\|^2 - R^2$), and prove the shift-pullback and shifted-convolution identity
``.

## Main declarations

* `Papers.arxiv_2105_02997.circleMeasure`, `Papers.arxiv_2105_02997.circleImpulse`,
  `Papers.arxiv_2105_02997.circleImpulseTempered`:
  arclength measure and distributional circle impulses on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2105_02997.circleMeasure_eq_smul_map_uniformSphere`,
  `Papers.arxiv_2105_02997.circleMeasure_eq_smul_map_polarVec2D`,
  `Papers.arxiv_2105_02997.integral_circleMeasure`,
  `Papers.arxiv_2105_02997.circleImpulse_apply_eq_intervalIntegral`:
  canonical sphere-measure and polar-angle parametrizations of `circleMeasure` and `circleImpulse`.
* `Papers.arxiv_2105_02997.circleMeasure_map_add`,
  `Papers.arxiv_2105_02997.circleMeasure_map_neg`,
  `Papers.arxiv_2105_02997.circleMeasure_map_linearIsometryEquiv`,
  `Papers.arxiv_2105_02997.isSingleLayer_circleImpulseTempered_zero_one`:
  translation, antipodal, orthogonal, and single-layer properties of circle measures and impulses.
* `Papers.arxiv_2105_02997.shiftTestFunCLM`, `Papers.arxiv_2105_02997.shiftPullback`,
  `Papers.arxiv_2105_02997.shiftMeasure`, `Papers.arxiv_2105_02997.shiftPullbackTempered`,
  `Papers.arxiv_2105_02997.shiftMeasure_conv`,
  `Papers.arxiv_2105_02997.shiftPullbackTempered_conv`:
  shift pullbacks $\tau_b^\pullback$ and shifted-convolution identity
  ``.
* `Papers.arxiv_2105_02997.tendsto_approxIdentity_circleDist`,
  `Papers.arxiv_2105_02997.tendsto_approxIdentity_circleDistSq`,
  `Papers.arxiv_2105_02997.norm_gradient_circleDist_eq_one`,
  `Papers.arxiv_2105_02997.norm_gradient_circleDistSq_eq`:
  approximate-identity pullback $\delta_C = g^\pullback \delta$ along $\|x - b\| - R$ and scaling
  along $\|x - b\|^2 - R^2$.

## Source correspondence

* `circle_convolution.tex` Section II (``):
  `circleMeasure`, `circleImpulse`, `circleImpulse_apply`,
  `circleImpulse_apply_eq_intervalIntegral`.
* `circle_convolution.tex` Section II.A ($\delta_C = g^\pullback \delta$ and
  ``):
  `tendsto_approxIdentity_circleDist`, `tendsto_approxIdentity_circleDistSq`,
  `shiftPullback_circleImpulse`, `shiftMeasure_conv`, `shiftPullbackTempered_conv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_02997

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions FourierTransform InnerProductSpace Real SchwartzMap Topology

private lemma two_pi_pos_imp : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma two_pi_ne_zero_imp : (2 * Real.pi : ℝ) ≠ 0 := two_pi_pos_imp.ne'

private lemma finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  simp

private lemma one_sub_finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by
  simp

private lemma toSphere_plane_univ :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere Set.univ =
      ENNReal.ofReal (2 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_plane]
  norm_num [Real.Gamma_one]

/-! ### Circle arclength measure and circle impulse distribution (``) -/

/-- Arclength measure along the circle `Metric.sphere b R` in `EuclideanSpace ℝ (Fin 2)`, defined
as `1`-dimensional Euclidean Hausdorff measure `μHE[1]` (which coincides with `μH[1]`) restricted to
the circle. -/
def circleMeasure (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.sphere b R)

/-- Unfolding identity for `circleMeasure`. -/
theorem circleMeasure_def (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    circleMeasure b R =
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.sphere b R) := by
  rfl

/-- `circleMeasure` coincides with the restriction of standard `1`-dimensional Hausdorff measure
`μH[1]` to the circle. -/
theorem circleMeasure_eq_hausdorffMeasure (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    circleMeasure b R =
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.sphere b R) := by
  rw [circleMeasure_def, Measure.euclideanHausdorffMeasure_one]

private lemma euclideanHausdorffMeasure_one_singleton (b : EuclideanSpace ℝ (Fin 2)) :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) {b} = 0 := by
  rcases Measure.euclideanHausdorffMeasure_zero_or_top zero_lt_one ({b} :
      Set (EuclideanSpace ℝ (Fin 2))) with h0 | htop
  · exact h0
  · exfalso
    rw [Measure.euclideanHausdorffMeasure_zero, TauCeti.hausdorffMeasure_zero_eq_count,
      Measure.count_singleton] at htop
    exact ENNReal.one_ne_top htop

/-- For `R > 0`, `circleMeasure b R` is `(2π R)` times the pushforward of `uniformSphereMeasure`
under `u ↦ b + R • u`. -/
theorem circleMeasure_eq_smul_map_uniformSphere (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) :
    circleMeasure b R =
      ENNReal.ofReal (2 * Real.pi * R) •
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).map
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ b + R • (u : _)) := by
  have hmeas_coe : Measurable
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) :=
    continuous_subtype_val.measurable
  have hmeas_aff : Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦ b + R • u) := by fun_prop
  have htoSphere :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
        ENNReal.ofReal (2 * Real.pi) •
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, toSphere_plane_univ, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr two_pi_pos_imp).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hsph :
      (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.sphere 0 1) =
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.map (↑) := by
    convert TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := EuclideanSpace ℝ (Fin 2))
    simp
  rw [circleMeasure_def, TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map 1 b hR,
    hsph, pow_one, Measure.map_map hmeas_aff hmeas_coe, htoSphere,
    Measure.map_smul _ (hmeas_aff.comp hmeas_coe).aemeasurable, smul_smul,
    ← ENNReal.ofReal_mul hR.le, mul_comm R (2 * Real.pi)]
  rfl

/-- Total arclength of the circle `Metric.sphere b R` for `0 ≤ R`: `2 * π * R`. -/
@[simp]
theorem circleMeasure_univ (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) :
    circleMeasure b R Set.univ = ENNReal.ofReal (2 * Real.pi * R) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [circleMeasure_def, euclideanHausdorffMeasure_one_singleton]
  · rw [circleMeasure_eq_smul_map_uniformSphere b hRpos, smul_apply, smul_eq_mul]
    have hprob : IsProbabilityMeasure
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).map
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ b + R • (u : _))) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    rw [measure_univ, mul_one]

/-- Every `circleMeasure b R` is a finite measure. -/
theorem isFiniteMeasure_circleMeasure (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    IsFiniteMeasure (circleMeasure b R) := by
  refine ⟨?_⟩
  rcases le_total 0 R with hR | hR
  · rw [circleMeasure_univ b hR]
    exact ENNReal.ofReal_lt_top
  · rcases eq_or_lt_of_le hR with rfl | hRneg
    · rw [circleMeasure_univ b le_rfl]
      exact ENNReal.ofReal_lt_top
    · rw [circleMeasure_def, Metric.sphere_eq_empty_of_neg hRneg, Measure.restrict_empty]
      simp

scoped instance instIsFiniteMeasureCircleMeasure (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    IsFiniteMeasure (circleMeasure b R) :=
  isFiniteMeasure_circleMeasure b R

/-- Real total mass `(circleMeasure b R).real univ = 2 * π * R` for `0 ≤ R`. -/
theorem circleMeasure_real_univ (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R) :
    (circleMeasure b R).real Set.univ = 2 * Real.pi * R := by
  rw [Measure.real, circleMeasure_univ b hR, ENNReal.toReal_ofReal (by positivity)]

private lemma charFun_circleMeasure_unit (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (circleMeasure 0 1) ξ = 2 * (Real.pi : ℂ) * (Real.besselJ 0 ‖ξ‖ : ℂ) := by
  have hmeas : Measurable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (0 : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ) • (u : _)) := by fun_prop
  rw [charFun_apply, circleMeasure_eq_smul_map_uniformSphere 0 zero_lt_one, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), mul_one,
    integral_map hmeas.aemeasurable (by fun_prop)]
  simp only [zero_add, one_smul]
  let v : EuclideanSpace ℝ (Fin 2) := (-(2 * Real.pi)⁻¹) • ξ
  have hint_eq :
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp ((⟪(u : EuclideanSpace ℝ (Fin 2)), ξ⟫_ℝ : ℂ) * Complex.I)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) =
      sphereMeasureFourier 2 v := by
    rw [sphereMeasureFourier_def]
    refine integral_congr_ae
      (ae_of_all (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) fun u ↦ ?_)
    dsimp only
    congr 1
    have hinner : -2 * Real.pi * ⟪v, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
        ⟪(u : EuclideanSpace ℝ (Fin 2)), ξ⟫_ℝ := by
      dsimp only [v]
      rw [real_inner_smul_left, real_inner_comm]
      field_simp [two_pi_ne_zero_imp]
    rw [← hinner]
    push_cast
    ring
  rw [hint_eq, sphereMeasureFourier_two]
  have hnorm : 2 * Real.pi * ‖v‖ = ‖ξ‖ := by
    dsimp only [v]
    rw [norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg two_pi_pos_imp.le]
    field_simp [two_pi_ne_zero_imp]
  rw [hnorm, Complex.real_smul]
  push_cast
  ring

private lemma charFun_polarVec2D_unit (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (((volume : Measure ℝ).restrict (Set.Ioo 0 (2 * Real.pi))).map (polarVec2D 1)) ξ =
      2 * (Real.pi : ℂ) * (Real.besselJ 0 ‖ξ‖ : ℂ) := by
  rw [charFun_apply,
    integral_map (continuous_polarVec2D_right 1).measurable.aemeasurable (by fun_prop),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le two_pi_pos_imp.le]
  have hcongr :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((⟪polarVec2D 1 θ, ξ⟫_ℝ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (((-ξ 0) * Real.cos θ + (-ξ 1) * Real.sin θ : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hinner : ⟪polarVec2D 1 θ, ξ⟫_ℝ = Real.cos θ * ξ 0 + Real.sin θ * ξ 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [polarVec2D_apply_zero, polarVec2D_apply_one]
      ring
    rw [hinner]
    congr 1
    push_cast
    ring
  rw [hcongr, integral_zero_two_pi_exp_cos_sin]
  have hnorm : Real.sqrt ((-ξ 0) ^ 2 + (-ξ 1) ^ 2) = ‖ξ‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [sq]
  rw [hnorm]

private lemma circleMeasure_zero_one_eq_map_polarVec2D :
    circleMeasure 0 1 =
      ((volume : Measure ℝ).restrict (Set.Ioo 0 (2 * Real.pi))).map (polarVec2D 1) := by
  have hfin₀ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))) := by
    refine ⟨?_⟩
    simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_lt_top
  have hfin : IsFiniteMeasure
      (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).map (polarVec2D 1)) :=
    Measure.isFiniteMeasure_map _ _
  exact Measure.ext_of_charFun (funext fun ξ ↦
    (charFun_circleMeasure_unit ξ).trans (charFun_polarVec2D_unit ξ).symm)

/-- For `R > 0`, `circleMeasure b R` is `R` times the pushforward of `1`-dimensional Lebesgue
measure on `(0, 2π)` under `θ ↦ b + polarVec2D R θ`. -/
theorem circleMeasure_eq_smul_map_polarVec2D (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) :
    circleMeasure b R =
      ENNReal.ofReal R •
        ((volume : Measure ℝ).restrict (Set.Ioo 0 (2 * Real.pi))).map
          (fun θ ↦ b + polarVec2D R θ) := by
  rw [circleMeasure_def, TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map 1 b hR,
    pow_one, ← circleMeasure_def, circleMeasure_zero_one_eq_map_polarVec2D,
    Measure.map_map (by fun_prop) (continuous_polarVec2D_right 1).measurable]
  congr 2
  ext θ
  simp [smul_polarVec2D]

/-- Integration against `circleMeasure b R` for `R > 0` reduces to the polar-angle integral
`R • ∫ θ in 0..(2π), f (b + polarVec2D R θ)`. -/
theorem integral_circleMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R) {f : EuclideanSpace ℝ (Fin 2) → F}
    (hf : Continuous f) :
    ∫ x, f x ∂(circleMeasure b R) =
      R • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (b + polarVec2D R θ) := by
  rw [circleMeasure_eq_smul_map_polarVec2D b hR, integral_smul_measure,
    ENNReal.toReal_ofReal hR.le,
    integral_map (by fun_prop) hf.aestronglyMeasurable,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le two_pi_pos_imp.le]

/-- Translation invariance of `circleMeasure`:
`(circleMeasure 0 R).map (· + b) = circleMeasure b R`. -/
theorem circleMeasure_map_add (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (circleMeasure 0 R).map (· + b) = circleMeasure b R := by
  rw [circleMeasure_def, circleMeasure_def]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.restrict_apply (hs.preimage (by fun_prop)),
    Measure.restrict_apply hs]
  have him : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x + b) '' ((· + b) ⁻¹' s ∩ Metric.sphere 0 R) =
      s ∩ Metric.sphere b R := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxs, hx0⟩, rfl⟩
      exact ⟨hxs, by simpa [Metric.mem_sphere, dist_eq_norm] using hx0⟩
    · rintro ⟨hys, hyb⟩
      refine ⟨y - b, ⟨by simpa using hys, ?_⟩, sub_add_cancel y b⟩
      simpa [Metric.mem_sphere, dist_eq_norm] using hyb
  rw [← him]
  change (μHE[1] : Measure _) _ = (μHE[1] : Measure _) ((IsometryEquiv.addRight b) '' _)
  rw [← (IsometryEquiv.addRight b).isometry.euclideanHausdorffMeasure_image]

/-- Central symmetry of the origin-centered circle measure under `x ↦ -x`. -/
theorem circleMeasure_map_neg (R : ℝ) :
    (circleMeasure 0 R).map Neg.neg = circleMeasure 0 R := by
  ext s hs
  rw [Measure.map_apply continuous_neg.measurable hs, circleMeasure_def,
    Measure.restrict_apply (hs.preimage continuous_neg.measurable),
    Measure.restrict_apply hs,
    ← (IsometryEquiv.neg (EuclideanSpace ℝ (Fin 2))).isometry.euclideanHausdorffMeasure_image]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxs, hx0⟩, rfl⟩
    exact ⟨hxs, by simpa [Metric.mem_sphere] using hx0⟩
  · rintro ⟨hys, hy0⟩
    exact ⟨-y, ⟨by simpa using hys, by simpa [Metric.mem_sphere] using hy0⟩, neg_neg y⟩

/-- Orthogonal invariance of the origin-centered circle measure under any linear isometry `A`. -/
theorem circleMeasure_map_linearIsometryEquiv
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    (circleMeasure 0 R).map A = circleMeasure 0 R := by
  ext s hs
  rw [Measure.map_apply A.continuous.measurable hs, circleMeasure_def,
    Measure.restrict_apply (hs.preimage A.continuous.measurable),
    Measure.restrict_apply hs, ← A.isometry.euclideanHausdorffMeasure_image]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxs, hx0⟩, rfl⟩
    exact ⟨hxs, by simpa [Metric.mem_sphere, dist_eq_norm] using hx0⟩
  · rintro ⟨hys, hy0⟩
    refine ⟨A.symm y, ⟨by simpa using hys, ?_⟩, A.apply_symm_apply y⟩
    simpa [Metric.mem_sphere, dist_eq_norm] using hy0

/-- Real circle impulse distribution $\delta_C \in \mathcal{D}'(\mathbb{R}^2, \mathbb{R})$
for the circle $C = \{x : \|x - b\| = R\}$ (``). -/
def circleImpulse (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    𝓓'((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
  Distribution.ofFun ⊤ (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (circleMeasure b R) ⊤

/-- Unfolding identity for `circleImpulse`. -/
theorem circleImpulse_def (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    circleImpulse b R =
      Distribution.ofFun ⊤ (1 : EuclideanSpace ℝ (Fin 2) → ℝ) (circleMeasure b R) ⊤ := by
  rw [circleImpulse]

/-- Arclength pairing formula (``):
$\langle \delta_C, \varphi \rangle = \int_C \varphi \, ds$. -/
theorem circleImpulse_apply (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    circleImpulse b R φ = ∫ x in Metric.sphere b R, φ x ∂(μHE[1] : Measure _) := by
  have hint : LocallyIntegrableOn (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) (circleMeasure b R) :=
    (integrableOn_const (hs := measure_ne_top (circleMeasure b R) _)).locallyIntegrableOn
  rw [circleImpulse_def, Distribution.ofFun_apply hint, circleMeasure_def]
  simp [smul_eq_mul]

/-- Polar-angle pairing formula for `circleImpulse` when `R > 0`:
$\langle \delta_C, \varphi \rangle =
R \int_0^{2\pi} \varphi(b + (R\cos\theta, R\sin\theta)) \, d\theta$. -/
theorem circleImpulse_apply_eq_intervalIntegral (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    circleImpulse b R φ = R * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ (b + polarVec2D R θ) := by
  rw [circleImpulse_apply, ← circleMeasure_def]
  exact integral_circleMeasure b hR φ.continuous

/-- The distributional support of `circleImpulse b R` is contained in the circle
`Metric.sphere b R`. -/
theorem dsupport_circleImpulse_subset (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Distribution.dsupport (circleImpulse b R) ⊆ Metric.sphere b R := by
  have hvan : Distribution.IsVanishingOn (circleImpulse b R) (Metric.sphere b R)ᶜ := by
    intro φ hφ
    rw [circleImpulse_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hφ hmem hx
  exact Set.disjoint_compl_right_iff_subset.mp
    (hvan.disjoint_dsupport Metric.isClosed_sphere.isOpen_compl).symm

/-- Complex tempered distribution $\delta_C \in \mathcal{S}'(\mathbb{R}^2, \mathbb{C})$ induced
by the arclength measure `circleMeasure b R`. -/
def circleImpulseTempered (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  (circleMeasure b R).toTemperedDistribution

/-- Unfolding identity for `circleImpulseTempered`. -/
theorem circleImpulseTempered_def (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    circleImpulseTempered b R = (circleMeasure b R).toTemperedDistribution := by
  rw [circleImpulseTempered]

/-- Evaluation of `circleImpulseTempered b R` on a Schwartz test function $\varphi$. -/
theorem circleImpulseTempered_apply (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    circleImpulseTempered b R φ = ∫ x in Metric.sphere b R, φ x ∂(μHE[1] : Measure _) := by
  rw [circleImpulseTempered_def, Measure.toTemperedDistribution_apply (μ := circleMeasure b R),
    circleMeasure_def]

/-- Polar-angle evaluation of `circleImpulseTempered b R` for `R > 0`. -/
theorem circleImpulseTempered_apply_eq_intervalIntegral (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 < R) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    circleImpulseTempered b R φ =
      (R : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ (b + polarVec2D R θ) := by
  rw [circleImpulseTempered_apply, ← circleMeasure_def,
    integral_circleMeasure b hR φ.continuous, Complex.real_smul]

/-- Bridge between `circleImpulseTempered b R` and `circleImpulse b R` via
`TemperedDistribution.toDistributionLM`. -/
theorem toDistributionLM_circleImpulseTempered (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    TemperedDistribution.toDistributionLM (circleImpulseTempered b R) =
      Distribution.mapCLM Complex.ofRealCLM (circleImpulse b R) := by
  ext φ
  rw [TemperedDistribution.toDistributionLM_apply, circleImpulseTempered_apply,
    Distribution.mapCLM_apply, circleImpulse_apply, Complex.ofRealCLM_apply]
  have hint : Integrable (fun x ↦ φ x)
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.sphere b R)) := by
    rw [← circleMeasure_def]
    exact φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun x _ ↦ ?_
  simp [TestFunction.toSchwartzCLM_apply]

/-- The unit circle impulse `circleImpulseTempered 0 1` satisfies the canonical `IsSingleLayer`
single-layer distribution predicate. -/
theorem isSingleLayer_circleImpulseTempered_zero_one :
    TemperedDistribution.IsSingleLayer (circleImpulseTempered 0 1) := by
  rw [TemperedDistribution.isSingleLayer_iff_forall_eq_zero_of_eq_zero_on_sphere]
  intro φ hφ
  rw [circleImpulseTempered_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hφ x hx

/-! ### Shift pullback $\tau_b^\pullback$, shifted convolution (``),
and eikonal pullback -/

private def shiftSupportedIn (b : EuclideanSpace ℝ (Fin 2))
    (K : Compacts (EuclideanSpace ℝ (Fin 2))) :
    𝓓^{⊤}_{K}(EuclideanSpace ℝ (Fin 2), ℝ) →L[ℝ]
      𝓓^{⊤}_{K.map (Homeomorph.addRight (-b)) (Homeomorph.addRight (-b)).continuous}(
        EuclideanSpace ℝ (Fin 2), ℝ) :=
  let P : 𝓓^{⊤}_{K}(EuclideanSpace ℝ (Fin 2), ℝ) →ₗ[ℝ]
      𝓓^{⊤}_{K.map (Homeomorph.addRight (-b)) (Homeomorph.addRight (-b)).continuous}(
        EuclideanSpace ℝ (Fin 2), ℝ) :=
    { toFun φ := ⟨fun y ↦ φ (y + b), φ.contDiff.comp (contDiff_id.add contDiff_const),
        fun y hy ↦ Function.notMem_support.1 fun h ↦ hy <| by
          rw [Compacts.coe_map]
          exact ⟨y + b, φ.support_subset h, by simp⟩⟩
      map_add' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl
      map_smul' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl }
  { toLinearMap := P
    cont := by
      refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
        (ContDiffMapSupportedIn.withSeminorms ..) _ (.of_real fun i ↦ ?_)
      refine ⟨{i}, 1, fun φ ↦ ?_⟩
      rw [Finset.sup_singleton, one_mul]
      refine ((P φ).seminorm_le_iff ℝ (apply_nonneg _ _) i).2 fun _ y _ ↦ ?_
      change ‖iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z + b)) y‖ ≤ _
      rw [iteratedFDeriv_comp_add_right]
      exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ le_top }

/-- Test-function shift map `(shiftTestFunCLM b φ) y = φ (y + b)` dual to $\tau_b(x) = x - b$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def shiftTestFunCLM (b : EuclideanSpace ℝ (Fin 2)) :
    𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) →L[ℝ]
      𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
  let T (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
      𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    ⟨fun y ↦ φ (y + b), φ.contDiff.comp (contDiff_id.add contDiff_const), by
      simpa [Function.comp_def] using
        φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight b),
      Set.subset_univ _⟩
  TestFunction.limitCLM ℝ T
    (fun K _ ↦ TestFunction.ofSupportedInCLM ℝ (Set.subset_univ _) ∘L shiftSupportedIn b K)
    (fun _ _ _ ↦ rfl)

/-- Pointwise evaluation of `shiftTestFunCLM`. -/
@[simp]
theorem shiftTestFunCLM_apply (b : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (y : EuclideanSpace ℝ (Fin 2)) :
    shiftTestFunCLM b φ y = φ (y + b) := by
  rw [shiftTestFunCLM]
  rfl

/-- Shift pullback $(\tau_b^\pullback T)\varphi = \langle T, y \mapsto \varphi(y + b) \rangle$ on
real distributions on `EuclideanSpace ℝ (Fin 2)`, corresponding to $\tau_b(x) = x - b$. -/
def shiftPullback (b : EuclideanSpace ℝ (Fin 2)) :
    𝓓'((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) →L[ℝ]
      𝓓'((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
  (shiftTestFunCLM b).precompCompactConvergenceCLM ℝ

/-- Pairing evaluation of `shiftPullback`. -/
@[simp]
theorem shiftPullback_apply (b : EuclideanSpace ℝ (Fin 2))
    (T : 𝓓'((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    shiftPullback b T φ = T (shiftTestFunCLM b φ) := by
  rw [shiftPullback]
  rfl

/-- Composition of shift pullbacks adds the shift vectors:
$\tau_{b_1}^\pullback (\tau_{b_2}^\pullback T) = \tau_{b_1 + b_2}^\pullback T$. -/
theorem shiftPullback_shiftPullback (b₁ b₂ : EuclideanSpace ℝ (Fin 2))
    (T : 𝓓'((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    shiftPullback b₁ (shiftPullback b₂ T) = shiftPullback (b₁ + b₂) T := by
  ext φ
  simp only [shiftPullback_apply]
  congr 1
  ext y
  simp [shiftTestFunCLM_apply, add_assoc, add_comm b₁ b₂]

/-- Shift pullback of a centered circle impulse equals the shifted circle impulse:
$\tau_b^\pullback \delta_{C_0} = \delta_{C_b}$. -/
theorem shiftPullback_circleImpulse (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    shiftPullback b (circleImpulse 0 R) = circleImpulse b R := by
  ext φ
  have hfin := isFiniteMeasure_circleMeasure 0 R
  have h1 : circleImpulse 0 R (shiftTestFunCLM b φ) =
      ∫ x, φ (x + b) ∂(circleMeasure 0 R) := by
    rw [circleImpulse_apply, ← circleMeasure_def]
    simp [shiftTestFunCLM_apply]
  have h2 : circleImpulse b R φ = ∫ y, φ y ∂(circleMeasure b R) := by
    rw [circleImpulse_apply, ← circleMeasure_def]
  rw [shiftPullback_apply, h1, h2, ← circleMeasure_map_add b R,
    integral_map (by fun_prop) φ.continuous.aestronglyMeasurable]

/-- Spatial shift of a measure by `b`: `shiftMeasure b μ = μ.map (· + b)`. -/
def shiftMeasure (b : EuclideanSpace ℝ (Fin 2)) (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  μ.map (· + b)

/-- Unfolding identity for `shiftMeasure`. -/
theorem shiftMeasure_def (b : EuclideanSpace ℝ (Fin 2)) (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    shiftMeasure b μ = μ.map (· + b) := by
  rw [shiftMeasure]

/-- Pushing forward a finite measure by translation preserves finiteness. -/
theorem isFiniteMeasure_shiftMeasure (b : EuclideanSpace ℝ (Fin 2))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ] :
    IsFiniteMeasure (shiftMeasure b μ) := by
  rw [shiftMeasure_def]
  exact Measure.isFiniteMeasure_map _ _

scoped instance instIsFiniteMeasureShiftMeasure (b : EuclideanSpace ℝ (Fin 2))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ] :
    IsFiniteMeasure (shiftMeasure b μ) :=
  isFiniteMeasure_shiftMeasure b μ

/-- Shifting the origin-centered circle measure yields `circleMeasure b R`. -/
theorem shiftMeasure_circleMeasure (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    shiftMeasure b (circleMeasure 0 R) = circleMeasure b R :=
  circleMeasure_map_add b R

/-- Shifted-convolution formula for finite measures (``):
$\tau_{b_1 + b_2}^\pullback (\mu_1 * \mu_2) =
(\tau_{b_1}^\pullback \mu_1) * (\tau_{b_2}^\pullback \mu_2)$. -/
theorem shiftMeasure_conv (b₁ b₂ : EuclideanSpace ℝ (Fin 2))
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    shiftMeasure (b₁ + b₂) (μ₁ ∗ μ₂) = shiftMeasure b₁ μ₁ ∗ shiftMeasure b₂ μ₂ := by
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [shiftMeasure_def, charFun_map_add_const, charFun_conv, charFun_conv,
    shiftMeasure_def, shiftMeasure_def, charFun_map_add_const, charFun_map_add_const,
    inner_add_left]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- Specialization of `` to circle measures:
$\tau_{b_1 + b_2}^\pullback (\mu_{C_{0, R_1}} * \mu_{C_{0, R_2}}) =
\mu_{C_{b_1, R_1}} * \mu_{C_{b_2, R_2}}$. -/
theorem shiftMeasure_conv_circleMeasure (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ : ℝ) :
    shiftMeasure (b₁ + b₂) (circleMeasure 0 R₁ ∗ circleMeasure 0 R₂) =
      circleMeasure b₁ R₁ ∗ circleMeasure b₂ R₂ := by
  rw [shiftMeasure_conv, shiftMeasure_circleMeasure, shiftMeasure_circleMeasure]

/-- Shift pullback $\tau_b^\pullback$ on tempered distributions, given by
`(shiftPullbackTempered b u) ψ = u (y ↦ ψ (y + b))`. -/
def shiftPullbackTempered (b : EuclideanSpace ℝ (Fin 2)) :
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compSubConstCLM ℂ (-b))

/-- Evaluation of `shiftPullbackTempered` on a Schwartz test function. -/
@[simp]
theorem shiftPullbackTempered_apply (b : EuclideanSpace ℝ (Fin 2))
    (u : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    shiftPullbackTempered b u ψ = u (ψ.compSubConstCLM ℂ (-b)) := by
  rw [shiftPullbackTempered]
  rfl

private lemma toTemperedDistribution_congr
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : μ₁ = μ₂) :
    μ₁.toTemperedDistribution = μ₂.toTemperedDistribution := by
  subst h
  rfl

private theorem shiftPullbackTempered_toTemperedDistribution (b : EuclideanSpace ℝ (Fin 2))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ] :
    shiftPullbackTempered b μ.toTemperedDistribution =
      (shiftMeasure b μ).toTemperedDistribution := by
  ext ψ
  simp only [shiftPullbackTempered_apply, Measure.toTemperedDistribution_apply]
  rw [shiftMeasure_def, integral_map (by fun_prop) ψ.continuous.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  rw [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

/-- Shift pullback of a concentric circle tempered distribution yields the shifted circle
tempered distribution. -/
theorem shiftPullbackTempered_circleImpulseTempered (b : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    shiftPullbackTempered b (circleImpulseTempered 0 R) = circleImpulseTempered b R := by
  rw [circleImpulseTempered_def, circleImpulseTempered_def,
    shiftPullbackTempered_toTemperedDistribution]
  exact toTemperedDistribution_congr (shiftMeasure_circleMeasure b R)

/-- Tempered-distribution shifted-convolution identity (``):
$\tau_{b_1 + b_2}^\pullback (\delta_{C_{0, R_1}} * \delta_{C_{0, R_2}}) =
\delta_{C_{b_1, R_1}} * \delta_{C_{b_2, R_2}}$. -/
theorem shiftPullbackTempered_conv (b₁ b₂ : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ : ℝ) :
    shiftPullbackTempered (b₁ + b₂)
        (circleMeasure 0 R₁ ∗ circleMeasure 0 R₂).toTemperedDistribution =
      (circleMeasure b₁ R₁ ∗ circleMeasure b₂ R₂).toTemperedDistribution := by
  rw [shiftPullbackTempered_toTemperedDistribution]
  exact toTemperedDistribution_congr (shiftMeasure_conv_circleMeasure b₁ b₂ R₁ R₂)

/-- Eikonal gradient normalization: away from the center `b`, the signed radial distance
$g(x) = \|x - b\| - R$ has unit gradient `‖∇g(x)‖ = 1`. -/
theorem norm_gradient_circleDist_eq_one {b x : EuclideanSpace ℝ (Fin 2)} (R : ℝ) (hx : x ≠ b) :
    ‖gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - b‖ - R) x‖ = 1 := by
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - b‖ ^ 2)
      ((2 : ℝ) • (x - b)) x :=
    TauCeti.hasGradientAt_norm_sq_sub b x
  have hpos : ‖x - b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
  have hsqrt := (Real.hasDerivAt_sqrt hpos).comp_hasGradientAt
    (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - b‖ ^ 2) hsq
  have hfun : Real.sqrt ∘ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - b‖ ^ 2) =
      fun y ↦ ‖y - b‖ := funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hfun, Real.sqrt_sq (norm_nonneg _), smul_smul] at hsqrt
  have hcoeff : 1 / (2 * ‖x - b‖) * 2 = ‖x - b‖⁻¹ := by
    have hne : ‖x - b‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
    field_simp [hne]
  rw [hcoeff] at hsqrt
  have hsub : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - b‖ - R)
      (‖x - b‖⁻¹ • (x - b)) x := by
    simpa [Function.comp_def] using
      ((hasDerivAt_id ‖x - b‖).sub_const R).comp_hasGradientAt
        (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - b‖) hsqrt
  rw [hsub.gradient, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))]

/-- Squared radial defining function $g_2(x) = \|x - b\|^2 - R^2$ has gradient norm `2 * R` on the
circle `‖x - b‖ = R`. -/
theorem norm_gradient_circleDistSq_eq {b x : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hx : x ∈ Metric.sphere b R) :
    ‖gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - b‖ ^ 2 - R ^ 2) x‖ = 2 * R := by
  have hxb : ‖x - b‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
  have hR : 0 ≤ R := hxb ▸ norm_nonneg _
  have hsq := TauCeti.hasGradientAt_norm_sq_sub b x
  have hg : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - b‖ ^ 2 - R ^ 2)
      ((2 : ℝ) • (x - b)) x := by
    simpa [Function.comp_def] using
      ((hasDerivAt_id (‖x - b‖ ^ 2)).sub_const (R ^ 2)).comp_hasGradientAt
        (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - b‖ ^ 2) hsq
  rw [hg.gradient, norm_smul, Real.norm_of_nonneg (by positivity), hxb]

private lemma tendsto_approxIdentity_radial_pullback {R : ℝ} (hR : 0 < R)
    {Φ : ℝ → ℝ} (hΦ_all : Continuous Φ) (hΦ_cont : ContDiffOn ℝ 1 Φ (Set.Ioi 0))
    (hΦZ : (Set.Ioi (0 : ℝ) ∩ Φ ⁻¹' {0}) = {R}) (hΦd : deriv Φ R ≠ 0)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hη_supp : Function.support η ⊆ Set.Ioo (-1) 1)
    (hη_int : ∫ t, η t = 1) (hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ r ∈ Set.Ioi (0 : ℝ), η (Φ r / ε) ≠ 0 → r ∈ Set.Icc (3 * R / 4) (5 * R / 4))
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    Tendsto
      (fun ε : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin 2), ε⁻¹ * η (Φ ‖y‖ / ε) * ψ y)
      (𝓝[>] 0) (𝓝 (|deriv Φ R|⁻¹ * circleImpulse 0 R ψ)) := by
  let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩
  let b₁ : ContDiffBump R := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let g : ℝ → ℝ := fun r ↦ r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ (polarVec2D r θ)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hF : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ ↦ ψ (polarVec2D p.1 (2 * Real.pi * p.2))) Set.univ := by
      refine (ψ.contDiff.comp ?_).contDiffOn
      have hpol : (fun p : ℝ × ℝ ↦ polarVec2D p.1 (2 * Real.pi * p.2)) =
          fun p : ℝ × ℝ ↦
            WithLp.toLp 2 ![p.1 * Real.cos (2 * Real.pi * p.2),
              p.1 * Real.sin (2 * Real.pi * p.2)] := by
        ext p i; fin_cases i <;> simp [polarVec2D_apply_zero, polarVec2D_apply_one]
      rw [hpol, contDiff_piLp]
      intro i; fin_cases i
      · exact contDiff_fst.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))
      · exact contDiff_fst.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))
    have hI : ContDiff ℝ (⊤ : ℕ∞)
        (fun r : ℝ ↦ ∫ t : unitInterval, ψ (polarVec2D r (2 * Real.pi * t.1))) := by
      have hOn := TauCeti.contDiffOn_integral_smul_of_contDiffOn
        (g := fun _ : unitInterval ↦ (1 : ℝ)) (μ := volume)
        (ι := fun t : unitInterval ↦ (t : ℝ))
        (F := fun p : ℝ × ℝ ↦ ψ (polarVec2D p.1 (2 * Real.pi * p.2)))
        (U := (Set.univ : Set ℝ))
        (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF
        (fun _ _ _ ↦ Set.mem_univ _)
      simpa only [one_smul] using contDiffOn_univ.1 hOn
    have heq : (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ (polarVec2D r θ)) =
        fun r : ℝ ↦ (2 * Real.pi) *
          ∫ t : unitInterval, ψ (polarVec2D r (2 * Real.pi * t.1)) := by
      ext r
      have hsub := intervalIntegral.integral_comp_mul_left
        (fun θ ↦ ψ (polarVec2D r θ)) (a := (0 : ℝ)) (b := (1 : ℝ)) two_pi_ne_zero_imp
      rw [mul_zero, mul_one, smul_eq_mul, TauCeti.intervalIntegral_eq_integral_unitInterval] at hsub
      rw [hsub]
      field_simp [two_pi_ne_zero_imp]
    change ContDiff ℝ (⊤ : ℕ∞) (fun r ↦ r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ (polarVec2D r θ))
    simp_rw [congrFun heq]
    exact contDiff_id.mul (contDiff_const.mul hI)
  have hb₁_sub : tsupport (b₁ : ℝ → ℝ) ⊆ (U : Set ℝ) := by
    rw [b₁.tsupport_eq]
    intro r hr
    have habs : |r - R| ≤ R / 2 := by simpa [b₁, Metric.mem_closedBall, Real.dist_eq] using hr
    exact show 0 < r by linarith [(abs_le.1 habs).1]
  let φ₁ : 𝓓(U, ℝ) :=
    ⟨fun r ↦ b₁ r * g r, b₁.contDiff.mul hg_smooth,
      b₁.hasCompactSupport.mul_right,
      fun x hx ↦ hb₁_sub (tsupport_mul_subset_left hx)⟩
  have hZfin : ((U : Set ℝ) ∩ Φ ⁻¹' {0}).Finite := by
    rw [show (U : Set ℝ) ∩ Φ ⁻¹' {0} = {R} from hΦZ]
    exact Set.finite_singleton R
  have h1D := tendsto_approxIdentity_comp_pullbackDiracZero1D U Φ hΦ_cont hZfin
    (fun θ hθ ↦ by
      have hθR : θ = R := by
        have : θ ∈ ({R} : Set ℝ) := by rwa [← hΦZ]
        exact this
      rwa [hθR])
    hη_cont hη_supp hη_int φ₁
  have hpulled : pullbackDiracZero1D U Φ φ₁ = |deriv Φ R|⁻¹ * circleImpulse 0 R ψ := by
    rw [pullbackDiracZero1D_eq_sum_delta U Φ hZfin
      (fun θ hθ ↦ by
        have hθR : θ = R := by
          have : θ ∈ ({R} : Set ℝ) := by rwa [← hΦZ]
          exact this
        have hdiff_R : DifferentiableAt ℝ Φ R :=
          (hΦ_cont.contDiffAt (isOpen_Ioi.mem_nhds hR)).differentiableAt one_ne_zero
        rwa [hθR])
      (fun θ hθ ↦ by
        have hθR : θ = R := by
          have : θ ∈ ({R} : Set ℝ) := by rwa [← hΦZ]
          exact this
        rwa [hθR])]
    have hfin : hZfin.toFinset = {R} := by ext x; simp [U, hΦZ]
    rw [hfin, Finset.sum_singleton, smul_apply, Distribution.delta_apply, smul_eq_mul]
    have hb₁_R : b₁ R = 1 := b₁.one_of_mem_closedBall (Metric.mem_closedBall_self b₁.rIn_pos.le)
    have hφ₁R : φ₁ R = circleImpulse 0 R ψ := by
      change b₁ R * g R = circleImpulse 0 R ψ
      rw [hb₁_R, one_mul, circleImpulse_apply_eq_intervalIntegral 0 hR]
      simp [g]
    rw [hφ₁R]
  rw [hpulled] at h1D
  refine h1D.congr' ?_
  filter_upwards [hsmall] with ε hε_small
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ε⁻¹ * η (Φ ‖y‖ / ε) * ψ y
  have hF_cont : Continuous F :=
    ((continuous_const.mul (hη_cont.comp ((hΦ_all.comp continuous_norm).div_const ε))).mul
      ψ.continuous)
  have hF_int : Integrable F volume :=
    hF_cont.integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.mono (Function.support_mul_subset_right _ _))
  rw [integral_eq_polar_euclideanFinTwo_zero_two_pi hF_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  have hpull : (r • ∫ θ in (0 : ℝ)..(2 * Real.pi), F (polarVec2D r θ)) =
      ε⁻¹ * η (Φ r / ε) * g r := by
    simp only [F, norm_polarVec2D_of_nonneg hr_pos.le, smul_eq_mul, mul_assoc,
      intervalIntegral.integral_const_mul]
    ring
  rw [hpull]
  by_cases hη0 : η (Φ r / ε) = 0
  · simp [hη0]
  · have hr_in : r ∈ Set.Icc (3 * R / 4) (5 * R / 4) := hε_small r hr hη0
    have hr_ball : r ∈ Metric.closedBall R (R / 4) := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hr_in.1, hr_in.2]
    have hb₁_r : b₁ r = 1 := b₁.one_of_mem_closedBall hr_ball
    change ε⁻¹ * η (Φ r / ε) * (b₁ r * g r) = ε⁻¹ * η (Φ r / ε) * g r
    rw [hb₁_r, one_mul]

/-- Approximate-identity pullback characterization of $\delta_C = g^\pullback \delta$ along
$g(x) = \|x - b\| - R$: for `R > 0`, as $\varepsilon \to 0^+$,
$\int_{\mathbb{R}^2} \varepsilon^{-1}\eta((\|x - b\| - R)/\varepsilon)\varphi(x)\,dx \to
\langle \delta_C, \varphi \rangle$. -/
theorem tendsto_approxIdentity_circleDist (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hη_supp : Function.support η ⊆ Set.Ioo (-1) 1)
    (hη_int : ∫ t, η t = 1)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2), ε⁻¹ * η ((‖x - b‖ - R) / ε) * φ x)
      (𝓝[>] 0) (𝓝 (circleImpulse b R φ)) := by
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) := shiftTestFunCLM b φ
  have hint_eq : ∀ ε : ℝ,
      (∫ x : EuclideanSpace ℝ (Fin 2), ε⁻¹ * η ((‖x - b‖ - R) / ε) * φ x) =
        ∫ y : EuclideanSpace ℝ (Fin 2), ε⁻¹ * η ((‖y‖ - R) / ε) * ψ y := by
    intro ε
    rw [← integral_add_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ε⁻¹ * η ((‖y‖ - R) / ε) * ψ y) (-b)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [ψ, shiftTestFunCLM_apply, sub_eq_add_neg, add_assoc]
  simp_rw [hint_eq]
  have hshift_imp : circleImpulse b R φ = circleImpulse 0 R ψ := by
    rw [← shiftPullback_circleImpulse b R, shiftPullback_apply]
  rw [hshift_imp]
  let Φ : ℝ → ℝ := fun r ↦ r - R
  have hΦ_all : Continuous Φ := continuous_id.sub continuous_const
  have hΦ_cont : ContDiffOn ℝ 1 Φ (Set.Ioi 0) :=
    (contDiff_id.sub contDiff_const).contDiffOn
  have hΦZ : (Set.Ioi (0 : ℝ) ∩ Φ ⁻¹' {0}) = {R} := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, Set.mem_singleton_iff, Φ,
      sub_eq_zero]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hR, h⟩⟩
  have hΦd : deriv Φ R = 1 := by
    have hd : HasDerivAt Φ 1 R := (hasDerivAt_id R).sub_const R
    exact hd.deriv
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ r ∈ Set.Ioi (0 : ℝ), η (Φ r / ε) ≠ 0 → r ∈ Set.Icc (3 * R / 4) (5 * R / 4) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < R / 4)] with ε hε r _ hr
    have habs : |(r - R) / ε| < 1 := abs_lt.2 (hη_supp hr)
    rw [abs_div, abs_of_pos hε.1, div_lt_one hε.1] at habs
    have hlt : |r - R| < R / 4 := habs.trans hε.2
    exact ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
  have hlim := tendsto_approxIdentity_radial_pullback hR hΦ_all hΦ_cont hΦZ (by rw [hΦd]; norm_num)
    hη_cont hη_supp hη_int hsmall ψ
  rwa [hΦd, abs_one, inv_one, one_mul] at hlim

/-- Scaling remark from Section II.A: choosing $g_2(x) = \|x - b\|^2 - R^2$ to describe the
circle $C$ yields $(2R)^{-1} \delta_C$ instead of $\delta_C$:
$\int_{\mathbb{R}^2} \varepsilon^{-1}\eta((\|x - b\|^2 - R^2)/\varepsilon)\varphi(x)\,dx \to
(2R)^{-1}\langle \delta_C, \varphi \rangle$. -/
theorem tendsto_approxIdentity_circleDistSq (b : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 < R)
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hη_supp : Function.support η ⊆ Set.Ioo (-1) 1)
    (hη_int : ∫ t, η t = 1)
    (φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ)) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2), ε⁻¹ * η ((‖x - b‖ ^ 2 - R ^ 2) / ε) * φ x)
      (𝓝[>] 0) (𝓝 ((2 * R)⁻¹ * circleImpulse b R φ)) := by
  let ψ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))), ℝ) := shiftTestFunCLM b φ
  have hint_eq : ∀ ε : ℝ,
      (∫ x : EuclideanSpace ℝ (Fin 2), ε⁻¹ * η ((‖x - b‖ ^ 2 - R ^ 2) / ε) * φ x) =
        ∫ y : EuclideanSpace ℝ (Fin 2), ε⁻¹ * η ((‖y‖ ^ 2 - R ^ 2) / ε) * ψ y := by
    intro ε
    rw [← integral_add_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ε⁻¹ * η ((‖y‖ ^ 2 - R ^ 2) / ε) * ψ y) (-b)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [ψ, shiftTestFunCLM_apply, sub_eq_add_neg, add_assoc]
  simp_rw [hint_eq]
  have hshift_imp : circleImpulse b R φ = circleImpulse 0 R ψ := by
    rw [← shiftPullback_circleImpulse b R, shiftPullback_apply]
  rw [hshift_imp]
  let Φ : ℝ → ℝ := fun r ↦ r ^ 2 - R ^ 2
  have hΦ_all : Continuous Φ := (continuous_id.pow 2).sub continuous_const
  have hΦ_cont : ContDiffOn ℝ 1 Φ (Set.Ioi 0) :=
    ((contDiff_id.pow 2).sub contDiff_const).contDiffOn
  have hΦZ : (Set.Ioi (0 : ℝ) ∩ Φ ⁻¹' {0}) = {R} := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, Set.mem_singleton_iff, Φ,
      sub_eq_zero]
    constructor
    · rintro ⟨hr0, hr2⟩
      have hsq : (r - R) * (r + R) = 0 := by linarith
      rcases mul_eq_zero.1 hsq with hsub | hadd
      · linarith
      · exfalso; linarith
    · rintro rfl
      exact ⟨hR, rfl⟩
  have hΦd : deriv Φ R = 2 * R := by
    have hd : HasDerivAt Φ (2 * R) R := by
      convert (hasDerivAt_pow 2 R).sub_const (R ^ 2) using 1
      norm_num
    exact hd.deriv
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ r ∈ Set.Ioi (0 : ℝ), η (Φ r / ε) ≠ 0 → r ∈ Set.Icc (3 * R / 4) (5 * R / 4) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < R ^ 2 / 4)] with ε hε r hr0 hr
    have habs : |(r ^ 2 - R ^ 2) / ε| < 1 := abs_lt.2 (hη_supp hr)
    rw [abs_div, abs_of_pos hε.1, div_lt_one hε.1] at habs
    have hprod : |r - R| * |r + R| < R ^ 2 / 4 := by
      rw [← abs_mul, show (r - R) * (r + R) = r ^ 2 - R ^ 2 by ring]
      exact habs.trans hε.2
    have hrR_pos : R < |r + R| := by
      rw [abs_of_pos (by linarith [mem_Ioi.1 hr0])]
      linarith [mem_Ioi.1 hr0]
    have hlt : |r - R| < R / 4 := by
      nlinarith [abs_nonneg (r - R)]
    exact ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
  have hlim := tendsto_approxIdentity_radial_pullback hR hΦ_all hΦ_cont hΦZ
    (by rw [hΦd]; positivity) hη_cont hη_supp hη_int hsmall ψ
  rwa [hΦd, abs_of_pos (by positivity : 0 < 2 * R)] at hlim

end

end Papers.arxiv_2105_02997
