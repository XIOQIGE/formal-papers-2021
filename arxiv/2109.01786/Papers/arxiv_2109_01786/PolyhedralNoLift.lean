module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.Ya. Helemskii, T. Oikhberg, "Free and
   projective generalized multinormed spaces", arXiv:2109.01786 (v1),
   https://arxiv.org/abs/2109.01786v1, DOI: https://doi.org/10.1016/j.jmaa.2022.126660. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.L1DirectSum.Defs
public import PaperLib.Analysis.NormedSpace.L1DirectSum.Theory
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2109_01786.Defs
public import Papers.arxiv_2109_01786.L1SumAndMin
public import Papers.arxiv_2109_01786.LpEquivalence
public import Papers.arxiv_2109_01786.LpPartitions

import PaperLib.Analysis.NormedSpace.Polyhedral
import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2109_01786.FiniteLpProjections
import TauCeti.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.TensorProduct.Isometry
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Non-Representability of `MIN(C(𝕋))` as an `L_1(0, 1)`-Strictly Coisometric Image

This module formalizes the closing obstruction result of Helemskii and Oikhberg (*Free and
projective generalized multinormed spaces*, arXiv:2109.01786v1), showing under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) that `C(Circle, ℝ)` equipped with its minimal
`L_1(0, 1)`-space structure `minLSpace ℝ (Lp ℝ 1 (volume.restrict (Set.Ioo 0 1))) C(Circle, ℝ)`
cannot be represented as an `L_1(0, 1)`-strictly coisometric image of any algebraic `ℓ_1`-sum
`⊕_{i ∈ ι} MIN(ℓ_∞^{n_i})`, nor of any `L_1^0(0, 1)`-space isometrically isomorphic to
`⊕_{i ∈ ι} MIN((Z_i)^*)` for finite-dimensional contractively complemented subspaces
`Z_i ≤ LpSimple ℝ 1 (volume.restrict (Set.Ioo 0 1))`.

## Proof outline

1. **Coordinate embedding into `C(Circle, ℝ)`**: the real and imaginary parts
   `circleCoordRe, circleCoordIm : C(Circle, ℝ)` span an isometric copy of `ℓ_2^2`
   (`circleCoordIsometry : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] C(Circle, ℝ)`).
2. **Normalized independent Gaussians in `L_1(0, 1)`**: transporting the product standard Gaussian
   measure `(gaussianReal 0 1).prod (gaussianReal 0 1)` to Lebesgue measure on `(0, 1)` via
   `MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval` produces `gaussianFirstLp` and
   `gaussianSecondLp` whose `L_1`-norm on linear combinations is rotationally invariant, yielding a
   linear isometric embedding `gaussianPairIsometry : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] L_1(0, 1)`.
3. **Gaussian-circle tensor `gaussianCircleTensor`**: for
   `u = g_1 ⊗ f_1 + g_2 ⊗ f_2 ∈ L_1(0, 1) ⊗ C(Circle, ℝ)`, the associated operator
   `ũ : StrongDual ℝ L_1(0, 1) →L[ℝ] C(Circle, ℝ)` factors as `circleCoordIsometry ∘ q` where `q`
   is strictly coisometric by Hahn–Banach (`LinearIsometry.exists_extension_norm_eq`), giving
   `(minLSpace ...).tensorNorm u = 1` and surjectivity of `ũ` from the dual unit ball onto the unit
   ball of `range circleCoordIsometry`.
4. **Polyhedral contradiction**: a norm-`≤ 1` lift `v` of `u` in
   `L_1(0, 1) ⊗ L1DirectSum ℝ (fun i ↦ PiLp ∞ (Fin (n i)))` is supported on a finite `s : Finset ι`
   and factors `ũ = τ_Z ∘ ṽ` through `Z = (⊕_{i ∈ s} ℓ_∞^{n_i})_1`. On `Y = range ṽ ≤ Z`, `τ_Z`
   maps the closed unit ball of `Y` onto the closed unit ball of
   `range circleCoordIsometry ≃ ℓ_2^2`.
   However, the closed unit ball of `Z` (and hence of every subspace `Y ≤ Z`) is a finite
   intersection of closed half-spaces and therefore a polytope (`Convex.IsPolytope`), whereas the
   unit disk of `ℓ_2^2` has infinitely many extreme points
   (`NormedSpace.not_isPolyhedral_of_strictConvexSpace`).

## Main declarations

- `Papers.arxiv_2109_01786.circleCoordRe`, `Papers.arxiv_2109_01786.circleCoordIm`,
  `Papers.arxiv_2109_01786.circleCoordIsometry`: coordinate functions on `Circle` and the linear
  isometric embedding `EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] C(Circle, ℝ)`.
- `Papers.arxiv_2109_01786.gaussianFirstLp`, `Papers.arxiv_2109_01786.gaussianSecondLp`,
  `Papers.arxiv_2109_01786.gaussianPairIsometry`: normalized independent Gaussian variables in
  `Lp ℝ 1 (volume.restrict (Set.Ioo 0 1))` realizing `EuclideanSpace ℝ (Fin 2)` isometrically.
- `Papers.arxiv_2109_01786.gaussianCircleTensor`,
  `Papers.arxiv_2109_01786.gaussianCircleTensor_tensorNorm`: the tensor
  `g_1 ⊗ f_1 + g_2 ⊗ f_2` and its minimal `L_1(0, 1)`-norm `1`.
- `Papers.arxiv_2109_01786.isPolytope_closedBall_subspace_piLp_one_top`: the closed unit ball of
  any subspace of a finite `ℓ_1`-sum of finite real `ℓ_∞`-spaces is a convex polytope.
- `Papers.arxiv_2109_01786.not_exists_strictCoisometry_l1DirectSum_min_piLp_top`: no
  `L_1(0, 1)`-strict coisometry exists from `⊕_{i ∈ ι} MIN(ℓ_∞^{n_i})` onto `MIN(C(Circle, ℝ))`.
- `Papers.arxiv_2109_01786.not_exists_strictCoisometry_l1DirectSum_min_strongDual`,
  `Papers.arxiv_2109_01786.not_exists_strictCoisometry_of_lp0Isometric_strongDualSum`,
  `Papers.arxiv_2109_01786.exists_l1Space_not_strictCoisometric_of_wellComposed`: no
  `L_1(0, 1)`-strict coisometry exists onto `MIN(C(Circle, ℝ))` from any `L_1^0(0, 1)`-space
  isometrically isomorphic to `⊕_{i ∈ ι} MIN((Z_i)^*)` for finite-dimensional contractively
  complemented subspaces `Z_i ≤ LpSimple ℝ 1 (volume.restrict (Set.Ioo 0 1))`.

## Source correspondence

- `\label{p:not a strict coisometry}` (`main.tex` L1309–1329):
  `circleCoordIsometry`, `gaussianPairIsometry`, `gaussianCircleTensor`,
  `gaussianCircleTensor_tensorNorm`, `isPolytope_closedBall_subspace_piLp_one_top`,
  `not_exists_strictCoisometry_l1DirectSum_min_piLp_top`,
  `not_exists_strictCoisometry_l1DirectSum_min_strongDual`,
  `not_exists_strictCoisometry_of_lp0Isometric_strongDualSum`,
  `exists_l1Space_not_strictCoisometric_of_wellComposed`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators DirectSum ENNReal NNReal TensorProduct unitInterval

namespace Papers.arxiv_2109_01786

open NormedSpace (L1DirectSum)

/-! ### Part 1: Coordinate isometric embedding `ℓ_2^2 →ₗᵢ[ℝ] C(Circle, ℝ)` -/

section CircleCoordinates

/-- First coordinate function `z ↦ Re(z)` in `C(Circle, ℝ)`. -/
def circleCoordRe : C(Circle, ℝ) :=
  ⟨fun z ↦ (z : ℂ).re, Complex.continuous_re.comp continuous_subtype_val⟩

/-- Definitional equality for `circleCoordRe`. -/
theorem circleCoordRe_def :
    circleCoordRe = ⟨fun z ↦ (z : ℂ).re, Complex.continuous_re.comp continuous_subtype_val⟩ := by
  unfold circleCoordRe; rfl

/-- Pointwise evaluation of `circleCoordRe`. -/
@[simp, grind =]
theorem circleCoordRe_apply (z : Circle) : circleCoordRe z = (z : ℂ).re := by
  rw [circleCoordRe_def]; rfl

/-- Second coordinate function `z ↦ Im(z)` in `C(Circle, ℝ)`. -/
def circleCoordIm : C(Circle, ℝ) :=
  ⟨fun z ↦ (z : ℂ).im, Complex.continuous_im.comp continuous_subtype_val⟩

/-- Definitional equality for `circleCoordIm`. -/
theorem circleCoordIm_def :
    circleCoordIm = ⟨fun z ↦ (z : ℂ).im, Complex.continuous_im.comp continuous_subtype_val⟩ := by
  unfold circleCoordIm; rfl

/-- Pointwise evaluation of `circleCoordIm`. -/
@[simp, grind =]
theorem circleCoordIm_apply (z : Circle) : circleCoordIm z = (z : ℂ).im := by
  rw [circleCoordIm_def]; rfl

private lemma euclidean_fin2_norm_sq (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith [sq ((z : ℂ).re), sq ((z : ℂ).im)]

/-- Linear isometric embedding `j : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] C(Circle, ℝ)` sending the
canonical basis of `ℓ_2^2` to `circleCoordRe` and `circleCoordIm`. -/
def circleCoordIsometry : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] C(Circle, ℝ) where
  toLinearMap :=
    { toFun := fun w ↦ w 0 • circleCoordRe + w 1 • circleCoordIm
      map_add' := fun u v ↦ by
        ext z
        simp only [PiLp.add_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun c u ↦ by
        ext z
        simp only [PiLp.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
  norm_map' w := by
    change ‖w 0 • circleCoordRe + w 1 • circleCoordIm‖ = ‖w‖
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (norm_nonneg w)]
      intro z
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, circleCoordRe_apply,
        circleCoordIm_apply, smul_eq_mul, Real.norm_eq_abs]
      have hsq : (w 0 * (z : ℂ).re + w 1 * (z : ℂ).im) ^ 2 ≤ ‖w‖ ^ 2 := by
        have hz := circle_re_sq_add_im_sq z
        have hw := euclidean_fin2_norm_sq w
        nlinarith [sq_nonneg (w 0 * (z : ℂ).im - w 1 * (z : ℂ).re)]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg w))
    · by_cases hw0 : w = 0
      · simp [hw0]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hw := euclidean_fin2_norm_sq w
        have hne : ‖w‖ ≠ 0 := hw_pos.ne'
        let ζ : ℂ := ⟨w 0, w 1⟩
        have hζ_norm : ‖ζ‖ = ‖w‖ := by
          rw [Complex.norm_def, Complex.normSq_apply]
          dsimp [ζ]
          rw [← sq, ← sq, ← hw, Real.sqrt_sq hw_pos.le]
        have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ_norm.trans_ne hne)
        let z₀ : Circle := Circle.exp (Complex.arg ζ)
        have hz₀_re : (z₀ : ℂ).re = w 0 / ‖w‖ := by
          change (Complex.exp (↑(Complex.arg ζ) * Complex.I)).re = w 0 / ‖w‖
          rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
            Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
            Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
            Complex.cos_arg hζ_ne, hζ_norm]
        have hz₀_im : (z₀ : ℂ).im = w 1 / ‖w‖ := by
          change (Complex.exp (↑(Complex.arg ζ) * Complex.I)).im = w 1 / ‖w‖
          rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
            Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im, mul_one,
            Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add,
            Complex.sin_arg, hζ_norm]
        have heval : (w 0 • circleCoordRe + w 1 • circleCoordIm) z₀ = ‖w‖ := by
          simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, circleCoordRe_apply,
            circleCoordIm_apply, smul_eq_mul, hz₀_re, hz₀_im]
          rw [← mul_div_assoc, ← mul_div_assoc, ← sq, ← sq, ← add_div, ← hw, sq,
            mul_div_cancel_right₀ _ hne]
        calc ‖w‖ = (w 0 • circleCoordRe + w 1 • circleCoordIm) z₀ := heval.symm
          _ ≤ ‖w 0 • circleCoordRe + w 1 • circleCoordIm‖ := ContinuousMap.apply_le_norm _ z₀

/-- Pointwise formula for `circleCoordIsometry`. -/
@[simp, grind =]
theorem circleCoordIsometry_apply (w : EuclideanSpace ℝ (Fin 2)) :
    circleCoordIsometry w = w 0 • circleCoordRe + w 1 • circleCoordIm := by
  unfold circleCoordIsometry; rfl

/-- Evaluation of `circleCoordIsometry w` at `z : Circle`. -/
theorem circleCoordIsometry_apply_circle (w : EuclideanSpace ℝ (Fin 2)) (z : Circle) :
    circleCoordIsometry w z = w 0 * (z : ℂ).re + w 1 * (z : ℂ).im := by
  simp [circleCoordIsometry_apply]

end CircleCoordinates

/-! ### Part 2: Normalized independent Gaussians in `L_1(0, 1)` -/

section GaussianEmbedding

private abbrev openIntervalMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)

private abbrev stdGaussian2D : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

private lemma nullSingletonClass_stdGaussian2D : NullSingletonClass stdGaussian2D := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  refine ⟨fun p ↦ ?_⟩
  have hp : ({p} : Set (ℝ × ℝ)) = {p.1} ×ˢ {p.2} := by
    ext ⟨x, y⟩; simp [Prod.ext_iff]
  rw [hp, Measure.prod_prod, measure_singleton, zero_mul]

private def clipToUnitInterval (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma measurable_clipToUnitInterval : Measurable clipToUnitInterval :=
  Measurable.subtype_mk (measurable_const.max (measurable_const.min measurable_id))

private lemma measurePreserving_clipToUnitInterval :
    MeasurePreserving clipToUnitInterval openIntervalMeasure (volume : Measure unitInterval) := by
  refine ⟨measurable_clipToUnitInterval, ?_⟩
  apply unitInterval.measurableEmbedding_coe.map_injective
  rw [Measure.map_map measurable_subtype_coe measurable_clipToUnitInterval,
    unitInterval.measurePreserving_coe.map_eq, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  have hae : (Subtype.val ∘ clipToUnitInterval) =ᵐ[openIntervalMeasure] (id : ℝ → ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [Function.comp_apply, clipToUnitInterval, id_eq]
    exact (max_eq_right (le_min zero_le_one ht.1.le)).trans (min_eq_right ht.2.le)
  rw [Measure.map_congr hae, Measure.map_id]

private lemma exists_measurePreserving_openInterval_stdGaussian2D :
    ∃ ψ : ℝ → ℝ × ℝ, MeasurePreserving ψ openIntervalMeasure stdGaussian2D := by
  have : NullSingletonClass stdGaussian2D := nullSingletonClass_stdGaussian2D
  obtain ⟨_, g, _, hg, _, _⟩ :=
    MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval stdGaussian2D
  exact ⟨g ∘ clipToUnitInterval, hg.comp measurePreserving_clipToUnitInterval⟩

private def gaussianTransport : ℝ → ℝ × ℝ :=
  exists_measurePreserving_openInterval_stdGaussian2D.choose

private lemma measurePreserving_gaussianTransport :
    MeasurePreserving gaussianTransport openIntervalMeasure stdGaussian2D :=
  exists_measurePreserving_openInterval_stdGaussian2D.choose_spec

private lemma map_linear_stdGaussian2D (a b : ℝ) :
    stdGaussian2D.map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      gaussianReal 0 (Real.toNNReal (a ^ 2 + b ^ 2)) := by
  have hm_a : Measurable (fun x : ℝ ↦ a * x) := measurable_const.mul measurable_id
  have hm_b : Measurable (fun y : ℝ ↦ b * y) := measurable_const.mul measurable_id
  have hm1 : Measurable (Prod.map (fun x : ℝ ↦ a * x) (fun y : ℝ ↦ b * y)) := hm_a.prodMap hm_b
  have hprod : Measure.map (Prod.map (fun x : ℝ ↦ a * x) (fun y : ℝ ↦ b * y)) stdGaussian2D =
      (Measure.map (fun x : ℝ ↦ a * x) (gaussianReal 0 1)).prod
        (Measure.map (fun y : ℝ ↦ b * y) (gaussianReal 0 1)) :=
    (Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1) hm_a hm_b).symm
  have hcomp : (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map (fun x : ℝ ↦ a * x) (fun y : ℝ ↦ b * y) := rfl
  rw [hcomp, ← Measure.map_map measurable_add hm1, hprod]
  change (Measure.map (a * ·) (gaussianReal 0 1)) ∗ (Measure.map (b * ·) (gaussianReal 0 1)) = _
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero, mul_one, mul_one,
    gaussianReal_conv_gaussianReal, add_zero]
  congr 1
  ext1
  simp [Real.coe_toNNReal _ (add_nonneg (sq_nonneg a) (sq_nonneg b))]

private lemma integrable_linear_stdGaussian2D (a b : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) stdGaussian2D := by
  let v : ℝ≥0 := Real.toNNReal (a ^ 2 + b ^ 2)
  have habs : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 v) :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 v
  rw [← map_linear_stdGaussian2D a b] at habs
  have hm : Measurable (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hcomp := (integrable_map_measure habs.aestronglyMeasurable hm.aemeasurable).mp habs
  have hnorm : Integrable (fun p : ℝ × ℝ ↦ ‖a * p.1 + b * p.2‖) stdGaussian2D := by
    simpa only [Function.comp_def, Real.norm_eq_abs] using hcomp
  exact (integrable_norm_iff hm.aestronglyMeasurable).mp hnorm

private lemma integral_abs_linear_stdGaussian2D (a b : ℝ) :
    ∫ p, |a * p.1 + b * p.2| ∂stdGaussian2D = Real.sqrt (2 * (a ^ 2 + b ^ 2) / Real.pi) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hmap := integral_map hm.aemeasurable (Continuous.aestronglyMeasurable continuous_abs)
    (μ := stdGaussian2D)
  rw [← hmap, map_linear_stdGaussian2D a b, TauCeti.Probability.integral_abs_gaussianReal]
  rw [Real.coe_toNNReal _ (add_nonneg (sq_nonneg a) (sq_nonneg b))]

private def gaussianNormConst : ℝ :=
  (Real.sqrt (2 / Real.pi))⁻¹

private lemma memLp_gaussianFirst :
    MemLp (fun t : ℝ ↦ gaussianNormConst * (gaussianTransport t).1) 1 openIntervalMeasure := by
  rw [memLp_one_iff_integrable]
  have hint := integrable_linear_stdGaussian2D gaussianNormConst 0
  simp only [zero_mul, add_zero] at hint
  rw [← measurePreserving_gaussianTransport.map_eq] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable
    (measurePreserving_gaussianTransport.measurable.aemeasurable (μ := openIntervalMeasure))).mp
    hint

private lemma memLp_gaussianSecond :
    MemLp (fun t : ℝ ↦ gaussianNormConst * (gaussianTransport t).2) 1 openIntervalMeasure := by
  rw [memLp_one_iff_integrable]
  have hint := integrable_linear_stdGaussian2D 0 gaussianNormConst
  simp only [zero_mul, zero_add] at hint
  rw [← measurePreserving_gaussianTransport.map_eq] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable
    (measurePreserving_gaussianTransport.measurable.aemeasurable (μ := openIntervalMeasure))).mp
    hint

/-- First normalized Gaussian random variable `g_1 ∈ L_1(0, 1)`. -/
def gaussianFirstLp : Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_gaussianFirst.toLp _

/-- Second normalized Gaussian random variable `g_2 ∈ L_1(0, 1)`, independent of `gaussianFirstLp`.
-/
def gaussianSecondLp : Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_gaussianSecond.toLp _

/-- Rotational invariance of the `L_1(0, 1)`-norm on linear combinations of `gaussianFirstLp` and
`gaussianSecondLp`: `‖w_0 g_1 + w_1 g_2‖_{L_1(0,1)} = ‖w‖_{ℓ_2^2}`. -/
theorem norm_linearComb_gaussianLp (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w 0 • gaussianFirstLp + w 1 • gaussianSecondLp‖ = ‖w‖ := by
  rw [L1.norm_eq_integral_norm]
  have hae : ⇑(w 0 • gaussianFirstLp + w 1 • gaussianSecondLp) =ᵐ[openIntervalMeasure]
      fun t ↦ (w 0 * gaussianNormConst) * (gaussianTransport t).1 +
        (w 1 * gaussianNormConst) * (gaussianTransport t).2 := by
    have h1 : ⇑gaussianFirstLp =ᵐ[openIntervalMeasure]
        fun t ↦ gaussianNormConst * (gaussianTransport t).1 := by
      unfold gaussianFirstLp; exact memLp_gaussianFirst.coeFn_toLp
    have h2 : ⇑gaussianSecondLp =ᵐ[openIntervalMeasure]
        fun t ↦ gaussianNormConst * (gaussianTransport t).2 := by
      unfold gaussianSecondLp; exact memLp_gaussianSecond.coeFn_toLp
    filter_upwards [Lp.coeFn_add (w 0 • gaussianFirstLp) (w 1 • gaussianSecondLp),
      Lp.coeFn_smul (w 0) gaussianFirstLp, Lp.coeFn_smul (w 1) gaussianSecondLp,
      h1, h2] with t hadd hs0 hs1 ht1 ht2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs0 hs1 ⊢
    rw [hadd, hs0, hs1, ht1, ht2]
    ring
  have hint_eq : ∫ t, ‖(w 0 • gaussianFirstLp + w 1 • gaussianSecondLp) t‖ ∂openIntervalMeasure =
      ∫ t, |(w 0 * gaussianNormConst) * (gaussianTransport t).1 +
        (w 1 * gaussianNormConst) * (gaussianTransport t).2| ∂openIntervalMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [Real.norm_eq_abs, ht]
  rw [hint_eq]
  have hmF : Measurable (fun p : ℝ × ℝ ↦
      |(w 0 * gaussianNormConst) * p.1 + (w 1 * gaussianNormConst) * p.2|) :=
    ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).norm
  have hmap : ∫ p, |(w 0 * gaussianNormConst) * p.1 + (w 1 * gaussianNormConst) * p.2|
        ∂(Measure.map gaussianTransport openIntervalMeasure) =
      ∫ t, |(w 0 * gaussianNormConst) * (gaussianTransport t).1 +
        (w 1 * gaussianNormConst) * (gaussianTransport t).2| ∂openIntervalMeasure :=
    integral_map
      (measurePreserving_gaussianTransport.measurable.aemeasurable (μ := openIntervalMeasure))
      hmF.aestronglyMeasurable
  rw [measurePreserving_gaussianTransport.map_eq] at hmap
  rw [← hmap, integral_abs_linear_stdGaussian2D]
  have hc_sq : (2 / Real.pi) * gaussianNormConst ^ 2 = 1 := by
    dsimp [gaussianNormConst]
    rw [inv_pow, Real.sq_sqrt (div_pos zero_lt_two Real.pi_pos).le,
      mul_inv_cancel₀ (div_pos zero_lt_two Real.pi_pos).ne']
  have hrad : 2 * ((w 0 * gaussianNormConst) ^ 2 + (w 1 * gaussianNormConst) ^ 2) / Real.pi =
      ‖w‖ ^ 2 := by
    calc 2 * ((w 0 * gaussianNormConst) ^ 2 + (w 1 * gaussianNormConst) ^ 2) / Real.pi
        = ((2 / Real.pi) * gaussianNormConst ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by ring
      _ = 1 * ‖w‖ ^ 2 := by rw [hc_sq, euclidean_fin2_norm_sq]
      _ = ‖w‖ ^ 2 := one_mul _
  rw [hrad, Real.sqrt_sq (norm_nonneg w)]

/-- Linear isometric embedding `q_* : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] L_1(0, 1)` sending the
canonical basis of `ℓ_2^2` to `gaussianFirstLp` and `gaussianSecondLp`. -/
def gaussianPairIsometry :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
    where
  toLinearMap :=
    { toFun := fun w ↦ w 0 • gaussianFirstLp + w 1 • gaussianSecondLp
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add] }
  norm_map' := norm_linearComb_gaussianLp

/-- Pointwise formula for `gaussianPairIsometry`. -/
@[simp, grind =]
theorem gaussianPairIsometry_apply (w : EuclideanSpace ℝ (Fin 2)) :
    gaussianPairIsometry w = w 0 • gaussianFirstLp + w 1 • gaussianSecondLp := by
  unfold gaussianPairIsometry; rfl

/-- `gaussianFirstLp` has unit `L_1(0, 1)`-norm. -/
@[simp]
theorem norm_gaussianFirstLp : ‖gaussianFirstLp‖ = 1 := by
  have h := gaussianPairIsometry.norm_map (EuclideanSpace.single 0 (1 : ℝ))
  simpa [gaussianPairIsometry_apply] using h

/-- `gaussianSecondLp` has unit `L_1(0, 1)`-norm. -/
@[simp]
theorem norm_gaussianSecondLp : ‖gaussianSecondLp‖ = 1 := by
  have h := gaussianPairIsometry.norm_map (EuclideanSpace.single 1 (1 : ℝ))
  simpa [gaussianPairIsometry_apply] using h

private lemma nontrivial_lp_openInterval :
    Nontrivial (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) :=
  ⟨gaussianFirstLp, 0, fun h ↦ by simpa [h] using norm_gaussianFirstLp⟩

end GaussianEmbedding

/-! ### Part 3: The Gaussian-circle tensor `u = g_1 ⊗ f_1 + g_2 ⊗ f_2` and its operator `ũ` -/

section GaussianCircleTensor

/-- The tensor `u = g_1 ⊗ f_1 + g_2 ⊗ f_2 ∈ L_1(0, 1) ⊗ C(Circle, ℝ)`. -/
def gaussianCircleTensor :
    Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) ⊗[ℝ] C(Circle, ℝ) :=
  gaussianFirstLp ⊗ₜ[ℝ] circleCoordRe + gaussianSecondLp ⊗ₜ[ℝ] circleCoordIm

/-- Definitional equality for `gaussianCircleTensor`. -/
theorem gaussianCircleTensor_def :
    gaussianCircleTensor =
      gaussianFirstLp ⊗ₜ[ℝ] circleCoordRe + gaussianSecondLp ⊗ₜ[ℝ] circleCoordIm := by
  unfold gaussianCircleTensor; rfl

private def gaussianAdjointMap :
    StrongDual ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
  e.toLinearIsometry.toContinuousLinearMap.comp
    (gaussianPairIsometry.toContinuousLinearMap.precomp ℝ)

private lemma gaussianAdjointMap_coord
    (φ : StrongDual ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))) :
    gaussianAdjointMap φ 0 = φ gaussianFirstLp ∧
      gaussianAdjointMap φ 1 = φ gaussianSecondLp := by
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
  have hinner : ∀ i : Fin 2,
      @inner ℝ _ _ (gaussianAdjointMap φ) (EuclideanSpace.single i 1) =
        φ (gaussianPairIsometry (EuclideanSpace.single i 1)) := fun i ↦ by
    change e (e.symm (φ.comp gaussianPairIsometry.toContinuousLinearMap))
        (EuclideanSpace.single i 1) = _
    rw [e.apply_symm_apply]
    rfl
  have h0 := hinner 0
  have h1 := hinner 1
  simp only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real,
    gaussianPairIsometry_apply, PiLp.single_apply, ↓reduceIte, Fin.isValue, zero_ne_one,
    one_ne_zero, one_smul, zero_smul, add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

private lemma contractStrongDual_gaussianCircleTensor
    (φ : StrongDual ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))) :
    TensorProduct.contractStrongDual ℝ
        (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) C(Circle, ℝ)
        gaussianCircleTensor φ =
      circleCoordIsometry (gaussianAdjointMap φ) := by
  obtain ⟨h0, h1⟩ := gaussianAdjointMap_coord φ
  rw [gaussianCircleTensor_def, map_add, add_apply,
    TensorProduct.contractStrongDual_tmul, TensorProduct.contractStrongDual_tmul,
    circleCoordIsometry_apply, h0, h1]

private lemma norm_gaussianAdjointMap_le
    (φ : StrongDual ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))) :
    ‖gaussianAdjointMap φ‖ ≤ ‖φ‖ := by
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
  change ‖e.symm (φ.comp gaussianPairIsometry.toContinuousLinearMap)‖ ≤ ‖φ‖
  rw [e.symm.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun w ↦ ?_
  calc ‖φ (gaussianPairIsometry w)‖ ≤ ‖φ‖ * ‖gaussianPairIsometry w‖ := φ.le_opNorm _
    _ = ‖φ‖ * ‖w‖ := by rw [gaussianPairIsometry.norm_map]

private lemma exists_dual_preimage_gaussianAdjointMap (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : StrongDual ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))),
      gaussianAdjointMap φ = w ∧ ‖φ‖ = ‖w‖ := by
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
  obtain ⟨φ, hφ_comp, hφ_norm⟩ :=
    gaussianPairIsometry.exists_extension_norm_eq (e w)
  refine ⟨φ, ?_, hφ_norm.trans (e.norm_map w)⟩
  change e.symm (φ.comp gaussianPairIsometry.toContinuousLinearMap) = w
  rw [hφ_comp, e.symm_apply_apply]

/-- The injective tensor seminorm of `gaussianCircleTensor` equals `1`. -/
@[simp]
theorem injectiveSeminorm_gaussianCircleTensor :
    TensorProduct.injectiveSeminorm ℝ
      (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) C(Circle, ℝ)
      gaussianCircleTensor = 1 := by
  rw [TensorProduct.injectiveSeminorm_apply]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
    rw [one_mul, contractStrongDual_gaussianCircleTensor, circleCoordIsometry.norm_map]
    exact norm_gaussianAdjointMap_le φ
  · obtain ⟨φ, hφ_eq, hφ_norm⟩ :=
      exists_dual_preimage_gaussianAdjointMap (EuclideanSpace.single 0 (1 : ℝ))
    have hw_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
    rw [hw_norm] at hφ_norm
    calc (1 : ℝ) = ‖circleCoordIsometry (EuclideanSpace.single 0 (1 : ℝ))‖ := by
          rw [circleCoordIsometry.norm_map, hw_norm]
      _ = ‖TensorProduct.contractStrongDual ℝ _ C(Circle, ℝ) gaussianCircleTensor φ‖ := by
          rw [contractStrongDual_gaussianCircleTensor, hφ_eq]
      _ ≤ ‖TensorProduct.contractStrongDual ℝ _ C(Circle, ℝ) gaussianCircleTensor‖ * ‖φ‖ :=
          ContinuousLinearMap.le_opNorm _ φ
      _ = ‖TensorProduct.contractStrongDual ℝ _ C(Circle, ℝ) gaussianCircleTensor‖ := by
          rw [hφ_norm, mul_one]

/-- The minimal `L_1(0, 1)`-norm of `gaussianCircleTensor` equals `1`. -/
theorem gaussianCircleTensor_tensorNorm :
    (minLSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
      C(Circle, ℝ)).tensorNorm gaussianCircleTensor = 1 := by
  rw [minLSpace_tensorNorm, injectiveSeminorm_gaussianCircleTensor]

end GaussianCircleTensor

/-! ### Part 4: Polytope unit balls for subspaces of finite `ℓ_1(ℓ_∞^{m_a})` sums -/

section PolyhedralSubspace

private def signedCoordCLM (m : ℕ) :
    Option (Fin m × Bool) → StrongDual ℝ (PiLp ∞ (fun _ : Fin m ↦ ℝ))
  | none => 0
  | some (k, true) => PiLp.proj ∞ (fun _ : Fin m ↦ ℝ) k
  | some (k, false) => -PiLp.proj ∞ (fun _ : Fin m ↦ ℝ) k

private lemma signedCoordCLM_le_norm {m : ℕ} (o : Option (Fin m × Bool))
    (x : PiLp ∞ (fun _ : Fin m ↦ ℝ)) :
    signedCoordCLM m o x ≤ ‖x‖ := by
  rcases o with _ | ⟨k, b⟩
  · simp [signedCoordCLM, norm_nonneg]
  · cases b
    · simp only [signedCoordCLM, neg_apply, PiLp.proj_apply]
      exact (neg_le_abs (x k)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k)
    · simp only [signedCoordCLM, PiLp.proj_apply]
      exact (le_abs_self (x k)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k)

private lemma exists_signedCoordCLM_eq_norm {m : ℕ} (x : PiLp ∞ (fun _ : Fin m ↦ ℝ)) :
    ∃ o : Option (Fin m × Bool), signedCoordCLM m o x = ‖x‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hx0 : x = 0 := Subsingleton.elim x 0
    exact ⟨none, by simp [signedCoordCLM, hx0]⟩
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨k₀, _, hk₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin m ↦ ‖x k‖)
    have hnorm_eq : ‖x‖ = |x k₀| := by
      have hsup : ‖x‖ = ‖x k₀‖ := by
        rw [PiLp.norm_eq_ciSup]
        exact le_antisymm
          (ciSup_le fun k ↦
            (Finset.le_sup' (fun j : Fin m ↦ ‖x j‖) (Finset.mem_univ k)).trans_eq hk₀)
          (le_ciSup (Finite.bddAbove_range (fun k : Fin m ↦ ‖x k‖)) k₀)
      simpa [Real.norm_eq_abs] using hsup
    by_cases hnonneg : 0 ≤ x k₀
    · refine ⟨some (k₀, true), ?_⟩
      simp [signedCoordCLM, hnorm_eq, abs_of_nonneg hnonneg]
    · refine ⟨some (k₀, false), ?_⟩
      simp [signedCoordCLM, hnorm_eq, abs_of_neg (lt_of_not_ge hnonneg)]

private def sumSignedCoordCLM {α : Type*} [Fintype α] (m : α → ℕ)
    (sel : (a : α) → Option (Fin (m a) × Bool)) :
    StrongDual ℝ (PiLp 1 (fun a : α ↦ PiLp ∞ (fun _ : Fin (m a) ↦ ℝ))) :=
  ∑ a : α, (signedCoordCLM (m a) (sel a)).comp
    (PiLp.proj 1 (fun b : α ↦ PiLp ∞ (fun _ : Fin (m b) ↦ ℝ)) a)

private lemma norm_le_one_piLp_one_top_iff {α : Type*} [Fintype α] (m : α → ℕ)
    (z : PiLp 1 (fun a : α ↦ PiLp ∞ (fun _ : Fin (m a) ↦ ℝ))) :
    ‖z‖ ≤ 1 ↔ ∀ (sel : (a : α) → Option (Fin (m a) × Bool)), sumSignedCoordCLM m sel z ≤ 1 := by
  constructor
  · intro hz sel
    have hle : sumSignedCoordCLM m sel z ≤ ‖z‖ := by
      simp only [sumSignedCoordCLM, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, PiLp.proj_apply]
      rw [PiLp.norm_eq_of_L1]
      exact Finset.sum_le_sum fun a _ ↦ signedCoordCLM_le_norm (sel a) (z a)
    exact hle.trans hz
  · intro hsel
    choose sel₀ hsel₀ using fun a : α ↦ exists_signedCoordCLM_eq_norm (z a)
    have heq : sumSignedCoordCLM m sel₀ z = ‖z‖ := by
      simp only [sumSignedCoordCLM, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, PiLp.proj_apply, hsel₀]
      rw [PiLp.norm_eq_of_L1]
    exact heq ▸ hsel sel₀

/-- The closed unit ball of every submodule `Y` of a finite `ℓ_1`-sum
`PiLp 1 (fun a : α ↦ PiLp ∞ (fun _ : Fin (m a) ↦ ℝ))` is a convex polytope. -/
theorem isPolytope_closedBall_subspace_piLp_one_top {α : Type*} [Fintype α] (m : α → ℕ)
    (Y : Submodule ℝ (PiLp 1 (fun a : α ↦ PiLp ∞ (fun _ : Fin (m a) ↦ ℝ)))) :
    Convex.IsPolytope (Metric.closedBall (0 : Y) 1) := by
  classical
  let Z := PiLp 1 (fun a : α ↦ PiLp ∞ (fun _ : Fin (m a) ↦ ℝ))
  have : ∀ a : α, FiniteDimensional ℝ (PiLp ∞ (fun _ : Fin (m a) ↦ ℝ)) := fun a ↦
    (WithLp.linearEquiv ∞ ℝ (Fin (m a) → ℝ)).symm.finiteDimensional
  have : FiniteDimensional ℝ Z :=
    (WithLp.linearEquiv 1 ℝ (∀ a : α, PiLp ∞ (fun _ : Fin (m a) ↦ ℝ))).symm.finiteDimensional
  have : FiniteDimensional ℝ Y := Submodule.finiteDimensional_of_le le_top
  let Idx := (a : α) → Option (Fin (m a) × Bool)
  let e := Fintype.equivFin Idx
  let l : Fin (Fintype.card Idx) → StrongDual ℝ Y :=
    fun r ↦ (sumSignedCoordCLM m (e.symm r)).comp Y.subtypeL
  have hball : Metric.closedBall (0 : Y) 1 = ⋂ r, (l r).supportingHalfspace 1 := by
    ext y
    rw [Metric.mem_closedBall, dist_zero_right, Set.mem_iInter]
    change ‖(y : Z)‖ ≤ 1 ↔ _
    rw [norm_le_one_piLp_one_top_iff m (y : Z)]
    simp only [ContinuousLinearMap.mem_supportingHalfspace_iff, l,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    exact ⟨fun h r ↦ h (e.symm r), fun h sel ↦ by simpa using h (e sel)⟩
  have hcp : Convex.IsCompactPolyhedron (Metric.closedBall (0 : Y) 1) :=
    Convex.isCompactPolyhedron_iff_exists_halfspace.mpr
      ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, isCompact_closedBall (0 : Y) 1,
        Fintype.card Idx, l, fun _ ↦ 1, hball⟩
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hcp).2

private lemma false_of_linear_image_closedBall_eq_euclidean_fin2 {α : Type*} [Fintype α]
    (m : α → ℕ) (Y : Submodule ℝ (PiLp 1 (fun a : α ↦ PiLp ∞ (fun _ : Fin (m a) ↦ ℝ))))
    (T : Y →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hT : T '' Metric.closedBall (0 : Y) 1 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    False := by
  have hpolyY : Convex.IsPolytope (Metric.closedBall (0 : Y) 1) :=
    isPolytope_closedBall_subspace_piLp_one_top m Y
  have hpolyE : Convex.IsPolytope (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hT ▸ hpolyY.image_linearMap T
  have hpoly : NormedSpace.IsPolyhedral (EuclideanSpace ℝ (Fin 2)) :=
    NormedSpace.isPolyhedral_iff.mpr hpolyE.extremePoints_finite
  have hdim : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  exact NormedSpace.not_isPolyhedral_of_strictConvexSpace hdim hpoly

end PolyhedralSubspace

/-! ### Part 5: Non-existence of `L_1(0, 1)`-strict coisometries onto `MIN(C(Circle, ℝ))` -/

section MainProposition

private lemma contractStrongDual_lTensorMap {L G E : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [AddCommGroup G] [Module ℝ G] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : G →ₗ[ℝ] E) (u : L ⊗[ℝ] G) (φ : StrongDual ℝ L) :
    TensorProduct.contractStrongDual ℝ L E (lTensorMap L ψ u) φ =
      ψ (TensorProduct.lid ℝ G ((φ : L →ₗ[ℝ] ℝ).rTensor G u)) := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x =>
      simp only [lTensorMap_tmul, TensorProduct.contractStrongDual_tmul,
        LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, TensorProduct.lid_tmul, map_smul]
  | add u₁ u₂ h₁ h₂ =>
      simp only [map_add, add_apply, h₁, h₂]

private lemma contractStrongDual_lTensorMap_normed {L G E : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : G →ₗ[ℝ] E) (u : L ⊗[ℝ] G) (φ : StrongDual ℝ L) :
    TensorProduct.contractStrongDual ℝ L E (lTensorMap L ψ u) φ =
      ψ (TensorProduct.contractStrongDual ℝ L G u φ) := by
  rw [contractStrongDual_lTensorMap, TensorProduct.contractStrongDual_apply]

private lemma directSum_sum_apply {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    {κ : Type*} (s : Finset κ) (f : κ → ⨁ i, M i) (j : ι) :
    (∑ k ∈ s, f k) j = ∑ k ∈ s, f k j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, DirectSum.add_apply, ih, Finset.sum_insert hk]

private lemma tensorRightDirectSumEquiv_lTensor_single_apply {L : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {ι : Type*} [DecidableEq ι]
    {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    (i j : ι) (u : L ⊗[ℝ] X i) :
    L1DirectSum.tensorRightDirectSumEquiv ℝ L X
        (lTensorMap L (L1DirectSum.single (𝕜 := ℝ) i).toLinearMap u) j =
      if h : j = i then h ▸ u else 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x =>
      rw [lTensorMap_tmul, L1DirectSum.tensorRightDirectSumEquiv_tmul]
      by_cases h : j = i
      · subst h
        have hsame : L1DirectSum.single (𝕜 := ℝ) j x j = x := by
          rw [← L1DirectSum.proj_apply]
          exact DFunLike.congr_fun (L1DirectSum.proj_comp_single_same (𝕜 := ℝ) (X := X) j) x
        simp [hsame]
      · have hne : L1DirectSum.single (𝕜 := ℝ) i x j = 0 := by
          rw [← L1DirectSum.proj_apply]
          exact L1DirectSum.proj_single_of_ne h x
        simp [h, hne]
  | add u₁ u₂ h₁ h₂ =>
      simp only [map_add, DirectSum.add_apply, h₁, h₂]
      split_ifs with h
      · subst h; rfl
      · simp

/-- No `L_1(0, 1)`-strict coisometry exists from an algebraic `ℓ_1`-sum
`⊕_{i ∈ ι} MIN(ℓ_∞^{n_i})` onto `MIN(C(Circle, ℝ))`. -/
theorem not_exists_strictCoisometry_l1DirectSum_min_piLp_top {ι : Type*} (n : ι → ℕ) :
    ¬ ∃ τ : L1DirectSum ℝ (fun i ↦ PiLp ∞ (fun _ : Fin (n i) ↦ ℝ)) →ₗ[ℝ] C(Circle, ℝ),
      IsLStrictlyCoisometric
        (l1DirectSumLSpace fun i ↦
          minLSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
            (PiLp ∞ (fun _ : Fin (n i) ↦ ℝ)))
        (minLSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) C(Circle, ℝ))
        τ := by
  classical
  rintro ⟨τ, hτ⟩
  let L := Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
  have : Nontrivial L := nontrivial_lp_openInterval
  let X : ι → Type := fun i ↦ PiLp ∞ (fun _ : Fin (n i) ↦ ℝ)
  let S_i : ∀ i, LSpace ℝ L (X i) := fun i ↦ minLSpace ℝ L (X i)
  let S_G : LSpace ℝ L (L1DirectSum ℝ X) := l1DirectSumLSpace S_i
  let S_E : LSpace ℝ L C(Circle, ℝ) := minLSpace ℝ L C(Circle, ℝ)
  obtain ⟨hτ_contr, hτ_surj⟩ := isLStrictlyCoisometric_iff.mp hτ
  have hu_le : S_E.tensorNorm gaussianCircleTensor ≤ 1 := by
    dsimp [S_E, L]; rw [gaussianCircleTensor_tensorNorm]
  obtain ⟨v, hv_norm, hv_lift⟩ := hτ_surj gaussianCircleTensor hu_le
  let vc : ⨁ i, (L ⊗[ℝ] X i) := L1DirectSum.tensorRightDirectSumEquiv ℝ L X v
  let s : Finset ι := vc.support
  have hs_mem : ∀ i, L1DirectSum.tensorRightDirectSumEquiv ℝ L X v i ≠ 0 → i ∈ s :=
    fun i hi ↦ DFinsupp.mem_support_toFun vc i |>.mpr hi
  have hsum_norm : ∑ i ∈ s, TensorProduct.injectiveSeminorm ℝ L (X i) (vc i) ≤ 1 := by
    have heq := l1DirectSumLSpace_tensorNorm_eq_sum_of_support_subset S_i v hs_mem
    simp only [S_i, minLSpace_tensorNorm] at heq
    exact heq ▸ hv_norm
  have hv_sum : v =
      ∑ i ∈ s, lTensorMap L (L1DirectSum.single (𝕜 := ℝ) i).toLinearMap (vc i) := by
    apply (L1DirectSum.tensorRightDirectSumEquiv ℝ L X).injective
    ext j
    rw [map_sum, directSum_sum_apply]
    simp_rw [tensorRightDirectSumEquiv_lTensor_single_apply]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceDIte]; rfl
      · intro i _ hij
        have hji : j ≠ i := Ne.symm hij
        simp [hji]
      · intro hnot; exact (hnot hj).elim
    · rw [Finset.sum_eq_zero]
      · exact not_not.mp fun hne ↦ hj (hs_mem j hne)
      · intro i hi
        have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
        simp [hji]
  let τi : ∀ i, X i →ₗ[ℝ] C(Circle, ℝ) :=
    fun i ↦ τ.comp (L1DirectSum.single (𝕜 := ℝ) i).toLinearMap
  have hτi_norm : ∀ (i : ι) (x : X i), ‖τi i x‖ ≤ ‖x‖ := fun i x ↦ by
    have hc : IsLContractive (S_i i) S_E (τi i) :=
      hτ_contr.comp (single_isLIsometric S_i i).isLContractive
    simpa [S_i, S_E, minLSpace_norm] using hc.norm_apply_le x
  have hu_op : ∀ φ : StrongDual ℝ L,
      TensorProduct.contractStrongDual ℝ L C(Circle, ℝ) gaussianCircleTensor φ =
        ∑ i ∈ s, τi i (TensorProduct.contractStrongDual ℝ L (X i) (vc i) φ) := fun φ ↦ by
    have h1 := congrArg
      (fun w ↦ TensorProduct.contractStrongDual ℝ L C(Circle, ℝ) w φ) hv_lift.symm
    rw [h1, hv_sum, map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← LinearMap.comp_apply (lTensorMap L τ), ← lTensorMap_comp,
      contractStrongDual_lTensorMap_normed]
  let Z := PiLp 1 (fun i : s ↦ X i.1)
  let vTildeLM : StrongDual ℝ L →ₗ[ℝ] Z :=
    (WithLp.linearEquiv 1 ℝ (∀ i : s, X i.1)).symm.toLinearMap.comp
      (LinearMap.pi fun i : s ↦
        (TensorProduct.contractStrongDual ℝ L (X i.1) (vc i.1)).toLinearMap)
  have hvTilde_apply : ∀ (φ : StrongDual ℝ L) (i : s),
      (vTildeLM φ).ofLp i = TensorProduct.contractStrongDual ℝ L (X i.1) (vc i.1) φ :=
    fun _ _ ↦ rfl
  have hvTilde_le : ∀ φ : StrongDual ℝ L, ‖vTildeLM φ‖ ≤ ‖φ‖ := fun φ ↦ by
    rw [PiLp.norm_eq_of_L1]
    simp_rw [hvTilde_apply]
    calc ∑ i : s, ‖TensorProduct.contractStrongDual ℝ L (X i.1) (vc i.1) φ‖
        ≤ ∑ i : s, TensorProduct.injectiveSeminorm ℝ L (X i.1) (vc i.1) * ‖φ‖ :=
          Finset.sum_le_sum fun i _ ↦ TensorProduct.norm_contractStrongDual_apply_le (vc i.1) φ
      _ = (∑ i : s, TensorProduct.injectiveSeminorm ℝ L (X i.1) (vc i.1)) * ‖φ‖ :=
          (Finset.sum_mul _ _ _).symm
      _ = (∑ i ∈ s, TensorProduct.injectiveSeminorm ℝ L (X i) (vc i)) * ‖φ‖ := by
          rw [Finset.sum_coe_sort s (fun j ↦ TensorProduct.injectiveSeminorm ℝ L (X j) (vc j))]
      _ ≤ 1 * ‖φ‖ := mul_le_mul_of_nonneg_right hsum_norm (norm_nonneg φ)
      _ = ‖φ‖ := one_mul _
  let tauZLM : Z →ₗ[ℝ] C(Circle, ℝ) :=
    (∑ i : s, (τi i.1).comp (LinearMap.proj i)).comp
      (WithLp.linearEquiv 1 ℝ (∀ i : s, X i.1)).toLinearMap
  have htauZ_apply : ∀ z : Z, tauZLM z = ∑ i : s, τi i.1 (z.ofLp i) := fun z ↦ by
    simp [tauZLM]
    rfl
  have htauZ_le : ∀ z : Z, ‖tauZLM z‖ ≤ ‖z‖ := fun z ↦ by
    rw [htauZ_apply, PiLp.norm_eq_of_L1]
    exact (norm_sum_le Finset.univ (fun i : s ↦ τi i.1 (z.ofLp i))).trans
      (Finset.sum_le_sum fun i _ ↦ hτi_norm i.1 (z.ofLp i))
  have hfactor : ∀ φ : StrongDual ℝ L,
      tauZLM (vTildeLM φ) = circleCoordIsometry (gaussianAdjointMap φ) := fun φ ↦ by
    rw [htauZ_apply]
    simp_rw [hvTilde_apply]
    rw [Finset.sum_coe_sort s
      (fun j ↦ τi j (TensorProduct.contractStrongDual ℝ L (X j) (vc j) φ)),
      ← hu_op φ, contractStrongDual_gaussianCircleTensor]
  let Y : Submodule ℝ Z := LinearMap.range vTildeLM
  let ej := circleCoordIsometry.equivRange
  have hmem_range : ∀ y : Y, tauZLM y.1 ∈ LinearMap.range circleCoordIsometry.toLinearMap := by
    rintro ⟨_, φ, rfl⟩
    exact ⟨gaussianAdjointMap φ, (hfactor φ).symm⟩
  let T : Y →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ ej.symm ⟨tauZLM y.1, hmem_range y⟩
      map_add' := fun y₁ y₂ ↦ by
        apply ej.injective
        have hlhs : ej (ej.symm ⟨tauZLM (y₁ + y₂).1, hmem_range (y₁ + y₂)⟩) =
            ⟨tauZLM (y₁ + y₂).1, hmem_range (y₁ + y₂)⟩ := ej.apply_symm_apply _
        have hrhs : ej (ej.symm ⟨tauZLM y₁.1, hmem_range y₁⟩ +
            ej.symm ⟨tauZLM y₂.1, hmem_range y₂⟩) =
            ⟨tauZLM y₁.1, hmem_range y₁⟩ + ⟨tauZLM y₂.1, hmem_range y₂⟩ := by
          rw [map_add, ej.apply_symm_apply, ej.apply_symm_apply]
        change ej (ej.symm ⟨tauZLM (y₁ + y₂).1, hmem_range (y₁ + y₂)⟩) =
          ej (ej.symm ⟨tauZLM y₁.1, hmem_range y₁⟩ + ej.symm ⟨tauZLM y₂.1, hmem_range y₂⟩)
        rw [hlhs, hrhs]
        ext1
        exact map_add tauZLM y₁.1 y₂.1
      map_smul' := fun c y ↦ by
        apply ej.injective
        have hlhs : ej (ej.symm ⟨tauZLM (c • y).1, hmem_range (c • y)⟩) =
            ⟨tauZLM (c • y).1, hmem_range (c • y)⟩ := ej.apply_symm_apply _
        have hrhs : ej (c • ej.symm ⟨tauZLM y.1, hmem_range y⟩) =
            c • ⟨tauZLM y.1, hmem_range y⟩ := by
          rw [map_smul, ej.apply_symm_apply]
        change ej (ej.symm ⟨tauZLM (c • y).1, hmem_range (c • y)⟩) =
          ej (RingHom.id ℝ c • ej.symm ⟨tauZLM y.1, hmem_range y⟩)
        rw [RingHom.id_apply, hlhs, hrhs]
        ext1
        exact map_smul tauZLM c y.1 }
  have hT_ball : T '' Metric.closedBall (0 : Y) 1 =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      have htn : ‖T y‖ = ‖tauZLM y.1‖ := by
        change ‖ej.symm ⟨tauZLM y.1, hmem_range y⟩‖ = ‖tauZLM y.1‖
        rw [ej.symm.norm_map]; rfl
      exact htn.trans_le ((htauZ_le y.1).trans hy)
    · intro hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      obtain ⟨φ, hφ_eq, hφ_norm⟩ := exists_dual_preimage_gaussianAdjointMap w
      let y : Y := ⟨vTildeLM φ, ⟨φ, rfl⟩⟩
      have hy_ball : y ∈ Metric.closedBall (0 : Y) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖vTildeLM φ‖ ≤ 1
        exact (hvTilde_le φ).trans (hφ_norm.trans_le hw)
      refine ⟨y, hy_ball, ?_⟩
      apply ej.injective
      change ej (ej.symm ⟨tauZLM y.1, hmem_range y⟩) = ej w
      rw [ej.apply_symm_apply]
      apply Subtype.ext
      change tauZLM (vTildeLM φ) = circleCoordIsometry w
      rw [hfactor φ, hφ_eq]
  exact false_of_linear_image_closedBall_eq_euclidean_fin2 (fun i : s ↦ n i.1) Y T hT_ball

/-! ### Part 6: Reduction from finite-dimensional contractively complemented subspaces -/

private def strongDualCongr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ F where
  toFun φ := φ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  invFun ψ := ψ.comp e.toLinearIsometry.toContinuousLinearMap
  left_inv φ := by ext x; simp
  right_inv ψ := by ext y; simp
  map_add' _ _ := by ext y; simp
  map_smul' _ _ := by ext y; simp
  norm_map' φ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun y ↦ ?_
      calc ‖φ (e.symm y)‖ ≤ ‖φ‖ * ‖e.symm y‖ := φ.le_opNorm _
        _ = ‖φ‖ * ‖y‖ := by rw [e.symm.norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      calc ‖φ x‖ = ‖(φ.comp e.symm.toLinearIsometry.toContinuousLinearMap) (e x)‖ := by simp
        _ ≤ ‖φ.comp e.symm.toLinearIsometry.toContinuousLinearMap‖ * ‖e x‖ :=
            ContinuousLinearMap.le_opNorm _ (e x)
        _ = ‖φ.comp e.symm.toLinearIsometry.toContinuousLinearMap‖ * ‖x‖ := by rw [e.norm_map]

private lemma isLStrictlyCoisometric_of_lIsometricEquiv {L G₁ G₂ E : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [AddCommGroup G₁] [Module ℝ G₁] [AddCommGroup G₂] [Module ℝ G₂]
    [AddCommGroup E] [Module ℝ E]
    {S₁ : LSpace ℝ L G₁} {S₂ : LSpace ℝ L G₂} {S_E : LSpace ℝ L E}
    (e : G₁ ≃ₗ[ℝ] G₂) (he : IsLIsometric S₁ S₂ e.toLinearMap)
    {τ : G₁ →ₗ[ℝ] E} (hτ : IsLStrictlyCoisometric S₁ S_E τ) :
    IsLStrictlyCoisometric S₂ S_E (τ.comp e.symm.toLinearMap) := by
  obtain ⟨hτ_contr, hτ_surj⟩ := isLStrictlyCoisometric_iff.mp hτ
  refine isLStrictlyCoisometric_iff.mpr ⟨hτ_contr.comp he.symm.isLContractive, fun v hv ↦ ?_⟩
  obtain ⟨u, hu_norm, rfl⟩ := hτ_surj v hv
  refine ⟨lTensorMap L e.toLinearMap u, ?_, ?_⟩
  · rwa [(isLIsometric_def S₁ S₂ e.toLinearMap).mp he u]
  · have hid : (τ.comp e.symm.toLinearMap).comp e.toLinearMap = τ := by ext x; simp
    rw [← LinearMap.comp_apply, ← lTensorMap_comp, hid]

private lemma mapLIE_isLIsometric_minLSpace {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {ι : Type*} {X Y : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (e : ∀ i, X i ≃ₗᵢ[ℝ] Y i) :
    IsLIsometric
      (l1DirectSumLSpace fun i ↦ minLSpace ℝ L (X i))
      (l1DirectSumLSpace fun i ↦ minLSpace ℝ L (Y i))
      (L1DirectSum.mapLIE e).toLinearEquiv.toLinearMap := by
  rw [isLIsometric_def]
  intro u
  rw [l1DirectSumLSpace_tensorNorm_eq_tsum, l1DirectSumLSpace_tensorNorm_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  have hcoord : L1DirectSum.tensorRightDirectSumEquiv ℝ L Y
      (lTensorMap L (L1DirectSum.mapLIE e).toLinearEquiv.toLinearMap u) i =
      lTensorMap L (e i).toLinearIsometry.toLinearMap
        (L1DirectSum.tensorRightDirectSumEquiv ℝ L X u i) := by
    induction u using TensorProduct.inductionOn with
    | tmul ξ x =>
        rw [lTensorMap_tmul, L1DirectSum.tensorRightDirectSumEquiv_tmul,
          L1DirectSum.tensorRightDirectSumEquiv_tmul, lTensorMap_tmul]
        change ξ ⊗ₜ[ℝ] (L1DirectSum.mapLIE e x i) = ξ ⊗ₜ[ℝ] (e i (x i))
        rw [L1DirectSum.mapLIE_apply]
    | add u₁ u₂ h₁ h₂ =>
        simp only [map_add, DirectSum.add_apply, h₁, h₂]
  rw [hcoord]
  exact (isLIsometric_def _ _ _).mp (isLIsometric_minLSpace_minLSpace (e i).toLinearIsometry) _

private lemma exists_strongDual_equiv_piLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (Z : Submodule ℝ (LpSimple ℝ 1 μ)) [FiniteDimensional ℝ Z]
    (P : LpSimple ℝ 1 μ →L[ℝ] Z) (hP_norm : ‖P‖ ≤ 1) (hP_proj : ∀ z : Z, P z = z) :
    ∃ n : ℕ, Nonempty (StrongDual ℝ Z ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ)) := by
  let P_endo : LpSimple ℝ 1 μ →L[ℝ] LpSimple ℝ 1 μ := Z.subtypeL.comp P
  have hPe_norm : ‖P_endo‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul Z.subtypeₗᵢ.norm_toContinuousLinearMap_le hP_norm
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hPe_idem : P_endo.comp P_endo = P_endo := by
    ext1 x
    change (P (P x) : LpSimple ℝ 1 μ) = P x
    rw [hP_proj (P x)]
  have hPe_range : LinearMap.range P_endo.toLinearMap = Z := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact (P y).2
    · intro hx; exact ⟨x, congrArg Subtype.val (hP_proj ⟨x, hx⟩)⟩
  obtain ⟨ν, Pπ, hPπ_norm, hPπ_idem, ⟨e₁⟩⟩ :=
    exists_partition_contractive_proj_of_finiteDimensional Z P_endo hPe_norm hPe_idem hPe_range
  obtain ⟨e₂⟩ := piLp_range_equiv_piLp_of_contractive_idem Pπ hPπ_norm hPπ_idem
  let m := Module.finrank ℝ (LinearMap.range Pπ.toLinearMap)
  let eZ : Z ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ) := e₁.trans e₂
  let eD : StrongDual ℝ Z ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin m ↦ ℝ) :=
    (strongDualCongr eZ).trans (piLpStrongDualEquiv ℝ (Fin m) 1 ∞).symm
  exact ⟨m, ⟨eD⟩⟩

/-- For any family `(Z_i)_{i ∈ ι}` of finite-dimensional subspaces of
`LpSimple ℝ 1 (volume.restrict (Set.Ioo 0 1))` admitting contractive linear projections `P_i`, no
`L_1(0, 1)`-strict coisometry exists from `⊕_{i ∈ ι} MIN((Z_i)^*)` onto `MIN(C(Circle, ℝ))`. -/
theorem not_exists_strictCoisometry_l1DirectSum_min_strongDual {ι : Type*}
    (Z : ι → Submodule ℝ (LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))))
    [∀ i, FiniteDimensional ℝ (Z i)]
    (P : ∀ i, LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ] Z i)
    (hP_norm : ∀ i, ‖P i‖ ≤ 1) (hP_proj : ∀ (i : ι) (z : Z i), P i z = z) :
    ¬ ∃ τ : L1DirectSum ℝ (fun i ↦ StrongDual ℝ (Z i)) →ₗ[ℝ] C(Circle, ℝ),
      IsLStrictlyCoisometric
        (l1DirectSumLSpace fun i ↦
          minLSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
            (StrongDual ℝ (Z i)))
        (minLSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) C(Circle, ℝ))
        τ := by
  have hex : ∀ i : ι, ∃ n : ℕ,
      Nonempty (StrongDual ℝ (Z i) ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin n ↦ ℝ)) :=
    fun i ↦ exists_strongDual_equiv_piLp_top (Z i) (P i) (hP_norm i) (hP_proj i)
  choose n hn using hex
  let e : ∀ i, StrongDual ℝ (Z i) ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin (n i) ↦ ℝ) :=
    fun i ↦ (hn i).some
  rintro ⟨τ, hτ⟩
  have hτ' := isLStrictlyCoisometric_of_lIsometricEquiv
    (L1DirectSum.mapLIE e).toLinearEquiv (mapLIE_isLIsometric_minLSpace e) hτ
  exact not_exists_strictCoisometry_l1DirectSum_min_piLp_top n ⟨_, hτ'⟩

/-- If an `L_1^0(0, 1)`-space `(G, S₀)` is `L_1^0(0, 1)`-isometrically isomorphic to
`⊕_{i ∈ ι} MIN((Z_i)^*)` for a family `(Z_i)_{i ∈ ι}` of finite-dimensional contractively
complemented subspaces of `LpSimple ℝ 1 (volume.restrict (Set.Ioo 0 1))`, then `MIN(C(Circle, ℝ))`
cannot be represented as an `L_1(0, 1)`-strictly coisometric image of `lp0ToLpLSpace S₀`. -/
theorem not_exists_strictCoisometry_of_lp0Isometric_strongDualSum {ι G : Type*}
    [AddCommGroup G] [Module ℝ G]
    (S₀ : LSpace ℝ (LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) G)
    (Z : ι → Submodule ℝ (LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))))
    [∀ i, FiniteDimensional ℝ (Z i)]
    (P : ∀ i, LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ] Z i)
    (hP_norm : ∀ i, ‖P i‖ ≤ 1) (hP_proj : ∀ (i : ι) (z : Z i), P i z = z)
    (e : G ≃ₗ[ℝ] L1DirectSum ℝ (fun i ↦ StrongDual ℝ (Z i)))
    (he : IsLIsometric S₀
      (l1DirectSumLSpace fun i ↦
        minLSpace ℝ (LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
          (StrongDual ℝ (Z i)))
      e.toLinearMap) :
    ¬ ∃ τ : G →ₗ[ℝ] C(Circle, ℝ),
      IsLStrictlyCoisometric (lp0ToLpLSpace S₀)
        (minLSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) C(Circle, ℝ))
        τ := by
  rintro ⟨τ, hτ⟩
  have he_lp : IsLIsometric (lp0ToLpLSpace S₀)
      (l1DirectSumLSpace fun i ↦
        minLSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
          (StrongDual ℝ (Z i)))
      e.toLinearMap := by
    have h1 := (isLIsometric_lp0ToLp_iff S₀ _ e.toLinearMap).mpr he
    simpa only [lp0ToLp_l1DirectSumLSpace, lp0ToLp_minLSpace] using h1
  have hτ' := isLStrictlyCoisometric_of_lIsometricEquiv e he_lp hτ
  exact not_exists_strictCoisometry_l1DirectSum_min_strongDual Z P hP_norm hP_proj ⟨_, hτ'⟩

/-- Existence of an `L_1(0, 1)`-space (namely `MIN(C(Circle, ℝ))`) that is not an
`L_1(0, 1)`-strictly coisometric image of any `L_1^0(0, 1)`-space isometrically isomorphic to an
`ℓ_1`-sum `⊕_{i ∈ ι} MIN((Z_i)^*)` of duals of finite-dimensional contractively complemented
subspaces `Z_i ≤ LpSimple ℝ 1 (volume.restrict (Set.Ioo 0 1))`. -/
theorem exists_l1Space_not_strictCoisometric_of_wellComposed.{u, v} :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E)
      (S_E : LSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) E),
      ∀ {ι : Type u} {G : Type v} [AddCommGroup G] [Module ℝ G]
        (S₀ : LSpace ℝ (LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) G)
        (Z : ι → Submodule ℝ (LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))))
        [∀ i, FiniteDimensional ℝ (Z i)]
        (P : ∀ i, LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ] Z i),
        (∀ i, ‖P i‖ ≤ 1) →
        (∀ (i : ι) (z : Z i), P i z = z) →
        ∀ (e : G ≃ₗ[ℝ] L1DirectSum ℝ (fun i ↦ StrongDual ℝ (Z i))),
          IsLIsometric S₀
            (l1DirectSumLSpace fun i ↦
              minLSpace ℝ (LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
                (StrongDual ℝ (Z i)))
            e.toLinearMap →
          ¬ ∃ τ : G →ₗ[ℝ] E, IsLStrictlyCoisometric (lp0ToLpLSpace S₀) S_E τ :=
  ⟨C(Circle, ℝ), inferInstance, inferInstance,
    minLSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) C(Circle, ℝ),
    fun {_ _ _ _} S₀ Z {_} P hP_norm hP_proj e he ↦
      not_exists_strictCoisometry_of_lp0Isometric_strongDualSum S₀ Z P hP_norm hP_proj e he⟩

end MainProposition

end Papers.arxiv_2109_01786

end
