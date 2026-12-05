module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoyu Dai, Yang Liu, Yifei Pan, "$L^2$
   estimate for polynomials of the Laplace operator with Gaussian measure", arXiv:2106.03938,
   https://arxiv.org/abs/2106.03938. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Papers.arxiv_2106_03938.GaussianCommutator
public import Papers.arxiv_2106_03938.WeightedAdjoint

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Affine Gaussian Scaling Calculus and Unweighted $L^2(\mathbb{R})$ Counterexample

This module formalizes two complementary developments for differential operators with Gaussian
weights on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms:

1. **Scaled and translated Gaussian weight calculus**: For $\lambda > 0$ and $x_0 \in \mathbb{R}^n$,
   we define the quadratic weight $\varphi_{\lambda, x_0}(x) = \lambda \|x - x_0\|^2$
   (`scaledGaussianWeight`) and the mutually inverse affine coordinate maps
   $y = \sqrt{\lambda}(x - x_0)$ (`toUnitGaussianCoord`) and $x = \lambda^{-1/2} y + x_0$
   (`fromUnitGaussianCoord`). We establish smoothness, compact-support preservation, weight
   pullback identities, exact Lebesgue Haar Jacobian formulas on `EuclideanSpace ℝ (Fin n)`,
   equivalence of weighted $L^2$ membership (`memLp_scaledGaussianWeight_iff`, with respect to
   `Complex.expWeightMeasure`) and exact weighted norm identities, scaling of the $k$-fold iterated
   Laplacian $\Delta^k$ under both coordinate maps, and scaling of local $L^2$ membership
   (`MeasureTheory.MemLpLoc`) and weak Laplacian / shifted Laplacian equations.
2. **Unweighted $L^2(\mathbb{R})$ non-solvability counterexample**: On $\mathbb{R}^1$, for the
   continuous piecewise profile $f(t) = 0$ ($t \le 0$), $t$ ($0 < t < 1$), $1/t$ ($t \ge 1$), we
   prove $f \in L^2(\mathbb{R})$ (`memLp_remark2Source`) with $\int_{\mathbb{R}} |f|^2 = 4/3$,
   evaluate the two-parameter solution family
   $u(x) = \int_0^x (x - t) f(t)\,dt + c_1 x + c_2 = -\frac{x}{2} + x \ln x + \frac{2}{3} + c_1 x
   + c_2$ for $x \ge 1$ (`remark2PrimitiveReal_eq_of_one_le`, `remark2Primitive_eq_of_one_le`),
   prove that every member is $C^2$ and solves $\Delta u = f$ classically and weakly
   (`hasWeakLaplacian_remark2Primitive`), prove $u \notin L^2(\mathbb{R})$ for all $c_1, c_2$
   (`not_memLp_remark2Primitive`), classify all distributional solutions of $\Delta u = f$ via
   Weyl's lemma (`exists_ae_eq_remark2Primitive_of_hasWeakLaplacian`), and conclude that no weak
   solution of $\Delta u = f$ belongs to unweighted $L^2(\mathbb{R})$
   (`not_exists_memLp_hasWeakLaplacian_remark2Source`).

## Main declarations

* `Papers.«arxiv-2106.03938».scaledGaussianWeight`: the scaled and translated Gaussian weight
  exponent $x \mapsto \lambda \|x - x_0\|^2$ on `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2106.03938».toUnitGaussianCoord`,
  `Papers.«arxiv-2106.03938».fromUnitGaussianCoord`: mutually inverse affine coordinate maps
  $x \mapsto \sqrt{\lambda}(x - x_0)$ and $y \mapsto \lambda^{-1/2} y + x_0$.
* `Papers.«arxiv-2106.03938».integral_comp_toUnitGaussianCoord`,
  `Papers.«arxiv-2106.03938».integral_comp_fromUnitGaussianCoord`: exact Bochner integral Jacobian
  identities on `EuclideanSpace ℝ (Fin n)` for $\lambda > 0$.
* `Papers.«arxiv-2106.03938».memLpLoc_comp_fromUnitGaussianCoord_iff`,
  `Papers.«arxiv-2106.03938».memLpLoc_comp_toUnitGaussianCoord_iff`: invariance of local $L^2$
  membership `MeasureTheory.MemLpLoc · 2 Set.univ volume` under affine Gaussian coordinate maps.
* `Papers.«arxiv-2106.03938».memLp_scaledGaussianWeight_iff`,
  `Papers.«arxiv-2106.03938».integral_norm_sq_comp_fromUnitGaussianCoord_mul_exp`,
  `Papers.«arxiv-2106.03938».weightedNorm_sq_scaledGaussianWeight_comp_toUnitGaussianCoord`:
  equivalence between $L^2(\mathbb{R}^n, e^{-\lambda|x - x_0|^2})$ and $L^2(\mathbb{R}^n,
  e^{-|y|^2})$ with respect to `Complex.expWeightMeasure` together with exact weighted $L^2$
  norm scaling.
* `Papers.«arxiv-2106.03938».iteratedLaplacian_comp_toUnitGaussianCoord`,
  `Papers.«arxiv-2106.03938».iteratedLaplacian_comp_fromUnitGaussianCoord`,
  `Papers.«arxiv-2106.03938».integral_mul_iteratedLaplacian_comp_fromUnitGaussianCoord`,
  `Papers.«arxiv-2106.03938».hasWeakShiftedLaplacian_scaledGaussianWeight_of_unit`: rescaling of
  $\Delta^k$, distributional test-function pairings, and weak shifted Laplace solutions under
  affine Gaussian coordinates.
* `Papers.«arxiv-2106.03938».remark2SourceReal`, `Papers.«arxiv-2106.03938».remark2Source`,
  `Papers.«arxiv-2106.03938».memLp_remark2Source`: the continuous $L^2(\mathbb{R})$ source profile.
* `Papers.«arxiv-2106.03938».remark2PrimitiveReal`, `Papers.«arxiv-2106.03938».remark2Primitive`,
  `Papers.«arxiv-2106.03938».remark2PrimitiveReal_eq_of_one_le`,
  `Papers.«arxiv-2106.03938».hasWeakLaplacian_remark2Primitive`: explicit $C^2$ / weak solution
  family and logarithmic closed form for $x \ge 1$.
* `Papers.«arxiv-2106.03938».not_memLp_remark2Primitive`,
  `Papers.«arxiv-2106.03938».exists_ae_eq_remark2Primitive_of_hasWeakLaplacian`,
  `Papers.«arxiv-2106.03938».not_exists_memLp_hasWeakLaplacian_remark2Source`: non-membership in
  $L^2(\mathbb{R})$ for every parameter choice and complete non-existence of unweighted
  $L^2(\mathbb{R})$ weak solutions.

## Source correspondence

* Section 4, Remark 1 and proof of Corollary 4.1 (`\label{thzy}`,
  `main.tex`, lines 419--461,
  equations `(\ref{101})`--`(\ref{110})`):
  - Weight $\varphi = \lambda |x - x_0|^2$: `scaledGaussianWeight`, `scaledGaussianWeight_one_zero`,
    `contDiff_scaledGaussianWeight`.
  - Coordinate change $x = y / \sqrt{\lambda} + x_0$, $y = \sqrt{\lambda}(x - x_0)$, and equation
    `(\ref{101})` transfer: `toUnitGaussianCoord`, `fromUnitGaussianCoord`,
    `integral_comp_toUnitGaussianCoord`, `integral_comp_fromUnitGaussianCoord`,
    `memLp_scaledGaussianWeight_iff`, `integral_norm_sq_comp_fromUnitGaussianCoord_mul_exp`.
  - Scaling of $\Delta^k$ and weak solutions in `(\ref{103})`--`(\ref{110})`:
    `memLpLoc_comp_fromUnitGaussianCoord_iff`, `memLpLoc_comp_toUnitGaussianCoord_iff`,
    `iteratedLaplacian_comp_toUnitGaussianCoord`, `iteratedLaplacian_comp_fromUnitGaussianCoord`,
    `integral_mul_iteratedLaplacian_comp_fromUnitGaussianCoord`,
    `weightedNorm_sq_scaledGaussianWeight_comp_toUnitGaussianCoord`,
    `hasWeakShiftedLaplacian_scaledGaussianWeight_of_unit`.
* Section 4, Remark 2 (`main.tex`, lines 463--475):
  - Piecewise $L^2(\mathbb{R})$ source $f$: `remark2SourceReal`, `remark2Source`,
    `memLp_remark2SourceReal`, `memLp_remark2Source`.
  - Solution formula $u(x) = \int_0^x (x - t) f(t)\,dt + c_1 x + c_2 = -\frac{x}{2} + x \ln x +
    \frac{2}{3} + c_1 x + c_2$ ($x \ge 1$): `remark2PrimitiveReal`, `remark2Primitive`,
    `remark2PrimitiveReal_eq_of_one_le`, `remark2Primitive_eq_of_one_le`,
    `hasWeakLaplacian_remark2Primitive`.
  - Non-membership $u \notin L^2(\mathbb{R})$ and absence of any $L^2(\mathbb{R})$ weak solution:
    `not_memLp_remark2PrimitiveReal`, `not_memLp_remark2Primitive`,
    `exists_ae_eq_remark2Primitive_of_hasWeakLaplacian`,
    `not_exists_memLp_hasWeakLaplacian_remark2Source`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions ENNReal Interval NNReal Topology

namespace Papers.arxiv_2106_03938

/-! ### Part A: Scaled and translated Gaussian weight calculus -/

section ScaledGaussianWeight

/-- Scaled and translated quadratic Gaussian weight exponent
$\varphi_{\lambda, x_0}(x) = \lambda \|x - x_0\|^2$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def scaledGaussianWeight {n : ℕ} (lam : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam * ‖x - x₀‖ ^ 2

/-- Function-level defining formula for `scaledGaussianWeight`. -/
theorem scaledGaussianWeight_def {n : ℕ} (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    scaledGaussianWeight lam x₀ = fun x ↦ lam * ‖x - x₀‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `scaledGaussianWeight`. -/
@[simp, grind =]
theorem scaledGaussianWeight_apply {n : ℕ} (lam : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    scaledGaussianWeight lam x₀ x = lam * ‖x - x₀‖ ^ 2 :=
  rfl

/-- At scale $\lambda = 1$ and center $x_0 = 0$, `scaledGaussianWeight` coincides with
`gaussianWeight n`. -/
theorem scaledGaussianWeight_one_zero (n : ℕ) :
    scaledGaussianWeight 1 (0 : EuclideanSpace ℝ (Fin n)) = gaussianWeight n := by
  ext x
  rw [scaledGaussianWeight_apply, gaussianWeight_apply, sub_zero, one_mul]

/-- For $\lambda \ge 0$, `scaledGaussianWeight lam x₀ x` is everywhere nonnegative. -/
theorem scaledGaussianWeight_nonneg {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ scaledGaussianWeight lam x₀ x :=
  mul_nonneg hlam (sq_nonneg _)

/-- The quadratic exponent `scaledGaussianWeight lam x₀` is smooth of arbitrary order `k`. -/
theorem contDiff_scaledGaussianWeight {n : ℕ} {k : WithTop ℕ∞} (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k (scaledGaussianWeight lam x₀) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)

/-- Affine rescaling map $x \mapsto \sqrt{\lambda}(x - x_0)$ taking the weight
$\lambda \|x - x_0\|^2$ to the unit Gaussian weight $\|y\|^2$. -/
noncomputable def toUnitGaussianCoord {n : ℕ} (lam : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  √lam • (x - x₀)

/-- Function-level defining formula for `toUnitGaussianCoord`. -/
theorem toUnitGaussianCoord_def {n : ℕ} (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    toUnitGaussianCoord lam x₀ = fun x ↦ √lam • (x - x₀) :=
  rfl

/-- Pointwise evaluation of `toUnitGaussianCoord`. -/
@[simp, grind =]
theorem toUnitGaussianCoord_apply {n : ℕ} (lam : ℝ) (x₀ x : EuclideanSpace ℝ (Fin n)) :
    toUnitGaussianCoord lam x₀ x = √lam • (x - x₀) :=
  rfl

/-- Inverse affine rescaling map $y \mapsto \lambda^{-1/2} y + x_0$ from unit Gaussian coordinates
back to $(x_0, \lambda)$-scaled coordinates. -/
noncomputable def fromUnitGaussianCoord {n : ℕ} (lam : ℝ)
    (x₀ y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (√lam)⁻¹ • y + x₀

/-- Function-level defining formula for `fromUnitGaussianCoord`. -/
theorem fromUnitGaussianCoord_def {n : ℕ} (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fromUnitGaussianCoord lam x₀ = fun y ↦ (√lam)⁻¹ • y + x₀ :=
  rfl

/-- Pointwise evaluation of `fromUnitGaussianCoord`. -/
@[simp, grind =]
theorem fromUnitGaussianCoord_apply {n : ℕ} (lam : ℝ) (x₀ y : EuclideanSpace ℝ (Fin n)) :
    fromUnitGaussianCoord lam x₀ y = (√lam)⁻¹ • y + x₀ :=
  rfl

/-- Right-inverse identity `toUnitGaussianCoord lam x₀ (fromUnitGaussianCoord lam x₀ y) = y`
for $\lambda > 0$. -/
theorem toUnitGaussianCoord_fromUnitGaussianCoord {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ y : EuclideanSpace ℝ (Fin n)) :
    toUnitGaussianCoord lam x₀ (fromUnitGaussianCoord lam x₀ y) = y := by
  have hsqrt : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [toUnitGaussianCoord_apply, fromUnitGaussianCoord_apply, add_sub_cancel_right, smul_smul,
    mul_inv_cancel₀ hsqrt, one_smul]

/-- Left-inverse identity `fromUnitGaussianCoord lam x₀ (toUnitGaussianCoord lam x₀ x) = x`
for $\lambda > 0$. -/
theorem fromUnitGaussianCoord_toUnitGaussianCoord {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    fromUnitGaussianCoord lam x₀ (toUnitGaussianCoord lam x₀ x) = x := by
  have hsqrt : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [fromUnitGaussianCoord_apply, toUnitGaussianCoord_apply, smul_smul, inv_mul_cancel₀ hsqrt,
    one_smul, sub_add_cancel]

/-- Smoothness of `toUnitGaussianCoord lam x₀` of arbitrary order `k`. -/
theorem contDiff_toUnitGaussianCoord {n : ℕ} {k : WithTop ℕ∞} (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k (toUnitGaussianCoord lam x₀) := by
  rw [toUnitGaussianCoord_def]
  fun_prop

/-- Smoothness of `fromUnitGaussianCoord lam x₀` of arbitrary order `k`. -/
theorem contDiff_fromUnitGaussianCoord {n : ℕ} {k : WithTop ℕ∞} (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k (fromUnitGaussianCoord lam x₀) := by
  rw [fromUnitGaussianCoord_def]
  fun_prop

private noncomputable def unitGaussianCoordHomeomorph {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun := toUnitGaussianCoord lam x₀
  invFun := fromUnitGaussianCoord lam x₀
  left_inv := by exact fromUnitGaussianCoord_toUnitGaussianCoord hlam x₀
  right_inv := by exact toUnitGaussianCoord_fromUnitGaussianCoord hlam x₀
  continuous_toFun := by exact (contDiff_toUnitGaussianCoord (k := ∞) lam x₀).continuous
  continuous_invFun := by exact (contDiff_fromUnitGaussianCoord (k := ∞) lam x₀).continuous

private lemma unitGaussianCoordHomeomorph_apply {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    unitGaussianCoordHomeomorph hlam x₀ x = toUnitGaussianCoord lam x₀ x :=
  rfl

private lemma unitGaussianCoordHomeomorph_symm_apply {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ y : EuclideanSpace ℝ (Fin n)) :
    (unitGaussianCoordHomeomorph hlam x₀).symm y = fromUnitGaussianCoord lam x₀ y :=
  rfl

/-- Compact support is preserved under right composition with `toUnitGaussianCoord lam x₀` when
$\lambda > 0$. -/
theorem hasCompactSupport_comp_toUnitGaussianCoord_iff {n : ℕ} {α : Type*} [Zero α] {lam : ℝ}
    (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n)) {g : EuclideanSpace ℝ (Fin n) → α} :
    HasCompactSupport (fun x ↦ g (toUnitGaussianCoord lam x₀ x)) ↔ HasCompactSupport g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_homeomorph (unitGaussianCoordHomeomorph hlam x₀)⟩
  have h1 := h.comp_homeomorph (unitGaussianCoordHomeomorph hlam x₀).symm
  have hfn : ((fun x ↦ g (toUnitGaussianCoord lam x₀ x)) ∘
      (unitGaussianCoordHomeomorph hlam x₀).symm) = g := by
    ext y
    dsimp only [Function.comp_apply]
    rw [unitGaussianCoordHomeomorph_symm_apply, toUnitGaussianCoord_fromUnitGaussianCoord hlam]
  rwa [hfn] at h1

/-- Compact support is preserved under right composition with `fromUnitGaussianCoord lam x₀` when
$\lambda > 0$. -/
theorem hasCompactSupport_comp_fromUnitGaussianCoord_iff {n : ℕ} {α : Type*} [Zero α] {lam : ℝ}
    (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n)) {g : EuclideanSpace ℝ (Fin n) → α} :
    HasCompactSupport (fun y ↦ g (fromUnitGaussianCoord lam x₀ y)) ↔ HasCompactSupport g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_homeomorph (unitGaussianCoordHomeomorph hlam x₀).symm⟩
  have h1 := h.comp_homeomorph (unitGaussianCoordHomeomorph hlam x₀)
  have hfn : ((fun y ↦ g (fromUnitGaussianCoord lam x₀ y)) ∘
      unitGaussianCoordHomeomorph hlam x₀) = g := by
    ext x
    dsimp only [Function.comp_apply]
    rw [unitGaussianCoordHomeomorph_apply, fromUnitGaussianCoord_toUnitGaussianCoord hlam]
  rwa [hfn] at h1

/-- Weight pullback identity `gaussianWeight n (toUnitGaussianCoord lam x₀ x) =
scaledGaussianWeight lam x₀ x` for $\lambda \ge 0$. -/
theorem gaussianWeight_toUnitGaussianCoord {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    gaussianWeight n (toUnitGaussianCoord lam x₀ x) = scaledGaussianWeight lam x₀ x := by
  rw [gaussianWeight_apply, toUnitGaussianCoord_apply, scaledGaussianWeight_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg lam), mul_pow, Real.sq_sqrt hlam]

/-- Weight pullback identity `scaledGaussianWeight lam x₀ (fromUnitGaussianCoord lam x₀ y) =
gaussianWeight n y` for $\lambda > 0$. -/
theorem scaledGaussianWeight_fromUnitGaussianCoord {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ y : EuclideanSpace ℝ (Fin n)) :
    scaledGaussianWeight lam x₀ (fromUnitGaussianCoord lam x₀ y) = gaussianWeight n y := by
  rw [← gaussianWeight_toUnitGaussianCoord hlam.le, toUnitGaussianCoord_fromUnitGaussianCoord hlam]

/-! #### Lebesgue Haar Jacobian and integrability identities -/

private lemma integral_comp_smul_pos {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 < r) (g : EuclideanSpace ℝ (Fin n) → F) :
    ∫ x, g (r • x) = ((r ^ n)⁻¹ : ℝ) • ∫ y, g y := by
  have hr0 : r ≠ 0 := hr.ne'
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smul (Units.mk0 r hr0)
  have he : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) ↦ r • x) :=
    e.measurableEmbedding
  rw [← he.integral_map, Measure.map_addHaar_smul volume hr0, finrank_euclideanSpace_fin,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le n)), integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le n))]

private lemma integrable_comp_smul_pos_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {r : ℝ} (hr : 0 < r) {g : EuclideanSpace ℝ (Fin n) → F} :
    Integrable (fun x ↦ g (r • x)) volume ↔ Integrable g volume := by
  have hr0 : r ≠ 0 := hr.ne'
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smul (Units.mk0 r hr0)
  have he : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) ↦ r • x) :=
    e.measurableEmbedding
  have hc0 : ENNReal.ofReal |(r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hr0))
  change Integrable (g ∘ fun x : EuclideanSpace ℝ (Fin n) ↦ r • x) volume ↔ _
  rw [← he.integrable_map_iff, Measure.map_addHaar_smul volume hr0,
    integrable_smul_measure hc0 ENNReal.ofReal_ne_top]

/-- Lebesgue Jacobian formula for `toUnitGaussianCoord`: for $\lambda > 0$,
$\int_{\mathbb{R}^n} F(\sqrt{\lambda}(x - x_0))\,dx = (\sqrt{\lambda})^{-n}
\int_{\mathbb{R}^n} F(y)\,dy$. -/
theorem integral_comp_toUnitGaussianCoord {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → F) :
    ∫ x, G (toUnitGaussianCoord lam x₀ x) = (((√lam) ^ n)⁻¹ : ℝ) • ∫ y, G y := by
  simp_rw [toUnitGaussianCoord_apply]
  rw [integral_sub_right_eq_self (fun z ↦ G (√lam • z)) x₀,
    integral_comp_smul_pos (Real.sqrt_pos.mpr hlam)]

/-- Lebesgue Jacobian formula for `fromUnitGaussianCoord`: for $\lambda > 0$,
$\int_{\mathbb{R}^n} G(\lambda^{-1/2} y + x_0)\,dy = (\sqrt{\lambda})^n
\int_{\mathbb{R}^n} G(x)\,dx$. -/
theorem integral_comp_fromUnitGaussianCoord {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    (G : EuclideanSpace ℝ (Fin n) → F) :
    ∫ y, G (fromUnitGaussianCoord lam x₀ y) = ((√lam) ^ n : ℝ) • ∫ x, G x := by
  have hinv : 0 < (√lam)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hlam)
  simp_rw [fromUnitGaussianCoord_apply]
  rw [integral_comp_smul_pos hinv (fun z ↦ G (z + x₀)), integral_add_right_eq_self G x₀,
    inv_pow, inv_inv]

/-- Integrability invariance under `toUnitGaussianCoord lam x₀` for $\lambda > 0$. -/
theorem integrable_comp_toUnitGaussianCoord_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {G : EuclideanSpace ℝ (Fin n) → F} :
    Integrable (fun x ↦ G (toUnitGaussianCoord lam x₀ x)) volume ↔ Integrable G volume := by
  simp_rw [toUnitGaussianCoord_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : Integrable (fun z ↦ G (√lam • z)) volume := by
      simpa only [add_sub_cancel_right] using h.comp_add_right x₀
    exact (integrable_comp_smul_pos_iff (Real.sqrt_pos.mpr hlam)).mp h1
  · exact ((integrable_comp_smul_pos_iff (Real.sqrt_pos.mpr hlam)).mpr h).comp_sub_right x₀

/-- Integrability invariance under `fromUnitGaussianCoord lam x₀` for $\lambda > 0$. -/
theorem integrable_comp_fromUnitGaussianCoord_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {G : EuclideanSpace ℝ (Fin n) → F} :
    Integrable (fun y ↦ G (fromUnitGaussianCoord lam x₀ y)) volume ↔ Integrable G volume := by
  have hinv : 0 < (√lam)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hlam)
  simp_rw [fromUnitGaussianCoord_apply]
  rw [integrable_comp_smul_pos_iff hinv (g := fun z ↦ G (z + x₀))]
  exact ⟨fun h ↦ by simpa only [sub_add_cancel] using h.comp_sub_right x₀,
    fun h ↦ h.comp_add_right x₀⟩

private lemma quasiMeasurePreserving_toUnitGaussianCoord {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    QuasiMeasurePreserving (toUnitGaussianCoord lam x₀) volume volume := by
  have hsmul : QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin n) ↦ √lam • z) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (Real.sqrt_pos.mpr hlam).ne'
  have hsub : QuasiMeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x - x₀) volume volume :=
    (measurePreserving_sub_right volume x₀).quasiMeasurePreserving
  rw [toUnitGaussianCoord_def]
  exact hsmul.comp hsub

private lemma quasiMeasurePreserving_fromUnitGaussianCoord {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    QuasiMeasurePreserving (fromUnitGaussianCoord lam x₀) volume volume := by
  have hadd : QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin n) ↦ z + x₀) volume volume :=
    (measurePreserving_add_right volume x₀).quasiMeasurePreserving
  have hsmul : QuasiMeasurePreserving
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (√lam)⁻¹ • y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero (Real.sqrt_pos.mpr hlam).ne')
  rw [fromUnitGaussianCoord_def]
  exact hadd.comp hsmul

private lemma aestronglyMeasurable_comp_fromUnitGaussianCoord_iff {n : ℕ} {F : Type*}
    [TopologicalSpace F] {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → F} :
    AEStronglyMeasurable (fun y ↦ f (fromUnitGaussianCoord lam x₀ y)) volume ↔
      AEStronglyMeasurable f volume := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.comp_quasiMeasurePreserving (quasiMeasurePreserving_fromUnitGaussianCoord hlam x₀)⟩
  have hcomp :=
    h.comp_quasiMeasurePreserving (quasiMeasurePreserving_toUnitGaussianCoord hlam x₀)
  simpa only [Function.comp_def, fromUnitGaussianCoord_toUnitGaussianCoord hlam] using hcomp

private lemma aestronglyMeasurable_of_memLpLoc {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {u : EuclideanSpace ℝ (Fin n) → F} (hu : MemLpLoc u 2 univ volume) :
    AEStronglyMeasurable u volume := by
  have h : AEStronglyMeasurable u
      (volume.restrict (⋃ i, compactCovering (EuclideanSpace ℝ (Fin n)) i)) :=
    aestronglyMeasurable_iUnion_iff.mpr fun i ↦
      (hu (compactCovering (EuclideanSpace ℝ (Fin n)) i) (subset_univ _)
        (isCompact_compactCovering (EuclideanSpace ℝ (Fin n)) i)).aestronglyMeasurable
  rwa [iUnion_compactCovering, Measure.restrict_univ] at h

/-- Equivalence of `MemLpLoc · 2 Set.univ volume` under `fromUnitGaussianCoord lam x₀` for
$\lambda > 0$. -/
theorem memLpLoc_comp_fromUnitGaussianCoord_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n) → F} :
    MemLpLoc (fun y ↦ u (fromUnitGaussianCoord lam x₀ y)) 2 univ volume ↔
      MemLpLoc u 2 univ volume := by
  refine ⟨fun h K _ hK ↦ ?_, fun h K _ hK ↦ ?_⟩
  · have hmeas_comp : AEStronglyMeasurable (fun y ↦ u (fromUnitGaussianCoord lam x₀ y)) volume :=
      aestronglyMeasurable_of_memLpLoc h
    have hmeas : AEStronglyMeasurable u volume :=
      (aestronglyMeasurable_comp_fromUnitGaussianCoord_iff hlam x₀).mp hmeas_comp
    rw [memLp_two_iff_integrable_sq_norm hmeas.restrict]
    let L := toUnitGaussianCoord lam x₀ '' K
    have hL : IsCompact L :=
      hK.image (contDiff_toUnitGaussianCoord (k := ∞) lam x₀).continuous
    have hint : Integrable
        (fun y ↦ L.indicator (fun z ↦ ‖u (fromUnitGaussianCoord lam x₀ z)‖ ^ 2) y) volume := by
      rw [integrable_indicator_iff hL.isClosed.measurableSet]
      exact (memLp_two_iff_integrable_sq_norm hmeas_comp.restrict).mp (h L (subset_univ _) hL)
    have hint' := (integrable_comp_toUnitGaussianCoord_iff hlam x₀).mpr hint
    refine (integrable_indicator_iff hK.isClosed.measurableSet).mp (hint'.congr (ae_of_all _
      fun x ↦ ?_))
    by_cases hx : x ∈ K
    · have hxL : toUnitGaussianCoord lam x₀ x ∈ L := ⟨x, hx, rfl⟩
      simp only [indicator_of_mem hxL, indicator_of_mem hx,
        fromUnitGaussianCoord_toUnitGaussianCoord hlam]
    · have hxL : toUnitGaussianCoord lam x₀ x ∉ L := by
        rintro ⟨x', hx', heq⟩
        have hxx' : x' = x := by
          rw [← fromUnitGaussianCoord_toUnitGaussianCoord hlam x₀ x', heq,
            fromUnitGaussianCoord_toUnitGaussianCoord hlam]
        exact hx (hxx' ▸ hx')
      simp only [indicator_of_notMem hxL, indicator_of_notMem hx]
  · have hmeas : AEStronglyMeasurable u volume := aestronglyMeasurable_of_memLpLoc h
    have hmeas_comp : AEStronglyMeasurable (fun y ↦ u (fromUnitGaussianCoord lam x₀ y)) volume :=
      (aestronglyMeasurable_comp_fromUnitGaussianCoord_iff hlam x₀).mpr hmeas
    rw [memLp_two_iff_integrable_sq_norm hmeas_comp.restrict]
    let L := fromUnitGaussianCoord lam x₀ '' K
    have hL : IsCompact L :=
      hK.image (contDiff_fromUnitGaussianCoord (k := ∞) lam x₀).continuous
    have hint : Integrable (fun x ↦ L.indicator (fun z ↦ ‖u z‖ ^ 2) x) volume := by
      rw [integrable_indicator_iff hL.isClosed.measurableSet]
      exact (memLp_two_iff_integrable_sq_norm hmeas.restrict).mp (h L (subset_univ _) hL)
    have hint' := (integrable_comp_fromUnitGaussianCoord_iff hlam x₀).mpr hint
    refine (integrable_indicator_iff hK.isClosed.measurableSet).mp (hint'.congr (ae_of_all _
      fun y ↦ ?_))
    by_cases hy : y ∈ K
    · have hyL : fromUnitGaussianCoord lam x₀ y ∈ L := ⟨y, hy, rfl⟩
      simp only [indicator_of_mem hyL, indicator_of_mem hy]
    · have hyL : fromUnitGaussianCoord lam x₀ y ∉ L := by
        rintro ⟨y', hy', heq⟩
        have hyy' : y' = y := by
          rw [← toUnitGaussianCoord_fromUnitGaussianCoord hlam x₀ y', heq,
            toUnitGaussianCoord_fromUnitGaussianCoord hlam]
        exact hy (hyy' ▸ hy')
      simp only [indicator_of_notMem hyL, indicator_of_notMem hy]

/-- Equivalence of `MemLpLoc · 2 Set.univ volume` under `toUnitGaussianCoord lam x₀` for
$\lambda > 0$. -/
theorem memLpLoc_comp_toUnitGaussianCoord_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℝ (Fin n) → F} :
    MemLpLoc (fun x ↦ v (toUnitGaussianCoord lam x₀ x)) 2 univ volume ↔
      MemLpLoc v 2 univ volume := by
  rw [← memLpLoc_comp_fromUnitGaussianCoord_iff hlam x₀]
  simp only [toUnitGaussianCoord_fromUnitGaussianCoord hlam]

/-! #### Weighted $L^2$ membership and norm identities -/

/-- Equivalence between `MemLp f 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀))`
and unit Gaussian `MemLp` of `y ↦ f (fromUnitGaussianCoord lam x₀ y)` for $\lambda > 0$. -/
theorem memLp_scaledGaussianWeight_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → F} :
    MemLp f 2 (Complex.expWeightMeasure volume (scaledGaussianWeight lam x₀)) ↔
      MemLp (fun y ↦ f (fromUnitGaussianCoord lam x₀ y)) 2
        (Complex.expWeightMeasure volume (gaussianWeight n)) := by
  have hφs : Measurable (scaledGaussianWeight lam x₀) :=
    (contDiff_scaledGaussianWeight (k := ∞) lam x₀).continuous.measurable
  have hφg : Measurable (gaussianWeight n) :=
    (contDiff_gaussianWeight (k := ∞) n).continuous.measurable
  rw [Complex.memLp_two_expWeightMeasure_iff hφs, Complex.memLp_two_expWeightMeasure_iff hφg,
    aestronglyMeasurable_comp_fromUnitGaussianCoord_iff hlam]
  refine and_congr_right fun _ ↦ ?_
  have hfun : (fun y ↦ ‖f (fromUnitGaussianCoord lam x₀ y)‖ ^ 2 *
        Real.exp (-gaussianWeight n y)) =
      fun y ↦ (fun x ↦ ‖f x‖ ^ 2 * Real.exp (-scaledGaussianWeight lam x₀ x))
        (fromUnitGaussianCoord lam x₀ y) := by
    ext y
    dsimp only
    rw [scaledGaussianWeight_fromUnitGaussianCoord hlam]
  rw [hfun]
  exact (integrable_comp_fromUnitGaussianCoord_iff hlam x₀).symm

/-- Exact weighted $L^2$ integral identity under $x = \lambda^{-1/2} y + x_0$ for $\lambda > 0$:
$\int_{\mathbb{R}^n} \|f(\lambda^{-1/2} y + x_0)\|^2 e^{-\|y\|^2}\,dy =
(\sqrt{\lambda})^n \int_{\mathbb{R}^n} \|f(x)\|^2 e^{-\lambda \|x - x_0\|^2}\,dx$. -/
theorem integral_norm_sq_comp_fromUnitGaussianCoord_mul_exp {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → F) :
    ∫ y, ‖f (fromUnitGaussianCoord lam x₀ y)‖ ^ 2 * Real.exp (-‖y‖ ^ 2) =
      (√lam) ^ n * ∫ x, ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2) := by
  have hfun : (fun y ↦ ‖f (fromUnitGaussianCoord lam x₀ y)‖ ^ 2 * Real.exp (-‖y‖ ^ 2)) =
      fun y ↦ (fun x ↦ ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2))
        (fromUnitGaussianCoord lam x₀ y) := by
    ext y
    dsimp only
    have hw := scaledGaussianWeight_fromUnitGaussianCoord hlam x₀ y
    rw [scaledGaussianWeight_apply, gaussianWeight_apply] at hw
    have hneg : -‖y‖ ^ 2 = -lam * ‖fromUnitGaussianCoord lam x₀ y - x₀‖ ^ 2 := by linarith
    rw [hneg]
  rw [hfun,
    integral_comp_fromUnitGaussianCoord hlam x₀
      (fun x ↦ ‖f x‖ ^ 2 * Real.exp (-lam * ‖x - x₀‖ ^ 2)),
    smul_eq_mul]

/-- Squared weighted norm identity for `y ↦ f (fromUnitGaussianCoord lam x₀ y)` with respect to
`gaussianWeight n`. -/
theorem weightedNorm_sq_gaussianWeight_comp_fromUnitGaussianCoord {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedNorm (gaussianWeight n) (fun y ↦ f (fromUnitGaussianCoord lam x₀ y)) ^ 2 =
      (√lam) ^ n * weightedNorm (scaledGaussianWeight lam x₀) f ^ 2 := by
  rw [weightedNorm_sq_eq_integral, weightedNorm_sq_eq_integral]
  simp_rw [gaussianWeight_apply, scaledGaussianWeight_apply, ← neg_mul]
  exact integral_norm_sq_comp_fromUnitGaussianCoord_mul_exp hlam x₀ f

/-- Squared weighted norm identity for `x ↦ v (toUnitGaussianCoord lam x₀ x)` with respect to
`scaledGaussianWeight lam x₀`. -/
theorem weightedNorm_sq_scaledGaussianWeight_comp_toUnitGaussianCoord {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedNorm (scaledGaussianWeight lam x₀)
        (fun x ↦ v (toUnitGaussianCoord lam x₀ x)) ^ 2 =
      ((√lam) ^ n)⁻¹ * weightedNorm (gaussianWeight n) v ^ 2 := by
  have hpow : (√lam) ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_pos.mpr hlam).ne'
  have h := weightedNorm_sq_gaussianWeight_comp_fromUnitGaussianCoord hlam x₀
    (fun x ↦ v (toUnitGaussianCoord lam x₀ x))
  simp_rw [toUnitGaussianCoord_fromUnitGaussianCoord hlam] at h
  rw [h, inv_mul_cancel_left₀ hpow]

/-! #### Iterated Laplacian and weak operator rescaling -/

/-- Under $x \mapsto v(\sqrt{\lambda}(x - x_0))$ with $\lambda > 0$, the $k$-fold iterated
Laplacian scales by $\lambda^k$. -/
theorem iteratedLaplacian_comp_toUnitGaussianCoord {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (v : EuclideanSpace ℝ (Fin n) → F) (x : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.iteratedLaplacian k (fun z ↦ v (toUnitGaussianCoord lam x₀ z)) x =
      (lam ^ k : ℝ) • InnerProductSpace.iteratedLaplacian k v (toUnitGaussianCoord lam x₀ x) := by
  have hfn : (fun z ↦ v (toUnitGaussianCoord lam x₀ z)) =
      fun z ↦ (fun w ↦ v (√lam • w)) (z + -x₀) := by
    ext z
    rw [toUnitGaussianCoord_apply, sub_eq_add_neg]
  rw [hfn, congrFun (InnerProductSpace.iteratedLaplacian_comp_add_right k
      (fun w ↦ v (√lam • w)) (-x₀)) x,
    congrFun (InnerProductSpace.iteratedLaplacian_comp_smul_right k (√lam) v) (x + -x₀),
    ← sub_eq_add_neg, ← toUnitGaussianCoord_apply, pow_mul, Real.sq_sqrt hlam.le]

/-- Under $y \mapsto \phi(\lambda^{-1/2} y + x_0)$ with $\lambda > 0$, the $k$-fold iterated
Laplacian scales by $(\lambda^{-1})^k$. -/
theorem iteratedLaplacian_comp_fromUnitGaussianCoord {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {lam : ℝ} (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (ϕ : EuclideanSpace ℝ (Fin n) → F) (y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.iteratedLaplacian k (fun z ↦ ϕ (fromUnitGaussianCoord lam x₀ z)) y =
      ((lam⁻¹) ^ k : ℝ) •
        InnerProductSpace.iteratedLaplacian k ϕ (fromUnitGaussianCoord lam x₀ y) := by
  have hfn : (fun z ↦ ϕ (fromUnitGaussianCoord lam x₀ z)) =
      fun z ↦ (fun w ↦ ϕ (w + x₀)) ((√lam)⁻¹ • z) := by
    ext z
    rfl
  rw [hfn, congrFun (InnerProductSpace.iteratedLaplacian_comp_smul_right k (√lam)⁻¹
      (fun w ↦ ϕ (w + x₀))) y,
    congrFun (InnerProductSpace.iteratedLaplacian_comp_add_right k ϕ x₀) ((√lam)⁻¹ • y),
    ← fromUnitGaussianCoord_apply, pow_mul, inv_pow, Real.sq_sqrt hlam.le]

/-- Distributional pairing change of variables for $\Delta^k$ under affine Gaussian coordinates:
for $\lambda > 0$,
$\int_{\mathbb{R}^n} v(y) \Delta^k(\phi \circ \mathrm{fromUnitGaussianCoord})(y)\,dy =
(\sqrt{\lambda})^n \lambda^{-k} \int_{\mathbb{R}^n} v(\sqrt{\lambda}(x - x_0)) \Delta^k\phi(x)\,dx$.
-/
theorem integral_mul_iteratedLaplacian_comp_fromUnitGaussianCoord {n : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (v ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    ∫ y, v y * InnerProductSpace.iteratedLaplacian k
        (fun z ↦ ϕ (fromUnitGaussianCoord lam x₀ z)) y =
      (((√lam) ^ n * (lam⁻¹) ^ k : ℝ) : ℂ) *
        ∫ x, v (toUnitGaussianCoord lam x₀ x) * InnerProductSpace.iteratedLaplacian k ϕ x := by
  have hpt : (fun y ↦ v y * InnerProductSpace.iteratedLaplacian k
        (fun z ↦ ϕ (fromUnitGaussianCoord lam x₀ z)) y) =
      fun y ↦ (((lam⁻¹) ^ k : ℝ) : ℂ) *
        ((fun x ↦ v (toUnitGaussianCoord lam x₀ x) * InnerProductSpace.iteratedLaplacian k ϕ x)
          (fromUnitGaussianCoord lam x₀ y)) := by
    ext y
    dsimp only
    rw [iteratedLaplacian_comp_fromUnitGaussianCoord hlam x₀ k ϕ y,
      toUnitGaussianCoord_fromUnitGaussianCoord hlam, Complex.real_smul]
    ring
  rw [hpt, integral_const_mul,
    integral_comp_fromUnitGaussianCoord hlam x₀
      (fun x ↦ v (toUnitGaussianCoord lam x₀ x) * InnerProductSpace.iteratedLaplacian k ϕ x),
    Complex.real_smul]
  push_cast
  ring

/-- Weak shifted Laplace equation rescaling: if $v$ solves $(\Delta + \xi / \lambda) v = g$ weakly
in unit coordinates with $g(y) = f(\lambda^{-1/2} y + x_0)$, then
$u(x) = \lambda^{-1} v(\sqrt{\lambda}(x - x_0))$ solves $(\Delta + \xi) u = f$ weakly. -/
theorem hasWeakShiftedLaplacian_scaledGaussianWeight_of_unit {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℂ) {v f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : HasWeakShiftedLaplacian (ξ / (lam : ℂ)) v
      (fun y ↦ f (fromUnitGaussianCoord lam x₀ y))) :
    HasWeakShiftedLaplacian ξ
      (fun x ↦ ((lam : ℂ))⁻¹ * v (toUnitGaussianCoord lam x₀ x)) f := by
  obtain ⟨hv_loc, hg_loc, hpair⟩ := hasWeakShiftedLaplacian_iff.mp hv
  have hu_loc :
      MemLpLoc (fun x ↦ ((lam : ℂ))⁻¹ * v (toUnitGaussianCoord lam x₀ x)) 2 univ volume :=
    memLpLoc_const_mul ((memLpLoc_comp_toUnitGaussianCoord_iff hlam x₀).mpr hv_loc)
      ((lam : ℂ))⁻¹
  have hf_loc : MemLpLoc f 2 univ volume :=
    (memLpLoc_comp_fromUnitGaussianCoord_iff hlam x₀).mp hg_loc
  rw [hasWeakShiftedLaplacian_iff]
  refine ⟨hu_loc, hf_loc, fun ϕ hϕ hϕc ↦ ?_⟩
  let ψ : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ ϕ (fromUnitGaussianCoord lam x₀ y)
  have hψ : ContDiff ℝ ∞ ψ := hϕ.comp (contDiff_fromUnitGaussianCoord lam x₀)
  have hψc : HasCompactSupport ψ :=
    (hasCompactSupport_comp_fromUnitGaussianCoord_iff hlam x₀).mpr hϕc
  have heq := hpair ψ hψ hψc
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hpow_c : (((√lam) ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero n (Real.sqrt_pos.mpr hlam).ne')
  have hlhs : ∫ y, v y * (Δ ψ y + ξ / (lam : ℂ) * ψ y) =
      (((√lam) ^ n : ℝ) : ℂ) *
        ∫ x, (((lam : ℂ))⁻¹ * v (toUnitGaussianCoord lam x₀ x)) * (Δ ϕ x + ξ * ϕ x) := by
    have hΔψ (y : EuclideanSpace ℝ (Fin n)) :
        Δ ψ y = ((lam⁻¹ : ℝ) : ℂ) * Δ ϕ (fromUnitGaussianCoord lam x₀ y) := by
      have h1 := iteratedLaplacian_comp_fromUnitGaussianCoord hlam x₀ 1 ϕ y
      simpa only [InnerProductSpace.iteratedLaplacian_one, pow_one, Complex.real_smul] using h1
    have hfn : (fun y ↦ v y * (Δ ψ y + ξ / (lam : ℂ) * ψ y)) =
        fun y ↦ (fun x ↦ (((lam : ℂ))⁻¹ * v (toUnitGaussianCoord lam x₀ x)) *
          (Δ ϕ x + ξ * ϕ x)) (fromUnitGaussianCoord lam x₀ y) := by
      ext y
      dsimp only [ψ]
      rw [hΔψ y, toUnitGaussianCoord_fromUnitGaussianCoord hlam, Complex.ofReal_inv]
      field_simp [hlam_c]
    rw [hfn,
      integral_comp_fromUnitGaussianCoord hlam x₀
        (fun x ↦ (((lam : ℂ))⁻¹ * v (toUnitGaussianCoord lam x₀ x)) * (Δ ϕ x + ξ * ϕ x)),
      Complex.real_smul]
  have hrhs : ∫ y, f (fromUnitGaussianCoord lam x₀ y) * ψ y =
      (((√lam) ^ n : ℝ) : ℂ) * ∫ x, f x * ϕ x := by
    have hfn : (fun y ↦ f (fromUnitGaussianCoord lam x₀ y) * ψ y) =
        fun y ↦ (fun x ↦ f x * ϕ x) (fromUnitGaussianCoord lam x₀ y) := rfl
    rw [hfn, integral_comp_fromUnitGaussianCoord hlam x₀ (fun x ↦ f x * ϕ x), Complex.real_smul]
  rw [hlhs, hrhs] at heq
  exact mul_left_cancel₀ hpow_c heq

end ScaledGaussianWeight

/-! ### Part B: Unweighted $L^2(\mathbb{R})$ non-solvability counterexample -/

section UnweightedCounterexample

/-- Continuous piecewise profile on `ℝ` equal to `0` on `(-∞, 0]`, `t` on `(0, 1)`, and `1 / t` on
`[1, ∞)`. -/
noncomputable def remark2SourceReal (t : ℝ) : ℝ :=
  if 1 ≤ t then 1 / t else if 0 < t then t else 0

/-- Defining formula for `remark2SourceReal`. -/
theorem remark2SourceReal_def (t : ℝ) :
    remark2SourceReal t = if 1 ≤ t then 1 / t else if 0 < t then t else 0 :=
  rfl

/-- Evaluation of `remark2SourceReal` on `(-∞, 0]`. -/
theorem remark2SourceReal_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    remark2SourceReal t = 0 := by
  rw [remark2SourceReal_def]
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

/-- Evaluation of `remark2SourceReal` on `[0, 1]`. -/
theorem remark2SourceReal_of_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    remark2SourceReal t = t := by
  rw [remark2SourceReal_def]
  split_ifs with h1 h2
  · have heq : t = 1 := le_antisymm ht1 h1
    subst heq
    norm_num
  · rfl
  · linarith

/-- Evaluation of `remark2SourceReal` on `[1, ∞)`. -/
theorem remark2SourceReal_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    remark2SourceReal t = 1 / t := by
  rw [remark2SourceReal_def, ite_eq_left_iff]
  exact fun h ↦ absurd ht h

/-- `remark2SourceReal` is everywhere nonnegative. -/
theorem remark2SourceReal_nonneg (t : ℝ) : 0 ≤ remark2SourceReal t := by
  rw [remark2SourceReal_def]
  split_ifs with h1 h2
  · positivity
  · exact h2.le
  · exact le_rfl

/-- `remark2SourceReal` is continuous on all of `ℝ` (matching at `t = 0` and `t = 1`). -/
theorem continuous_remark2SourceReal : Continuous remark2SourceReal := by
  have heq : remark2SourceReal = fun t : ℝ ↦ min (max t 0) 1 / max t 1 := by
    ext t
    rcases le_or_gt 1 t with ht1 | ht1
    · rw [remark2SourceReal_of_one_le ht1, max_eq_left (zero_le_one.trans ht1),
        min_eq_right ht1, max_eq_left ht1]
    · rcases le_or_gt t 0 with ht0 | ht0
      · rw [remark2SourceReal_of_nonpos ht0, max_eq_right ht0, min_eq_left zero_le_one,
          max_eq_right ht1.le, zero_div]
      · rw [remark2SourceReal_of_Icc ht0.le ht1.le, max_eq_left ht0.le,
          min_eq_left ht1.le, max_eq_right ht1.le, div_one]
  rw [heq]
  exact ((continuous_id.max continuous_const).min continuous_const).div
    (continuous_id.max continuous_const) fun t ↦ (zero_lt_one.trans_le (le_max_right t 1)).ne'

/-- Square-integrability of `remark2SourceReal` on `ℝ`. -/
theorem integrable_remark2SourceReal_sq :
    Integrable (fun t : ℝ ↦ remark2SourceReal t ^ 2) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (1 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hsplit : Iic (1 : ℝ) = Iic (0 : ℝ) ∪ Ioc (0 : ℝ) 1 :=
      (Iic_union_Ioc_eq_Iic zero_le_one).symm
    rw [hsplit, integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Iic
      dsimp only
      rw [remark2SourceReal_of_nonpos ht, zero_pow two_ne_zero]
    · exact ((continuous_remark2SourceReal.pow 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
  · refine (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) zero_lt_one).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    have ht1 : 1 < t := mem_Ioi.mp ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hpow : t ^ (-2 : ℝ) = (t ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
    rw [hpow, remark2SourceReal_of_one_le ht1.le, one_div, inv_pow]

/-- Exact $L^2(\mathbb{R})$ norm-square evaluation $\int_{\mathbb{R}} f(t)^2\,dt = 4/3$. -/
theorem integral_remark2SourceReal_sq :
    ∫ t : ℝ, remark2SourceReal t ^ 2 = 4 / 3 := by
  have hi := integrable_remark2SourceReal_sq
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (1 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn]
  have h1 : ∫ t in Iic (1 : ℝ), remark2SourceReal t ^ 2 = 1 / 3 := by
    rw [← Iic_union_Ioc_eq_Iic zero_le_one,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hi.integrableOn hi.integrableOn]
    have hneg : ∫ t in Iic (0 : ℝ), remark2SourceReal t ^ 2 = 0 := by
      have hc0 : ∫ t in Iic (0 : ℝ), remark2SourceReal t ^ 2 =
          ∫ _t in Iic (0 : ℝ), (0 : ℝ) := by
        refine setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
        rw [remark2SourceReal_of_nonpos ht, zero_pow two_ne_zero]
      rw [hc0, integral_zero]
    have hmid : ∫ t in Ioc (0 : ℝ) 1, remark2SourceReal t ^ 2 = 1 / 3 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hcongr : ∫ t in (0 : ℝ)..1, remark2SourceReal t ^ 2 = ∫ t in (0 : ℝ)..1, t ^ 2 := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        rw [remark2SourceReal_of_Icc ht.1 ht.2]
      rw [hcongr, integral_pow]
      norm_num
    rw [hneg, hmid, zero_add]
  have h2 : ∫ t in Ioi (1 : ℝ), remark2SourceReal t ^ 2 = 1 := by
    have hcongr : ∫ t in Ioi (1 : ℝ), remark2SourceReal t ^ 2 =
        ∫ t in Ioi (1 : ℝ), t ^ (-2 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht1 : 1 < t := mem_Ioi.mp ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hpow : t ^ (-2 : ℝ) = (t ^ (2 : ℕ))⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
      rw [hpow, remark2SourceReal_of_one_le ht1.le, one_div, inv_pow]
    rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  linarith

/-- Membership `MemLp remark2SourceReal 2 volume` on `ℝ`. -/
theorem memLp_remark2SourceReal : MemLp remark2SourceReal 2 volume := by
  rw [memLp_two_iff_integrable_sq continuous_remark2SourceReal.aestronglyMeasurable]
  exact integrable_remark2SourceReal_sq

/-- Complex-valued source function on `EuclideanSpace ℝ (Fin 1)` lifted from `remark2SourceReal`. -/
noncomputable def remark2Source (x : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  (remark2SourceReal (x 0) : ℂ)

/-- Defining formula for `remark2Source`. -/
theorem remark2Source_def :
    remark2Source = fun x : EuclideanSpace ℝ (Fin 1) ↦ (remark2SourceReal (x 0) : ℂ) :=
  rfl

/-- Pointwise evaluation of `remark2Source`. -/
@[simp, grind =]
theorem remark2Source_apply (x : EuclideanSpace ℝ (Fin 1)) :
    remark2Source x = (remark2SourceReal (x 0) : ℂ) :=
  rfl

private noncomputable def euclideanOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

private lemma euclideanOneEquivReal_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanOneEquivReal x = x 0 := by
  let b := OrthonormalBasis.singleton (Fin 1) ℝ
  have h1 : b.repr (b.repr.symm x) 0 = b.repr.symm x :=
    OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (b.repr.symm x) 0
  have h2 : b.repr (b.repr.symm x) = x := b.repr.apply_symm_apply x
  rw [h2] at h1
  exact h1.symm

/-- Continuity of `remark2Source` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem continuous_remark2Source : Continuous remark2Source := by
  have hfn : remark2Source =
      (fun t : ℝ ↦ (remark2SourceReal t : ℂ)) ∘ euclideanOneEquivReal := by
    ext x
    simp [remark2Source_apply, euclideanOneEquivReal_apply]
  rw [hfn]
  exact (Complex.continuous_ofReal.comp continuous_remark2SourceReal).comp
    euclideanOneEquivReal.continuous

/-- Unweighted global square-integrability `MemLp remark2Source 2 volume` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem memLp_remark2Source : MemLp remark2Source 2 volume := by
  have hc : MemLp (fun t : ℝ ↦ (remark2SourceReal t : ℂ)) 2 volume :=
    (Complex.ofRealCLM.lipschitzWith.memLp_comp_iff_of_antilipschitz
      Complex.isometry_ofReal.antilipschitzWith Complex.ofRealCLM.map_zero).mpr
      memLp_remark2SourceReal
  have hcomp := hc.comp_measurePreserving euclideanOneEquivReal.measurePreserving
  refine hcomp.ae_eq (ae_of_all _ fun x ↦ ?_)
  simp [remark2Source_apply, euclideanOneEquivReal_apply]

/-- Two-parameter real solution family $u(x) = \int_0^x (x - t) f(t)\,dt + c_1 x + c_2$ on `ℝ`. -/
noncomputable def remark2PrimitiveReal (c₁ c₂ x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, (x - t) * remark2SourceReal t) + c₁ * x + c₂

/-- Defining formula for `remark2PrimitiveReal`. -/
theorem remark2PrimitiveReal_def (c₁ c₂ x : ℝ) :
    remark2PrimitiveReal c₁ c₂ x =
      (∫ t in (0 : ℝ)..x, (x - t) * remark2SourceReal t) + c₁ * x + c₂ :=
  rfl

/-- Two-parameter complex-valued solution family on `EuclideanSpace ℝ (Fin 1)` given by
$x \mapsto \int_0^{x_0} (x_0 - t) f(t)\,dt + c_1 x_0 + c_2$. -/
noncomputable def remark2Primitive (c₁ c₂ : ℂ) (x : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  ((∫ t in (0 : ℝ)..(x 0), (x 0 - t) * remark2SourceReal t : ℝ) : ℂ) + c₁ * (x 0 : ℂ) + c₂

/-- Defining formula for `remark2Primitive`. -/
theorem remark2Primitive_def (c₁ c₂ : ℂ) :
    remark2Primitive c₁ c₂ = fun x : EuclideanSpace ℝ (Fin 1) ↦
      ((∫ t in (0 : ℝ)..(x 0), (x 0 - t) * remark2SourceReal t : ℝ) : ℂ) +
        c₁ * (x 0 : ℂ) + c₂ :=
  rfl

/-- Pointwise evaluation of `remark2Primitive`. -/
@[simp, grind =]
theorem remark2Primitive_apply (c₁ c₂ : ℂ) (x : EuclideanSpace ℝ (Fin 1)) :
    remark2Primitive c₁ c₂ x =
      ((∫ t in (0 : ℝ)..(x 0), (x 0 - t) * remark2SourceReal t : ℝ) : ℂ) +
        c₁ * (x 0 : ℂ) + c₂ :=
  rfl

/-- Compatibility between `remark2Primitive` and `remark2PrimitiveReal` for real constants
$c_1, c_2 \in \mathbb{R}$. -/
theorem remark2Primitive_ofReal (c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    remark2Primitive (c₁ : ℂ) (c₂ : ℂ) x = (remark2PrimitiveReal c₁ c₂ (x 0) : ℂ) := by
  rw [remark2Primitive_apply, remark2PrimitiveReal_def]
  push_cast
  ring

private lemma integral_sub_mul_remark2SourceReal_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (0 : ℝ)..x, (x - t) * remark2SourceReal t = -x / 2 + x * Real.log x + 2 / 3 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ (x - t) * remark2SourceReal t) volume a b :=
    fun a b ↦ ((continuous_const.sub continuous_id).mul
      continuous_remark2SourceReal).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 x)]
  have h01 : ∫ t in (0 : ℝ)..1, (x - t) * remark2SourceReal t = x / 2 - 1 / 3 := by
    have hcongr : ∫ t in (0 : ℝ)..1, (x - t) * remark2SourceReal t =
        ∫ t in (0 : ℝ)..1, (x * t - t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [remark2SourceReal_of_Icc ht.1 ht.2]
      ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ x * t) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ x * t).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).intervalIntegrable 0 1
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    ring
  have h1x : ∫ t in (1 : ℝ)..x, (x - t) * remark2SourceReal t = x * Real.log x - x + 1 := by
    have hcongr : ∫ t in (1 : ℝ)..x, (x - t) * remark2SourceReal t =
        ∫ t in (1 : ℝ)..x, (x * t⁻¹ - 1) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      rw [remark2SourceReal_of_one_le ht.1, one_div]
      field_simp [ht0]
    have hinv_int : IntervalIntegrable (fun t : ℝ ↦ x * t⁻¹) volume 1 x := by
      refine (ContinuousOn.const_mul ?_ x).intervalIntegrable
      rw [uIcc_of_le hx]
      exact fun t ht ↦ (continuousAt_inv₀ (by linarith [ht.1])).continuousWithinAt
    rw [hcongr, intervalIntegral.integral_sub hinv_int intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith),
      div_one, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h01, h1x]
  ring

/-- Closed-form logarithmic evaluation of `remark2PrimitiveReal` for $x \ge 1$:
$u(x) = -\frac{x}{2} + x \ln x + \frac{2}{3} + c_1 x + c_2$. -/
theorem remark2PrimitiveReal_eq_of_one_le (c₁ c₂ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    remark2PrimitiveReal c₁ c₂ x = -x / 2 + x * Real.log x + 2 / 3 + c₁ * x + c₂ := by
  rw [remark2PrimitiveReal_def, integral_sub_mul_remark2SourceReal_of_one_le hx]

/-- Closed-form logarithmic evaluation of `remark2Primitive` for $x_0 \ge 1$. -/
theorem remark2Primitive_eq_of_one_le (c₁ c₂ : ℂ) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : 1 ≤ x 0) :
    remark2Primitive c₁ c₂ x =
      -(x 0 : ℂ) / 2 + (x 0 : ℂ) * (Real.log (x 0) : ℂ) + 2 / 3 + c₁ * (x 0 : ℂ) + c₂ := by
  rw [remark2Primitive_apply, integral_sub_mul_remark2SourceReal_of_one_le hx]
  push_cast
  ring

/-! #### Classical $C^2$ regularity and weak Laplacian equation -/

private lemma hasDerivAt_integral_sub_mul_remark2SourceReal (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, (s - t) * remark2SourceReal t)
      (∫ t in (0 : ℝ)..x, remark2SourceReal t) x := by
  let G₁ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, remark2SourceReal t
  let G₂ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, t * remark2SourceReal t
  have hcont₂ : Continuous (fun t : ℝ ↦ t * remark2SourceReal t) :=
    continuous_id.mul continuous_remark2SourceReal
  have hG₁ : HasDerivAt G₁ (remark2SourceReal x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_remark2SourceReal.intervalIntegrable 0 x)
      (continuous_remark2SourceReal.stronglyMeasurableAtFilter volume (𝓝 x))
      continuous_remark2SourceReal.continuousAt
  have hG₂ : HasDerivAt G₂ (x * remark2SourceReal x) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont₂.intervalIntegrable 0 x)
      (hcont₂.stronglyMeasurableAtFilter volume (𝓝 x)) hcont₂.continuousAt
  have hsplit : ∀ s : ℝ, ∫ t in (0 : ℝ)..s, (s - t) * remark2SourceReal t =
      s * G₁ s - G₂ s := fun s ↦ by
    have hc1 : Continuous fun t : ℝ ↦ s * remark2SourceReal t :=
      continuous_const.mul continuous_remark2SourceReal
    have h1 : IntervalIntegrable (fun t ↦ s * remark2SourceReal t) volume 0 s :=
      hc1.intervalIntegrable 0 s
    have h2 : IntervalIntegrable (fun t ↦ t * remark2SourceReal t) volume 0 s :=
      hcont₂.intervalIntegrable 0 s
    have hfn : (fun t ↦ (s - t) * remark2SourceReal t) =
        fun t ↦ s * remark2SourceReal t - t * remark2SourceReal t := by
      ext t; ring
    rw [hfn, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  have hd := ((hasDerivAt_id x).mul hG₁).sub hG₂
  have hd' : HasDerivAt ((id * G₁) - G₂) (G₁ x) x := by
    convert hd using 1
    dsimp only [id]
    ring
  exact hd'.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [hsplit s])

/-- Every `remark2PrimitiveReal c₁ c₂` is twice continuously differentiable on `ℝ`. -/
theorem contDiff_remark2PrimitiveReal (c₁ c₂ : ℝ) :
    ContDiff ℝ 2 (remark2PrimitiveReal c₁ c₂) := by
  let F₀ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, (x - t) * remark2SourceReal t
  let G₁ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, remark2SourceReal t
  have hG₁_deriv : ∀ x, HasDerivAt G₁ (remark2SourceReal x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      (continuous_remark2SourceReal.intervalIntegrable 0 x)
      (continuous_remark2SourceReal.stronglyMeasurableAtFilter volume (𝓝 x))
      continuous_remark2SourceReal.continuousAt
  have hG₁_c1 : ContDiff ℝ 1 G₁ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hG₁_deriv x).differentiableAt, ?_⟩
    rw [funext fun x ↦ (hG₁_deriv x).deriv]
    exact continuous_remark2SourceReal
  have hF₀_c2 : ContDiff ℝ 2 F₀ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_integral_sub_mul_remark2SourceReal x).differentiableAt,
      by simp, ?_⟩
    rw [funext fun x ↦ (hasDerivAt_integral_sub_mul_remark2SourceReal x).deriv]
    exact hG₁_c1
  have hfn : remark2PrimitiveReal c₁ c₂ = fun x ↦ F₀ x + c₁ * x + c₂ := by
    ext x; rfl
  rw [hfn]
  fun_prop

/-- Classical second derivative identity `(remark2PrimitiveReal c₁ c₂)'' = remark2SourceReal` on
all of `ℝ`. -/
theorem iteratedDeriv_two_remark2PrimitiveReal (c₁ c₂ : ℝ) :
    iteratedDeriv 2 (remark2PrimitiveReal c₁ c₂) = remark2SourceReal := by
  ext x
  have h1 : ∀ s : ℝ, HasDerivAt (remark2PrimitiveReal c₁ c₂)
      ((∫ t in (0 : ℝ)..s, remark2SourceReal t) + c₁) s := fun s ↦ by
    have hd := ((hasDerivAt_integral_sub_mul_remark2SourceReal s).add
      ((hasDerivAt_id s).const_mul c₁)).add_const c₂
    rw [mul_one] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
      simp [remark2PrimitiveReal_def])
  have hderiv1 : deriv (remark2PrimitiveReal c₁ c₂) =
      fun s ↦ (∫ t in (0 : ℝ)..s, remark2SourceReal t) + c₁ :=
    funext fun s ↦ (h1 s).deriv
  have h2 : HasDerivAt (fun s : ℝ ↦ (∫ t in (0 : ℝ)..s, remark2SourceReal t) + c₁)
      (remark2SourceReal x) x :=
    (intervalIntegral.integral_hasDerivAt_right
      (continuous_remark2SourceReal.intervalIntegrable 0 x)
      (continuous_remark2SourceReal.stronglyMeasurableAtFilter volume (𝓝 x))
      continuous_remark2SourceReal.continuousAt).add_const c₁
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1, h2.deriv]

/-- Every `remark2Primitive c₁ c₂` is twice continuously differentiable on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_remark2Primitive (c₁ c₂ : ℂ) :
    ContDiff ℝ 2 (remark2Primitive c₁ c₂) := by
  have h0 : ContDiff ℝ 2 (remark2PrimitiveReal 0 0) := contDiff_remark2PrimitiveReal 0 0
  have hcoord : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = euclideanOneEquivReal :=
      funext fun x ↦ (euclideanOneEquivReal_apply x).symm
    rw [heq]
    exact euclideanOneEquivReal.contDiff
  have hfn : remark2Primitive c₁ c₂ = fun x : EuclideanSpace ℝ (Fin 1) ↦
      Complex.ofRealCLM (remark2PrimitiveReal 0 0 (x 0)) +
        c₁ * Complex.ofRealCLM (x 0) + c₂ := by
    ext x
    simp [remark2Primitive_apply, remark2PrimitiveReal_def]
  rw [hfn]
  fun_prop

/-- Classical Laplacian identity `Δ (remark2Primitive c₁ c₂) = remark2Source` everywhere on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem laplacian_remark2Primitive (c₁ c₂ : ℂ) :
    Δ (remark2Primitive c₁ c₂) = remark2Source := by
  let U : ℝ → ℂ := fun t ↦ ((remark2PrimitiveReal 0 0 t : ℝ) : ℂ) + c₁ * (t : ℂ) + c₂
  have hcomp : remark2Primitive c₁ c₂ = U ∘ euclideanOneEquivReal := by
    ext x
    simp [U, remark2Primitive_apply, remark2PrimitiveReal_def, euclideanOneEquivReal_apply]
  have hU_deriv1 : ∀ s : ℝ, HasDerivAt U
      (((∫ t in (0 : ℝ)..s, remark2SourceReal t : ℝ) : ℂ) + c₁) s := fun s ↦ by
    have hf0 : HasDerivAt (remark2PrimitiveReal 0 0)
        (∫ t in (0 : ℝ)..s, remark2SourceReal t) s := by
      refine (hasDerivAt_integral_sub_mul_remark2SourceReal s).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ ?_)
      simp [remark2PrimitiveReal_def]
    have hc : HasDerivAt (fun t : ℝ ↦ ((remark2PrimitiveReal 0 0 t : ℝ) : ℂ))
        ((∫ t in (0 : ℝ)..s, remark2SourceReal t : ℝ) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hf0
    have hlin : HasDerivAt (fun t : ℝ ↦ c₁ * (t : ℂ)) c₁ s := by
      have ht := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
      rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at ht
      have ht' : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := ht
      simpa using ht'.const_mul c₁
    exact ((hc.add hlin).add_const c₂).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [U])
  have hU_deriv2 : ∀ s : ℝ, HasDerivAt (deriv U) (remark2SourceReal s : ℂ) s := fun s ↦ by
    rw [funext fun r ↦ (hU_deriv1 r).deriv]
    have hg : HasDerivAt (fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, remark2SourceReal t)
        (remark2SourceReal s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (continuous_remark2SourceReal.intervalIntegrable 0 s)
        (continuous_remark2SourceReal.stronglyMeasurableAtFilter volume (𝓝 s))
        continuous_remark2SourceReal.continuousAt
    have hgc : HasDerivAt (fun r : ℝ ↦ ((∫ t in (0 : ℝ)..r, remark2SourceReal t : ℝ) : ℂ))
        (remark2SourceReal s : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hg
    exact hgc.add_const c₁
  rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right]
  ext x
  rw [Function.comp_apply, InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    iteratedDeriv_succ, iteratedDeriv_one, (hU_deriv2 (euclideanOneEquivReal x)).deriv,
    euclideanOneEquivReal_apply, remark2Source_apply]

/-- Every `remark2Primitive c₁ c₂` is a weak solution of $\Delta u = \mathrm{remark2Source}$ on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem hasWeakLaplacian_remark2Primitive (c₁ c₂ : ℂ) :
    HasWeakLaplacian (remark2Primitive c₁ c₂) remark2Source := by
  rw [← laplacian_remark2Primitive c₁ c₂]
  exact hasWeakLaplacian_of_contDiff (contDiff_remark2Primitive c₁ c₂)

/-! #### Non-membership in unweighted $L^2(\mathbb{R})$ and complete weak-solution classification -/

/-- For every $c_1, c_2 \in \mathbb{C}$, `remark2Primitive c₁ c₂` does not belong to unweighted
$L^2(\mathbb{R}^1)$. -/
theorem not_memLp_remark2Primitive (c₁ c₂ : ℂ) :
    ¬ MemLp (remark2Primitive c₁ c₂) 2 volume := by
  intro hm
  have hint : Integrable (fun x ↦ ‖remark2Primitive c₁ c₂ x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  let M : ℝ := max 1 (Real.exp (|c₁.re| + |c₂.re| + 3))
  have hsub : euclideanOneEquivReal ⁻¹' Ici M ⊆
      {x : EuclideanSpace ℝ (Fin 1) | (1 : ℝ) ≤ ‖remark2Primitive c₁ c₂ x‖ ^ 2} := by
    intro x hx
    rw [mem_preimage, mem_Ici, euclideanOneEquivReal_apply] at hx
    have ht1 : 1 ≤ x 0 := (le_max_left _ _).trans hx
    have htexp : Real.exp (|c₁.re| + |c₂.re| + 3) ≤ x 0 := (le_max_right _ _).trans hx
    have hlog : |c₁.re| + |c₂.re| + 3 ≤ Real.log (x 0) := by
      have h1 := Real.log_le_log (Real.exp_pos _) htexp
      rwa [Real.log_exp] at h1
    have hre_eq : (remark2Primitive c₁ c₂ x).re =
        x 0 * (Real.log (x 0) - 1 / 2 + c₁.re) + (2 / 3 + c₂.re) := by
      rw [remark2Primitive_eq_of_one_le c₁ c₂ ht1]
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.re_ofNat, mul_zero, sub_zero]
      ring
    have hc1 : -|c₁.re| ≤ c₁.re := neg_abs_le c₁.re
    have hc2 : -|c₂.re| ≤ c₂.re := neg_abs_le c₂.re
    have hfac : |c₂.re| + 2 ≤ Real.log (x 0) - 1 / 2 + c₁.re := by linarith
    have hfac_nn : 0 ≤ |c₂.re| + 2 := by positivity
    have hmul : 1 * (|c₂.re| + 2) ≤ x 0 * (Real.log (x 0) - 1 / 2 + c₁.re) :=
      mul_le_mul ht1 hfac hfac_nn (by linarith)
    have hre1 : 1 ≤ (remark2Primitive c₁ c₂ x).re := by linarith
    have hnorm1 : 1 ≤ ‖remark2Primitive c₁ c₂ x‖ :=
      hre1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    change 1 ≤ ‖remark2Primitive c₁ c₂ x‖ ^ 2
    nlinarith
  have hfin : volume {x : EuclideanSpace ℝ (Fin 1) |
      (1 : ℝ) ≤ ‖remark2Primitive c₁ c₂ x‖ ^ 2} < ⊤ :=
    hint.measure_ge_lt_top zero_lt_one
  have hinf : volume (euclideanOneEquivReal ⁻¹' Ici M) = ⊤ := by
    rw [euclideanOneEquivReal.measurePreserving.measure_preimage
        measurableSet_Ici.nullMeasurableSet, Real.volume_Ici]
  have hlt : volume (euclideanOneEquivReal ⁻¹' Ici M) < ⊤ :=
    (measure_mono hsub).trans_lt hfin
  rw [hinf] at hlt
  exact lt_irrefl _ hlt

/-- Real-valued formulation: for every $c_1, c_2 \in \mathbb{R}$, `remark2PrimitiveReal c₁ c₂`
does not belong to $L^2(\mathbb{R})$. -/
theorem not_memLp_remark2PrimitiveReal (c₁ c₂ : ℝ) :
    ¬ MemLp (remark2PrimitiveReal c₁ c₂) 2 volume := by
  intro hm
  have hc : MemLp (fun t : ℝ ↦ (remark2PrimitiveReal c₁ c₂ t : ℂ)) 2 volume :=
    (Complex.ofRealCLM.lipschitzWith.memLp_comp_iff_of_antilipschitz
      Complex.isometry_ofReal.antilipschitzWith Complex.ofRealCLM.map_zero).mpr hm
  have hlift : MemLp (remark2Primitive (c₁ : ℂ) (c₂ : ℂ)) 2 volume := by
    have hcomp := hc.comp_measurePreserving euclideanOneEquivReal.measurePreserving
    refine hcomp.ae_eq (ae_of_all _ fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [euclideanOneEquivReal_apply, remark2Primitive_ofReal]
  exact not_memLp_remark2Primitive (c₁ : ℂ) (c₂ : ℂ) hlift

private lemma harmonic_euclideanOne_eq_affine {v : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hv : HarmonicOnNhd v (univ : Set (EuclideanSpace ℝ (Fin 1)))) :
    ∃ c₁ c₂ : ℂ, ∀ x : EuclideanSpace ℝ (Fin 1), v x = c₁ * (x 0 : ℂ) + c₂ := by
  have hv_c2 : ContDiff ℝ 2 v :=
    contDiff_iff_contDiffAt.mpr fun x ↦ (hv x (mem_univ x)).1
  let g : ℝ → ℂ := v ∘ euclideanOneEquivReal.symm
  have hg_c2 : ContDiff ℝ 2 g := hv_c2.comp euclideanOneEquivReal.symm.contDiff
  have hg_d1 : Differentiable ℝ g := hg_c2.differentiable (by norm_num)
  have hg_d2 : Differentiable ℝ (deriv g) := hg_c2.differentiable_deriv_two
  have hdd0 : ∀ t : ℝ, deriv (deriv g) t = 0 := fun t ↦ by
    have hlap : Δ g t = Δ v (euclideanOneEquivReal.symm t) :=
      congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right
        euclideanOneEquivReal.symm v) t
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
      iteratedDeriv_one] at hlap
    exact hlap.trans (hv _ (mem_univ _)).2.eq_of_nhds
  let c₁ : ℂ := deriv g 0
  have hd_const : ∀ t : ℝ, deriv g t = c₁ := fun t ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := deriv g) (f' := fun _ ↦ (0 : ℂ))
      (fun s _ ↦ by simpa [hdd0 s] using (hg_d2 s).hasDerivAt) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  let c₂ : ℂ := g 0
  have hg_eq : ∀ t : ℝ, g t = c₁ * (t : ℂ) + c₂ := fun t ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := g) (f' := fun _ ↦ c₁)
      (fun s _ ↦ by simpa [hd_const s] using (hg_d1 s).hasDerivAt) intervalIntegrable_const
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul] at hftc
    dsimp only [c₂]
    linear_combination -hftc
  refine ⟨c₁, c₂, fun x ↦ ?_⟩
  have hx : v x = g (euclideanOneEquivReal x) := by
    simp [g]
  rw [hx, hg_eq, euclideanOneEquivReal_apply]

/-- Complete classification of distributional solutions: every weak solution $u$ of
$\Delta u = \mathrm{remark2Source}$ on `EuclideanSpace ℝ (Fin 1)` agrees almost everywhere with
`remark2Primitive c₁ c₂` for some $c_1, c_2 \in \mathbb{C}$. -/
theorem exists_ae_eq_remark2Primitive_of_hasWeakLaplacian
    {u : EuclideanSpace ℝ (Fin 1) → ℂ} (hu : HasWeakLaplacian u remark2Source) :
    ∃ c₁ c₂ : ℂ, u =ᵐ[volume] remark2Primitive c₁ c₂ := by
  let u₀ := remark2Primitive 0 0
  have hu₀ : HasWeakLaplacian u₀ remark2Source := hasWeakLaplacian_remark2Primitive 0 0
  have hw0 : HasWeakLaplacian (u - u₀) 0 :=
    (hu.sub hu₀).congr_ae EventuallyEq.rfl (ae_of_all _ fun x ↦ sub_self _)
  obtain ⟨hw_loc, -, hw_pair⟩ := hasWeakLaplacian_iff.mp hw0
  have hwh : TauCeti.WeaklyHarmonicOn volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) (u - u₀) := by
    rw [TauCeti.weaklyHarmonicOn_iff]
    refine ⟨hw_loc.locallyIntegrableOn (by norm_num) isOpen_univ.isLocallyClosed, fun φ ↦ ?_⟩
    let ϕ : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ (φ x : ℂ)
    have hϕ : ContDiff ℝ ∞ ϕ := Complex.ofRealCLM.contDiff.comp φ.contDiff
    have hϕc : HasCompactSupport ϕ := φ.hasCompactSupport.comp_left Complex.ofReal_zero
    have hp := hw_pair ϕ hϕ hϕc
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hp
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hp
    have hΔ : Δ ϕ x = (Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x : ℂ) := by
      have hc2 : ContDiffAt ℝ 2 (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x :=
        (φ.contDiff.of_le (by simp)).contDiffAt
      exact hc2.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    change (Δ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x : ℝ) • (u - u₀) x = _
    rw [Complex.real_smul, hΔ, mul_comm]
  obtain ⟨v, hv_harm, hv_ae⟩ := hwh.exists_harmonicOnNhd_ae_eq
  rw [Opens.coe_top, Measure.restrict_univ] at hv_ae
  obtain ⟨c₁, c₂, hv_eq⟩ := harmonic_euclideanOne_eq_affine hv_harm
  refine ⟨c₁, c₂, ?_⟩
  filter_upwards [hv_ae] with x hx
  have hux : u x = u₀ x + (u - u₀) x := by simp [Pi.sub_apply]
  rw [hux, hx, hv_eq x]
  dsimp only [u₀]
  rw [remark2Primitive_apply, remark2Primitive_apply]
  ring

/-- Strong unweighted non-solvability theorem: although `remark2Source` belongs to unweighted
$L^2(\mathbb{R}^1)$, there exists no weak solution $u \in L^2(\mathbb{R}^1)$ satisfying
`HasWeakLaplacian u remark2Source`. -/
theorem not_exists_memLp_hasWeakLaplacian_remark2Source :
    ¬ ∃ u : EuclideanSpace ℝ (Fin 1) → ℂ,
        MemLp u 2 volume ∧ HasWeakLaplacian u remark2Source := by
  rintro ⟨u, hu_mem, hu_weak⟩
  obtain ⟨c₁, c₂, hae⟩ := exists_ae_eq_remark2Primitive_of_hasWeakLaplacian hu_weak
  exact not_memLp_remark2Primitive c₁ c₂ (hu_mem.ae_eq hae)

end UnweightedCounterexample

end Papers.arxiv_2106_03938
