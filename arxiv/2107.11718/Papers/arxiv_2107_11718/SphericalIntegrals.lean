module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Integrals, Integrability, Polar Reduction, and 2D Shell Theorem

Defines `sphIntG` ($g_\alpha(r)$) and `sphIntCapG` ($G_\alpha(r)$) on `uniformSphereMeasure`,
establishes oddness, integrability for `\alpha \ge 2`, continuity for `\alpha > 2`, polar-angle
representations, Jensen's circle logarithm vanishing, Newton's 2D shell theorem vanishing at
`n = \alpha = 2`, `|r| < 1`, and exact values at `\alpha = 2, r = 1` for all `n \ge 2`.

## Main declarations

* `Papers.«arxiv-2107.11718».sphIntG`, `Papers.«arxiv-2107.11718».sphIntCapG`,
  `Papers.«arxiv-2107.11718».sphIntG_neg`, `Papers.«arxiv-2107.11718».sphIntCapG_neg`,
  `Papers.«arxiv-2107.11718».integrable_sphIntG_integrand`,
  `Papers.«arxiv-2107.11718».integrable_sphIntCapG_integrand`,
  `Papers.«arxiv-2107.11718».continuous_sphIntG`,
  `Papers.«arxiv-2107.11718».continuous_sphIntCapG`,
  `Papers.«arxiv-2107.11718».ae_abs_coord_zero_lt_one`,
  `Papers.«arxiv-2107.11718».sphIntG_eq_inv_beta_mul_integral_cos`,
  `Papers.«arxiv-2107.11718».sphIntCapG_eq_inv_beta_mul_integral_cos`,
  `Papers.«arxiv-2107.11718».integral_log_sq_sub_two_mul_cos_add_one`,
  `Papers.«arxiv-2107.11718».sphIntG_two_two_of_abs_lt_one`,
  `Papers.«arxiv-2107.11718».sphIntCapG_two_two_of_abs_lt_one`,
  `Papers.«arxiv-2107.11718».sphIntG_two_one`, `Papers.«arxiv-2107.11718».sphIntCapG_two_one`.

## Source correspondence

* `main.tex` (`\label{positive}`, Remark 3.2, lines 711–834).

## Formalization notes

* Remark 3.2 (`main.tex:723-724`) parenthetically states that
  `\eqref{gal}` and `\eqref{Gal}` no longer converge absolutely when `\alpha = 2, n = 2, r = 1`;
  in fact they equal `1/2` and `1/4` for every `n \ge 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real
open scoped ENNReal InnerProductSpace Topology Interval

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Definitions and odd symmetry -/

/-- The spherical shell radial force integral
`g_α(r) = ∫_{S^{n-1}} (r - y₀) ‖r e₀ - y‖^{α - 4} dσ(y)`. -/
def sphIntG (n : ℕ) [NeZero n] (α r : ℝ) : ℝ :=
  ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
      ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 4)
    ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `Papers.«arxiv-2107.11718».sphIntG`. -/
theorem sphIntG_def (n : ℕ) [NeZero n] (α r : ℝ) :
    sphIntG n α r =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
          ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 4)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by rw [sphIntG]

/-- The spherical shell curvature integral
`G_α(r) = ∫_{S^{n-1}} ‖r e₀ - y‖^{α - 6} (r - y₀) (1 - y₀^2) dσ(y)`. -/
def sphIntCapG (n : ℕ) [NeZero n] (α r : ℝ) : ℝ :=
  ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 6) *
      (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
      (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2)
    ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `Papers.«arxiv-2107.11718».sphIntCapG`. -/
theorem sphIntCapG_def (n : ℕ) [NeZero n] (α r : ℝ) :
    sphIntCapG n α r =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 6) *
          (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
          (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  rw [sphIntCapG]

private def negSphereMap (n : ℕ) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  Subtype.map (LinearIsometryEquiv.neg ℝ) fun x hx ↦ by simpa using hx

private lemma map_negSphereMap_uniformSphereMeasure (n : ℕ) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map (negSphereMap n) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure

private lemma integral_comp_negSphereMap {n : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (hf : Measurable f) :
    ∫ y, f (negSphereMap n y)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      ∫ y, f y ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have hmap := integral_map
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    (φ := negSphereMap n)
    ((LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _).aemeasurable
    hf.aestronglyMeasurable
  rw [map_negSphereMap_uniformSphereMeasure] at hmap
  exact hmap.symm

private lemma norm_neg_smul_sub_neg {n : ℕ} [NeZero n] (r : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖(-r) • EuclideanSpace.single (0 : Fin n) 1 - -y‖ =
      ‖r • EuclideanSpace.single (0 : Fin n) 1 - y‖ := by
  rw [show (-r) • EuclideanSpace.single (0 : Fin n) 1 - -y =
    -(r • EuclideanSpace.single (0 : Fin n) 1 - y) by rw [neg_smul]; abel, norm_neg]

/-- `sphIntG n α` is an odd function of `r`. -/
theorem sphIntG_neg (n : ℕ) [NeZero n] (α r : ℝ) : sphIntG n α (-r) = -sphIntG n α r := by
  let f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y ↦
    (-r - (y : EuclideanSpace ℝ (Fin n)) 0) *
      ‖(-r) • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 4)
  rw [sphIntG_def, sphIntG_def, ← integral_comp_negSphereMap f (by fun_prop)]
  have hpt : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (negSphereMap n y) =
      -((r - (y : EuclideanSpace ℝ (Fin n)) 0) *
        ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
          (α - 4)) := fun y ↦ by
    change (-r - (-(y : EuclideanSpace ℝ (Fin n))) 0) *
        ‖(-r) • EuclideanSpace.single (0 : Fin n) 1 - -(y : EuclideanSpace ℝ (Fin n))‖ ^
          (α - 4) = _
    rw [PiLp.neg_apply, norm_neg_smul_sub_neg]; ring
  simp_rw [hpt, integral_neg]

/-- `sphIntCapG n α` is an odd function of `r`. -/
theorem sphIntCapG_neg (n : ℕ) [NeZero n] (α r : ℝ) :
    sphIntCapG n α (-r) = -sphIntCapG n α r := by
  let f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y ↦
    ‖(-r) • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 6) *
      (-r - (y : EuclideanSpace ℝ (Fin n)) 0) * (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2)
  rw [sphIntCapG_def, sphIntCapG_def, ← integral_comp_negSphereMap f (by fun_prop)]
  have hpt : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (negSphereMap n y) =
      -(‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 6) *
        (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
        (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2)) := fun y ↦ by
    change ‖(-r) • EuclideanSpace.single (0 : Fin n) 1 - -(y : EuclideanSpace ℝ (Fin n))‖ ^
          (α - 6) * (-r - (-(y : EuclideanSpace ℝ (Fin n))) 0) *
        (1 - ((-(y : EuclideanSpace ℝ (Fin n))) 0) ^ 2) = _
    rw [PiLp.neg_apply, neg_sq, norm_neg_smul_sub_neg]; ring
  simp_rw [hpt, integral_neg]

/-- `sphIntG n α` vanishes at `r = 0`. -/
@[simp]
theorem sphIntG_zero_right (n : ℕ) [NeZero n] (α : ℝ) : sphIntG n α 0 = 0 := by
  have h := sphIntG_neg n α 0; rw [neg_zero] at h; linarith

/-- `sphIntCapG n α` vanishes at `r = 0`. -/
@[simp]
theorem sphIntCapG_zero_right (n : ℕ) [NeZero n] (α : ℝ) : sphIntCapG n α 0 = 0 := by
  have h := sphIntCapG_neg n α 0; rw [neg_zero] at h; linarith

/-! ### Section 2: Geometric identities, integrability, and continuity -/

private lemma norm_single_zero_fin (n : ℕ) [NeZero n] :
    ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [EuclideanSpace.single]

private lemma norm_sub_single_sq {n : ℕ} [NeZero n] (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      r ^ 2 - 2 * r * (y : EuclideanSpace ℝ (Fin n)) 0 + 1 := by
  have hin : ⟪(EuclideanSpace.single (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n)),
      (y : EuclideanSpace ℝ (Fin n))⟫_ℝ = (y : EuclideanSpace ℝ (Fin n)) 0 := by
    simp [EuclideanSpace.inner_single_left]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_single_zero_fin,
    one_pow, mul_one, inner_smul_left, hin, norm_eq_of_mem_sphere y, one_pow]
  simp only [starRingEnd_apply, star_trivial]; ring

private lemma norm_sub_single_rpow_eq {n : ℕ} [NeZero n] (p r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ p =
      (r ^ 2 - 2 * r * (y : EuclideanSpace ℝ (Fin n)) 0 + 1) ^ (p / 2) := by
  conv_lhs => rw [show p = (2 : ℝ) * (p / 2) by ring]
  rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two, norm_sub_single_sq]

private lemma abs_coord_zero_le_one {n : ℕ} [NeZero n]
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : |(y : EuclideanSpace ℝ (Fin n)) 0| ≤ 1 := by
  simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere y] using
    PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin n)) (0 : Fin n)

private lemma one_sub_coord_zero_sq_nonneg {n : ℕ} [NeZero n]
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 ≤ 1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 := by
  have h := abs_le.mp (abs_coord_zero_le_one y); nlinarith

private lemma abs_sub_le_norm_sub_single {n : ℕ} [NeZero n] (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |r - (y : EuclideanSpace ℝ (Fin n)) 0| ≤
      ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (by rw [norm_sub_single_sq]; linarith [one_sub_coord_zero_sq_nonneg y])

private lemma one_sub_sq_le_norm_sub_single_sq {n : ℕ} [NeZero n] (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 ≤
      ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  rw [norm_sub_single_sq]; linarith [sq_nonneg (r - (y : EuclideanSpace ℝ (Fin n)) 0)]

private lemma norm_sub_single_ge_abs_abs_sub_one {n : ℕ} [NeZero n] (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |(|r| - 1)| ≤ ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ := by
  simpa [norm_smul, Real.norm_eq_abs, norm_single_zero_fin, norm_eq_of_mem_sphere y] using
    abs_norm_sub_norm_le (r • EuclideanSpace.single (0 : Fin n) 1) (y : EuclideanSpace ℝ (Fin n))

private lemma norm_sub_single_pos_of_abs_lt_one {n : ℕ} [NeZero n] {r : ℝ} (hr : |r| < 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ :=
  lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hr.ne)) (norm_sub_single_ge_abs_abs_sub_one r y)

private lemma norm_sub_single_pos_of_abs_coord_lt_one {n : ℕ} [NeZero n] (r : ℝ)
    {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hy : |(y : EuclideanSpace ℝ (Fin n)) 0| < 1) :
    0 < ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ := by
  have hsq := lt_of_lt_of_le (by nlinarith [abs_lt.mp hy] : 0 < 1 - (y.1 0) ^ 2)
    (one_sub_sq_le_norm_sub_single_sq r y)
  exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by simp [← h] at hsq)

private lemma norm_sub_single_le_abs_add_one {n : ℕ} [NeZero n] (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ≤ |r| + 1 :=
  (norm_sub_le _ _).trans_eq (by
    rw [norm_smul, Real.norm_eq_abs, norm_single_zero_fin, mul_one, norm_eq_of_mem_sphere y])

private lemma norm_sub_single_rpow_le_of_abs_ne_one {n : ℕ} [NeZero n] (p : ℝ) {r : ℝ}
    (hr : |r| ≠ 1) (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ p ≤
      max ((|(|r| - 1)|) ^ p) ((|r| + 1) ^ p) := by
  have hd_pos : 0 < ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ :=
    lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hr)) (norm_sub_single_ge_abs_abs_sub_one r y)
  by_cases hp : 0 ≤ p
  · exact le_trans (Real.rpow_le_rpow hd_pos.le (norm_sub_single_le_abs_add_one r y) hp)
      (le_max_right _ _)
  · exact le_trans (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr hr))
      (norm_sub_single_ge_abs_abs_sub_one r y) (le_of_not_ge hp)) (le_max_left _ _)

private lemma norm_sub_single_sq_of_abs_eq_one {n : ℕ} [NeZero n] {r : ℝ} (hr : |r| = 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      2 * (1 - r * (y : EuclideanSpace ℝ (Fin n)) 0) := by
  have hr2 : r ^ 2 = 1 := by rw [← sq_abs r, hr, one_pow]
  rw [norm_sub_single_sq, hr2]; ring

private lemma abs_sub_eq_half_norm_sq_of_abs_eq_one {n : ℕ} [NeZero n] {r : ℝ} (hr : |r| = 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |r - (y : EuclideanSpace ℝ (Fin n)) 0| =
      ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 / 2 := by
  have hr2 : r ^ 2 = 1 := by rw [← sq_abs r, hr, one_pow]
  have h1 : 0 ≤ 1 - r * (y : EuclideanSpace ℝ (Fin n)) 0 := by
    linarith [norm_sub_single_sq_of_abs_eq_one hr y,
      sq_nonneg ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖]
  have hfact : r - (y : EuclideanSpace ℝ (Fin n)) 0 =
      r * (1 - r * (y : EuclideanSpace ℝ (Fin n)) 0) := by
    rw [mul_sub, ← mul_assoc, ← sq, hr2, one_mul, mul_one]
  rw [hfact, abs_mul, hr, one_mul, abs_of_nonneg h1, norm_sub_single_sq_of_abs_eq_one hr y]; ring

private lemma sub_zero_of_norm_sub_single_eq_zero {n : ℕ} [NeZero n] {r : ℝ} (hr : |r| = 1)
    {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hd : 0 = ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖) :
    r - (y : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  have h := abs_sub_eq_half_norm_sq_of_abs_eq_one hr y
  rw [← hd, zero_pow two_ne_zero, zero_div] at h
  exact abs_eq_zero.mp h

private lemma integrable_sphIntG_integrand_aux {n : ℕ} [NeZero n] {α : ℝ} (hα : 2 ≤ α) (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖(r - (y : EuclideanSpace ℝ (Fin n)) 0) *
        ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 4)‖ ≤
      if |r| = 1 then (1 / 2 : ℝ) * (2 : ℝ) ^ (α - 2)
      else (|r| + 1) * max ((|(|r| - 1)|) ^ (α - 4)) ((|r| + 1) ^ (α - 4)) := by
  let d := ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖
  split_ifs with hr
  · rcases eq_or_lt_of_le (norm_nonneg (r • EuclideanSpace.single (0 : Fin n) 1 -
        (y : EuclideanSpace ℝ (Fin n)))) with hd0 | hd_pos
    · rw [sub_zero_of_norm_sub_single_eq_zero hr hd0, zero_mul, norm_zero]; positivity
    · have hd2 : d ≤ 2 := (norm_sub_single_le_abs_add_one r y).trans (by rw [hr]; norm_num)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _),
        abs_sub_eq_half_norm_sq_of_abs_eq_one hr y]
      have hcomb : (d ^ 2 / 2) * d ^ (α - 4) = (1 / 2 : ℝ) * d ^ (α - 2) := by
        rw [← Real.rpow_two d, show d ^ (2 : ℝ) / 2 * d ^ (α - 4) =
            (1 / 2 : ℝ) * (d ^ (2 : ℝ) * d ^ (α - 4)) by ring,
          ← Real.rpow_add hd_pos, show (2 : ℝ) + (α - 4) = α - 2 by ring]
      change (d ^ 2 / 2) * d ^ (α - 4) ≤ _
      rw [hcomb]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd_pos.le hd2 (sub_nonneg.mpr hα))
        (by norm_num)
  · have h1 : |r - (y : EuclideanSpace ℝ (Fin n)) 0| ≤ |r| + 1 :=
      (abs_sub _ _).trans (by linarith [abs_coord_zero_le_one y])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul h1 (norm_sub_single_rpow_le_of_abs_ne_one (α - 4) hr y)
      (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)

private lemma integrable_sphIntCapG_integrand_aux {n : ℕ} [NeZero n] {α : ℝ} (hα : 2 ≤ α) (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 6) *
        (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
        (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2)‖ ≤
      if |r| = 1 then (1 / 2 : ℝ) * (2 : ℝ) ^ (α - 2)
      else (|r| + 1) * max ((|(|r| - 1)|) ^ (α - 6)) ((|r| + 1) ^ (α - 6)) := by
  let d := ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖
  split_ifs with hr
  · rcases eq_or_lt_of_le (norm_nonneg (r • EuclideanSpace.single (0 : Fin n) 1 -
        (y : EuclideanSpace ℝ (Fin n)))) with hd0 | hd_pos
    · rw [sub_zero_of_norm_sub_single_eq_zero hr hd0, mul_zero, zero_mul, norm_zero]; positivity
    · have hd2 : d ≤ 2 := (norm_sub_single_le_abs_add_one r y).trans (by rw [hr]; norm_num)
      have h1y : |1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2| ≤ d ^ 2 := by
        rw [abs_of_nonneg (one_sub_coord_zero_sq_nonneg y)]
        exact one_sub_sq_le_norm_sub_single_sq r y
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
      calc d ^ (α - 6) * |r - (y : EuclideanSpace ℝ (Fin n)) 0| *
            |1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2|
          ≤ d ^ (α - 6) * (d ^ 2 / 2) * d ^ 2 := by
            rw [abs_sub_eq_half_norm_sq_of_abs_eq_one hr y]; gcongr
        _ = (1 / 2 : ℝ) * (d ^ (4 : ℝ) * d ^ (α - 6)) := by rw [Real.rpow_ofNat]; ring
        _ = (1 / 2 : ℝ) * d ^ (α - 2) := by
            rw [← Real.rpow_add hd_pos, show (4 : ℝ) + (α - 6) = α - 2 by ring]
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (α - 2) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hd_pos.le hd2 (sub_nonneg.mpr hα)) (by norm_num)
  · have h1 : |r - (y : EuclideanSpace ℝ (Fin n)) 0| ≤ |r| + 1 :=
      (abs_sub _ _).trans (by linarith [abs_coord_zero_le_one y])
    have h3 : |1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (one_sub_coord_zero_sq_nonneg y)]
      linarith [sq_nonneg ((y : EuclideanSpace ℝ (Fin n)) 0)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc d ^ (α - 6) * |r - (y : EuclideanSpace ℝ (Fin n)) 0| *
          |1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2|
        ≤ d ^ (α - 6) * |r - (y : EuclideanSpace ℝ (Fin n)) 0| * 1 := by gcongr
      _ = |r - (y : EuclideanSpace ℝ (Fin n)) 0| * d ^ (α - 6) := by ring
      _ ≤ (|r| + 1) * max ((|(|r| - 1)|) ^ (α - 6)) ((|r| + 1) ^ (α - 6)) :=
          mul_le_mul h1 (norm_sub_single_rpow_le_of_abs_ne_one (α - 6) hr y)
            (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)

/-- For all `α ≥ 2` and every `r : ℝ`, the integrand of `sphIntG n α r` is integrable with respect
to `uniformSphereMeasure (EuclideanSpace ℝ (Fin n))`. -/
theorem integrable_sphIntG_integrand {n : ℕ} [NeZero n] {α : ℝ} (hα : 2 ≤ α) (r : ℝ) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
          ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 4))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable _
    (ae_of_all _ (integrable_sphIntG_integrand_aux hα r))

/-- For all `α ≥ 2` and every `r : ℝ`, the integrand of `sphIntCapG n α r` is integrable with
respect to `uniformSphereMeasure (EuclideanSpace ℝ (Fin n))`. -/
theorem integrable_sphIntCapG_integrand {n : ℕ} [NeZero n] {α : ℝ} (hα : 2 ≤ α) (r : ℝ) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 6) *
          (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
          (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable _
    (ae_of_all _ (integrable_sphIntCapG_integrand_aux hα r))

/-- Almost every point on the unit sphere $S^{n-1}$ ($n \ge 2$) has first coordinate in
$(-1, 1)$. -/
theorem ae_abs_coord_zero_lt_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ∀ᵐ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))),
      |(y : EuclideanSpace ℝ (Fin n)) 0| < 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hmap := TauCeti.Probability.map_eval_uniformSphereMeasure (ι := Fin n) 0
  simp only [Fintype.card_fin] at hmap
  have hbeta : ∀ᵐ x ∂(ProbabilityTheory.betaMeasure a a).map (fun t : ℝ ↦ -1 + 2 * t),
      |x| < 1 := by
    rw [ae_map_iff (by fun_prop) (by measurability)]
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure a a] with t ht
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  rwa [← hmap, ae_map_iff (by fun_prop) (by measurability)] at hbeta

private lemma integrable_one_sub_coord_sq_rpow {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ}
    (hα : 2 < α) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2) ^ ((α - 3) / 2))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have har : 0 < a + (α - 3) / 2 := by dsimp [a]; linarith
  have hint := (TauCeti.Probability.integrable_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure_iff
    (r := (α - 3) / 2) ha 0).mpr har
  simp only [pow_zero, one_mul] at hint
  have hmap := TauCeti.Probability.map_eval_uniformSphereMeasure (ι := Fin n) 0
  simp only [Fintype.card_fin] at hmap; rw [← hmap] at hint
  exact (integrable_map_measure (by measurability : Measurable _).aestronglyMeasurable
    (by fun_prop)).mp hint

private lemma rpow_sub_three_le_bound {n : ℕ} [NeZero n] {α r₀ r : ℝ} (hr : r ∈ ball r₀ 1)
    {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hy : |(y : EuclideanSpace ℝ (Fin n)) 0| < 1) :
    ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 3) ≤
      if α ≤ 3 then (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2) ^ ((α - 3) / 2)
      else (|r₀| + 2) ^ (α - 3) := by
  have hd_pos := norm_sub_single_pos_of_abs_coord_lt_one r hy
  have hpos_sq : 0 < 1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2 := by nlinarith [abs_lt.mp hy]
  split_ifs with hα3
  · have hsq_le : √(1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2) ≤
        ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ := by
      rw [← Real.sqrt_sq hd_pos.le]; exact Real.sqrt_le_sqrt (one_sub_sq_le_norm_sub_single_sq r y)
    have hle := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hpos_sq) hsq_le (sub_nonpos.mpr hα3)
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hpos_sq.le,
      show (1 / 2 : ℝ) * (α - 3) = (α - 3) / 2 by ring] at hle
  · have hdist : |r - r₀| < 1 := by simpa [Real.dist_eq] using mem_ball.mp hr
    have hr_abs : |r| + 1 ≤ |r₀| + 2 := by
      have htri := abs_add_le (r - r₀) r₀; rw [sub_add_cancel] at htri; linarith
    exact Real.rpow_le_rpow hd_pos.le ((norm_sub_single_le_abs_add_one r y).trans hr_abs)
      (by linarith)

private lemma continuousAt_norm_sub_single_rpow {n : ℕ} [NeZero n] (p r₀ : ℝ)
    {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (hy : |(y : EuclideanSpace ℝ (Fin n)) 0| < 1) :
    ContinuousAt (fun r : ℝ ↦
      ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ p) r₀ :=
  (((continuousAt_id.smul continuousAt_const).sub continuousAt_const).norm).rpow_const
    (Or.inl (norm_sub_single_pos_of_abs_coord_lt_one r₀ hy).ne')

private lemma continuous_parametric_dominated_rpow_sub_three {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {α : ℝ} (hα : 2 < α) {F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hF_meas : ∀ r, Measurable (F r))
    (hF_le : ∀ (r : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      |(y : EuclideanSpace ℝ (Fin n)) 0| < 1 →
      ‖F r y‖ ≤ ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^
        (α - 3))
    (hF_cont : ∀ (r₀ : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      |(y : EuclideanSpace ℝ (Fin n)) 0| < 1 → ContinuousAt (fun r ↦ F r y) r₀) :
    Continuous (fun r ↦ ∫ y, F r y
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) := by
  rw [continuous_iff_continuousAt]; intro r₀
  let bound : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y ↦
    if α ≤ 3 then (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2) ^ ((α - 3) / 2)
    else (|r₀| + 2) ^ (α - 3)
  have hbound_int : Integrable bound
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
    by_cases hα3 : α ≤ 3
    · simp only [bound, hα3, ↓reduceIte]; exact integrable_one_sub_coord_sq_rpow hn hα
    · simp only [bound, hα3, ↓reduceIte]; exact integrable_const _
  refine continuousAt_of_dominated
    (Filter.Eventually.of_forall fun r ↦ (hF_meas r).aestronglyMeasurable) ?_ hbound_int ?_
  · filter_upwards [ball_mem_nhds r₀ zero_lt_one] with r hr
    filter_upwards [ae_abs_coord_zero_lt_one hn] with y hy
    exact (hF_le r y hy).trans (rpow_sub_three_le_bound hr hy)
  · filter_upwards [ae_abs_coord_zero_lt_one hn] with y hy; exact hF_cont r₀ y hy

/-- For `n ≥ 2` and `α > 2`, `sphIntG n α` is continuous on `ℝ`. -/
theorem continuous_sphIntG {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : 2 < α) :
    Continuous (sphIntG n α) := by
  rw [show sphIntG n α = _ from funext (sphIntG_def n α)]
  refine continuous_parametric_dominated_rpow_sub_three hn hα (fun _ ↦ by fun_prop)
    (fun r y hy ↦ ?_) (fun r₀ y hy ↦ ?_)
  · have hd_pos := norm_sub_single_pos_of_abs_coord_lt_one r hy
    let d := ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
    calc |r - (y : EuclideanSpace ℝ (Fin n)) 0| * d ^ (α - 4)
        ≤ d * d ^ (α - 4) := mul_le_mul_of_nonneg_right (abs_sub_le_norm_sub_single r y)
          (Real.rpow_nonneg hd_pos.le _)
      _ = d ^ (1 : ℝ) * d ^ (α - 4) := by rw [Real.rpow_one]
      _ = d ^ (α - 3) := by rw [← Real.rpow_add hd_pos, show (1 : ℝ) + (α - 4) = α - 3 by ring]
  · exact (ContinuousAt.sub continuousAt_id continuousAt_const).mul
      (continuousAt_norm_sub_single_rpow (α - 4) r₀ hy)

/-- For `n ≥ 2` and `α > 2`, `sphIntCapG n α` is continuous on `ℝ`. -/
theorem continuous_sphIntCapG {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : 2 < α) :
    Continuous (sphIntCapG n α) := by
  rw [show sphIntCapG n α = _ from funext (sphIntCapG_def n α)]
  refine continuous_parametric_dominated_rpow_sub_three hn hα (fun _ ↦ by fun_prop)
    (fun r y hy ↦ ?_) (fun r₀ y hy ↦ ?_)
  · have hd_pos := norm_sub_single_pos_of_abs_coord_lt_one r hy
    let d := ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le _),
      abs_of_nonneg (one_sub_coord_zero_sq_nonneg y)]
    calc d ^ (α - 6) * |r - (y : EuclideanSpace ℝ (Fin n)) 0| *
          (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2)
        ≤ d ^ (α - 6) * d * d ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_sub_le_norm_sub_single r y)
            (Real.rpow_nonneg hd_pos.le _)) (one_sub_sq_le_norm_sub_single_sq r y)
            (one_sub_coord_zero_sq_nonneg y) (by positivity)
      _ = d ^ (α - 6) * d ^ (1 : ℝ) * d ^ (2 : ℝ) := by rw [Real.rpow_one, Real.rpow_two]
      _ = d ^ (α - 3) := by
          rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos, show α - 6 + 1 + 2 = α - 3 by ring]
  · exact ((continuousAt_norm_sub_single_rpow (α - 6) r₀ hy).mul
      (ContinuousAt.sub continuousAt_id continuousAt_const)).mul continuousAt_const

/-! ### Section 3: Polar coordinate reduction and `n = 2, α = 2` vanishing -/

private lemma beta_half_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < ProbabilityTheory.beta (1 / 2) (((n : ℝ) - 1) / 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact ProbabilityTheory.beta_pos (by norm_num) (by linarith)

private lemma cos_image_Ioo_zero_pi : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 := by
  ext t
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [Real.cos_pi] using
        Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ (right_mem_Icc.2 Real.pi_pos.le) hθ.2
    · simpa [Real.cos_zero] using
        Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  · intro ht
    exact ⟨Real.arccos t, ⟨Real.arccos_pos.mpr ht.2, Real.arccos_lt_pi.mpr ht.1⟩,
      Real.cos_arccos ht.1.le ht.2.le⟩

private lemma integral_uniformSphereMeasure_comp_eval_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {f : ℝ → ℝ} (hf_meas : Measurable f) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ((y : EuclideanSpace ℝ (Fin n)) 0)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      (ProbabilityTheory.beta (1 / 2) (((n : ℝ) - 1) / 2))⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * (Real.sin θ) ^ (n - 2) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hbeta_pos := beta_half_pos hn
  have hmap : σ.map (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (y : EuclideanSpace ℝ (Fin n)) 0) =
      volume.withDensity ((Ioo (-1 : ℝ) 1).indicator fun t ↦
        ENNReal.ofReal ((1 - t ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a)) := by
    have h1 := TauCeti.Probability.map_eval_uniformSphereMeasure (ι := Fin n) 0
    simp only [Fintype.card_fin] at h1
    rw [h1, TauCeti.Probability.betaMeasure_map_centered_eq_withDensity a]
  let ρ : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator fun t ↦
    (1 - t ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a
  have hρ_eq : (fun t ↦ ENNReal.ofReal (ρ t)) =
      (Ioo (-1 : ℝ) 1).indicator fun t ↦
        ENNReal.ofReal ((1 - t ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a) := by
    funext t; by_cases ht : t ∈ Ioo (-1 : ℝ) 1 <;> simp [ρ, ht]
  have hρ_meas : AEMeasurable ρ volume :=
    ((by fun_prop : Measurable fun t : ℝ ↦
      (1 - t ^ 2) ^ (a - 1) / ProbabilityTheory.beta (1 / 2) a).indicator
      measurableSet_Ioo).aemeasurable
  have hρ_nn : 0 ≤ᵐ[volume] ρ := ae_of_all _ fun t ↦ by
    change 0 ≤ ρ t; dsimp only [ρ]
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem ht]
      exact div_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _) hbeta_pos.le
    · rw [indicator_of_notMem ht]
  have h1 : ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f ((y : EuclideanSpace ℝ (Fin n)) 0) ∂σ = (ProbabilityTheory.beta (1 / 2) a)⁻¹ *
      ∫ t in Ioo (-1 : ℝ) 1, f t * (1 - t ^ 2) ^ (a - 1) := by
    rw [← integral_map (by fun_prop : AEMeasurable _ σ) hf_meas.aestronglyMeasurable,
      hmap, ← hρ_eq, TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn]
    have hrew : (fun t : ℝ ↦ ρ t * f t) = (Ioo (-1 : ℝ) 1).indicator fun t ↦
        (ProbabilityTheory.beta (1 / 2) a)⁻¹ * (f t * (1 - t ^ 2) ^ (a - 1)) := by
      funext t; by_cases ht : t ∈ Ioo (-1 : ℝ) 1
      · simp only [ρ, indicator_of_mem ht]; ring
      · simp only [ρ, indicator_of_notMem ht, zero_mul]
    change ∫ t, ρ t * f t = _
    rw [hrew, integral_indicator measurableSet_Ioo, integral_const_mul]
  rw [h1, ← cos_image_Ioo_zero_pi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  have hcongr : EqOn
      (fun θ ↦ |-Real.sin θ| • (f (Real.cos θ) * (1 - Real.cos θ ^ 2) ^ (a - 1)))
      (fun θ ↦ f (Real.cos θ) * (Real.sin θ) ^ (n - 2)) (Ioo 0 Real.pi) := fun θ hθ ↦ by
    dsimp only
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hexp : (2 : ℝ) * (a - 1) + 1 = ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn]; push_cast; dsimp [a]; ring
    rw [smul_eq_mul, abs_neg, abs_of_pos hsin_pos, hsq, ← Real.rpow_two (Real.sin θ),
      ← Real.rpow_mul hsin_pos.le,
      show Real.sin θ * (f (Real.cos θ) * Real.sin θ ^ (2 * (a - 1))) =
        f (Real.cos θ) * (Real.sin θ ^ (2 * (a - 1)) * Real.sin θ) by ring]
    conv_lhs => rhs; rhs; rw [← Real.rpow_one (Real.sin θ)]
    rw [← Real.rpow_add hsin_pos, hexp, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-- Polar-angle representation of `sphIntG n α r` for `n ≥ 2` and all `α : ℝ`. -/
theorem sphIntG_eq_inv_beta_mul_integral_cos {n : ℕ} [NeZero n] (hn : 2 ≤ n) (α r : ℝ) :
    sphIntG n α r =
      (ProbabilityTheory.beta (1 / 2) (((n : ℝ) - 1) / 2))⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi,
          (r - Real.cos θ) * (r ^ 2 - 2 * r * Real.cos θ + 1) ^ ((α - 4) / 2) *
            (Real.sin θ) ^ (n - 2) := by
  let f : ℝ → ℝ := fun t ↦ (r - t) * (r ^ 2 - 2 * r * t + 1) ^ ((α - 4) / 2)
  have heq : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
          ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 4)) =
      fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f ((y : EuclideanSpace ℝ (Fin n)) 0) := funext fun y ↦ by
    dsimp [f]; rw [norm_sub_single_rpow_eq]
  rw [sphIntG_def, heq]
  exact integral_uniformSphereMeasure_comp_eval_zero hn (by fun_prop)

/-- Polar-angle representation of `sphIntCapG n α r` for `n ≥ 2` and all `α : ℝ`. -/
theorem sphIntCapG_eq_inv_beta_mul_integral_cos {n : ℕ} [NeZero n] (hn : 2 ≤ n) (α r : ℝ) :
    sphIntCapG n α r =
      (ProbabilityTheory.beta (1 / 2) (((n : ℝ) - 1) / 2))⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi,
          (r ^ 2 - 2 * r * Real.cos θ + 1) ^ ((α - 6) / 2) *
            (r - Real.cos θ) * (Real.sin θ) ^ n := by
  let f : ℝ → ℝ := fun t ↦ (r ^ 2 - 2 * r * t + 1) ^ ((α - 6) / 2) * (r - t) * (1 - t ^ 2)
  have heq : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖r • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ (α - 6) *
          (r - (y : EuclideanSpace ℝ (Fin n)) 0) *
          (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2)) =
      fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        f ((y : EuclideanSpace ℝ (Fin n)) 0) := funext fun y ↦ by
    dsimp [f]; rw [norm_sub_single_rpow_eq]
  rw [sphIntCapG_def, heq, integral_uniformSphereMeasure_comp_eval_zero hn (by fun_prop)]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hn2 : Real.sin θ ^ 2 * Real.sin θ ^ (n - 2) = Real.sin θ ^ n := by
    rw [← pow_add, show 2 + (n - 2) = n by omega]
  dsimp [f]; rw [hsq, mul_assoc, hn2]

private lemma quad_cos_pos_of_abs_lt_one {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < r ^ 2 - 2 * r * Real.cos θ + 1 := by
  have h1 : |r * Real.cos θ| ≤ |r| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one θ)
  nlinarith [abs_le.mp h1, sq_abs r, sq_pos_of_pos (sub_pos.mpr hr)]

private lemma quad_cos_neg_pos_of_abs_lt_one {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < r ^ 2 - 2 * r * (-Real.cos θ) + 1 := by
  simpa [Real.cos_pi_sub] using quad_cos_pos_of_abs_lt_one hr (Real.pi - θ)

private lemma one_sub_sq_ne_zero_of_abs_lt_one {r : ℝ} (hr : |r| < 1) : 1 - r ^ 2 ≠ 0 := by
  rw [← sq_abs r]; exact sub_ne_zero.mpr (by nlinarith [abs_nonneg r])

private lemma mem_ball_abs_le {r s δ : ℝ} (hs : s ∈ ball r δ) : |s| ≤ |r| + δ := by
  have hdist : |s - r| < δ := by simpa [Real.dist_eq] using mem_ball.mp hs
  have htri := abs_add_le (s - r) r; rw [sub_add_cancel] at htri; linarith

private lemma mem_ball_abs_lt_one {r₀ s : ℝ} (hr₀ : |r₀| < 1)
    (hs : s ∈ ball r₀ ((1 - |r₀|) / 2)) : |s| < 1 := by
  have hdist : |s - r₀| < (1 - |r₀|) / 2 := by simpa [Real.dist_eq] using mem_ball.mp hs
  have htri := abs_add_le (s - r₀) r₀; rw [sub_add_cancel] at htri; linarith

private lemma quad_cos_ge_of_mem_ball {r₀ r : ℝ} (hr₀ : |r₀| < 1)
    (hr : r ∈ ball r₀ ((1 - |r₀|) / 2)) (θ : ℝ) :
    ((1 - |r₀|) / 2) ^ 2 ≤ r ^ 2 - 2 * r * Real.cos θ + 1 := by
  have hr_abs : |r| ≤ (1 + |r₀|) / 2 := by have := mem_ball_abs_le hr; linarith
  have hcos : |r * Real.cos θ| ≤ |r| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one θ)
  have h_sq : ((1 - |r₀|) / 2) ^ 2 ≤ (1 - |r|) ^ 2 := by nlinarith
  nlinarith [abs_le.mp hcos, sq_abs r]

private lemma hasDerivAt_quad_cos (s θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2 * x * Real.cos θ + 1) (2 * (s - Real.cos θ)) s := by
  refine ((hasDerivAt_pow 2 s).sub
    ((hasDerivAt_id s).const_mul 2 |>.mul_const (Real.cos θ)) |>.add_const 1).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

/-- Jensen's logarithmic circle integral vanishes inside the unit disk:
`∫ θ in 0..π, log (r ^ 2 - 2 * r * cos θ + 1) = 0` for `|r| < 1`. -/
theorem integral_log_sq_sub_two_mul_cos_add_one {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.log (r ^ 2 - 2 * r * Real.cos θ + 1) = 0 := by
  have hca := circleAverage_log_norm_sub_const_of_mem_closedBall (c := (0 : ℂ)) (R := (1 : ℝ))
    (a := (r : ℂ)) (by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_one]
      exact hr.le)
  rw [Real.log_one, Real.circleAverage_def, smul_eq_mul, mul_eq_zero] at hca
  have h2pi_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖circleMap 0 1 θ - (r : ℂ)‖ = 0 := hca.resolve_left (inv_ne_zero (by positivity))
  have hnorm_sq : ∀ θ : ℝ, ‖circleMap 0 1 θ - (r : ℂ)‖ ^ 2 = r ^ 2 - 2 * r * Real.cos θ + 1 :=
    fun θ ↦ by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      linarith [Real.sin_sq_add_cos_sq θ,
        show (Real.cos θ - r) * (Real.cos θ - r) + Real.sin θ * Real.sin θ =
          r ^ 2 - 2 * r * Real.cos θ + (Real.sin θ ^ 2 + Real.cos θ ^ 2) by ring]
  have hlog : ∀ θ : ℝ, Real.log ‖circleMap 0 1 θ - (r : ℂ)‖ =
      (1 / 2 : ℝ) * Real.log (r ^ 2 - 2 * r * Real.cos θ + 1) := fun θ ↦ by
    rw [← hnorm_sq θ, Real.log_pow, Nat.cast_ofNat]; ring
  simp_rw [hlog, intervalIntegral.integral_const_mul] at h2pi_int
  have hfull := (mul_eq_zero.mp h2pi_int).resolve_left (by norm_num)
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun θ ↦ Real.log (r ^ 2 - 2 * r * Real.cos θ + 1)) volume a b := fun a b ↦
    Continuous.intervalIntegrable (Continuous.log (by fun_prop) fun θ ↦
      (quad_cos_pos_of_abs_lt_one hr θ).ne') a b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 Real.pi)
    (hint Real.pi (2 * Real.pi))
  have hsym : ∫ θ in Real.pi..(2 * Real.pi), Real.log (r ^ 2 - 2 * r * Real.cos θ + 1) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.log (r ^ 2 - 2 * r * Real.cos θ + 1) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun u ↦ Real.log (r ^ 2 - 2 * r * Real.cos u + 1)) (2 * Real.pi) (a := 0) (b := Real.pi)
    simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hc
    rw [← hc]; exact intervalIntegral.integral_congr fun x _ ↦ by rw [Real.cos_two_pi_sub]
  rw [hfull, hsym] at hsplit; linarith

private lemma integral_deriv_zero_of_const_on_ball {r δ c C : ℝ} (hδ : 0 < δ)
    (F F' : ℝ → ℝ → ℝ) (hF_meas : ∀ s, Measurable (F s)) (hF'_meas : Measurable (F' r))
    (hF_int : IntervalIntegrable (F r) volume 0 Real.pi)
    (hconst : ∀ s ∈ ball r δ, ∫ θ in (0 : ℝ)..Real.pi, F s θ = c)
    (h_bound : ∀ θ, ∀ s ∈ ball r δ, ‖F' s θ‖ ≤ C)
    (h_diff : ∀ θ, ∀ s ∈ ball r δ, HasDerivAt (fun x ↦ F x θ) (F' s θ) s) :
    ∫ θ in (0 : ℝ)..Real.pi, F' r θ = 0 :=
  ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds r hδ)
    (Filter.Eventually.of_forall fun s ↦ (hF_meas s).aestronglyMeasurable)
    hF_int hF'_meas.aestronglyMeasurable
    (ae_of_all _ fun θ _ ↦ h_bound θ) intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ h_diff θ)).2).unique
    ((hasDerivAt_const r c).congr_of_eventuallyEq (by
      filter_upwards [ball_mem_nhds r hδ] with s hs; exact hconst s hs))

/-- For `n = 2` and `α = 2`, `sphIntG 2 2 r = 0` for all `|r| < 1` (Newton's 2D shell theorem). -/
theorem sphIntG_two_two_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    sphIntG 2 2 r = 0 := by
  let δ : ℝ := (1 - |r|) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hr)
  let F : ℝ → ℝ → ℝ := fun s θ ↦ Real.log (s ^ 2 - 2 * s * Real.cos θ + 1)
  let F' : ℝ → ℝ → ℝ := fun s θ ↦ 2 * (s - Real.cos θ) / (s ^ 2 - 2 * s * Real.cos θ + 1)
  have hI0 : ∫ θ in (0 : ℝ)..Real.pi, F' r θ = 0 :=
    integral_deriv_zero_of_const_on_ball hδ F F' (fun _ ↦ by fun_prop) (by fun_prop)
      (Continuous.intervalIntegrable (Continuous.log (by fun_prop) fun θ ↦
        (quad_cos_pos_of_abs_lt_one hr θ).ne') _ _)
      (fun s hs ↦ integral_log_sq_sub_two_mul_cos_add_one (mem_ball_abs_lt_one hr hs))
      (fun θ s hs ↦ by
        have hq := quad_cos_ge_of_mem_ball hr hs θ
        have hnum : |2 * (s - Real.cos θ)| ≤ 2 * (|r| + δ + 1) := by
          rw [abs_mul, abs_two]
          linarith [abs_sub s (Real.cos θ), mem_ball_abs_le hs, Real.abs_cos_le_one θ]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hδ) hq)]
        exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hδ) hq)
      (fun θ s hs ↦ (hasDerivAt_quad_cos s θ).log
        (quad_cos_pos_of_abs_lt_one (mem_ball_abs_lt_one hr hs) θ).ne')
  have hI_simp : ∫ θ in (0 : ℝ)..Real.pi,
      (r - Real.cos θ) * (r ^ 2 - 2 * r * Real.cos θ + 1) ^ (((2 : ℝ) - 4) / 2) *
        (Real.sin θ) ^ (2 - 2) = 0 := by
    have hrew : (fun θ ↦ F' r θ) = fun θ ↦
        2 * ((r - Real.cos θ) * (r ^ 2 - 2 * r * Real.cos θ + 1) ^ (((2 : ℝ) - 4) / 2) *
          (Real.sin θ) ^ (2 - 2)) := funext fun θ ↦ by
      simp only [F', show ((2 : ℝ) - 4) / 2 = -1 by norm_num, Nat.sub_self, pow_zero, mul_one,
        Real.rpow_neg_one]; ring
    rw [hrew, intervalIntegral.integral_const_mul] at hI0
    exact (mul_eq_zero.mp hI0).resolve_left two_ne_zero
  rw [sphIntG_eq_inv_beta_mul_integral_cos (n := 2) (by omega) 2 r, hI_simp, mul_zero]

private lemma integral_inv_sq_sub_two_mul_cos_add_one {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0 : ℝ)..Real.pi, (r ^ 2 - 2 * r * Real.cos θ + 1)⁻¹ = Real.pi / (1 - r ^ 2) := by
  have hg0 := sphIntG_two_two_of_abs_lt_one hr
  rw [sphIntG_eq_inv_beta_mul_integral_cos (n := 2) (by omega) 2 r] at hg0
  have hI0 : ∫ θ in (0 : ℝ)..Real.pi, (r - Real.cos θ) / (r ^ 2 - 2 * r * Real.cos θ + 1) = 0 := by
    have h1 := (mul_eq_zero.mp hg0).resolve_left
      (inv_ne_zero (beta_half_pos (n := 2) (by omega)).ne')
    refine Eq.trans (intervalIntegral.integral_congr fun θ _ ↦ ?_) h1
    rw [show ((2 : ℝ) - 4) / 2 = -1 by norm_num, Nat.sub_self, pow_zero, mul_one,
      Real.rpow_neg_one, div_eq_mul_inv]
  have hid : (fun θ : ℝ ↦ 1 - (1 - r ^ 2) * (r ^ 2 - 2 * r * Real.cos θ + 1)⁻¹) =
      fun θ ↦ (2 * r) * ((r - Real.cos θ) / (r ^ 2 - 2 * r * Real.cos θ + 1)) := funext fun θ ↦ by
    have hq := (quad_cos_pos_of_abs_lt_one hr θ).ne'
    have hinv : (r ^ 2 - 2 * r * Real.cos θ + 1)⁻¹ * (r ^ 2 - 2 * r * Real.cos θ + 1) = 1 :=
      inv_mul_cancel₀ hq
    have hdiv : ((r - Real.cos θ) / (r ^ 2 - 2 * r * Real.cos θ + 1)) *
        (r ^ 2 - 2 * r * Real.cos θ + 1) = r - Real.cos θ := div_mul_cancel₀ _ hq
    exact mul_right_cancel₀ hq (by linear_combination -(1 - r ^ 2) * hinv - 2 * r * hdiv)
  have hint_inv : IntervalIntegrable (fun θ : ℝ ↦ (r ^ 2 - 2 * r * Real.cos θ + 1)⁻¹)
      volume 0 Real.pi := Continuous.intervalIntegrable
    (Continuous.inv₀ (by fun_prop) fun θ ↦ (quad_cos_pos_of_abs_lt_one hr θ).ne') _ _
  have hint := congrArg (fun f ↦ ∫ θ in (0 : ℝ)..Real.pi, f θ) hid; dsimp only at hint
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_inv.const_mul (1 - r ^ 2)),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hI0, mul_zero] at hint
  exact eq_div_of_mul_eq (one_sub_sq_ne_zero_of_abs_lt_one hr) (by linarith)

private lemma integral_sin_sq_div_sq_sub_two_mul_cos_add_one {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 / (r ^ 2 - 2 * r * Real.cos θ + 1) = Real.pi / 2 := by
  by_cases hr0 : r = 0
  · subst hr0; simp [integral_sin_sq]
  · have hq_ne : ∀ θ : ℝ, r ^ 2 - 2 * r * Real.cos θ + 1 ≠ 0 :=
      fun θ ↦ (quad_cos_pos_of_abs_lt_one hr θ).ne'
    have hid : (fun θ : ℝ ↦ (4 * r ^ 2) * (Real.sin θ ^ 2 / (r ^ 2 - 2 * r * Real.cos θ + 1))) =
        fun θ ↦ -(1 - r ^ 2) ^ 2 * (r ^ 2 - 2 * r * Real.cos θ + 1)⁻¹ +
          (1 + r ^ 2 + 2 * r * Real.cos θ) := funext fun θ ↦ by
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      have hq := hq_ne θ
      have hinv : (r ^ 2 - 2 * r * Real.cos θ + 1)⁻¹ * (r ^ 2 - 2 * r * Real.cos θ + 1) = 1 :=
        inv_mul_cancel₀ hq
      have hdiv : (Real.sin θ ^ 2 / (r ^ 2 - 2 * r * Real.cos θ + 1)) *
          (r ^ 2 - 2 * r * Real.cos θ + 1) = Real.sin θ ^ 2 := div_mul_cancel₀ _ hq
      exact mul_right_cancel₀ hq
        (by linear_combination 4 * r ^ 2 * hdiv + (1 - r ^ 2) ^ 2 * hinv + 4 * r ^ 2 * hsc)
    have hint_inv : IntervalIntegrable (fun θ : ℝ ↦ (r ^ 2 - 2 * r * Real.cos θ + 1)⁻¹)
        volume 0 Real.pi := Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) hq_ne) _ _
    have hint := congrArg (fun f ↦ ∫ θ in (0 : ℝ)..Real.pi, f θ) hid; dsimp only at hint
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_inv.const_mul (-(1 - r ^ 2) ^ 2))
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_inv_sq_sub_two_mul_cos_add_one hr] at hint
    have hlin_val : ∫ θ in (0 : ℝ)..Real.pi, (1 + r ^ 2 + 2 * r * Real.cos θ) =
        (1 + r ^ 2) * Real.pi := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos]
      simp; ring
    rw [hlin_val] at hint
    have hcalc : -(1 - r ^ 2) ^ 2 * (Real.pi / (1 - r ^ 2)) + (1 + r ^ 2) * Real.pi =
        (4 * r ^ 2) * (Real.pi / 2) := by
      field_simp [one_sub_sq_ne_zero_of_abs_lt_one hr]; ring
    rw [hcalc] at hint; exact mul_left_cancel₀ (by positivity) hint

/-- For `n = 2` and `α = 2`, `sphIntCapG 2 2 r = 0` for all `|r| < 1`. -/
theorem sphIntCapG_two_two_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    sphIntCapG 2 2 r = 0 := by
  let δ : ℝ := (1 - |r|) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hr)
  let F : ℝ → ℝ → ℝ := fun s θ ↦ Real.sin θ ^ 2 / (s ^ 2 - 2 * s * Real.cos θ + 1)
  let F' : ℝ → ℝ → ℝ := fun s θ ↦
    -2 * (s - Real.cos θ) * Real.sin θ ^ 2 / (s ^ 2 - 2 * s * Real.cos θ + 1) ^ 2
  have hI0 : ∫ θ in (0 : ℝ)..Real.pi, F' r θ = 0 :=
    integral_deriv_zero_of_const_on_ball hδ F F' (fun _ ↦ by fun_prop) (by fun_prop)
      (Continuous.intervalIntegrable (Continuous.div (by fun_prop) (by fun_prop)
        fun θ ↦ (quad_cos_pos_of_abs_lt_one hr θ).ne') _ _)
      (fun s hs ↦ integral_sin_sq_div_sq_sub_two_mul_cos_add_one (mem_ball_abs_lt_one hr hs))
      (fun θ s hs ↦ by
        have hq : δ ^ 2 ≤ s ^ 2 - 2 * s * Real.cos θ + 1 := quad_cos_ge_of_mem_ball hr hs θ
        have hq2 : δ ^ 4 ≤ (s ^ 2 - 2 * s * Real.cos θ + 1) ^ 2 := by nlinarith [sq_nonneg δ]
        have hnum : |-2 * (s - Real.cos θ) * Real.sin θ ^ 2| ≤ 2 * (|r| + δ + 1) := by
          rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (sq_nonneg (Real.sin θ))]
          have hle2 : 2 * |s - Real.cos θ| ≤ 2 * (|r| + δ + 1) := by
            linarith [abs_sub s (Real.cos θ), mem_ball_abs_le hs, Real.abs_cos_le_one θ]
          exact (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) (by positivity)).trans
            (by linarith)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le (pow_pos hδ 4) hq2)]
        exact div_le_div₀ (by positivity) hnum (pow_pos hδ 4) hq2)
      (fun θ s hs ↦ ((hasDerivAt_const s (Real.sin θ ^ 2)).div (hasDerivAt_quad_cos s θ)
        (quad_cos_pos_of_abs_lt_one (mem_ball_abs_lt_one hr hs) θ).ne').congr_deriv (by ring))
  have hI_simp : ∫ θ in (0 : ℝ)..Real.pi,
      (r ^ 2 - 2 * r * Real.cos θ + 1) ^ (((2 : ℝ) - 6) / 2) *
        (r - Real.cos θ) * (Real.sin θ) ^ 2 = 0 := by
    have hrew : (fun θ ↦ F' r θ) = fun θ ↦
        (-2 : ℝ) * ((r ^ 2 - 2 * r * Real.cos θ + 1) ^ (((2 : ℝ) - 6) / 2) *
          (r - Real.cos θ) * (Real.sin θ) ^ 2) := funext fun θ ↦ by
      simp only [F', show ((2 : ℝ) - 6) / 2 = (-2 : ℤ) by norm_num, Real.rpow_intCast,
        zpow_neg, zpow_two]; ring
    rw [hrew, intervalIntegral.integral_const_mul] at hI0
    exact (mul_eq_zero.mp hI0).resolve_left (by norm_num)
  rw [sphIntCapG_eq_inv_beta_mul_integral_cos (n := 2) (by omega) 2 r, hI_simp, mul_zero]

private lemma ae_norm_sub_single_sq_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ∀ᵐ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))),
      1 - (y : EuclideanSpace ℝ (Fin n)) 0 ≠ 0 ∧
        ‖(1 : ℝ) • EuclideanSpace.single (0 : Fin n) 1 - (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
          2 * (1 - (y : EuclideanSpace ℝ (Fin n)) 0) := by
  filter_upwards [ae_abs_coord_zero_lt_one hn] with y hy
  exact ⟨sub_ne_zero.mpr (ne_of_lt (abs_lt.mp hy).2).symm,
    by simpa using norm_sub_single_sq_of_abs_eq_one (r := (1 : ℝ)) (by simp) y⟩

/-- Exact value at `α = 2`, `r = 1` for every `n ≥ 2`: `sphIntG n 2 1 = 1 / 2`. -/
theorem sphIntG_two_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : sphIntG n 2 1 = 1 / 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [sphIntG_def]
  have hae : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (1 - (y : EuclideanSpace ℝ (Fin n)) 0) *
          ‖(1 : ℝ) • EuclideanSpace.single (0 : Fin n) 1 -
            (y : EuclideanSpace ℝ (Fin n))‖ ^ ((2 : ℝ) - 4))
      =ᵐ[TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))]
      fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [ae_norm_sub_single_sq_one hn] with y ⟨hne, hsq⟩
    rw [show (2 : ℝ) - 4 = (-2 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, hsq]; field_simp [hne]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Exact value at `α = 2`, `r = 1` for every `n ≥ 2`: `sphIntCapG n 2 1 = 1 / 4`. -/
theorem sphIntCapG_two_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : sphIntCapG n 2 1 = 1 / 4 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [sphIntCapG_def]
  have hae : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖(1 : ℝ) • EuclideanSpace.single (0 : Fin n) 1 -
          (y : EuclideanSpace ℝ (Fin n))‖ ^ ((2 : ℝ) - 6) *
          (1 - (y : EuclideanSpace ℝ (Fin n)) 0) * (1 - ((y : EuclideanSpace ℝ (Fin n)) 0) ^ 2))
      =ᵐ[TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))]
      fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (1 + (y : EuclideanSpace ℝ (Fin n)) 0) / 4 := by
    filter_upwards [ae_norm_sub_single_sq_one hn] with y ⟨hne, hsq⟩
    rw [show (2 : ℝ) - 6 = (-4 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (4 : ℤ) = (2 * 2 : ℕ) by rfl, zpow_natCast, pow_mul, hsq]; field_simp [hne]; ring
  have hmean0 : ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (y : EuclideanSpace ℝ (Fin n)) 0
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) = 0 := by
    have hcomp := integral_comp_negSphereMap
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (y : EuclideanSpace ℝ (Fin n)) 0)
      (by fun_prop)
    have hneg : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ((negSphereMap n y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
          EuclideanSpace ℝ (Fin n)) 0) =
        fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ -((y : EuclideanSpace ℝ (Fin n)) 0) :=
      funext fun y ↦ by change (-(y : EuclideanSpace ℝ (Fin n))).ofLp 0 = _; rw [PiLp.neg_apply]
    have hneg_int : ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (y : EuclideanSpace ℝ (Fin n)) 0
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
        -∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (y : EuclideanSpace ℝ (Fin n)) 0
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
      conv_lhs => rw [← hcomp]
      simp_rw [hneg, integral_neg]
    linarith
  have hint_coord : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (y : EuclideanSpace ℝ (Fin n)) 0)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp
      continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_congr_ae hae]; simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_add (integrable_const _) hint_coord, integral_const,
    probReal_univ, smul_eq_mul, mul_one, hmean0, add_zero]


end Papers.arxiv_2107_11718
