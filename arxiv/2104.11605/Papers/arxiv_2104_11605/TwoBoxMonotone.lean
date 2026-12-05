/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "A new look at the
   Hardy-Littlewood-Pólya inequality of majorization", arXiv:2104.11605 (arXiv:2104.11605v1),
   https://arxiv.org/abs/2104.11605, DOI: https://doi.org/10.1016/j.jmaa.2021.125211. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_11605.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.FourPoint
import TauCeti.Analysis.Convex.Midpoint

/-!
# Second-Order Monotonicity Criteria, `2`-Box Monotonicity, and Benchmark Examples

Multivariate criteria for isotonicity of Gâteaux differentials on `EuclideanSpace ℝ (Fin N)`,
Popoviciu's `2`-box monotonicity, and benchmark examples and counterexamples (smooth strongly
convex mollifier approximation on compact boxes is proved in `TwoBoxApprox.lean`):

1. **Positive orthant and planar independence witnesses**: `posOrthant`, `negTwoGeomMean`, and
   `prodShiftedLinear2`.
2. **Second-order Gâteaux partial derivative criterion**: `gateauxSecondPartial`,
   `isIsotoneDerivOn_iff_gateauxSecondPartial_nonneg`, and
   `isIsotoneDerivOn_iff_mixed_gateauxSecondPartial_nonneg_of_convexOn`.
3. **Open/compact boxes, `2`-box increments, and `C¹` equivalence**: `IsOpenBox`,
   `IsCompactBox`, `twoBoxUpdate`, `twoBoxIncrement`, `IsTwoBoxMonotoneOn`,
   `IsVectorTwoBoxMonotoneOn`, `integral_integral_gateauxSecondPartial_eq_twoBoxIncrement`, and
   `isIsotoneDerivOn_iff_isTwoBoxMonotoneOn`.
4. **Fréchet–Hoeffding copula bounds, equal increments, and log-sum-exp**:
   `minCoord2`, `frechetLower2`, `not_isTwoBoxMonotoneOn_negTwoGeomMean`,
   `convexOn_Icc_iff_increment_mono`, `convexOn_and_isTwoBoxMonotoneOn_comp_inner`, and
   `logSumExp` (bridging to `Finset.logSumExp` from
   `PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`).

## Main declarations

* `posOrthant`, `negTwoGeomMean`, `contDiffOn_negTwoGeomMean`,
  `convexOn_negTwoGeomMean`, `gateauxDeriv_negTwoGeomMean`,
  `not_isIsotoneDerivOn_negTwoGeomMean`, `prodShiftedLinear2`,
  `isIsotoneDerivOn_prodShiftedLinear2`, `not_convexOn_prodShiftedLinear2`
* `gateauxSecondPartial`, `gateauxSecondPartial_eq_fderiv_fderiv`,
  `isIsotoneDerivOn_iff_gateauxSecondPartial_nonneg`,
  `isIsotoneDerivOn_iff_mixed_gateauxSecondPartial_nonneg_of_convexOn`
* `IsOpenBox`, `IsCompactBox`, `isCompactBox_empty`, `isCompactBox_Icc`,
  `twoBoxUpdate`, `twoBoxIncrement`, `IsTwoBoxMonotoneOn`,
  `IsVectorTwoBoxMonotoneOn`,
  `integral_integral_gateauxSecondPartial_eq_twoBoxIncrement`,
  `isIsotoneDerivOn_iff_isTwoBoxMonotoneOn`
* `minCoord2`, `isTwoBoxMonotoneOn_minCoord2`, `not_convexOn_minCoord2`,
  `frechetLower2`, `isTwoBoxMonotoneOn_frechetLower2`,
  `convexOn_frechetLower2`, `not_isTwoBoxMonotoneOn_negTwoGeomMean`,
  `convexOn_Icc_iff_increment_mono`,
  `convexOn_and_isTwoBoxMonotoneOn_comp_inner`, `logSumExp`,
  `contDiff_logSumExp`, `convexOn_logSumExp`,
  `twoBoxIncrement_logSumExp_unit_eq`, `twoBoxIncrement_logSumExp_unit_neg`,
  `not_isTwoBoxMonotoneOn_logSumExp`, `not_isIsotoneDerivOn_logSumExp`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, Section 2 and
Section 3):

* `\label{rem4}` (`main.tex:474–511`): `posOrthant`, `negTwoGeomMean`,
  `contDiffOn_negTwoGeomMean`, `convexOn_negTwoGeomMean`,
  `gateauxDeriv_negTwoGeomMean`, `not_isIsotoneDerivOn_negTwoGeomMean`,
  `prodShiftedLinear2`, `differentiable_prodShiftedLinear2`,
  `isIsotoneDerivOn_prodShiftedLinear2`, `not_convexOn_prodShiftedLinear2`.
* `\label{lemconsamann}` (`main.tex:516–526`): `gateauxSecondPartial`,
  `isIsotoneDerivOn_iff_gateauxSecondPartial_nonneg`,
  `isIsotoneDerivOn_iff_mixed_gateauxSecondPartial_nonneg_of_convexOn`.
* `\label{def2boxmon}` (`main.tex:546–565`), `C²` integral identity (`main.tex:570–579`), and
  `\label{lem2box}` (`main.tex:584–630`): `IsOpenBox`, `IsCompactBox`,
  `isCompactBox_empty`, `isCompactBox_Icc`, `twoBoxUpdate`, `twoBoxIncrement`,
  `IsTwoBoxMonotoneOn`, `IsVectorTwoBoxMonotoneOn`,
  `integral_integral_gateauxSecondPartial_eq_twoBoxIncrement`,
  `isIsotoneDerivOn_iff_isTwoBoxMonotoneOn`.
* Copula bounds, equal increments, and LSE (`main.tex:632–670`): `minCoord2`,
  `isTwoBoxMonotoneOn_minCoord2`, `not_convexOn_minCoord2`,
  `frechetLower2`, `isTwoBoxMonotoneOn_frechetLower2`,
  `convexOn_frechetLower2`, `not_isTwoBoxMonotoneOn_negTwoGeomMean`,
  `convexOn_Icc_iff_increment_mono`,
  `convexOn_and_isTwoBoxMonotoneOn_comp_inner`, `logSumExp`,
  `contDiff_logSumExp`, `convexOn_logSumExp`,
  `twoBoxIncrement_logSumExp_unit_eq`, `twoBoxIncrement_logSumExp_unit_neg`,
  `not_isTwoBoxMonotoneOn_logSumExp`, `not_isIsotoneDerivOn_logSumExp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11605

open Filter Finset Function MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace

/-! ### 1. Positive orthant and planar independence witnesses -/

/-- The open positive orthant `(0, ∞)^N` in `EuclideanSpace ℝ (Fin N)`. -/
def posOrthant (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) := {x | ∀ k : Fin N, 0 < x k}

theorem posOrthant_def (N : ℕ) : posOrthant N = {x | ∀ k : Fin N, 0 < x k} := by rw [posOrthant]

@[simp, grind =]
theorem mem_posOrthant_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ posOrthant N ↔ ∀ k : Fin N, 0 < x k := by rw [posOrthant_def]; rfl

/-- `posOrthant N` is an open subset of `EuclideanSpace ℝ (Fin N)`. -/
theorem isOpen_posOrthant (N : ℕ) : IsOpen (posOrthant N) := by
  rw [show posOrthant N = ⋂ k : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) k) ⁻¹' Ioi (0 : ℝ) by
    ext x; simp]
  exact isOpen_iInter_of_finite fun k ↦
    isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) k).continuous

/-- `posOrthant N` is a convex subset of `EuclideanSpace ℝ (Fin N)`. -/
theorem convex_posOrthant (N : ℕ) : Convex ℝ (posOrthant N) := by
  intro x hx y hy a b ha hb hab
  rw [mem_posOrthant_iff] at hx hy ⊢
  intro k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using hy k
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx k)) (mul_nonneg hb (hy k).le)

/-- `posOrthant N` is nonempty for every dimension `N`. -/
theorem posOrthant_nonempty (N : ℕ) : (posOrthant N).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), by rw [mem_posOrthant_iff]; exact fun _ ↦ zero_lt_one⟩

/-- The planar function `Φ(x₀, x₁) = -2 √(x₀ x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def negTwoGeomMean (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * Real.sqrt (x 0 * x 1)

theorem negTwoGeomMean_def (x : EuclideanSpace ℝ (Fin 2)) :
    negTwoGeomMean x = -2 * Real.sqrt (x 0 * x 1) := by rw [negTwoGeomMean]

@[simp, grind =]
theorem negTwoGeomMean_apply (x : EuclideanSpace ℝ (Fin 2)) :
    negTwoGeomMean x = -2 * Real.sqrt (x 0 * x 1) := negTwoGeomMean_def x

/-- `negTwoGeomMean` is infinitely differentiable (`C^∞`) on `(0, ∞)²`. -/
theorem contDiffOn_negTwoGeomMean : ContDiffOn ℝ ∞ negTwoGeomMean (posOrthant 2) := by
  intro x hx; rw [mem_posOrthant_iff] at hx
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt (x := x) (n := ∞)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt (x := x) (n := ∞)
  have hcd : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * Real.sqrt (z 0 * z 1)) x :=
    contDiffAt_const.mul ((h0.mul h1).sqrt (mul_pos (hx 0) (hx 1)).ne')
  exact (hcd.congr_of_eventuallyEq (Eventually.of_forall negTwoGeomMean_def)).contDiffWithinAt

/-- `negTwoGeomMean` is twice continuously differentiable (`C²`) on `(0, ∞)²`. -/
theorem contDiffOn_two_negTwoGeomMean : ContDiffOn ℝ 2 negTwoGeomMean (posOrthant 2) :=
  contDiffOn_negTwoGeomMean.of_le (by simp)

/-- `negTwoGeomMean` is convex on `(0, ∞)²`. -/
theorem convexOn_negTwoGeomMean : ConvexOn ℝ (posOrthant 2) negTwoGeomMean := by
  refine ⟨convex_posOrthant 2, fun x hx y hy a b ha hb _ ↦ ?_⟩
  rw [mem_posOrthant_iff] at hx hy
  simp only [negTwoGeomMean_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hx0 : 0 ≤ x 0 := (hx 0).le; have hx1 : 0 ≤ x 1 := (hx 1).le
  have hy0 : 0 ≤ y 0 := (hy 0).le; have hy1 : 0 ≤ y 1 := (hy 1).le
  have hsq : (a * Real.sqrt (x 0 * x 1) + b * Real.sqrt (y 0 * y 1)) ^ 2 ≤
      (a * x 0 + b * y 0) * (a * x 1 + b * y 1) := by
    rw [Real.sqrt_mul hx0, Real.sqrt_mul hy0]
    let u0 := Real.sqrt (x 0); let u1 := Real.sqrt (x 1)
    let v0 := Real.sqrt (y 0); let v1 := Real.sqrt (y 1)
    have h1 : (a * (u0 ^ 2) + b * (v0 ^ 2)) * (a * (u1 ^ 2) + b * (v1 ^ 2)) -
        (a * (u0 * u1) + b * (v0 * v1)) ^ 2 = a * b * (u0 * v1 - v0 * u1) ^ 2 := by ring
    rw [show u0 ^ 2 = x 0 from Real.sq_sqrt hx0, show u1 ^ 2 = x 1 from Real.sq_sqrt hx1,
      show v0 ^ 2 = y 0 from Real.sq_sqrt hy0, show v1 ^ 2 = y 1 from Real.sq_sqrt hy1] at h1
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u0 * v1 - v0 * u1))]
  linarith [Real.le_sqrt_of_sq_le hsq]

private lemma hasFDerivAt_negTwoGeomMean {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2) :
    HasFDerivAt negTwoGeomMean
      (-(Real.sqrt (x 1) / Real.sqrt (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0 -
        (Real.sqrt (x 0) / Real.sqrt (x 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  rw [mem_posOrthant_iff] at hx
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hpos0 : 0 < x 0 := hx 0; have hpos1 : 0 < x 1 := hx 1
  have hsqrt := (Real.hasDerivAt_sqrt (mul_pos hpos0 hpos1).ne').comp_hasFDerivAt x (hp0.mul hp1)
  refine ((hsqrt.const_mul (-2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (negTwoGeomMean_def z).symm)).congr_fderiv ?_
  ext v; simp only [smul_apply, add_apply, sub_apply, PiLp.proj_apply, smul_eq_mul]
  change -2 * (1 / (2 * Real.sqrt (x 0 * x 1)) * (x 0 * v 1 + x 1 * v 0)) =
    (-(Real.sqrt (x 1) / Real.sqrt (x 0)) * v 0) - (Real.sqrt (x 0) / Real.sqrt (x 1) * v 1)
  have hs0 : Real.sqrt (x 0) ≠ 0 := (Real.sqrt_pos.mpr hpos0).ne'
  have hs1 : Real.sqrt (x 1) ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
  rw [Real.sqrt_mul hpos0.le]
  calc -2 * (1 / (2 * (Real.sqrt (x 0) * Real.sqrt (x 1))) * (x 0 * v 1 + x 1 * v 0))
      = -(Real.sqrt (x 0) ^ 2 * v 1 + Real.sqrt (x 1) ^ 2 * v 0) /
          (Real.sqrt (x 0) * Real.sqrt (x 1)) := by
          rw [Real.sq_sqrt hpos0.le, Real.sq_sqrt hpos1.le]; ring
    _ = -(Real.sqrt (x 1) / Real.sqrt (x 0)) * v 0 - Real.sqrt (x 0) / Real.sqrt (x 1) * v 1 := by
          field_simp; ring

/-- Explicit Gâteaux differential formula for `negTwoGeomMean` on `(0, ∞)²`. -/
theorem gateauxDeriv_negTwoGeomMean {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    _root_.gateauxDeriv ℝ negTwoGeomMean x v =
      -(Real.sqrt (x 1) / Real.sqrt (x 0) * v 0 + Real.sqrt (x 0) / Real.sqrt (x 1) * v 1) := by
  rw [(hasFDerivAt_negTwoGeomMean hx).hasGateauxDerivAt.gateauxDeriv]
  simp only [sub_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

/-- `negTwoGeomMean` on `(0, ∞)²` does not have an isotone differential. -/
theorem not_isIsotoneDerivOn_negTwoGeomMean :
    ¬ IsIsotoneDerivOn negTwoGeomMean (posOrthant 2) := by
  intro hiso
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hp : p ∈ posOrthant 2 := by rw [mem_posOrthant_iff]; intro k; fin_cases k <;> simp [p]
  have hq : q ∈ posOrthant 2 := by rw [mem_posOrthant_iff]; intro k; fin_cases k <;> simp [q]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hle := operatorConeLe_def _ _ |>.mp
    (isIsotoneDerivOn_def _ _ |>.mp hiso hp hq (fun k ↦ by fin_cases k <;> simp [p, q]))
    (v := e1) (fun k ↦ by fin_cases k <;> simp [e1])
  rw [gateauxDeriv_negTwoGeomMean hp e1, gateauxDeriv_negTwoGeomMean hq e1] at hle
  simp only [p, q, e1, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one, div_one,
    mul_zero, mul_one, zero_add, neg_le_neg_iff] at hle
  exact (not_le_of_gt (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two))
    hle

/-- The quadratic bilinear shift `H(x₀, x₁) = (2 x₀ - 1)(2 x₁ - 1)` on `ℝ²`. -/
def prodShiftedLinear2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (2 * x 0 - 1) * (2 * x 1 - 1)

theorem prodShiftedLinear2_def (x : EuclideanSpace ℝ (Fin 2)) :
    prodShiftedLinear2 x = (2 * x 0 - 1) * (2 * x 1 - 1) := by rw [prodShiftedLinear2]

@[simp, grind =]
theorem prodShiftedLinear2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    prodShiftedLinear2 x = (2 * x 0 - 1) * (2 * x 1 - 1) := prodShiftedLinear2_def x

/-- `prodShiftedLinear2` is infinitely differentiable (`C^∞`) on `ℝ²`. -/
theorem contDiff_prodShiftedLinear2 : ContDiff ℝ ∞ prodShiftedLinear2 := by
  rw [funext prodShiftedLinear2_def]
  exact ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
    contDiff_const).mul
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub contDiff_const)

/-- `prodShiftedLinear2` is Fréchet differentiable on `ℝ²`. -/
theorem differentiable_prodShiftedLinear2 : Differentiable ℝ prodShiftedLinear2 :=
  contDiff_prodShiftedLinear2.differentiable (by simp)

private lemma hasFDerivAt_prodShiftedLinear2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt prodShiftedLinear2
      ((2 * (2 * x 1 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * (2 * x 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  have hp0 :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul 2).sub_const 1
  have hp1 :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul 2).sub_const 1
  refine ((hp0.mul hp1).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (prodShiftedLinear2_def z).symm)).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

/-- `prodShiftedLinear2` has an isotone Gâteaux differential on all of `ℝ²`. -/
theorem isIsotoneDerivOn_prodShiftedLinear2 : IsIsotoneDerivOn prodShiftedLinear2 univ := by
  refine isIsotoneDerivOn_def _ _ |>.mpr fun x _ y _ hxy ↦
    operatorConeLe_def _ _ |>.mpr fun v hv ↦ ?_
  rw [(hasFDerivAt_prodShiftedLinear2 x).hasGateauxDerivAt.gateauxDeriv,
    (hasFDerivAt_prodShiftedLinear2 y).hasGateauxDerivAt.gateauxDeriv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  have hx0 : x 0 ≤ y 0 := hxy 0; have hx1 : x 1 ≤ y 1 := hxy 1
  have hv0 : 0 ≤ v 0 := hv 0; have hv1 : 0 ≤ v 1 := hv 1
  nlinarith

/-- `prodShiftedLinear2` is not convex on `ℝ²`. -/
theorem not_convexOn_prodShiftedLinear2 : ¬ ConvexOn ℝ univ prodShiftedLinear2 := by
  intro hconv
  have hmid := hconv.2 (mem_univ (WithLp.toLp 2 ![1, 0])) (mem_univ (WithLp.toLp 2 ![0, 1]))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [prodShiftedLinear2_apply, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul] at hmid
  norm_num at hmid

/-! ### 2. Second-order Gâteaux partial derivative criterion -/

/-- Second-order Gâteaux partial derivative `∂²Φ / (∂x_i ∂x_j)` at `x`. -/
noncomputable def gateauxSecondPartial {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (i j : Fin N) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  _root_.gateauxDeriv ℝ (fun z ↦ _root_.gateauxDeriv ℝ Φ z (EuclideanSpace.single j 1)) x
    (EuclideanSpace.single i 1)

theorem gateauxSecondPartial_def {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (i j : Fin N) (x : EuclideanSpace ℝ (Fin N)) :
    gateauxSecondPartial Φ i j x =
      _root_.gateauxDeriv ℝ (fun z ↦ _root_.gateauxDeriv ℝ Φ z (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := by rw [gateauxSecondPartial]

private lemma euclidean_eq_sum_single {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    v = ∑ j : Fin N, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  change v k = EuclideanSpace.proj (𝕜 := ℝ) k (∑ j : Fin N, v j • EuclideanSpace.single j (1 : ℝ))
  rw [map_sum]
  have hterm : ∀ j : Fin N, EuclideanSpace.proj (𝕜 := ℝ) k
      (v j • EuclideanSpace.single j (1 : ℝ)) = if k = j then v j else 0 := fun j ↦ by
    simp only [PiLp.proj_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hterm]; simp

private lemma single_one_nonneg {N : ℕ} (j : Fin N) :
    0 ≤ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin N)) := by
  intro k; change (0 : ℝ) ≤ (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin N)) k
  rw [PiLp.single_apply]; split_ifs <;> norm_num

private lemma operatorConeLe_iff_forall_single {N : ℕ}
    {L₁ L₂ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ} :
    OperatorConeLe L₁ L₂ ↔
      ∀ j : Fin N, L₁ (EuclideanSpace.single j 1) ≤ L₂ (EuclideanSpace.single j 1) := by
  rw [operatorConeLe_def]
  refine ⟨fun h j ↦ h (single_one_nonneg j), fun h v hv ↦ ?_⟩
  rw [euclidean_eq_sum_single v, map_sum, map_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h j) (hv j)

private lemma isIsotoneDerivOn_iff_forall_coord_monotoneOn {N : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsIsotoneDerivOn Φ C ↔
      ∀ j : Fin N,
        MonotoneOn (fun z ↦ _root_.gateauxDeriv ℝ Φ z (EuclideanSpace.single j 1)) C := by
  rw [isIsotoneDerivOn_def]; simp only [operatorConeLe_iff_forall_single]
  exact ⟨fun h j x hx y hy hxy ↦ h hx hy hxy j, fun h x hx y hy hxy j ↦ h j hx hy hxy⟩

private lemma hasGateauxDerivAt_coord_gateauxDeriv {N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (h : _root_.GateauxDifferentiableAt ℝ (_root_.gateauxDeriv ℝ Φ) x) (j : Fin N) :
    _root_.HasGateauxDerivAt (fun z ↦ _root_.gateauxDeriv ℝ Φ z (EuclideanSpace.single j 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (_root_.gateauxDeriv ℝ (_root_.gateauxDeriv ℝ Φ) x)) x := by
  refine _root_.hasGateauxDerivAt_iff.mpr fun v ↦ ?_
  let ev := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))
  have hv : HasDerivAt (fun t : ℝ ↦ _root_.gateauxDeriv ℝ Φ (x + t • v))
      (_root_.gateauxDeriv ℝ (_root_.gateauxDeriv ℝ Φ) x v) 0 :=
    _root_.hasGateauxDerivAt_iff.mp h.hasGateauxDerivAt v
  exact ev.hasFDerivAt.comp_hasDerivAt 0 hv

private lemma gateauxSecondPartial_eq_iterated {N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (h : _root_.GateauxDifferentiableAt ℝ (_root_.gateauxDeriv ℝ Φ) x) (i j : Fin N) :
    gateauxSecondPartial Φ i j x =
      _root_.gateauxDeriv ℝ (_root_.gateauxDeriv ℝ Φ) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [gateauxSecondPartial_def, (hasGateauxDerivAt_coord_gateauxDeriv h j).gateauxDeriv]; rfl

/-- Agreement of `gateauxSecondPartial` with the second Fréchet derivative at `(e_i, e_j)`. -/
theorem gateauxSecondPartial_eq_fderiv_fderiv {N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (h₁ : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ Φ z) (h₂ : DifferentiableAt ℝ (fderiv ℝ Φ) x)
    (i j : Fin N) :
    gateauxSecondPartial Φ i j x =
      fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hF : HasFDerivAt (_root_.gateauxDeriv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) x) x :=
    h₂.hasFDerivAt.congr_of_eventuallyEq (h₁.mono fun _ hz ↦ hz.gateauxDeriv_eq_fderiv)
  have hFG := hF.hasGateauxDerivAt
  rw [gateauxSecondPartial_eq_iterated hFG.gateauxDifferentiableAt, hFG.gateauxDeriv]

/-- Symmetry of second-order Gâteaux partial derivatives at any `C²` point. -/
theorem gateauxSecondPartial_symm_of_contDiffAt {N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hΦ : ContDiffAt ℝ 2 Φ x) (i j : Fin N) :
    gateauxSecondPartial Φ i j x = gateauxSecondPartial Φ j i x := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hΦ.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hu_nhds with ⟨v, hvu, hv_open, hxv⟩
  have h₁ : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ Φ z := by
    filter_upwards [hv_open.mem_nhds hxv] with z hz
    exact ((hu_cd.mono hvu z hz).contDiffAt (hv_open.mem_nhds hz)).differentiableAt two_ne_zero
  have h₂ : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [gateauxSecondPartial_eq_fderiv_fderiv h₁ h₂ i j,
    gateauxSecondPartial_eq_fderiv_fderiv h₁ h₂ j i]
  exact hΦ.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma hasDerivAt_line_of_hasLineDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {a v : E} {t d : ℝ}
    (h : HasLineDerivAt ℝ g d (a + t • v) v) : HasDerivAt (fun s : ℝ ↦ g (a + s • v)) d t := by
  have h0 : HasDerivAt (fun u : ℝ ↦ g ((a + t • v) + u • v)) d 0 := h
  have hcomp := HasDerivAt.comp_of_eq t h0 ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  rw [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only; congr 1; rw [sub_smul]; abel

private lemma nonneg_of_hasLineDerivAt_mono_ray {N : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin N))} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hC_open : IsOpen C) {x v : EuclideanSpace ℝ (Fin N)} (hx : x ∈ C) {d : ℝ}
    (hline : HasLineDerivAt ℝ g d x v)
    (hmono : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ C → g x ≤ g (x + t • v)) : 0 ≤ d := by
  have hcont_ray : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ C :=
    hcont_ray.continuousAt.preimage_mem_nhds (by simpa using hC_open.mem_nhds hx)
  refine ge_of_tendsto hline.tendsto_slope_zero_right ?_
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin, hmono] with t htC (ht0 : 0 < t) hm
  exact smul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr (hm htC))

/-- **Second-order partial derivative criterion for isotone differentials**. -/
theorem isIsotoneDerivOn_iff_gateauxSecondPartial_nonneg {N : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hdiff₂ : GateauxDifferentiableOn (_root_.gateauxDeriv ℝ Φ) C) :
    IsIsotoneDerivOn Φ C ↔ ∀ i j : Fin N, ∀ x ∈ C, 0 ≤ gateauxSecondPartial Φ i j x := by
  rw [isIsotoneDerivOn_iff_forall_coord_monotoneOn]
  refine ⟨fun hmono i j x hx ↦ ?_, fun hpos j x hx y hy hxy ↦ ?_⟩
  · have hg := hasGateauxDerivAt_coord_gateauxDeriv
      (gateauxDifferentiableOn_def _ C |>.mp hdiff₂ x hx) j
    have hline :
        HasLineDerivAt ℝ (fun z ↦ _root_.gateauxDeriv ℝ Φ z (EuclideanSpace.single j 1))
          (gateauxSecondPartial Φ i j x) x (EuclideanSpace.single i 1) := by
      rw [gateauxSecondPartial_def, hg.gateauxDeriv]
      exact _root_.hasGateauxDerivAt_iff.mp hg _
    refine nonneg_of_hasLineDerivAt_mono_ray hC_open hx hline ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t) htC
    exact hmono j hx htC (le_add_of_nonneg_right (smul_nonneg ht0.le (single_one_nonneg i)))
  · let φ : ℝ → ℝ :=
      fun t ↦ _root_.gateauxDeriv ℝ Φ (x + t • (y - x)) (EuclideanSpace.single j 1)
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ C := fun t ht ↦ by
      rw [show x + t • (y - x) = (1 - t) • x + t • y by rw [sub_smul, one_smul, smul_sub]; abel]
      exact hC_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ
        (∑ i : Fin N, (y i - x i) * gateauxSecondPartial Φ i j (x + t • (y - x))) t := by
      intro t ht; set z := x + t • (y - x)
      have hda := gateauxDifferentiableOn_def _ C |>.mp hdiff₂ z (hseg t ht)
      have hg := hasGateauxDerivAt_coord_gateauxDeriv hda j
      have hline := _root_.hasGateauxDerivAt_iff.mp hg (y - x)
      have hval : ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (_root_.gateauxDeriv ℝ (_root_.gateauxDeriv ℝ Φ) z)) (y - x) =
          ∑ i : Fin N, (y i - x i) * gateauxSecondPartial Φ i j z := by
        conv_lhs => rw [euclidean_eq_sum_single (y - x), map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, PiLp.sub_apply, smul_eq_mul, gateauxSecondPartial_eq_iterated hda i j]; rfl
      rw [hval] at hline; exact hasDerivAt_line_of_hasLineDerivAt hline
    have hmono_φ := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hφ_deriv t ht').deriv]
        exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (sub_nonneg.mpr (hxy i)) (hpos i j _ (hseg t ht'))
    simpa [φ] using hmono_φ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_le_one

/-- **Mixed-partial criterion for convex twice Gâteaux differentiable functions**. -/
theorem isIsotoneDerivOn_iff_mixed_gateauxSecondPartial_nonneg_of_convexOn {N : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hC_open : IsOpen C) (hconv : ConvexOn ℝ C Φ)
    (hdiff₁ : GateauxDifferentiableOn Φ C)
    (hdiff₂ : GateauxDifferentiableOn (_root_.gateauxDeriv ℝ Φ) C) :
    IsIsotoneDerivOn Φ C ↔
      ∀ i j : Fin N, i ≠ j → ∀ x ∈ C, 0 ≤ gateauxSecondPartial Φ i j x := by
  rw [isIsotoneDerivOn_iff_gateauxSecondPartial_nonneg hC_open hconv.1 hdiff₂]
  refine ⟨fun h i j _ x hx ↦ h i j x hx, fun hmixed i j x hx ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    let e_i : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i 1
    let S : Set ℝ := {t : ℝ | x + t • e_i ∈ C}
    have hlin : ∀ a b t₁ t₂ : ℝ, a + b = 1 →
        x + (a • t₁ + b • t₂) • e_i = a • (x + t₁ • e_i) + b • (x + t₂ • e_i) :=
      fun a b t₁ t₂ h ↦ by
        rw [smul_eq_mul, smul_eq_mul, add_smul, mul_smul, mul_smul, smul_add, smul_add]
        conv_lhs => rw [(Convex.combo_self h x).symm]
        abel
    have hf_conv : ConvexOn ℝ S (fun t ↦ Φ (x + t • e_i)) :=
      ⟨fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
        change x + (a • t₁ + b • t₂) • e_i ∈ C
        rw [hlin a b t₁ t₂ hab]; exact hconv.1 ht₁ ht₂ ha hb hab,
       fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
        change Φ (x + (a • t₁ + b • t₂) • e_i) ≤ _
        rw [hlin a b t₁ t₂ hab]; exact hconv.2 ht₁ ht₂ ha hb hab⟩
    have hf_deriv : ∀ t ∈ S, HasDerivAt (fun s ↦ Φ (x + s • e_i))
        (_root_.gateauxDeriv ℝ Φ (x + t • e_i) e_i) t := fun t ht ↦
      hasDerivAt_line_of_hasLineDerivAt (_root_.hasGateauxDerivAt_iff.mp
        (gateauxDifferentiableOn_def Φ C |>.mp hdiff₁ (x + t • e_i) ht).hasGateauxDerivAt e_i)
    have hmono_df := hf_conv.monotoneOn_deriv fun t ht ↦ (hf_deriv t ht).differentiableAt
    have hg := hasGateauxDerivAt_coord_gateauxDeriv
      (gateauxDifferentiableOn_def _ C |>.mp hdiff₂ x hx) i
    have hline : HasLineDerivAt ℝ (fun z ↦ _root_.gateauxDeriv ℝ Φ z e_i)
        (gateauxSecondPartial Φ i i x) x e_i := by
      rw [gateauxSecondPartial_def, hg.gateauxDeriv]
      exact _root_.hasGateauxDerivAt_iff.mp hg e_i
    refine nonneg_of_hasLineDerivAt_mono_ray hC_open hx hline ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t) htC
    have h0S : (0 : ℝ) ∈ S := by simpa [S] using hx
    have hle := hmono_df h0S htC ht0.le
    rwa [(hf_deriv 0 h0S).deriv, (hf_deriv t htC).deriv, zero_smul, add_zero] at hle
  · exact hmixed i j hij x hx

/-! ### 3. Open and compact boxes, `2`-box monotonicity, `C²` integral identity, and `C¹` lemma -/

/-- An **open box** in `EuclideanSpace ℝ (Fin N)` is either `∅` or a Cartesian product `∏ k, I k`
of open convex subsets of `ℝ`. -/
def IsOpenBox {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  C = ∅ ∨ ∃ I : Fin N → Set ℝ, (∀ k, IsOpen (I k) ∧ Convex ℝ (I k)) ∧ C = {x | ∀ k, x k ∈ I k}

theorem isOpenBox_def {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin N))) :
    IsOpenBox C ↔ C = ∅ ∨
      ∃ I : Fin N → Set ℝ, (∀ k, IsOpen (I k) ∧ Convex ℝ (I k)) ∧ C = {x | ∀ k, x k ∈ I k} := by
  rw [IsOpenBox]

@[simp, grind =]
theorem isOpenBox_iff {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))} :
    IsOpenBox C ↔ C = ∅ ∨
      ∃ I : Fin N → Set ℝ, (∀ k, IsOpen (I k) ∧ Convex ℝ (I k)) ∧ C = {x | ∀ k, x k ∈ I k} :=
  isOpenBox_def C

/-- Every open box in `EuclideanSpace ℝ (Fin N)` is open. -/
theorem IsOpenBox.isOpen {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))} (hC : IsOpenBox C) :
    IsOpen C := by
  rcases isOpenBox_def C |>.mp hC with rfl | ⟨I, hI, rfl⟩
  · exact isOpen_empty
  · rw [show {x : EuclideanSpace ℝ (Fin N) | ∀ k, x k ∈ I k} =
        ⋂ k : Fin N, (EuclideanSpace.proj (𝕜 := ℝ) k) ⁻¹' (I k) by ext x; simp]
    exact isOpen_iInter_of_finite fun k ↦
      (hI k).1.preimage (EuclideanSpace.proj (𝕜 := ℝ) k).continuous

/-- Every open box in `EuclideanSpace ℝ (Fin N)` is convex. -/
theorem IsOpenBox.convex {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))} (hC : IsOpenBox C) :
    Convex ℝ C := by
  rcases isOpenBox_def C |>.mp hC with rfl | ⟨I, hI, rfl⟩
  · exact convex_empty
  · exact fun _ hx _ hy _ _ ha hb hab k ↦ (hI k).2 (hx k) (hy k) ha hb hab

/-- The empty set is an open box. -/
theorem isOpenBox_empty (N : ℕ) : IsOpenBox (∅ : Set (EuclideanSpace ℝ (Fin N))) :=
  isOpenBox_def _ |>.mpr (Or.inl rfl)

/-- The whole space `Set.univ` is an open box. -/
theorem isOpenBox_univ (N : ℕ) : IsOpenBox (univ : Set (EuclideanSpace ℝ (Fin N))) :=
  isOpenBox_def _ |>.mpr (Or.inr ⟨fun _ ↦ univ, fun _ ↦ ⟨isOpen_univ, convex_univ⟩, by ext; simp⟩)

/-- The positive orthant `posOrthant N = (0, ∞)^N` is an open box. -/
theorem isOpenBox_posOrthant (N : ℕ) : IsOpenBox (posOrthant N) :=
  isOpenBox_def _ |>.mpr
    (Or.inr ⟨fun _ ↦ Ioi 0, fun _ ↦ ⟨isOpen_Ioi, convex_Ioi 0⟩, posOrthant_def N⟩)

/-- Any bounded open coordinate box `∏ k, (a k, b k)` is an open box. -/
theorem isOpenBox_Ioo {N : ℕ} (a b : Fin N → ℝ) :
    IsOpenBox {x : EuclideanSpace ℝ (Fin N) | ∀ k, x k ∈ Ioo (a k) (b k)} :=
  isOpenBox_def _ |>.mpr
    (Or.inr ⟨fun k ↦ Ioo (a k) (b k), fun k ↦ ⟨isOpen_Ioo, convex_Ioo (a k) (b k)⟩, rfl⟩)

/-- A **compact box** in `EuclideanSpace ℝ (Fin N)` is either `∅` or a nonempty closed
coordinate box `∏ k, [a k, b k]` with `a k ≤ b k` for every `k`. -/
def IsCompactBox {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  K = ∅ ∨ ∃ a b : Fin N → ℝ, (∀ k, a k ≤ b k) ∧ K = {x | ∀ k, x k ∈ Set.Icc (a k) (b k)}

theorem isCompactBox_def {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N))) :
    IsCompactBox K ↔
      K = ∅ ∨ ∃ a b : Fin N → ℝ, (∀ k, a k ≤ b k) ∧ K = {x | ∀ k, x k ∈ Set.Icc (a k) (b k)} := by
  rw [IsCompactBox]

@[simp, grind =]
theorem isCompactBox_iff {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} :
    IsCompactBox K ↔
      K = ∅ ∨ ∃ a b : Fin N → ℝ, (∀ k, a k ≤ b k) ∧ K = {x | ∀ k, x k ∈ Set.Icc (a k) (b k)} :=
  isCompactBox_def K

/-- The empty set is a compact box. -/
theorem isCompactBox_empty (N : ℕ) : IsCompactBox (∅ : Set (EuclideanSpace ℝ (Fin N))) :=
  isCompactBox_def _ |>.mpr (Or.inl rfl)

/-- Any closed coordinate box `∏ k, [a k, b k]` with `a k ≤ b k` is a compact box. -/
theorem isCompactBox_Icc {N : ℕ} {a b : Fin N → ℝ} (hab : ∀ k, a k ≤ b k) :
    IsCompactBox {x : EuclideanSpace ℝ (Fin N) | ∀ k, x k ∈ Set.Icc (a k) (b k)} :=
  isCompactBox_def _ |>.mpr (Or.inr ⟨a, b, hab, rfl⟩)

private lemma isCompact_Icc_box {N : ℕ} (a b : Fin N → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin N) | ∀ k, x k ∈ Set.Icc (a k) (b k)} := by
  rw [show {x : EuclideanSpace ℝ (Fin N) | ∀ k, x k ∈ Set.Icc (a k) (b k)} =
      (EuclideanSpace.equiv (Fin N) ℝ).symm '' Set.pi univ (fun k : Fin N ↦ Set.Icc (a k) (b k)) by
    ext x; refine ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin N) ℝ x, fun k _ ↦ hx k,
      (EuclideanSpace.equiv (Fin N) ℝ).symm_apply_apply x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ k; exact hy k (mem_univ k)]
  exact (isCompact_univ_pi fun k ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous

/-- Every compact box in `EuclideanSpace ℝ (Fin N)` is compact. -/
theorem IsCompactBox.isCompact {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompactBox K) : IsCompact K := by
  rcases isCompactBox_def K |>.mp hK with rfl | ⟨a, b, _, rfl⟩
  · exact isCompact_empty
  · exact isCompact_Icc_box a b

/-- Every compact box in `EuclideanSpace ℝ (Fin N)` is convex. -/
theorem IsCompactBox.convex {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompactBox K) : Convex ℝ K := by
  rcases isCompactBox_def K |>.mp hK with rfl | ⟨a, b, _, rfl⟩
  · exact convex_empty
  · exact fun _ hx _ hy _ _ hc hd hcd k ↦ convex_Icc (a k) (b k) (hx k) (hy k) hc hd hcd

/-- Every finite subset of an open box `C` is contained in a compact box `K ⊆ C`. -/
theorem IsOpenBox.exists_isCompactBox_subset {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    (hC : IsOpenBox C) {s : Finset (EuclideanSpace ℝ (Fin N))}
    (hs : (s : Set (EuclideanSpace ℝ (Fin N))) ⊆ C) :
    ∃ K : Set (EuclideanSpace ℝ (Fin N)),
      IsCompactBox K ∧ (s : Set (EuclideanSpace ℝ (Fin N))) ⊆ K ∧ K ⊆ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · exact ⟨∅, isCompactBox_def _ |>.mpr (Or.inl rfl), by simp, empty_subset C⟩
  · rcases isOpenBox_def C |>.mp hC with rfl | ⟨I, hI, rfl⟩
    · obtain ⟨x₀, hx₀⟩ := hs_ne; exact False.elim (hs hx₀)
    · have hne : s.Nonempty := hs_ne
      obtain ⟨x₀, hx₀⟩ := hs_ne
      let a : Fin N → ℝ := fun k ↦ s.inf' hne (fun x ↦ x k)
      let b : Fin N → ℝ := fun k ↦ s.sup' hne (fun x ↦ x k)
      have hab : ∀ k : Fin N, a k ≤ b k := fun k ↦
        (Finset.inf'_le (fun z ↦ z k) hx₀).trans (Finset.le_sup' (fun z ↦ z k) hx₀)
      refine ⟨{x | ∀ k, x k ∈ Set.Icc (a k) (b k)},
        isCompactBox_def _ |>.mpr (Or.inr ⟨a, b, hab, rfl⟩),
        fun x hx k ↦ ⟨Finset.inf'_le (fun z ↦ z k) hx, Finset.le_sup' (fun z ↦ z k) hx⟩,
        fun x hx k ↦ ?_⟩
      obtain ⟨u, hu_mem, hu_eq⟩ := s.exists_mem_eq_inf' hne (fun z ↦ z k)
      obtain ⟨v, hv_mem, hv_eq⟩ := s.exists_mem_eq_sup' hne (fun z ↦ z k)
      exact (hI k).2.ordConnected.out (by dsimp only [a]; rw [hu_eq]; exact hs hu_mem k)
        (by dsimp only [b]; rw [hv_eq]; exact hs hv_mem k) (hx k)

/-- Coordinate update replacing coordinate `i` by `xi` and coordinate `j` by `xj` in `u`. -/
def twoBoxUpdate {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) (i j : Fin N) (xi xj : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Function.update (Function.update (WithLp.ofLp u) i xi) j xj)

theorem twoBoxUpdate_def {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) (i j : Fin N) (xi xj : ℝ) :
    twoBoxUpdate u i j xi xj =
      WithLp.toLp 2 (Function.update (Function.update (WithLp.ofLp u) i xi) j xj) := by
  rw [twoBoxUpdate]

@[simp, grind =]
theorem twoBoxUpdate_apply {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) (i j k : Fin N) (xi xj : ℝ) :
    twoBoxUpdate u i j xi xj k = if k = j then xj else if k = i then xi else u k := by
  simp [twoBoxUpdate_def, Function.update_apply]

theorem twoBoxUpdate_comm {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) {i j : Fin N} (hij : i ≠ j)
    (xi xj : ℝ) : twoBoxUpdate u i j xi xj = twoBoxUpdate u j i xj xi := by
  ext k; simp only [twoBoxUpdate_apply]
  by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [hij.symm, *]

theorem twoBoxUpdate_eq_add_smul_right {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) (i j : Fin N)
    (xi xj : ℝ) :
    twoBoxUpdate u i j xi xj =
      twoBoxUpdate u i j xi 0 + xj • EuclideanSpace.single j (1 : ℝ) := by
  ext k; simp only [twoBoxUpdate_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]
  by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [*]

theorem twoBoxUpdate_eq_add_smul_left {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) {i j : Fin N}
    (hij : i ≠ j) (xi xj : ℝ) :
    twoBoxUpdate u i j xi xj =
      twoBoxUpdate u i j 0 xj + xi • EuclideanSpace.single i (1 : ℝ) := by
  rw [twoBoxUpdate_comm u hij xi xj, twoBoxUpdate_eq_add_smul_right,
    twoBoxUpdate_comm u hij.symm xj 0]

private lemma continuous_twoBoxUpdate_right {N : ℕ} (u : EuclideanSpace ℝ (Fin N))
    (i j : Fin N) (xi : ℝ) : Continuous (fun xj : ℝ ↦ twoBoxUpdate u i j xi xj) := by
  rw [funext (twoBoxUpdate_eq_add_smul_right u i j xi)]; fun_prop

private lemma hasDerivAt_comp_twoBoxUpdate_right {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (u : EuclideanSpace ℝ (Fin N)) (i j : Fin N) (xi xj d : ℝ)
    (h : HasLineDerivAt ℝ g d (twoBoxUpdate u i j xi xj) (EuclideanSpace.single j 1)) :
    HasDerivAt (fun s : ℝ ↦ g (twoBoxUpdate u i j xi s)) d xj := by
  have hline : HasLineDerivAt ℝ g d
      (twoBoxUpdate u i j xi 0 + xj • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) := by rwa [← twoBoxUpdate_eq_add_smul_right u i j xi xj]
  refine (hasDerivAt_line_of_hasLineDerivAt hline).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [← twoBoxUpdate_eq_add_smul_right u i j xi s]

private lemma sum_twoBoxUpdate {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) {i j : Fin N} (hij : i ≠ j)
    (ti tj : ℝ) (g : Fin N → ℝ → ℝ) :
    ∑ k : Fin N, g k (twoBoxUpdate u i j ti tj k) =
      (∑ k ∈ (Finset.univ.erase i).erase j, g k (u k)) + g i ti + g j tj := by
  rw [← Finset.add_sum_erase _ _ (mem_univ j),
    ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hij, mem_univ i⟩)]
  have hj : twoBoxUpdate u i j ti tj j = tj := by simp [twoBoxUpdate_apply]
  have hi : twoBoxUpdate u i j ti tj i = ti := by simp [twoBoxUpdate_apply, hij]
  have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, g k (twoBoxUpdate u i j ti tj k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, g k (u k) := by
    rw [Finset.erase_right_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [twoBoxUpdate_apply, (mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).1]
  rw [hj, hi, hrest]; ring

/-- Planar `2`-box increment `Φ(vi, vj) - Φ(vi, wj) - Φ(wi, vj) + Φ(wi, wj)` in plane `(i, j)`. -/
def twoBoxIncrement {N : ℕ} {F : Type*} [AddCommGroup F]
    (Φ : EuclideanSpace ℝ (Fin N) → F) (u : EuclideanSpace ℝ (Fin N))
    (i j : Fin N) (vi wi vj wj : ℝ) : F :=
  Φ (twoBoxUpdate u i j vi vj) - Φ (twoBoxUpdate u i j vi wj) -
    Φ (twoBoxUpdate u i j wi vj) + Φ (twoBoxUpdate u i j wi wj)

theorem twoBoxIncrement_def {N : ℕ} {F : Type*} [AddCommGroup F]
    (Φ : EuclideanSpace ℝ (Fin N) → F) (u : EuclideanSpace ℝ (Fin N))
    (i j : Fin N) (vi wi vj wj : ℝ) :
    twoBoxIncrement Φ u i j vi wi vj wj =
      Φ (twoBoxUpdate u i j vi vj) - Φ (twoBoxUpdate u i j vi wj) -
        Φ (twoBoxUpdate u i j wi vj) + Φ (twoBoxUpdate u i j wi wj) := by rw [twoBoxIncrement]

theorem twoBoxIncrement_comm {N : ℕ} {F : Type*} [AddCommGroup F]
    (Φ : EuclideanSpace ℝ (Fin N) → F) (u : EuclideanSpace ℝ (Fin N))
    {i j : Fin N} (hij : i ≠ j) (vi wi vj wj : ℝ) :
    twoBoxIncrement Φ u i j vi wi vj wj = twoBoxIncrement Φ u j i vj wj vi wi := by
  simp only [twoBoxIncrement_def, twoBoxUpdate_comm u hij]; abel

/-- **`2`-box monotonicity** of a real-valued function `Φ` on `C ⊆ ℝ^N`. -/
def IsTwoBoxMonotoneOn {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin N)))
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ i j : Fin N, i < j → ∀ (u : EuclideanSpace ℝ (Fin N)) (vi wi vj wj : ℝ),
    vi < wi → vj < wj →
    (∀ ti ∈ Set.Icc vi wi, ∀ tj ∈ Set.Icc vj wj, twoBoxUpdate u i j ti tj ∈ C) →
    0 ≤ twoBoxIncrement Φ u i j vi wi vj wj

theorem isTwoBoxMonotoneOn_def {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin N)))
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsTwoBoxMonotoneOn C Φ ↔
      ∀ i j : Fin N, i < j → ∀ (u : EuclideanSpace ℝ (Fin N)) (vi wi vj wj : ℝ),
        vi < wi → vj < wj →
        (∀ ti ∈ Set.Icc vi wi, ∀ tj ∈ Set.Icc vj wj, twoBoxUpdate u i j ti tj ∈ C) →
        0 ≤ twoBoxIncrement Φ u i j vi wi vj wj := by rw [IsTwoBoxMonotoneOn]

@[simp, grind =]
theorem isTwoBoxMonotoneOn_iff {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsTwoBoxMonotoneOn C Φ ↔
      ∀ i j : Fin N, i < j → ∀ (u : EuclideanSpace ℝ (Fin N)) (vi wi vj wj : ℝ),
        vi < wi → vj < wj →
        (∀ ti ∈ Set.Icc vi wi, ∀ tj ∈ Set.Icc vj wj, twoBoxUpdate u i j ti tj ∈ C) →
        0 ≤ twoBoxIncrement Φ u i j vi wi vj wj := isTwoBoxMonotoneOn_def C Φ

/-- Equivalent formulation of `IsTwoBoxMonotoneOn` allowing degenerate intervals. -/
theorem isTwoBoxMonotoneOn_iff_le {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsTwoBoxMonotoneOn C Φ ↔
      ∀ i j : Fin N, i < j → ∀ (u : EuclideanSpace ℝ (Fin N)) (vi wi vj wj : ℝ),
        vi ≤ wi → vj ≤ wj →
        (∀ ti ∈ Set.Icc vi wi, ∀ tj ∈ Set.Icc vj wj, twoBoxUpdate u i j ti tj ∈ C) →
        0 ≤ twoBoxIncrement Φ u i j vi wi vj wj := by
  rw [isTwoBoxMonotoneOn_def]
  refine ⟨fun h i j hij u vi wi vj wj hvi hvj hB ↦ ?_,
    fun h i j hij u vi wi vj wj hvi hvj hB ↦ h i j hij u vi wi vj wj hvi.le hvj.le hB⟩
  rcases eq_or_lt_of_le hvi with rfl | hvi'
  · simp [twoBoxIncrement_def]
  · rcases eq_or_lt_of_le hvj with rfl | hvj'
    · simp [twoBoxIncrement_def]
    · exact h i j hij u vi wi vj wj hvi' hvj' hB

/-- Equivalent formulation of `IsTwoBoxMonotoneOn` ranging over `i ≠ j`. -/
theorem isTwoBoxMonotoneOn_iff_ne {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsTwoBoxMonotoneOn C Φ ↔
      ∀ i j : Fin N, i ≠ j → ∀ (u : EuclideanSpace ℝ (Fin N)) (vi wi vj wj : ℝ),
        vi < wi → vj < wj →
        (∀ ti ∈ Set.Icc vi wi, ∀ tj ∈ Set.Icc vj wj, twoBoxUpdate u i j ti tj ∈ C) →
        0 ≤ twoBoxIncrement Φ u i j vi wi vj wj := by
  rw [isTwoBoxMonotoneOn_def]
  refine ⟨fun h i j hij u vi wi vj wj hvi hvj hB ↦ ?_, fun h i j hij ↦ h i j hij.ne⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt u vi wi vj wj hvi hvj hB
  · rw [twoBoxIncrement_comm Φ u hij]
    exact h j i hgt u vj wj vi wi hvj hvi fun tj htj ti hti ↦ by
      rw [← twoBoxUpdate_comm u hij ti tj]; exact hB ti hti tj htj

theorem IsTwoBoxMonotoneOn.mono {N : ℕ} {C D : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} (h : IsTwoBoxMonotoneOn C Φ) (hDC : D ⊆ C) :
    IsTwoBoxMonotoneOn D Φ :=
  isTwoBoxMonotoneOn_def D Φ |>.mpr fun i j hij u vi wi vj wj hvi hvj hB ↦
    isTwoBoxMonotoneOn_def C Φ |>.mp h i j hij u vi wi vj wj hvi hvj
      fun ti hti tj htj ↦ hDC (hB ti hti tj htj)

/-- **Vector-valued `2`-box monotonicity** of `Φ : EuclideanSpace ℝ (Fin N) → F` on `C`. -/
def IsVectorTwoBoxMonotoneOn {N : ℕ} {F : Type*} [AddCommGroup F] [PartialOrder F]
    (C : Set (EuclideanSpace ℝ (Fin N))) (Φ : EuclideanSpace ℝ (Fin N) → F) : Prop :=
  ∀ i j : Fin N, i < j → ∀ (u : EuclideanSpace ℝ (Fin N)) (vi wi vj wj : ℝ),
    vi < wi → vj < wj →
    (∀ ti ∈ Set.Icc vi wi, ∀ tj ∈ Set.Icc vj wj, twoBoxUpdate u i j ti tj ∈ C) →
    0 ≤ twoBoxIncrement Φ u i j vi wi vj wj

theorem isVectorTwoBoxMonotoneOn_def {N : ℕ} {F : Type*} [AddCommGroup F] [PartialOrder F]
    (C : Set (EuclideanSpace ℝ (Fin N))) (Φ : EuclideanSpace ℝ (Fin N) → F) :
    IsVectorTwoBoxMonotoneOn C Φ ↔
      ∀ i j : Fin N, i < j → ∀ (u : EuclideanSpace ℝ (Fin N)) (vi wi vj wj : ℝ),
        vi < wi → vj < wj →
        (∀ ti ∈ Set.Icc vi wi, ∀ tj ∈ Set.Icc vj wj, twoBoxUpdate u i j ti tj ∈ C) →
        0 ≤ twoBoxIncrement Φ u i j vi wi vj wj := by rw [IsVectorTwoBoxMonotoneOn]

@[simp, grind =]
theorem isVectorTwoBoxMonotoneOn_iff {N : ℕ} {F : Type*} [AddCommGroup F] [PartialOrder F]
    {C : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → F} :
    IsVectorTwoBoxMonotoneOn C Φ ↔
      ∀ i j : Fin N, i < j → ∀ (u : EuclideanSpace ℝ (Fin N)) (vi wi vj wj : ℝ),
        vi < wi → vj < wj →
        (∀ ti ∈ Set.Icc vi wi, ∀ tj ∈ Set.Icc vj wj, twoBoxUpdate u i j ti tj ∈ C) →
        0 ≤ twoBoxIncrement Φ u i j vi wi vj wj := isVectorTwoBoxMonotoneOn_def C Φ

/-- For real-valued maps, `IsVectorTwoBoxMonotoneOn` coincides with `IsTwoBoxMonotoneOn`. -/
@[grind =]
theorem isVectorTwoBoxMonotoneOn_real_iff {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsVectorTwoBoxMonotoneOn C Φ ↔ IsTwoBoxMonotoneOn C Φ := by
  rw [isVectorTwoBoxMonotoneOn_def, isTwoBoxMonotoneOn_def]

/-- Scalarization of `IsVectorTwoBoxMonotoneOn` via positive continuous linear functionals. -/
theorem isVectorTwoBoxMonotoneOn_iff_forall_isPositiveCLM {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]
    [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {C : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → F} :
    IsVectorTwoBoxMonotoneOn C Φ ↔
      ∀ w : F →L[ℝ] ℝ, IsPositiveCLM w → IsTwoBoxMonotoneOn C (w ∘ Φ) := by
  rw [isVectorTwoBoxMonotoneOn_def]
  refine ⟨fun h w hw ↦ isTwoBoxMonotoneOn_def _ _ |>.mpr fun i j hij u vi wi vj wj hvi hvj hB ↦ ?_,
    fun h i j hij u vi wi vj wj hvi hvj hB ↦ le_iff_forall_isPositiveCLM.mpr fun w hw ↦ ?_⟩
  · simpa only [twoBoxIncrement_def, comp_apply, map_zero, map_add, map_sub] using
      le_iff_forall_isPositiveCLM.mp (h i j hij u vi wi vj wj hvi hvj hB) w hw
  · simpa only [twoBoxIncrement_def, comp_apply, map_zero, map_add, map_sub] using
      isTwoBoxMonotoneOn_def _ _ |>.mp (h w hw) i j hij u vi wi vj wj hvi hvj hB

private lemma continuousOn_gateauxDeriv_single_of_contDiffOn {N : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hC : IsOpen C) (hΦ : ContDiffOn ℝ 1 Φ C) (k : Fin N) :
    ContinuousOn (fun z ↦ _root_.gateauxDeriv ℝ Φ z (EuclideanSpace.single k 1)) C := by
  refine ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp_continuousOn
    (hΦ.continuousOn_fderiv_of_isOpen hC le_rfl)).congr fun z hz ↦ ?_
  dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
  rw [((hΦ.contDiffAt (hC.mem_nhds hz)).differentiableAt one_ne_zero).gateauxDeriv_eq_fderiv]

private lemma intervalIntegrable_gateauxDeriv_twoBoxUpdate_right {N : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hC : IsOpen C) (hΦ : ContDiffOn ℝ 1 Φ C) (u : EuclideanSpace ℝ (Fin N))
    (i j k : Fin N) {c vj wj : ℝ} (hvj : vj ≤ wj)
    (hB : ∀ t ∈ Set.Icc vj wj, twoBoxUpdate u i j c t ∈ C) :
    IntervalIntegrable
      (fun t ↦ _root_.gateauxDeriv ℝ Φ (twoBoxUpdate u i j c t) (EuclideanSpace.single k 1))
      volume vj wj :=
  ((continuousOn_gateauxDeriv_single_of_contDiffOn hC hΦ k).comp
    (continuous_twoBoxUpdate_right u i j c).continuousOn
    ((uIcc_of_le hvj).symm ▸ hB)).intervalIntegrable

private lemma integral_sub_gateauxDeriv_eq_twoBoxIncrement {N : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hC : IsOpen C) (hΦ : ContDiffOn ℝ 1 Φ C) (u : EuclideanSpace ℝ (Fin N))
    (i j : Fin N) {vi wi vj wj : ℝ} (hvi : vi ≤ wi) (hvj : vj ≤ wj)
    (hB : ∀ ti ∈ Set.Icc vi wi, ∀ tj ∈ Set.Icc vj wj, twoBoxUpdate u i j ti tj ∈ C) :
    ∫ t in vj..wj,
        (_root_.gateauxDeriv ℝ Φ (twoBoxUpdate u i j wi t) (EuclideanSpace.single j 1) -
          _root_.gateauxDeriv ℝ Φ (twoBoxUpdate u i j vi t) (EuclideanSpace.single j 1)) =
      twoBoxIncrement Φ u i j vi wi vj wj := by
  have h1d : ∀ c ∈ Set.Icc vi wi,
      ∫ t in vj..wj,
          _root_.gateauxDeriv ℝ Φ (twoBoxUpdate u i j c t) (EuclideanSpace.single j 1) =
        Φ (twoBoxUpdate u i j c wj) - Φ (twoBoxUpdate u i j c vj) := fun c hc ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by
        rw [uIcc_of_le hvj] at ht
        have hz := (hΦ.contDiffAt (hC.mem_nhds (hB c hc t ht))).differentiableAt one_ne_zero
        exact hasDerivAt_comp_twoBoxUpdate_right u i j c t _
          (_root_.hasGateauxDerivAt_iff.mp hz.gateauxDifferentiableAt.hasGateauxDerivAt _))
      (intervalIntegrable_gateauxDeriv_twoBoxUpdate_right hC hΦ u i j j hvj (hB c hc))
  rw [intervalIntegral.integral_sub
      (intervalIntegrable_gateauxDeriv_twoBoxUpdate_right hC hΦ u i j j hvj
        (hB wi (right_mem_Icc.mpr hvi)))
      (intervalIntegrable_gateauxDeriv_twoBoxUpdate_right hC hΦ u i j j hvj
        (hB vi (left_mem_Icc.mpr hvi))),
    h1d wi (right_mem_Icc.mpr hvi), h1d vi (left_mem_Icc.mpr hvi), twoBoxIncrement_def]
  ring

private lemma hasFDerivAt_gateauxDeriv_of_contDiffOn {N : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hC : IsOpen C) (hΦ : ContDiffOn ℝ 2 Φ C) {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ C) :
    HasFDerivAt (_root_.gateauxDeriv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) z) z := by
  obtain ⟨v, hv_sub, hv_open, hzv⟩ := mem_nhds_iff.mp (hC.mem_nhds hz)
  have h₁ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Φ w := by
    filter_upwards [hv_open.mem_nhds hzv] with w hw
    exact (hΦ.contDiffAt (hC.mem_nhds (hv_sub hw))).differentiableAt two_ne_zero
  exact (((hΦ.contDiffAt (hC.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
      (h₁.mono fun _ hw ↦ hw.gateauxDeriv_eq_fderiv)

/-- **`C²` mixed-partial double-integral identity for `2`-box increments**. -/
theorem integral_integral_gateauxSecondPartial_eq_twoBoxIncrement {N : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hC : IsOpen C) (hΦ : ContDiffOn ℝ 2 Φ C) {i j : Fin N} (hij : i ≠ j)
    (u : EuclideanSpace ℝ (Fin N)) {vi wi vj wj : ℝ} (hvi : vi ≤ wi) (hvj : vj ≤ wj)
    (hB : ∀ ti ∈ Set.Icc vi wi, ∀ tj ∈ Set.Icc vj wj, twoBoxUpdate u i j ti tj ∈ C) :
    (∫ xi in vi..wi, ∫ xj in vj..wj,
        gateauxSecondPartial Φ i j (twoBoxUpdate u i j xi xj)) =
      twoBoxIncrement Φ u i j vi wi vj wj := by
  have hsp_cont : ContinuousOn (gateauxSecondPartial Φ j i) C := by
    have heval : Continuous
        (fun A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
          A (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
          (EuclideanSpace.single j 1)).continuous
    refine (heval.comp_continuousOn
      ((hΦ.fderiv_of_isOpen hC (by norm_num)).continuousOn_fderiv_of_isOpen hC le_rfl)).congr
      fun z hz ↦ ?_
    dsimp only [Function.comp_apply]
    have hFG := (hasFDerivAt_gateauxDeriv_of_contDiffOn hC hΦ hz).hasGateauxDerivAt
    rw [gateauxSecondPartial_eq_iterated hFG.gateauxDifferentiableAt, hFG.gateauxDeriv]
  have hinner : ∀ xi ∈ uIcc vi wi,
      (∫ xj in vj..wj, gateauxSecondPartial Φ i j (twoBoxUpdate u i j xi xj)) =
        _root_.gateauxDeriv ℝ Φ (twoBoxUpdate u i j xi wj) (EuclideanSpace.single i 1) -
          _root_.gateauxDeriv ℝ Φ (twoBoxUpdate u i j xi vj) (EuclideanSpace.single i 1) := by
    intro xi hxi; rw [uIcc_of_le hvi] at hxi
    rw [intervalIntegral.integral_congr fun xj hxj ↦ gateauxSecondPartial_symm_of_contDiffAt
      (hΦ.contDiffAt (hC.mem_nhds (hB xi hxi xj ((uIcc_of_le hvj) ▸ hxj)))) i j]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦
        _root_.gateauxDeriv ℝ Φ (twoBoxUpdate u i j xi s) (EuclideanSpace.single i 1))
      (fun xj hxj ↦ by
        rw [uIcc_of_le hvj] at hxj
        have hFG :=
          (hasFDerivAt_gateauxDeriv_of_contDiffOn hC hΦ (hB xi hxi xj hxj)).hasGateauxDerivAt
        have hg := hasGateauxDerivAt_coord_gateauxDeriv hFG.gateauxDifferentiableAt i
        refine hasDerivAt_comp_twoBoxUpdate_right
          (g := fun w ↦ _root_.gateauxDeriv ℝ Φ w (EuclideanSpace.single i 1)) u i j xi xj _ ?_
        rw [gateauxSecondPartial_def, hg.gateauxDeriv]
        exact _root_.hasGateauxDerivAt_iff.mp hg (EuclideanSpace.single j 1))
      ((hsp_cont.comp (continuous_twoBoxUpdate_right u i j xi).continuousOn
        ((uIcc_of_le hvj).symm ▸ hB xi hxi)).intervalIntegrable)
  rw [intervalIntegral.integral_congr hinner]
  simp_rw [twoBoxUpdate_comm u hij _ wj, twoBoxUpdate_comm u hij _ vj]
  rw [integral_sub_gateauxDeriv_eq_twoBoxIncrement hC (hΦ.of_le (by norm_num)) u j i hvj hvi
      (fun tj htj ti hti ↦ by rw [← twoBoxUpdate_comm u hij ti tj]; exact hB ti hti tj htj),
    twoBoxIncrement_comm Φ u hij.symm]

private lemma isTwoBoxMonotoneOn_single_coord_step {N : ℕ} {I : Fin N → Set ℝ}
    (hI : ∀ k, IsOpen (I k) ∧ Convex ℝ (I k)) {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ {x | ∀ k, x k ∈ I k}) (hconv : ConvexOn ℝ {x | ∀ k, x k ∈ I k} Φ)
    (h2box : IsTwoBoxMonotoneOn {x | ∀ k, x k ∈ I k} Φ) {u : EuclideanSpace ℝ (Fin N)}
    (huC : u ∈ {x | ∀ k, x k ∈ I k}) (m k : Fin N) {xm ym : ℝ} (hxmI : xm ∈ I m)
    (hymI : ym ∈ I m) (hxm_le : xm ≤ ym) :
    _root_.gateauxDeriv ℝ Φ (twoBoxUpdate u m m 0 xm) (EuclideanSpace.single k 1) ≤
      _root_.gateauxDeriv ℝ Φ (twoBoxUpdate u m m 0 ym) (EuclideanSpace.single k 1) := by
  set C : Set (EuclideanSpace ℝ (Fin N)) := {x | ∀ r, x r ∈ I r}
  have hC_open : IsOpen C := (isOpenBox_def C |>.mpr (Or.inr ⟨I, hI, rfl⟩)).isOpen
  rcases eq_or_lt_of_le hxm_le with rfl | hxm_lt
  · exact le_rfl
  have hupdC : ∀ t ∈ I m, twoBoxUpdate u m m 0 t ∈ C := fun t ht r ↦ by
    rw [twoBoxUpdate_apply]; split_ifs with hrm <;> [exact hrm ▸ ht; exact huC r]
  by_cases hmk : m = k
  · subst hmk
    have hf_conv : ConvexOn ℝ (I m) (fun t ↦ Φ (twoBoxUpdate u m m 0 t)) :=
      ⟨(hI m).2, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
        have hlin : twoBoxUpdate u m m 0 (a • t₁ + b • t₂) =
            a • twoBoxUpdate u m m 0 t₁ + b • twoBoxUpdate u m m 0 t₂ := by
          ext r; simp only [twoBoxUpdate_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          split_ifs <;> [rfl; linear_combination u r * hab.symm]
        change Φ (twoBoxUpdate u m m 0 (a • t₁ + b • t₂)) ≤ _
        rw [hlin]; exact hconv.2 (hupdC t₁ ht₁) (hupdC t₂ ht₂) ha hb hab⟩
    have hf_deriv : ∀ t ∈ I m, HasDerivAt (fun s ↦ Φ (twoBoxUpdate u m m 0 s))
        (_root_.gateauxDeriv ℝ Φ (twoBoxUpdate u m m 0 t) (EuclideanSpace.single m 1)) t :=
      fun t ht ↦ by
        have hz_diff :=
          (hΦ.contDiffAt (hC_open.mem_nhds (hupdC t ht))).differentiableAt one_ne_zero
        exact hasDerivAt_comp_twoBoxUpdate_right u m m 0 t _
          (_root_.hasGateauxDerivAt_iff.mp hz_diff.gateauxDifferentiableAt.hasGateauxDerivAt _)
    have hle := (hf_conv.monotoneOn_deriv fun t ht ↦ (hf_deriv t ht).differentiableAt)
      hxmI hymI hxm_lt.le
    rwa [(hf_deriv xm hxmI).deriv, (hf_deriv ym hymI).deriv] at hle
  · have heq_upd : ∀ x₀ : ℝ, twoBoxUpdate u m m 0 x₀ = twoBoxUpdate u m k x₀ (u k) := fun x₀ ↦ by
      ext r; change twoBoxUpdate u m m 0 x₀ r = twoBoxUpdate u m k x₀ (u k) r
      rw [twoBoxUpdate_apply, twoBoxUpdate_apply]
      by_cases hrk : r = k
      · subst hrk; simp [Ne.symm hmk]
      · by_cases hrm : r = m <;> [subst hrm; skip] <;> simp [*]
    rw [heq_upd xm, heq_upd ym]
    let d : ℝ → ℝ := fun t ↦
      _root_.gateauxDeriv ℝ Φ (twoBoxUpdate u m k ym t) (EuclideanSpace.single k 1) -
        _root_.gateauxDeriv ℝ Φ (twoBoxUpdate u m k xm t) (EuclideanSpace.single k 1)
    suffices 0 ≤ d (u k) from sub_nonneg.mp this
    by_contra hlt_neg; push Not at hlt_neg
    have hcont_gk := continuousOn_gateauxDeriv_single_of_contDiffOn hC_open hΦ k
    have hd_cont : ContinuousAt d (u k) :=
      ((hcont_gk.continuousAt (hC_open.mem_nhds (heq_upd ym ▸ hupdC ym hymI))).comp
        (continuous_twoBoxUpdate_right u m k ym).continuousAt).sub
        ((hcont_gk.continuousAt (hC_open.mem_nhds (heq_upd xm ▸ hupdC xm hxmI))).comp
          (continuous_twoBoxUpdate_right u m k xm).continuousAt)
    let c : ℝ := d (u k) / 2
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem ((hI k).1.mem_nhds (huC k))
        (hd_cont.eventually (gt_mem_nhds (show d (u k) < c by dsimp only [c]; linarith))))
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε_pos
    have hsub_ball : ∀ t ∈ Set.Icc (u k) (u k + δ), t ∈ I k ∧ d t ≤ c := fun t ht ↦ by
      have hmem_ball : t ∈ Metric.ball (u k) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have ht2 : t ≤ u k + δ := ht.2; dsimp only [δ] at ht2; linarith
      exact ⟨(hball hmem_ball).1, (hball hmem_ball).2.le⟩
    have hB : ∀ ti ∈ Set.Icc xm ym, ∀ tj ∈ Set.Icc (u k) (u k + δ),
        twoBoxUpdate u m k ti tj ∈ C := fun ti hti tj htj r ↦ by
      rw [twoBoxUpdate_apply]
      split_ifs with hrk hrm
      · exact hrk ▸ (hsub_ball tj htj).1
      · exact hrm ▸ (hI m).2.ordConnected.out hxmI hymI hti
      · exact huC r
    have hinc_nonneg := isTwoBoxMonotoneOn_iff_ne.mp h2box m k hmk u xm ym (u k) (u k + δ)
      hxm_lt (lt_add_of_pos_right (u k) hδ_pos) hB
    have hinc_eq := integral_sub_gateauxDeriv_eq_twoBoxIncrement hC_open hΦ u m k
      hxm_lt.le (le_add_of_nonneg_right hδ_pos.le) hB
    have hd_int : IntervalIntegrable d volume (u k) (u k + δ) :=
      (intervalIntegrable_gateauxDeriv_twoBoxUpdate_right hC_open hΦ u m k k
        (le_add_of_nonneg_right hδ_pos.le) (hB ym (right_mem_Icc.mpr hxm_lt.le))).sub
        (intervalIntegrable_gateauxDeriv_twoBoxUpdate_right hC_open hΦ u m k k
          (le_add_of_nonneg_right hδ_pos.le) (hB xm (left_mem_Icc.mpr hxm_lt.le)))
    have hint_le := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hδ_pos.le) hd_int
      intervalIntegrable_const fun t ht ↦ (hsub_ball t ht).2
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint_le
    have hneg : ∫ t in (u k)..(u k + δ), d t < 0 :=
      hint_le.trans_lt (mul_neg_of_pos_of_neg hδ_pos (by dsimp only [c]; linarith))
    dsimp only [d] at hneg
    linarith [hinc_nonneg, hinc_eq, hneg]

/-- **Characterization of isotone differentials via `2`-box monotonicity for `C¹` convex
functions**. -/
theorem isIsotoneDerivOn_iff_isTwoBoxMonotoneOn {N : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hC : IsOpenBox C) (hΦ : ContDiffOn ℝ 1 Φ C) (hconv : ConvexOn ℝ C Φ) :
    IsIsotoneDerivOn Φ C ↔ IsTwoBoxMonotoneOn C Φ := by
  refine ⟨fun hiso ↦ isTwoBoxMonotoneOn_def C Φ |>.mpr fun i j _ u vi wi vj wj hvi hvj hB ↦ ?_,
    fun h2box ↦ ?_⟩
  · rw [← integral_sub_gateauxDeriv_eq_twoBoxIncrement hC.isOpen hΦ u i j hvi.le hvj.le hB]
    refine intervalIntegral.integral_nonneg hvj.le fun t ht ↦ ?_
    have hle_pt : twoBoxUpdate u i j vi t ≤ twoBoxUpdate u i j wi t := fun r ↦ by
      change twoBoxUpdate u i j vi t r ≤ twoBoxUpdate u i j wi t r
      rw [twoBoxUpdate_apply, twoBoxUpdate_apply]
      split_ifs <;> [exact le_rfl; exact hvi.le; exact le_rfl]
    exact sub_nonneg.mpr (operatorConeLe_def _ _ |>.mp
      (isIsotoneDerivOn_def _ _ |>.mp hiso
        (hB vi (left_mem_Icc.mpr hvi.le) t ht)
        (hB wi (right_mem_Icc.mpr hvi.le) t ht) hle_pt) (single_one_nonneg j))
  · rcases isOpenBox_def C |>.mp hC with rfl | ⟨I, hI, rfl⟩
    · exact isIsotoneDerivOn_def _ _ |>.mpr fun _ hx ↦ False.elim hx
    rw [isIsotoneDerivOn_iff_forall_coord_monotoneOn]
    intro k x hxC y hyC hxy
    let path : ℕ → EuclideanSpace ℝ (Fin N) :=
      fun n ↦ WithLp.toLp 2 (fun r : Fin N ↦ if r.val < n then y r else x r)
    have hpath_C : ∀ n : ℕ, path n ∈ {z : EuclideanSpace ℝ (Fin N) | ∀ r, z r ∈ I r} :=
      fun n r ↦ by simp only [path]; split_ifs <;> [exact hyC r; exact hxC r]
    suffices ∀ n : ℕ, n ≤ N →
        _root_.gateauxDeriv ℝ Φ x (EuclideanSpace.single k 1) ≤
          _root_.gateauxDeriv ℝ Φ (path n) (EuclideanSpace.single k 1) by
      have hpN : path N = y := by ext r; simp [path, r.isLt]
      simpa only [hpN] using this N le_rfl
    intro n hn
    induction n with
    | zero =>
      have hp0 : path 0 = x := by ext r; simp [path]
      rw [hp0]
    | succ n ih =>
      have hn_lt : n < N := Nat.lt_of_succ_le hn
      let m : Fin N := ⟨n, hn_lt⟩
      have hp1 : twoBoxUpdate (path n) m m 0 (x m) = path n := by
        ext r; simp only [twoBoxUpdate_apply, path]
        by_cases hrm : r = m <;> [subst hrm; skip] <;> simp [m, *]
      have hp2 : twoBoxUpdate (path n) m m 0 (y m) = path (n + 1) := by
        ext r; simp only [twoBoxUpdate_apply, path]
        by_cases hrm : r = m
        · subst hrm; simp [m]
        · have hiff : (r.val < n) ↔ (r.val < n + 1) := by
            have : r.val ≠ n := fun hv ↦ hrm (Fin.ext hv); omega
          simp [hrm, hiff]
      have hstep := isTwoBoxMonotoneOn_single_coord_step hI hΦ hconv h2box (hpath_C n) m k
        (hxC m) (hyC m) (hxy m)
      rw [hp1, hp2] at hstep
      exact (ih hn_lt.le).trans hstep

/-! ### 4. Fréchet–Hoeffding bounds, equal increasing increments, and log-sum-exp -/

/-- Upper Fréchet–Hoeffding copula bound `min (x 0) (x 1)` on `ℝ²`. -/
def minCoord2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := min (x 0) (x 1)

theorem minCoord2_def (x : EuclideanSpace ℝ (Fin 2)) : minCoord2 x = min (x 0) (x 1) := by
  rw [minCoord2]

@[simp, grind =]
theorem minCoord2_apply (x : EuclideanSpace ℝ (Fin 2)) : minCoord2 x = min (x 0) (x 1) :=
  minCoord2_def x

/-- `minCoord2` is `2`-box monotone on `ℝ²`. -/
theorem isTwoBoxMonotoneOn_minCoord2 : IsTwoBoxMonotoneOn univ minCoord2 := by
  refine isTwoBoxMonotoneOn_def _ _ |>.mpr fun i j hij u vi wi vj wj hvi hvj _ ↦ ?_
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  simp only [twoBoxIncrement_def, minCoord2_apply, twoBoxUpdate_apply, Fin.zero_eq_one_iff,
    OfNat.ofNat_ne_one, ↓reduceIte]
  rcases le_total vi vj with h1 | h1 <;> rcases le_total wi wj with h2 | h2 <;>
    rcases le_total vi wj with h3 | h3 <;> rcases le_total wi vj with h4 | h4 <;>
    simp [h1, h2, h3, h4] <;> linarith

/-- `minCoord2` is not convex on the unit square `[0, 1]²`. -/
theorem not_convexOn_minCoord2 :
    ¬ ConvexOn ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}
      minCoord2 := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hmid := hconv.2 (x := p) (y := q) (by simp [p, Set.mem_Icc]) (by simp [q, Set.mem_Icc])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [minCoord2_apply, PiLp.add_apply, PiLp.smul_apply, p, q, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul] at hmid
  norm_num at hmid

/-- Lower Fréchet–Hoeffding copula bound `max (x 0 + x 1 - 1) 0` on `ℝ²`. -/
def frechetLower2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := max (x 0 + x 1 - 1) 0

theorem frechetLower2_def (x : EuclideanSpace ℝ (Fin 2)) :
    frechetLower2 x = max (x 0 + x 1 - 1) 0 := by rw [frechetLower2]

@[simp, grind =]
theorem frechetLower2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    frechetLower2 x = max (x 0 + x 1 - 1) 0 := frechetLower2_def x

/-- `frechetLower2` is `2`-box monotone on `ℝ²`. -/
theorem isTwoBoxMonotoneOn_frechetLower2 : IsTwoBoxMonotoneOn univ frechetLower2 := by
  refine isTwoBoxMonotoneOn_def _ _ |>.mpr fun i j hij u vi wi vj wj hvi hvj _ ↦ ?_
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  simp only [twoBoxIncrement_def, frechetLower2_apply, twoBoxUpdate_apply, Fin.zero_eq_one_iff,
    OfNat.ofNat_ne_one, ↓reduceIte]
  have hconv : ConvexOn ℝ univ (fun t : ℝ ↦ max (t - 1) 0) :=
    ((convexOn_id convex_univ).sub (concaveOn_const 1 convex_univ)).sup
      (convexOn_const 0 convex_univ)
  linarith [TauCeti.add_le_add_of_convexOn_of_add_eq hconv (mem_univ (vi + vj))
    (mem_univ (wi + wj)) (by linarith) (by linarith)
    (by ring : (vi + wj) + (wi + vj) = (vi + vj) + (wi + wj))]

/-- `frechetLower2` is convex on `ℝ²`. -/
theorem convexOn_frechetLower2 : ConvexOn ℝ univ frechetLower2 := by
  rw [funext frechetLower2_def]
  exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.convexOn convex_univ).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap.convexOn convex_univ)).sub
      (concaveOn_const 1 convex_univ)).sup (convexOn_const 0 convex_univ)

/-- `negTwoGeomMean` on `(0, ∞)²` is not `2`-box monotone (combining `convexOn_negTwoGeomMean`
and `minCoord2`, convexity and `2`-box monotonicity are independent in dimension `N ≥ 2`). -/
theorem not_isTwoBoxMonotoneOn_negTwoGeomMean :
    ¬ IsTwoBoxMonotoneOn (posOrthant 2) negTwoGeomMean := fun h2box ↦
  not_isIsotoneDerivOn_negTwoGeomMean
    ((isIsotoneDerivOn_iff_isTwoBoxMonotoneOn (isOpenBox_posOrthant 2)
      (contDiffOn_negTwoGeomMean.of_le (by simp)) convexOn_negTwoGeomMean).mpr h2box)

/-- **One-dimensional equal increasing increments** characterization of convexity on `[a, b]`. -/
theorem convexOn_Icc_iff_increment_mono {a b : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) :
    ConvexOn ℝ (Set.Icc a b) f ↔
      ∀ x y z : ℝ, a ≤ x → x ≤ y → 0 < z → y + z ≤ b → f (x + z) - f x ≤ f (y + z) - f y := by
  refine ⟨fun hf x y z hax _ hz hyz ↦ ?_, fun hinc ↦ ?_⟩
  · linarith [TauCeti.add_le_add_of_convexOn_of_add_eq hf ⟨hax, by linarith⟩ ⟨by linarith, hyz⟩
      (by linarith) (by linarith) (by ring : (x + z) + y = x + (y + z))]
  · refine TauCeti.convexOn_of_midpoint (convex_Icc a b) hf_cont.upperSemicontinuousOn
      fun u hu v hv ↦ ?_
    have hlt_case : ∀ {p q : ℝ}, p ∈ Set.Icc a b → q ∈ Set.Icc a b → p < q →
        f (midpoint ℝ p q) ≤ (f p + f q) / 2 := fun {p q} hp hq hpq ↦ by
      rw [show midpoint ℝ p q = (p + q) / 2 by
        rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; ring]
      have hstep := hinc p ((p + q) / 2) ((q - p) / 2) hp.1 (by linarith) (by linarith)
        (by linarith [hq.2])
      rw [show p + (q - p) / 2 = (p + q) / 2 by ring,
        show (p + q) / 2 + (q - p) / 2 = q by ring] at hstep
      linarith
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact hlt_case hu hv huv
    · rw [midpoint_self]; linarith
    · rw [midpoint_comm, add_comm (f u)]; exact hlt_case hv hu hvu

/-- If `f : ℝ → ℝ` is convex on `ℝ` and `0 ≤ w`, then `x ↦ f ⟪x, w⟫_ℝ` is convex and `2`-box
monotone on `ℝ^N`. -/
theorem convexOn_and_isTwoBoxMonotoneOn_comp_inner {N : ℕ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) {w : EuclideanSpace ℝ (Fin N)} (hw : 0 ≤ w) :
    ConvexOn ℝ univ (fun x ↦ f ⟪x, w⟫_ℝ) ∧ IsTwoBoxMonotoneOn univ (fun x ↦ f ⟪x, w⟫_ℝ) := by
  refine ⟨?_, isTwoBoxMonotoneOn_def _ _ |>.mpr fun i j hij u vi wi vj wj hvi hvj _ ↦ ?_⟩
  · rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ f ⟪x, w⟫_ℝ) =
        f ∘ (innerSL ℝ w : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ) by ext x; simp [real_inner_comm]]
    exact hf.comp_linearMap _
  · let sx : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ ⟪z, w⟫_ℝ
    have hsplit : ∀ ti tj, sx (twoBoxUpdate u i j ti tj) =
        (∑ k ∈ (Finset.univ.erase i).erase j, u k * w k) + ti * w i + tj * w j := fun ti tj ↦ by
      rw [show sx (twoBoxUpdate u i j ti tj) = ∑ k : Fin N, twoBoxUpdate u i j ti tj k * w k by
        simp [sx, PiLp.inner_apply, mul_comm]]
      exact sum_twoBoxUpdate u hij.ne ti tj (fun k val ↦ val * w k)
    set c := ∑ k ∈ (Finset.univ.erase i).erase j, u k * w k
    have h1 : vj * w j ≤ wj * w j := mul_le_mul_of_nonneg_right hvj.le (hw j)
    have h2 : vi * w i ≤ wi * w i := mul_le_mul_of_nonneg_right hvi.le (hw i)
    have hle := TauCeti.add_le_add_of_convexOn_of_add_eq hf
      (c := c + vi * w i + vj * w j) (d := c + wi * w i + wj * w j)
      (a := c + vi * w i + wj * w j) (b := c + wi * w i + vj * w j) (mem_univ _) (mem_univ _)
      (by linarith) (by linarith) (by ring)
    simp only [twoBoxIncrement_def]
    change 0 ≤ f (sx (twoBoxUpdate u i j vi vj)) - f (sx (twoBoxUpdate u i j vi wj)) -
      f (sx (twoBoxUpdate u i j wi vj)) + f (sx (twoBoxUpdate u i j wi wj))
    rw [hsplit vi vj, hsplit vi wj, hsplit wi vj, hsplit wi wj]; linarith

/-- The **log-sum-exp** function `log (∑ k, exp (x k))` on `EuclideanSpace ℝ (Fin N)`. -/
public noncomputable abbrev logSumExp {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Finset.univ.logSumExp (fun k ↦ x k)

theorem logSumExp_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    logSumExp x = Real.log (∑ k : Fin N, Real.exp (x k)) :=
  Finset.logSumExp_def Finset.univ (fun k ↦ x k)

@[simp, grind =]
theorem logSumExp_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    logSumExp x = Real.log (∑ k : Fin N, Real.exp (x k)) := logSumExp_def x

/-- `logSumExp` is infinitely differentiable (`C^∞`) on `ℝ^N` whenever `1 ≤ N`. -/
theorem contDiff_logSumExp {N : ℕ} (hN : 1 ≤ N) : ContDiff ℝ ∞ (logSumExp (N := N)) := by
  rw [funext logSumExp_def]
  exact ContDiff.log (ContDiff.sum fun k _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.exp)
    fun x ↦ (Finset.sum_pos (fun k _ ↦ Real.exp_pos (x k)) ⟨⟨0, hN⟩, mem_univ _⟩).ne'

/-- `logSumExp` is convex on `ℝ^N`. -/
theorem convexOn_logSumExp {N : ℕ} : ConvexOn ℝ univ (logSumExp (N := N)) := by
  cases N with
  | zero =>
    have hzero : (logSumExp (N := 0)) = fun _ ↦ 0 := funext fun x ↦
      Finset.logSumExp_empty (fun k : Fin 0 ↦ x k)
    rw [hzero]
    exact convexOn_const 0 convex_univ
  | succ n =>
    exact (Finset.convexOn_univ_logSumExp
      (Finset.univ_nonempty (α := Fin (n + 1)))).comp_linearMap
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toLinearMap

/-- Exact `2`-box increment of `logSumExp` over `[0, 1] × [0, 1] × {0}^{N-2}` for `2 ≤ N`. -/
theorem twoBoxIncrement_logSumExp_unit_eq {N : ℕ} (hN : 2 ≤ N) :
    twoBoxIncrement (logSumExp (N := N)) 0 ⟨0, by omega⟩ ⟨1, by omega⟩ 0 1 0 1 =
      Real.log N - 2 * Real.log (Real.exp 1 + N - 1) + Real.log (2 * Real.exp 1 + N - 2) := by
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hsum : ∀ a b : ℝ,
      ∑ k : Fin N, Real.exp (twoBoxUpdate (0 : EuclideanSpace ℝ (Fin N)) i0 i1 a b k) =
        Real.exp a + Real.exp b + (N - 2 : ℝ) := fun a b ↦ by
    rw [sum_twoBoxUpdate 0 h01 a b (fun _ val ↦ Real.exp val),
      Finset.sum_congr rfl (fun _ _ ↦ show Real.exp ((0 : EuclideanSpace ℝ (Fin N)) _) = 1 by simp),
      Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (mem_erase.mpr ⟨h01.symm, mem_univ i1⟩),
      Finset.card_erase_of_mem (mem_univ i0), Finset.card_fin,
      show N - 1 - 1 = N - 2 by omega, Nat.cast_sub hN, Nat.cast_ofNat]
    ring
  simp only [twoBoxIncrement_def, logSumExp_apply]
  change Real.log (∑ k : Fin N, Real.exp (twoBoxUpdate 0 i0 i1 0 0 k)) -
      Real.log (∑ k : Fin N, Real.exp (twoBoxUpdate 0 i0 i1 0 1 k)) -
      Real.log (∑ k : Fin N, Real.exp (twoBoxUpdate 0 i0 i1 1 0 k)) +
      Real.log (∑ k : Fin N, Real.exp (twoBoxUpdate 0 i0 i1 1 1 k)) = _
  rw [hsum 0 0, hsum 0 1, hsum 1 0, hsum 1 1, Real.exp_zero]
  rw [show (1 : ℝ) + 1 + (N - 2) = N by ring,
    show (1 : ℝ) + Real.exp 1 + (N - 2) = Real.exp 1 + N - 1 by ring,
    show Real.exp 1 + 1 + (N - 2) = Real.exp 1 + N - 1 by ring,
    show Real.exp 1 + Real.exp 1 + (N - 2) = 2 * Real.exp 1 + N - 2 by ring]
  ring

/-- The `[0, 1] × [0, 1] × {0}^{N-2}` increment of `logSumExp` is strictly negative for `2 ≤ N`. -/
theorem twoBoxIncrement_logSumExp_unit_neg {N : ℕ} (hN : 2 ≤ N) :
    twoBoxIncrement (logSumExp (N := N)) 0 ⟨0, by omega⟩ ⟨1, by omega⟩ 0 1 0 1 < 0 := by
  rw [twoBoxIncrement_logSumExp_unit_eq hN]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by norm_num) hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have h2_pos : 0 < 2 * Real.exp 1 + N - 2 := by linarith
  have hineq : (N : ℝ) * (2 * Real.exp 1 + N - 2) < (Real.exp 1 + N - 1) ^ 2 := by
    have : (Real.exp 1 + N - 1) ^ 2 - (N : ℝ) * (2 * Real.exp 1 + N - 2) =
        (Real.exp 1 - 1) ^ 2 := by ring
    linarith [sq_pos_of_pos (sub_pos.mpr hexp_gt)]
  have hlog := Real.log_lt_log (mul_pos hN_pos h2_pos) hineq
  rw [Real.log_mul hN_pos.ne' h2_pos.ne', Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- `logSumExp` is not `2`-box monotone on `ℝ^N` whenever `2 ≤ N`. -/
theorem not_isTwoBoxMonotoneOn_logSumExp {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsTwoBoxMonotoneOn univ (logSumExp (N := N)) := fun h2box ↦
  (not_le_of_gt (twoBoxIncrement_logSumExp_unit_neg hN))
    (isTwoBoxMonotoneOn_def _ _ |>.mp h2box ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def])
      0 0 1 0 1 zero_lt_one zero_lt_one fun _ _ _ _ ↦ mem_univ _)

/-- `logSumExp` does not have an isotone differential on `ℝ^N` whenever `2 ≤ N`. -/
theorem not_isIsotoneDerivOn_logSumExp {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsIsotoneDerivOn (logSumExp (N := N)) univ := fun hiso ↦
  not_isTwoBoxMonotoneOn_logSumExp hN
    ((isIsotoneDerivOn_iff_isTwoBoxMonotoneOn (isOpenBox_univ N)
      (((contDiff_logSumExp (by omega)).of_le (by simp)).contDiffOn)
      convexOn_logSumExp).mp hiso)

end Papers.arxiv_2104_11605

end
