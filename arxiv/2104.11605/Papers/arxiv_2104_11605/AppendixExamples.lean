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

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Papers.arxiv_2104_11605.MajorizationInequalities
public import Papers.arxiv_2104_11605.StrongSmoothnessDuality
public import Papers.arxiv_2104_11605.TwoBoxMonotone

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Appendix Examples of Isotone Functions and Isotone Differentials

This module formalizes the first four benchmark examples in Section 6 (`main.tex:1296–1372`) of
`main.tex` (`arXiv:2104.11605v1`):

1. **Perspective function (`\label{ex1}`, `main.tex:1299–1316`)**:
   `perspectiveDomain`, `perspectiveCone`, and `perspectiveFun` on `EuclideanSpace ℝ (Fin 2)` with
   bridge to `TauCeti.realPerspective`, convexity on `perspectiveCone I` for arbitrary convex
   `I ⊆ ℝ` and on `perspectiveDomain I` for ray-closed intervals (`Set.Iic 0`, `Set.Ici 0`,
   `Set.univ`, `Set.Iio 0`), `C^2` first- and second-order Gâteaux partial derivatives, isotone
   differential on `(-\infty, 0) × (0, \infty)`, and order monotonicity when `f ≥ 0` is monotone on
   `(-\infty, 0)` or `(-\infty, 0]`.
2. **`L^p` norm power (`\label{ex4}`, `main.tex:1318–1335`)**:
   `lpNormPow` (`Φ(f) = ‖f‖_p^p = ∫ |f|^p dμ`) on `MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ` and its
   specialization to `L^p(ℝ)` (`volume : Measure ℝ`), global convexity for `1 ≤ p`, Hölder-bounded
   continuous linear Gâteaux differential `lpNormPowDerivCLM` for `1 < p`, isotonicity of `Φ` and
   `dΦ` on the nonnegative cone `{f | 0 ≤ f}`, and an infinite-dimensional `L^2(ℝ)` indicator
   instantiation of `LDownMajorized.convexOn_le`.
3. **Negative Shannon entropy (`\label{ex5}`, `main.tex:1337–1354`)**:
   `C^∞` regularity of `Convex.negEntropy` on `posOrthant N`, strong convexity on `convexHull ℝ K`
   for every compact `K ⊆ posOrthant N` (and on every compact convex `K ⊆ posOrthant N`), explicit
   Fréchet/Gâteaux differential `∑ k, (1 + log (x k)) * v k`, and isotone differential on
   `posOrthant N`.
4. **Log-sum-exp and simplex Fenchel duality (`\label{ex6}`, `main.tex:1356–1372`)**:
   bridge from `logSumExp` to `Finset.logSumExp`, global monotonicity on `ℝ^N`, failure of global
   `α`-strong convexity for every `α > 0`, identification of `logSumExp` as the restricted
   Legendre–Fenchel conjugate of `Convex.negEntropy` on `Convex.probSimplex (Fin N)` (and on
   `Convex.probSimplexInt (Fin N)`), and `1`-strong smoothness of `logSumExp` on `ℝ^N` deduced from
   strong-convexity conjugate duality.

## Main declarations

* `perspectiveDomain`, `perspectiveCone`, `perspectiveFun`, `perspectiveFun_eq_realPerspective`,
  `convex_perspectiveDomain`, `convexOn_perspectiveCone_perspectiveFun`, `convexOn_perspectiveFun`,
  `hasFDerivAt_perspectiveFun`, `gateauxDeriv_perspectiveFun`,
  `gateauxSecondPartial_perspectiveFun_zero_zero`, `gateauxSecondPartial_perspectiveFun_zero_one`,
  `gateauxSecondPartial_perspectiveFun_one_zero`, `gateauxSecondPartial_perspectiveFun_one_one`,
  `isIsotoneDerivOn_perspectiveFun_Iio`, `monotoneOn_perspectiveFun_of_nonpos`,
  `monotoneOn_perspectiveFun_Iio`, `monotoneOn_perspectiveFun_Iic`
* `lpNormPow`, `lpNormPow_eq_integral`, `convexOn_lpNormPow`, `lpNormPowDerivCLM`,
  `norm_lpNormPowDerivCLM_le`, `hasGateauxDerivAt_lpNormPow`, `gateauxDeriv_lpNormPow`,
  `monotoneOn_lpNormPow`, `isIsotoneDerivOn_lpNormPow`, `lpNormPow_real_properties`,
  `exists_ldownMajorized_lpNormPow_real_witness`
* `contDiffOn_negEntropy_posOrthant`, `exists_strongConvexOn_convexHull_negEntropy_of_isCompact`,
  `exists_strongConvexOn_negEntropy_of_isCompact`, `hasFDerivAt_negEntropy_posOrthant`,
  `gateauxDeriv_negEntropy_posOrthant`, `isIsotoneDerivOn_negEntropy_posOrthant`
* `logSumExp_eq_finset_logSumExp`, `monotone_logSumExp`, `not_strongConvexOn_univ_logSumExp`,
  `restrictedFenchelConjugate_probSimplex_negEntropy`,
  `restrictedFenchelConjugate_probSimplexInt_negEntropy`, `isStronglySmoothOn_univ_logSumExp`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, `main.tex:1296–1372`):

* `\label{ex1}` (`main.tex:1299–1316`): `perspectiveDomain`, `perspectiveCone`, `perspectiveFun`,
  `convexOn_perspectiveFun`, `gateauxDeriv_perspectiveFun`,
  `gateauxSecondPartial_perspectiveFun_zero_one`, `isIsotoneDerivOn_perspectiveFun_Iio`,
  `monotoneOn_perspectiveFun_Iio`, `monotoneOn_perspectiveFun_Iic`.
* `\label{ex4}` (`main.tex:1318–1335`): `lpNormPow`, `lpNormPow_eq_integral`, `convexOn_lpNormPow`,
  `lpNormPowDerivCLM`, `hasGateauxDerivAt_lpNormPow`, `monotoneOn_lpNormPow`,
  `isIsotoneDerivOn_lpNormPow`, `lpNormPow_real_properties`,
  `exists_ldownMajorized_lpNormPow_real_witness`.
* `\label{ex5}` (`main.tex:1337–1354`): `contDiffOn_negEntropy_posOrthant`,
  `exists_strongConvexOn_convexHull_negEntropy_of_isCompact`,
  `exists_strongConvexOn_negEntropy_of_isCompact`, `hasFDerivAt_negEntropy_posOrthant`,
  `gateauxDeriv_negEntropy_posOrthant`, `isIsotoneDerivOn_negEntropy_posOrthant`.
* `\label{ex6}` (`main.tex:1356–1372`): `logSumExp_eq_finset_logSumExp`, `monotone_logSumExp`,
  `not_strongConvexOn_univ_logSumExp`, `restrictedFenchelConjugate_probSimplex_negEntropy`,
  `restrictedFenchelConjugate_probSimplexInt_negEntropy`, `isStronglySmoothOn_univ_logSumExp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11605

open Convex Filter Finset Function MeasureTheory Metric Set
open scoped Topology ContDiff ENNReal InnerProductSpace RealInnerProductSpace

/-! ### 1. Perspective functions on planar cones and ray-closed intervals -/

section PerspectiveExample

/-- Cartesian perspective domain `I × (0, ∞)` in `EuclideanSpace ℝ (Fin 2)`. -/
def perspectiveDomain (I : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ I ∧ 0 < u 1}

theorem perspectiveDomain_def (I : Set ℝ) :
    perspectiveDomain I = {u | u 0 ∈ I ∧ 0 < u 1} := by rw [perspectiveDomain]

@[simp, grind =]
theorem mem_perspectiveDomain_iff {I : Set ℝ} {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ perspectiveDomain I ↔ u 0 ∈ I ∧ 0 < u 1 := by rw [perspectiveDomain_def]; rfl

/-- Open-ray perspective cone `{u | u 0 / u 1 ∈ I ∧ 0 < u 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
def perspectiveCone (I : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 / u 1 ∈ I ∧ 0 < u 1}

theorem perspectiveCone_def (I : Set ℝ) :
    perspectiveCone I = {u | u 0 / u 1 ∈ I ∧ 0 < u 1} := by rw [perspectiveCone]

@[simp, grind =]
theorem mem_perspectiveCone_iff {I : Set ℝ} {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ perspectiveCone I ↔ u 0 / u 1 ∈ I ∧ 0 < u 1 := by rw [perspectiveCone_def]; rfl

/-- Planar perspective function `u ↦ u 1 * f (u 0 / u 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def perspectiveFun (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 1 * f (u 0 / u 1)

theorem perspectiveFun_def (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    perspectiveFun f u = u 1 * f (u 0 / u 1) := by rw [perspectiveFun]

@[simp, grind =]
theorem perspectiveFun_apply (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    perspectiveFun f u = u 1 * f (u 0 / u 1) := perspectiveFun_def f u

/-- Agreement of `perspectiveFun f u` with `TauCeti.realPerspective f (u 0, u 1)` on `0 < u 1`. -/
theorem perspectiveFun_eq_realPerspective (f : ℝ → ℝ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : 0 < u 1) :
    perspectiveFun f u = TauCeti.realPerspective f (u 0, u 1) := by
  rw [perspectiveFun_apply, TauCeti.realPerspective_of_pos f hu, smul_eq_mul, inv_mul_eq_div]

/-- When `I` is closed under division by positive scalars, `perspectiveDomain I` is contained in
`perspectiveCone I`. -/
theorem perspectiveDomain_subset_perspectiveCone {I : Set ℝ}
    (hscale : ∀ x ∈ I, ∀ y : ℝ, 0 < y → x / y ∈ I) :
    perspectiveDomain I ⊆ perspectiveCone I := fun _ hu ↦
  mem_perspectiveCone_iff.mpr ⟨hscale _ (mem_perspectiveDomain_iff.mp hu).1 _
    (mem_perspectiveDomain_iff.mp hu).2, (mem_perspectiveDomain_iff.mp hu).2⟩

/-- On `Set.Iio 0 = (-∞, 0)`, `perspectiveDomain` and `perspectiveCone` coincide. -/
theorem perspectiveDomain_Iio_eq_perspectiveCone :
    perspectiveDomain (Set.Iio 0) = perspectiveCone (Set.Iio 0) := by
  ext u
  simp only [mem_perspectiveDomain_iff, mem_perspectiveCone_iff, Set.mem_Iio]
  refine and_congr_left fun hu1 ↦ ⟨fun hu0 ↦ div_neg_of_neg_of_pos hu0 hu1, fun hdiv ↦ ?_⟩
  have hmul := mul_neg_of_neg_of_pos hdiv hu1
  rwa [div_mul_cancel₀ (u 0) hu1.ne'] at hmul

/-- For any convex set `I ⊆ ℝ`, `perspectiveDomain I = I × (0, ∞)` is convex. -/
theorem convex_perspectiveDomain {I : Set ℝ} (hI : Convex ℝ I) :
    Convex ℝ (perspectiveDomain I) := by
  intro u hu v hv a b ha hb hab
  rw [mem_perspectiveDomain_iff] at hu hv ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨hI hu.1 hv.1 ha hb hab, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using hv.2
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu.2) (mul_nonneg hb hv.2.le)

/-- If `I ⊆ ℝ` is open, `perspectiveDomain I` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_perspectiveDomain {I : Set ℝ} (hI : IsOpen I) :
    IsOpen (perspectiveDomain I) := by
  rw [perspectiveDomain_def]
  exact (hI.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- If `I ⊆ ℝ` is open, `perspectiveCone I` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_perspectiveCone {I : Set ℝ} (hI : IsOpen I) :
    IsOpen (perspectiveCone I) := by
  have hU : IsOpen {u : EuclideanSpace ℝ (Fin 2) | 0 < u 1} :=
    isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hcont : ContinuousOn (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 / u 1) {u | 0 < u 1} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn.div
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn fun _ hu ↦ ne_of_gt hu
  have heq : perspectiveCone I =
      {u : EuclideanSpace ℝ (Fin 2) | 0 < u 1} ∩ (fun u ↦ u 0 / u 1) ⁻¹' I := by
    ext u; simp [and_comm]
  rw [heq]
  exact hcont.isOpen_inter_preimage hU hI

/-- Joint convexity of `perspectiveFun f` on `perspectiveCone I` for any `ConvexOn ℝ I f`. -/
theorem convexOn_perspectiveCone_perspectiveFun {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) :
    ConvexOn ℝ (perspectiveCone I) (perspectiveFun f) := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.prod (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have hcomp := (TauCeti.convexOn_realPerspective hf).comp_linearMap L
  have hdom : L ⁻¹' {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ I} = perspectiveCone I := by
    ext u; simp [L, smul_eq_mul, inv_mul_eq_div, and_comm]
  rw [hdom] at hcomp
  refine ⟨hcomp.1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hineq := hcomp.2 hu hv ha hb hab
  have hcomb := hcomp.1 hu hv ha hb hab
  simp only [Function.comp_apply, L, LinearMap.prod_apply, Function.prod_apply,
    ContinuousLinearMap.coe_coe, PiLp.proj_apply] at hineq
  rwa [← perspectiveFun_eq_realPerspective f (mem_perspectiveCone_iff.mp hcomb).2,
    ← perspectiveFun_eq_realPerspective f (mem_perspectiveCone_iff.mp hu).2,
    ← perspectiveFun_eq_realPerspective f (mem_perspectiveCone_iff.mp hv).2] at hineq

/-- Joint convexity of `perspectiveFun f` on `perspectiveDomain I = I × (0, ∞)` whenever
`ConvexOn ℝ I f` and `I` is closed under division by positive scalars (simultaneously covering
`Set.Iic 0`, `Set.Ici 0`, `Set.univ`, `Set.Iio 0`, and `Set.Ioi 0`). -/
theorem convexOn_perspectiveFun {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f)
    (hscale : ∀ x ∈ I, ∀ y : ℝ, 0 < y → x / y ∈ I) :
    ConvexOn ℝ (perspectiveDomain I) (perspectiveFun f) :=
  (convexOn_perspectiveCone_perspectiveFun hf).subset
    (perspectiveDomain_subset_perspectiveCone hscale) (convex_perspectiveDomain hf.1)

private lemma hasFDerivAt_coord_quotient {u : EuclideanSpace ℝ (Fin 2)} (hu1 : 0 < u 1) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 / z 1)
      ((1 / u 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        (u 0 / u 1 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)
  have hinv := (hasDerivAt_inv hu1.ne').comp_hasFDerivAt u hp1
  refine ((hp0.mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (div_eq_mul_inv (z 0) (z 1)).symm)).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, Function.comp_apply, PiLp.proj_apply, smul_eq_mul]
  field_simp [hu1.ne']
  ring

/-- If `ContDiffOn ℝ 2 f I`, then `perspectiveFun f` is `C^2` on `perspectiveCone I`. -/
theorem contDiffOn_perspectiveCone_perspectiveFun {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) :
    ContDiffOn ℝ 2 (perspectiveFun f) (perspectiveCone I) := by
  have hquot : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 / z 1)
      (perspectiveCone I) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.div
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
      fun _ hz ↦ (mem_perspectiveCone_iff.mp hz).2.ne'
  have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 / z 1) (perspectiveCone I) I :=
    fun _ hz ↦ (mem_perspectiveCone_iff.mp hz).1
  have hprod := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn.mul
    (hf.comp hquot hmaps)
  exact hprod.congr fun z _ ↦ perspectiveFun_def f z

/-- Explicit Fréchet derivative of `perspectiveFun f` at `u ∈ perspectiveCone I` when `I` is open
and `ContDiffOn ℝ 1 f I`. -/
theorem hasFDerivAt_perspectiveFun {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f I) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ perspectiveCone I) :
    HasFDerivAt (perspectiveFun f)
      (deriv f (u 0 / u 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (-(u 0 / u 1) * deriv f (u 0 / u 1) + f (u 0 / u 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
  obtain ⟨huI, hu1⟩ := mem_perspectiveCone_iff.mp hu
  have hdf : HasDerivAt f (deriv f (u 0 / u 1)) (u 0 / u 1) :=
    ((hf.contDiffAt (hI.mem_nhds huI)).differentiableAt one_ne_zero).hasDerivAt
  have hcomp := hdf.comp_hasFDerivAt u (hasFDerivAt_coord_quotient hu1)
  have hmul := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)).mul hcomp
  refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    (perspectiveFun_def f z).symm)).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, Function.comp_apply, PiLp.proj_apply, smul_eq_mul]
  field_simp [hu1.ne']
  ring

/-- Directional Gâteaux differential formula for `perspectiveFun f` on `perspectiveCone I`. -/
theorem gateauxDeriv_perspectiveFun {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f I) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ perspectiveCone I)
    (v : EuclideanSpace ℝ (Fin 2)) :
    _root_.gateauxDeriv ℝ (perspectiveFun f) u v =
      deriv f (u 0 / u 1) * v 0 +
        (-(u 0 / u 1) * deriv f (u 0 / u 1) + f (u 0 / u 1)) * v 1 := by
  rw [(hasFDerivAt_perspectiveFun hI hf hu).hasGateauxDerivAt.gateauxDeriv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]

/-- First partial derivative `∂_0 (perspectiveFun f)(u) = f'(u 0 / u 1)` on `perspectiveCone I`. -/
theorem gateauxDeriv_perspectiveFun_single_zero {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f I) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ perspectiveCone I) :
    _root_.gateauxDeriv ℝ (perspectiveFun f) u (EuclideanSpace.single 0 1) =
      deriv f (u 0 / u 1) := by
  rw [gateauxDeriv_perspectiveFun hI hf hu]
  simp

/-- First partial derivative `∂_1 (perspectiveFun f)(u) = -(u 0 / u 1) f'(u 0 / u 1) + f(u 0 / u 1)`
on `perspectiveCone I`. -/
theorem gateauxDeriv_perspectiveFun_single_one {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f I) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ perspectiveCone I) :
    _root_.gateauxDeriv ℝ (perspectiveFun f) u (EuclideanSpace.single 1 1) =
      -(u 0 / u 1) * deriv f (u 0 / u 1) + f (u 0 / u 1) := by
  rw [gateauxDeriv_perspectiveFun hI hf hu]
  simp

private lemma hasFDerivAt_partial_zero_perspectiveFun {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ perspectiveCone I) :
    HasFDerivAt
      (fun z ↦ _root_.gateauxDeriv ℝ (perspectiveFun f) z (EuclideanSpace.single 0 1))
      (deriv (deriv f) (u 0 / u 1) •
        ((1 / u 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
          (u 0 / u 1 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) u := by
  obtain ⟨huI, hu1⟩ := mem_perspectiveCone_iff.mp hu
  have hdf' : HasDerivAt (deriv f) (deriv (deriv f) (u 0 / u 1)) (u 0 / u 1) :=
    (((hf.deriv_of_isOpen hI (by norm_num)).contDiffAt
      (hI.mem_nhds huI)).differentiableAt one_ne_zero).hasDerivAt
  have hcomp := hdf'.comp_hasFDerivAt u (hasFDerivAt_coord_quotient hu1)
  have hev : (fun z ↦ deriv f (z 0 / z 1)) =ᶠ[𝓝 u]
      (fun z ↦ _root_.gateauxDeriv ℝ (perspectiveFun f) z (EuclideanSpace.single 0 1)) := by
    filter_upwards [(isOpen_perspectiveCone hI).mem_nhds hu] with z hz
    exact (gateauxDeriv_perspectiveFun_single_zero hI (hf.of_le (by norm_num)) hz).symm
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext v; simp [smul_eq_mul, mul_sub]

private lemma hasFDerivAt_partial_one_perspectiveFun {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ perspectiveCone I) :
    HasFDerivAt
      (fun z ↦ _root_.gateauxDeriv ℝ (perspectiveFun f) z (EuclideanSpace.single 1 1))
      ((-(u 0 / u 1) * deriv (deriv f) (u 0 / u 1)) •
        ((1 / u 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
          (u 0 / u 1 ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) u := by
  obtain ⟨huI, hu1⟩ := mem_perspectiveCone_iff.mp hu
  set t : ℝ := u 0 / u 1
  have hdf : HasDerivAt f (deriv f t) t :=
    ((hf.contDiffAt (hI.mem_nhds huI)).differentiableAt two_ne_zero).hasDerivAt
  have hdf' : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    (((hf.deriv_of_isOpen hI (by norm_num)).contDiffAt
      (hI.mem_nhds huI)).differentiableAt one_ne_zero).hasDerivAt
  have h1d : HasDerivAt (fun s : ℝ ↦ -s * deriv f s + f s) (-t * deriv (deriv f) t) t := by
    convert ((hasDerivAt_id t).neg.mul hdf').add hdf using 1
    · ext s; simp
    · simp
  have hcomp := h1d.comp_hasFDerivAt u (hasFDerivAt_coord_quotient hu1)
  have hev : (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(z 0 / z 1) * deriv f (z 0 / z 1) +
        f (z 0 / z 1)) =ᶠ[𝓝 u]
      (fun z ↦ _root_.gateauxDeriv ℝ (perspectiveFun f) z (EuclideanSpace.single 1 1)) := by
    filter_upwards [(isOpen_perspectiveCone hI).mem_nhds hu] with z hz
    exact (gateauxDeriv_perspectiveFun_single_one hI (hf.of_le (by norm_num)) hz).symm
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext v; simp [t, smul_eq_mul, mul_sub]

/-- Second partial derivative `∂²_{0,0} (perspectiveFun f)(u) = (1 / u 1) * f''(u 0 / u 1)`. -/
theorem gateauxSecondPartial_perspectiveFun_zero_zero {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ perspectiveCone I) :
    gateauxSecondPartial (perspectiveFun f) 0 0 u =
      (1 / u 1) * deriv (deriv f) (u 0 / u 1) := by
  rw [gateauxSecondPartial_def,
    (hasFDerivAt_partial_zero_perspectiveFun hI hf hu).hasGateauxDerivAt.gateauxDeriv]
  simp only [smul_apply, sub_apply, PiLp.proj_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, smul_eq_mul, mul_zero, sub_zero, mul_one]
  ring

/-- Mixed second partial `∂²_{0,1} (perspectiveFun f)(u) = -(u 0 / u 1 ^ 2) * f''(u 0 / u 1)`. -/
theorem gateauxSecondPartial_perspectiveFun_zero_one {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ perspectiveCone I) :
    gateauxSecondPartial (perspectiveFun f) 0 1 u =
      -(u 0 / u 1 ^ 2) * deriv (deriv f) (u 0 / u 1) := by
  obtain ⟨_, hu1⟩ := mem_perspectiveCone_iff.mp hu
  rw [gateauxSecondPartial_def,
    (hasFDerivAt_partial_one_perspectiveFun hI hf hu).hasGateauxDerivAt.gateauxDeriv]
  simp only [smul_apply, sub_apply, PiLp.proj_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, smul_eq_mul, mul_zero, sub_zero, mul_one]
  field_simp [hu1.ne']

/-- Mixed second partial `∂²_{1,0} (perspectiveFun f)(u) = -(u 0 / u 1 ^ 2) * f''(u 0 / u 1)`. -/
theorem gateauxSecondPartial_perspectiveFun_one_zero {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ perspectiveCone I) :
    gateauxSecondPartial (perspectiveFun f) 1 0 u =
      -(u 0 / u 1 ^ 2) * deriv (deriv f) (u 0 / u 1) := by
  rw [gateauxSecondPartial_def,
    (hasFDerivAt_partial_zero_perspectiveFun hI hf hu).hasGateauxDerivAt.gateauxDeriv]
  simp only [smul_apply, sub_apply, PiLp.proj_apply, PiLp.single_apply, Fin.isValue,
    zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero, zero_sub, mul_one]
  ring

/-- Second partial derivative
`∂²_{1,1} (perspectiveFun f)(u) = (u 0 ^ 2 / u 1 ^ 3) * f''(u 0 / u 1)`. -/
theorem gateauxSecondPartial_perspectiveFun_one_one {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f I) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ perspectiveCone I) :
    gateauxSecondPartial (perspectiveFun f) 1 1 u =
      (u 0 ^ 2 / u 1 ^ 3) * deriv (deriv f) (u 0 / u 1) := by
  obtain ⟨_, hu1⟩ := mem_perspectiveCone_iff.mp hu
  rw [gateauxSecondPartial_def,
    (hasFDerivAt_partial_one_perspectiveFun hI hf hu).hasGateauxDerivAt.gateauxDeriv]
  simp only [smul_apply, sub_apply, PiLp.proj_apply, PiLp.single_apply, Fin.isValue,
    zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero, zero_sub, mul_one]
  field_simp [hu1.ne']

/-- On `(-∞, 0) × (0, ∞)`, every `C^2` convex function `f : (-∞, 0) → ℝ` yields an isotone Gâteaux
differential for `perspectiveFun f`. -/
theorem isIsotoneDerivOn_perspectiveFun_Iio {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ 2 f (Set.Iio 0))
    (hf_conv : ConvexOn ℝ (Set.Iio 0) f) :
    IsIsotoneDerivOn (perspectiveFun f) (perspectiveDomain (Set.Iio 0)) := by
  rw [perspectiveDomain_Iio_eq_perspectiveCone]
  have hopen : IsOpen (perspectiveCone (Set.Iio 0)) := isOpen_perspectiveCone isOpen_Iio
  have hC2 := contDiffOn_perspectiveCone_perspectiveFun hf_cd
  have hdiff₁ : GateauxDifferentiableOn (perspectiveFun f) (perspectiveCone (Set.Iio 0)) :=
    gateauxDifferentiableOn_of_differentiableOn (hC2.of_le (by norm_num)).differentiableOn_one
      hopen
  have hdiff₂ : GateauxDifferentiableOn (_root_.gateauxDeriv ℝ (perspectiveFun f))
      (perspectiveCone (Set.Iio 0)) := by
    refine gateauxDifferentiableOn_def _ _ |>.mpr fun z hz ↦ ?_
    have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (perspectiveFun f) w := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact (hC2.contDiffAt (hopen.mem_nhds hw)).differentiableAt two_ne_zero
    have hf2 : HasFDerivAt (_root_.gateauxDeriv ℝ (perspectiveFun f))
        (fderiv ℝ (fderiv ℝ (perspectiveFun f)) z) z :=
      (((hC2.contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
        (hev.mono fun _ hw ↦ hw.gateauxDeriv_eq_fderiv)
    exact hf2.hasGateauxDerivAt.gateauxDifferentiableAt
  rw [isIsotoneDerivOn_iff_mixed_gateauxSecondPartial_nonneg_of_convexOn hopen
    (convexOn_perspectiveCone_perspectiveFun hf_conv) hdiff₁ hdiff₂]
  intro i j hij u hu
  obtain ⟨hu_div, hu1⟩ := mem_perspectiveCone_iff.mp hu
  have hu0 : u 0 < 0 := by
    have hmul := mul_neg_of_neg_of_pos (Set.mem_Iio.mp hu_div) hu1
    rwa [div_mul_cancel₀ (u 0) hu1.ne'] at hmul
  have hf''_nonneg : 0 ≤ deriv (deriv f) (u 0 / u 1) := by
    have hmono : MonotoneOn (deriv f) (Set.Iio 0) :=
      hf_conv.monotoneOn_deriv fun t ht ↦
        ((hf_cd.contDiffAt (isOpen_Iio.mem_nhds ht)).differentiableAt two_ne_zero)
    have hcd1 : ContDiffOn ℝ 1 (deriv f) (Set.Iio 0) :=
      hf_cd.deriv_of_isOpen isOpen_Iio (by norm_num)
    have hd2 := ((hcd1.contDiffAt (isOpen_Iio.mem_nhds hu_div)).differentiableAt
      one_ne_zero).hasDerivAt
    refine ge_of_tendsto hd2.tendsto_slope_zero_right ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_Iio.mem_nhds (neg_pos.mpr (Set.mem_Iio.mp hu_div))),
      self_mem_nhdsWithin] with s hs_lt (hs0 : 0 < s)
    have hs_mem : u 0 / u 1 + s ∈ Set.Iio 0 :=
      Set.mem_Iio.mpr (by linarith [Set.mem_Iio.mp hs_lt])
    exact smul_nonneg (inv_nonneg.mpr hs0.le)
      (sub_nonneg.mpr (hmono hu_div hs_mem (le_add_of_nonneg_right hs0.le)))
  have hcoef : 0 ≤ -(u 0 / u 1 ^ 2) := by
    rw [← neg_div]; exact div_nonneg (neg_nonneg.mpr hu0.le) (sq_nonneg _)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact absurd rfl hij
  · rw [gateauxSecondPartial_perspectiveFun_zero_one isOpen_Iio hf_cd hu]
    exact mul_nonneg hcoef hf''_nonneg
  · rw [gateauxSecondPartial_perspectiveFun_one_zero isOpen_Iio hf_cd hu]
    exact mul_nonneg hcoef hf''_nonneg
  · exact absurd rfl hij

/-- Order monotonicity of `perspectiveFun f` on `perspectiveDomain I` for any nonpositive ray-closed
interval `I ⊆ Set.Iic 0` whenever `f` is nonnegative and monotone on `I`. -/
theorem monotoneOn_perspectiveFun_of_nonpos {I : Set ℝ} (hI_nonpos : I ⊆ Set.Iic 0)
    (hscale : ∀ x ∈ I, ∀ y : ℝ, 0 < y → x / y ∈ I) {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ∈ I, 0 ≤ f t) (hf_mono : MonotoneOn f I) :
    MonotoneOn (perspectiveFun f) (perspectiveDomain I) := by
  intro u hu v hv huv
  obtain ⟨hu0, hu1⟩ := mem_perspectiveDomain_iff.mp hu
  obtain ⟨hv0, hv1⟩ := mem_perspectiveDomain_iff.mp hv
  have hxy0 : u 0 ≤ v 0 := huv 0
  have hxy1 : u 1 ≤ v 1 := huv 1
  have hv0_le : v 0 ≤ 0 := hI_nonpos hv0
  have hdiv_le : u 0 / u 1 ≤ v 0 / v 1 := by
    have h1 : u 0 / u 1 ≤ v 0 / u 1 := div_le_div_of_nonneg_right hxy0 hu1.le
    have h2 : v 0 / u 1 ≤ v 0 / v 1 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left (inv_anti₀ hu1 hxy1) hv0_le
    exact h1.trans h2
  have hfu_nonneg : 0 ≤ f (u 0 / u 1) := hf_nonneg _ (hscale _ hu0 _ hu1)
  have hf_le : f (u 0 / u 1) ≤ f (v 0 / v 1) :=
    hf_mono (hscale _ hu0 _ hu1) (hscale _ hv0 _ hv1) hdiv_le
  rw [perspectiveFun_apply, perspectiveFun_apply]
  exact mul_le_mul hxy1 hf_le hfu_nonneg hv1.le

/-- Order monotonicity of `perspectiveFun f` on `(-∞, 0) × (0, ∞)` when `0 ≤ f` and `MonotoneOn f`
on `(-∞, 0)`. -/
theorem monotoneOn_perspectiveFun_Iio {f : ℝ → ℝ} (hf_nonneg : ∀ t ∈ Set.Iio (0 : ℝ), 0 ≤ f t)
    (hf_mono : MonotoneOn f (Set.Iio 0)) :
    MonotoneOn (perspectiveFun f) (perspectiveDomain (Set.Iio 0)) :=
  monotoneOn_perspectiveFun_of_nonpos Set.Iio_subset_Iic_self
    (fun _ hx _ hy ↦ div_neg_of_neg_of_pos hx hy) hf_nonneg hf_mono

/-- Order monotonicity of `perspectiveFun f` on `(-∞, 0] × (0, ∞)` when `0 ≤ f` and `MonotoneOn f`
on `(-∞, 0]`. -/
theorem monotoneOn_perspectiveFun_Iic {f : ℝ → ℝ} (hf_nonneg : ∀ t ∈ Set.Iic (0 : ℝ), 0 ≤ f t)
    (hf_mono : MonotoneOn f (Set.Iic 0)) :
    MonotoneOn (perspectiveFun f) (perspectiveDomain (Set.Iic 0)) :=
  monotoneOn_perspectiveFun_of_nonpos Subset.rfl
    (fun _ hx _ hy ↦ div_nonpos_of_nonpos_of_nonneg hx hy.le) hf_nonneg hf_mono

end PerspectiveExample

/-! ### 2. `L^p` norm power functional, Gâteaux differential, and positive-cone isotonicity -/

section LpNormPowExample

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The `p`-th power of the `L^p(μ)` norm, `Φ(f) = ‖f‖ ^ p`. -/
noncomputable def lpNormPow (p : ℝ) (f : Lp ℝ (ENNReal.ofReal p) μ) : ℝ := ‖f‖ ^ p

theorem lpNormPow_def (p : ℝ) (f : Lp ℝ (ENNReal.ofReal p) μ) :
    lpNormPow p f = ‖f‖ ^ p := by rw [lpNormPow]

@[simp, grind =]
theorem lpNormPow_apply (p : ℝ) (f : Lp ℝ (ENNReal.ofReal p) μ) :
    lpNormPow p f = ‖f‖ ^ p := lpNormPow_def p f

/-- Integral representation `‖f‖_p^p = ∫ t, |f t| ^ p ∂μ` for `0 < p`. -/
theorem lpNormPow_eq_integral {p : ℝ} (hp : 0 < p) (f : Lp ℝ (ENNReal.ofReal p) μ) :
    lpNormPow p f = ∫ t, |f t| ^ p ∂μ := by
  have hr := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top f
  rw [ENNReal.toReal_ofReal hp.le] at hr
  rw [lpNormPow_apply, ← hr]
  simp_rw [Real.norm_eq_abs]

/-- Global convexity of `lpNormPow p` on `Lp ℝ (ENNReal.ofReal p) μ` for `1 ≤ p`. -/
theorem convexOn_lpNormPow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNormPow (μ := μ) p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  refine ⟨convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
  simp only [lpNormPow_apply, smul_eq_mul]
  have htri : ‖a • f + b • g‖ ≤ a * ‖f‖ + b * ‖g‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have hmono : ‖a • f + b • g‖ ^ p ≤ (a * ‖f‖ + b * ‖g‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) htri ( zero_le_one.trans hp)
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr (norm_nonneg f))
    (mem_Ici.mpr (norm_nonneg g)) ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hmono.trans hconv

/-- Order monotonicity of `lpNormPow p` on the positive cone `{f | 0 ≤ f}` for `0 ≤ p`. -/
theorem monotoneOn_lpNormPow {p : ℝ} (hp : 0 ≤ p) :
    MonotoneOn (lpNormPow (μ := μ) p) {f | 0 ≤ f} := by
  intro f hf g _ hfg
  rw [lpNormPow_apply, lpNormPow_apply]
  have hf0 : 0 ≤ᵐ[μ] f := (Lp.coeFn_nonneg f).mpr hf
  have hfg_ae : f ≤ᵐ[μ] g := (Lp.coeFn_le f g).mpr hfg
  have hnorm_ae : ∀ᵐ t ∂μ, ‖f t‖ ≤ ‖g t‖ := by
    filter_upwards [hf0, hfg_ae] with t hft hfgt
    rw [Real.norm_of_nonneg hft, Real.norm_of_nonneg (hft.trans hfgt)]
    exact hfgt
  have heLp : eLpNorm f (ENNReal.ofReal p) μ ≤ eLpNorm g (ENNReal.ofReal p) μ :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable f) hnorm_ae
  have hnorm_le : ‖f‖ ≤ ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) heLp
  have hf_norm_nonneg : 0 ≤ ‖f‖ := by rw [Lp.norm_def]; positivity
  exact Real.rpow_le_rpow hf_norm_nonneg hnorm_le hp

private lemma norm_abs_rpow_mul_sign {p : ℝ} (hp : 1 < p) (x : ℝ) :
    ‖|x| ^ (p - 1) * Real.sign x‖ = |x| ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, mul_neg_one, norm_neg, Real.norm_of_nonneg (by positivity)]
  · rw [Real.sign_zero, mul_zero, norm_zero, abs_zero, Real.zero_rpow hp1.ne']
  · rw [Real.sign_of_pos hx, mul_one, Real.norm_of_nonneg (by positivity)]

private lemma continuous_abs_rpow_mul_sign {p : ℝ} (hp : 1 < p) :
    Continuous (fun x : ℝ ↦ |x| ^ (p - 1) * Real.sign x) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ (-y) ^ (p - 1) * (-1)) =ᶠ[𝓝 x]
        (fun y : ℝ ↦ |y| ^ (p - 1) * Real.sign y) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      rw [abs_of_neg hy, Real.sign_of_neg hy]
    exact (((continuous_neg.continuousAt.rpow_const (Or.inr hp1.le)).mul
      continuousAt_const)).congr hev
  · rw [ContinuousAt, abs_zero, Real.zero_rpow hp1.ne', zero_mul]
    refine squeeze_zero_norm (a := fun y ↦ |y| ^ (p - 1))
      (fun y ↦ (norm_abs_rpow_mul_sign hp y).le) ?_
    have hc : ContinuousAt (fun y : ℝ ↦ |y| ^ (p - 1)) 0 :=
      continuous_abs.continuousAt.rpow_const (Or.inr hp1.le)
    simpa [Real.zero_rpow hp1.ne'] using hc.tendsto
  · have hev : (fun y : ℝ ↦ y ^ (p - 1)) =ᶠ[𝓝 x]
        (fun y : ℝ ↦ |y| ^ (p - 1) * Real.sign y) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      rw [abs_of_pos hy, Real.sign_of_pos hy, mul_one]
    exact (continuousAt_id.rpow_const (Or.inr hp1.le)).congr hev

private lemma memLp_abs_rpow_sub_one_mul_sign {p : ℝ} (hp : 1 < p)
    (f : Lp ℝ (ENNReal.ofReal p) μ) :
    MemLp (fun t ↦ |f t| ^ (p - 1) * Real.sign (f t))
      (ENNReal.ofReal (Real.conjExponent p)) μ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hdiv : ENNReal.ofReal p / ENNReal.ofReal (p - 1) =
      ENNReal.ofReal (Real.conjExponent p) := by
    rw [← ENNReal.ofReal_div_of_pos hp1, (Real.HolderConjugate.conjExponent hp).conjugate_eq]
  have hbase : MemLp (fun t ↦ ‖f t‖ ^ (p - 1)) (ENNReal.ofReal (Real.conjExponent p)) μ := by
    have h1 := (Lp.memLp f).norm_rpow_div (ENNReal.ofReal (p - 1))
    rwa [ENNReal.toReal_ofReal hp1.le, hdiv] at h1
  have hmeas : AEStronglyMeasurable (fun t ↦ |f t| ^ (p - 1) * Real.sign (f t)) μ :=
    (continuous_abs_rpow_mul_sign hp).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  exact hbase.of_le hmeas (Eventually.of_forall fun t ↦ by
    rw [norm_abs_rpow_mul_sign hp, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs])

private lemma integrable_mul_abs_rpow_sign {p : ℝ} (hp : 1 < p)
    (f h : Lp ℝ (ENNReal.ofReal p) μ) :
    Integrable (fun t ↦ h t * |f t| ^ (p - 1) * Real.sign (f t)) μ := by
  have hpq := Real.HolderConjugate.conjExponent hp
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (Real.conjExponent p)) :=
    ⟨by simpa using hpq.inv_add_inv_ennreal⟩
  have hint := (Lp.memLp h).integrable_mul (memLp_abs_rpow_sub_one_mul_sign hp f)
  exact hint.congr (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)

private lemma abs_integral_mul_abs_rpow_sign_le {p : ℝ} (hp : 1 < p)
    (f h : Lp ℝ (ENNReal.ofReal p) μ) :
    |∫ t, h t * |f t| ^ (p - 1) * Real.sign (f t) ∂μ| ≤ ‖h‖ * ‖f‖ ^ (p - 1) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p
  have hq0 : 0 < q := hpq.symm.pos
  let g : α → ℝ := fun t ↦ |f t| ^ (p - 1) * Real.sign (f t)
  have hg_mem : MemLp g (ENNReal.ofReal q) μ := memLp_abs_rpow_sub_one_mul_sign hp f
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hpq (Lp.memLp h) hg_mem
  have hint_h : (∫ t, ‖h t‖ ^ p ∂μ) ^ (1 / p) = ‖h‖ := by
    have heq : ∫ t, ‖h t‖ ^ p ∂μ = ‖h‖ ^ p := by
      simpa [Real.norm_eq_abs] using (lpNormPow_eq_integral hp0 h).symm
    rw [heq, one_div, Real.rpow_rpow_inv (norm_nonneg h) hp0.ne']
  have hint_g : (∫ t, ‖g t‖ ^ q ∂μ) ^ (1 / q) = ‖f‖ ^ (p - 1) := by
    have hpt : ∀ t, ‖g t‖ ^ q = |f t| ^ p := fun t ↦ by
      rw [norm_abs_rpow_mul_sign hp (f t), ← Real.rpow_mul (abs_nonneg _), hpq.sub_one_mul_conj]
    simp_rw [hpt]
    rw [← lpNormPow_eq_integral hp0 f, lpNormPow_apply, ← Real.rpow_mul (norm_nonneg f),
      one_div, ← div_eq_mul_inv, hpq.div_conj_eq_sub_one]
  calc |∫ t, h t * |f t| ^ (p - 1) * Real.sign (f t) ∂μ|
      = ‖∫ t, h t * g t ∂μ‖ := by
        rw [Real.norm_eq_abs]; congr 1; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only [g]; ring
    _ ≤ ∫ t, ‖h t * g t‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ t, ‖h t‖ * ‖g t‖ ∂μ := integral_congr_ae (Eventually.of_forall fun _ ↦ norm_mul _ _)
    _ ≤ (∫ t, ‖h t‖ ^ p ∂μ) ^ (1 / p) * (∫ t, ‖g t‖ ^ q ∂μ) ^ (1 / q) := hholder
    _ = ‖h‖ * ‖f‖ ^ (p - 1) := by rw [hint_h, hint_g]

/-- Continuous linear functional `h ↦ p * ∫ t, h t * |f t| ^ (p - 1) * Real.sign (f t) ∂μ`
representing the Gâteaux differential of `lpNormPow p` at `f` for `1 < p`. -/
noncomputable def lpNormPowDerivCLM (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : Lp ℝ (ENNReal.ofReal p) μ) : Lp ℝ (ENNReal.ofReal p) μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ p * ∫ t, h t * |f t| ^ (p - 1) * Real.sign (f t) ∂μ
      map_add' := fun h₁ h₂ ↦ by
        have hae : (fun t ↦ (h₁ + h₂) t * |f t| ^ (p - 1) * Real.sign (f t)) =ᵐ[μ]
            fun t ↦ h₁ t * |f t| ^ (p - 1) * Real.sign (f t) +
              h₂ t * |f t| ^ (p - 1) * Real.sign (f t) := by
          filter_upwards [Lp.coeFn_add h₁ h₂] with t ht
          rw [ht, Pi.add_apply]; ring
        rw [integral_congr_ae hae, integral_add (integrable_mul_abs_rpow_sign hp f h₁)
          (integrable_mul_abs_rpow_sign hp f h₂), mul_add]
      map_smul' := fun c h ↦ by
        have hae : (fun t ↦ (c • h) t * |f t| ^ (p - 1) * Real.sign (f t)) =ᵐ[μ]
            fun t ↦ c * (h t * |f t| ^ (p - 1) * Real.sign (f t)) := by
          filter_upwards [Lp.coeFn_smul c h] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul]
        ring }
    (p * ‖f‖ ^ (p - 1))
    fun h ↦ by
      have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0]
      calc p * |∫ t, h t * |f t| ^ (p - 1) * Real.sign (f t) ∂μ|
          ≤ p * (‖h‖ * ‖f‖ ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left (abs_integral_mul_abs_rpow_sign_le hp f h) hp0
        _ = p * ‖f‖ ^ (p - 1) * ‖h‖ := by ring

theorem lpNormPowDerivCLM_def (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f h : Lp ℝ (ENNReal.ofReal p) μ) :
    lpNormPowDerivCLM p hp f h = p * ∫ t, h t * |f t| ^ (p - 1) * Real.sign (f t) ∂μ := by
  rw [lpNormPowDerivCLM]; rfl

@[simp, grind =]
theorem lpNormPowDerivCLM_apply (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f h : Lp ℝ (ENNReal.ofReal p) μ) :
    lpNormPowDerivCLM p hp f h = p * ∫ t, h t * |f t| ^ (p - 1) * Real.sign (f t) ∂μ :=
  lpNormPowDerivCLM_def p hp f h

/-- Operator norm bound `‖lpNormPowDerivCLM p hp f‖ ≤ p * ‖f‖ ^ (p - 1)` for `1 < p`. -/
theorem norm_lpNormPowDerivCLM_le (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : Lp ℝ (ENNReal.ofReal p) μ) :
    ‖lpNormPowDerivCLM p hp f‖ ≤ p * ‖f‖ ^ (p - 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [lpNormPowDerivCLM_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (zero_lt_one.trans hp).le]
  calc p * |∫ t, h t * |f t| ^ (p - 1) * Real.sign (f t) ∂μ|
      ≤ p * (‖h‖ * ‖f‖ ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left (abs_integral_mul_abs_rpow_sign_le hp f h)
          (zero_lt_one.trans hp).le
    _ = p * ‖f‖ ^ (p - 1) * ‖h‖ := by ring

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |x| ^ (p - 1) * Real.sign x) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hd : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-x) ^ (p - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.mpr hx).ne')).comp x
        (hasDerivAt_id x).neg
    have hev : (fun t : ℝ ↦ (-t) ^ p) =ᶠ[𝓝 x] (fun t : ℝ ↦ |t| ^ p) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
      rw [abs_of_neg ht]
    simpa only [abs_of_neg hx, Real.sign_of_neg hx] using hd.congr_of_eventuallyEq hev.symm
  · rw [Real.sign_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
    have hc : ContinuousAt (fun h : ℝ ↦ |h| ^ (p - 1)) 0 :=
      continuous_abs.continuousAt.rpow_const (Or.inr hp1.le)
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1.ne'] using hc.tendsto
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with h hh
    simp only [zero_add, abs_zero, Real.zero_rpow hp0.ne', smul_zero, sub_zero,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) p)]
    rcases eq_or_ne h 0 with rfl | hne
    · simp [Real.zero_rpow hp0.ne']
    · have hsplit : |h| ^ p = |h| ^ (p - 1) * |h| := by
        rw [← Real.rpow_add_one (abs_pos.mpr hne).ne' (p - 1), sub_add_cancel]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hd : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hev : (fun t : ℝ ↦ t ^ p) =ᶠ[𝓝 x] (fun t : ℝ ↦ |t| ^ p) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      rw [abs_of_pos ht]
    simpa only [abs_of_pos hx, Real.sign_of_pos hx, mul_one] using
      hd.congr_of_eventuallyEq hev.symm

/-- Gâteaux differentiability of `lpNormPow p` on `Lp ℝ (ENNReal.ofReal p) μ` for `1 < p`, with
derivative `lpNormPowDerivCLM p hp f`. -/
theorem hasGateauxDerivAt_lpNormPow (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f : Lp ℝ (ENNReal.ofReal p) μ) :
    _root_.HasGateauxDerivAt (lpNormPow p) (lpNormPowDerivCLM p hp f) f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine _root_.hasGateauxDerivAt_iff.mpr fun h ↦ ?_
  let F : ℝ → α → ℝ := fun s t ↦ |f t + s * h t| ^ p
  let F' : ℝ → α → ℝ := fun s t ↦
    p * h t * |f t + s * h t| ^ (p - 1) * Real.sign (f t + s * h t)
  let bound : α → ℝ := fun t ↦ p * (|h t| * (|f t| + |h t|) ^ (p - 1))
  have hline_eq : ∀ s : ℝ, lpNormPow p (f + s • h) = ∫ t, F s t ∂μ := fun s ↦ by
    rw [lpNormPow_eq_integral hp0]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f (s • h), Lp.coeFn_smul s h] with t hadd hsmul
    dsimp only [F]
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) μ := fun s ↦ by
    have hc : Continuous (fun p_pair : ℝ × ℝ ↦ |p_pair.1 + s * p_pair.2| ^ p) :=
      (continuous_fst.add (continuous_const.mul continuous_snd)).abs.rpow_const
        fun _ ↦ Or.inr hp0.le
    exact hc.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).prodMk (Lp.aestronglyMeasurable h))
  have hF0_int : Integrable (F 0) μ := by
    have hr := (Lp.memLp f).norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le, memLp_one_iff_integrable] at hr
    exact hr.congr (Eventually.of_forall fun t ↦ by simp [F, Real.norm_eq_abs])
  have hF'0_int : Integrable (F' 0) μ := by
    refine ((integrable_mul_abs_rpow_sign hp f h).const_mul p).congr
      (Eventually.of_forall fun t ↦ ?_)
    simp only [F', zero_mul, add_zero]; ring
  have hbound_int : Integrable bound μ := by
    have hpq := Real.HolderConjugate.conjExponent hp
    let _ : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (Real.conjExponent p)) :=
      ⟨by simpa using hpq.inv_add_inv_ennreal⟩
    have hsum_lp : MemLp (fun t ↦ |f t| + |h t|) (ENNReal.ofReal p) μ :=
      MemLp.ae_eq (Eventually.of_forall fun t ↦ by simp [Pi.add_apply, Real.norm_eq_abs])
        ((Lp.memLp f).norm.add (Lp.memLp h).norm)
    have hdiv : ENNReal.ofReal p / ENNReal.ofReal (p - 1) =
        ENNReal.ofReal (Real.conjExponent p) := by
      rw [← ENNReal.ofReal_div_of_pos hp1, hpq.conjugate_eq]
    have hrpow_lq : MemLp (fun t ↦ (|f t| + |h t|) ^ (p - 1))
        (ENNReal.ofReal (Real.conjExponent p)) μ := by
      have h1 := hsum_lp.norm_rpow_div (ENNReal.ofReal (p - 1))
      rw [ENNReal.toReal_ofReal hp1.le, hdiv] at h1
      exact MemLp.ae_eq (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (by positivity)]) h1
    have habs_h : MemLp (fun t ↦ |h t|) (ENNReal.ofReal p) μ :=
      MemLp.ae_eq (Eventually.of_forall fun t ↦ Real.norm_eq_abs (h t)) (Lp.memLp h).norm
    exact (habs_h.integrable_mul hrpow_lq).const_mul p
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball (0 : ℝ) 1) (x₀ := (0 : ℝ)) (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall hF_meas)
    hF0_int
    hF'0_int.aestronglyMeasurable
    (Eventually.of_forall fun t s hs ↦ by
      have hs_le : |s| ≤ 1 := by
        have hlt : |s| < 1 := by simpa [Metric.mem_ball] using hs
        exact hlt.le
      have htri : |f t + s * h t| ≤ |f t| + |h t| := calc
        |f t + s * h t| ≤ |f t| + |s * h t| := abs_add_le _ _
        _ = |f t| + |s| * |h t| := by rw [abs_mul]
        _ ≤ |f t| + 1 * |h t| :=
          add_le_add_right (mul_le_mul_of_nonneg_right hs_le (abs_nonneg _)) _
        _ = |f t| + |h t| := by ring
      have hnorm_F' : ‖F' s t‖ = p * |h t| * |f t + s * h t| ^ (p - 1) := by
        dsimp only [F']
        rw [mul_assoc (p * h t), norm_mul, norm_abs_rpow_mul_sign hp, norm_mul,
          Real.norm_of_nonneg hp0.le, Real.norm_eq_abs]
      rw [hnorm_F']
      dsimp only [bound]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) htri hp1.le) (mul_nonneg hp0.le (abs_nonneg _)))
    hbound_int
    (Eventually.of_forall fun t s _ ↦ by
      have h1 := (hasDerivAt_abs_rpow hp (f t + s * h t)).comp s
        (((hasDerivAt_id s).mul_const (h t)).const_add (f t))
      refine h1.congr_deriv ?_
      dsimp only [F']; ring)
  have hint_eq : ∫ t, F' 0 t ∂μ = lpNormPowDerivCLM p hp f h := by
    rw [lpNormPowDerivCLM_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [F', zero_mul, add_zero]; ring
  change HasDerivAt (fun s : ℝ ↦ lpNormPow p (f + s • h)) (lpNormPowDerivCLM p hp f h) 0
  rw [funext hline_eq, ← hint_eq]
  exact hdom.2

/-- Global Gâteaux differentiability of `lpNormPow p` for `1 < p`. -/
theorem gateauxDifferentiableOn_lpNormPow (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (C : Set (Lp ℝ (ENNReal.ofReal p) μ)) :
    GateauxDifferentiableOn (lpNormPow (μ := μ) p) C :=
  gateauxDifferentiableOn_def _ C |>.mpr fun f _ ↦
    (hasGateauxDerivAt_lpNormPow p hp f).gateauxDifferentiableAt

/-- Explicit formula for `_root_.gateauxDeriv ℝ (lpNormPow p) f h` for `1 < p`. -/
theorem gateauxDeriv_lpNormPow (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (f h : Lp ℝ (ENNReal.ofReal p) μ) :
    _root_.gateauxDeriv ℝ (lpNormPow p) f h =
      p * ∫ t, h t * |f t| ^ (p - 1) * Real.sign (f t) ∂μ := by
  rw [(hasGateauxDerivAt_lpNormPow p hp f).gateauxDeriv, lpNormPowDerivCLM_apply]

/-- Isotonicity of the Gâteaux differential of `lpNormPow p` on the positive cone `{f | 0 ≤ f}`
for `1 < p`. -/
theorem isIsotoneDerivOn_lpNormPow (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    IsIsotoneDerivOn (lpNormPow (μ := μ) p) {f | 0 ≤ f} := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine isIsotoneDerivOn_def _ _ |>.mpr fun f hf g _ hfg ↦
    operatorConeLe_def _ _ |>.mpr fun h hh ↦ ?_
  rw [gateauxDeriv_lpNormPow p hp f h, gateauxDeriv_lpNormPow p hp g h]
  refine mul_le_mul_of_nonneg_left ?_ hp0.le
  refine integral_mono_ae (integrable_mul_abs_rpow_sign hp f h)
    (integrable_mul_abs_rpow_sign hp g h) ?_
  filter_upwards [(Lp.coeFn_nonneg f).mpr hf, (Lp.coeFn_le f g).mpr hfg,
    (Lp.coeFn_nonneg h).mpr hh] with t hft hfgt hht
  have hgt : 0 ≤ g t := hft.trans hfgt
  have hval_nonneg : ∀ x : ℝ, 0 ≤ x → |x| ^ (p - 1) * Real.sign x = x ^ (p - 1) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [Real.sign_zero, mul_zero, Real.zero_rpow hp1.ne']
    · rw [abs_of_pos hx_pos, Real.sign_of_pos hx_pos, mul_one]
  rw [mul_assoc (h t), mul_assoc (h t), hval_nonneg (f t) hft, hval_nonneg (g t) hgt]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hft hfgt hp1.le) hht

/-- Specialization to `L^p(ℝ)` (`volume : Measure ℝ`): for `1 < p`, `lpNormPow p` is globally
convex and Gâteaux differentiable with differential `lpNormPowDerivCLM p hp`, and both
`lpNormPow p` and its differential are isotone on the positive cone `{f | 0 ≤ f}`. -/
theorem lpNormPow_real_properties (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ConvexOn ℝ Set.univ (lpNormPow (μ := (volume : Measure ℝ)) p) ∧
      (∀ f : Lp ℝ (ENNReal.ofReal p) (volume : Measure ℝ),
        _root_.HasGateauxDerivAt (lpNormPow p) (lpNormPowDerivCLM p hp f) f) ∧
      MonotoneOn (lpNormPow (μ := (volume : Measure ℝ)) p) {f | 0 ≤ f} ∧
      IsIsotoneDerivOn (lpNormPow (μ := (volume : Measure ℝ)) p) {f | 0 ≤ f} :=
  ⟨convexOn_lpNormPow hp.le, hasGateauxDerivAt_lpNormPow p hp,
    monotoneOn_lpNormPow (zero_lt_one.trans hp).le, isIsotoneDerivOn_lpNormPow p hp⟩

/-- Infinite-dimensional intended-domain instantiation on `L^2(ℝ)`: explicit distinct nonnegative
step functions on `[0, 1]` (`(2 · 1_{[0,1]}, 1_{[0,1]})` and `(3 · 1_{[0,1]}, 0)`) satisfy
`LDownMajorized` in `{f | 0 ≤ f}` and instantiate `LDownMajorized.convexOn_le` for `lpNormPow 2`
with strict inequality `5 / 2 < 9 / 2`. -/
theorem exists_ldownMajorized_lpNormPow_real_witness :
    ∃ x y : Fin 2 → Lp ℝ (ENNReal.ofReal 2) (volume : Measure ℝ),
      x ≠ y ∧
      (∀ k, 0 ≤ x k) ∧
      (∀ k, 0 ≤ y k) ∧
      LDownMajorized (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x y ∧
      ∑ k : Fin 2, (1 / 2 : ℝ) * lpNormPow 2 (x k) ≤
        ∑ k : Fin 2, (1 / 2 : ℝ) * lpNormPow 2 (y k) ∧
      ∑ k : Fin 2, (1 / 2 : ℝ) * lpNormPow 2 (x k) <
        ∑ k : Fin 2, (1 / 2 : ℝ) * lpNormPow 2 (y k) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  have hmeas : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
  have hfin : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ (⊤ : ℝ≥0∞) := by simp
  let ind : ℝ → Lp ℝ (ENNReal.ofReal 2) (volume : Measure ℝ) :=
    fun c ↦ indicatorConstLp (ENNReal.ofReal 2) hmeas hfin c
  let x : Fin 2 → Lp ℝ (ENNReal.ofReal 2) (volume : Measure ℝ) := ![ind 2, ind 1]
  let y : Fin 2 → Lp ℝ (ENNReal.ofReal 2) (volume : Measure ℝ) := ![ind 3, ind 0]
  have hind_le : ∀ a b : ℝ, a ≤ b → ind a ≤ ind b := fun a b hab ↦ by
    rw [← Lp.coeFn_le]
    filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal 2) (hs := hmeas) (hμs := hfin)
      (c := a), indicatorConstLp_coeFn (p := ENNReal.ofReal 2) (hs := hmeas) (hμs := hfin)
      (c := b)] with t hta htb
    dsimp only [ind] at *
    rw [hta, htb]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht, hab]
  have hind_zero : ind 0 = 0 := by
    have h := TauCeti.indicatorConstLp_smul (p := ENNReal.ofReal 2) hmeas hfin (0 : ℝ) (1 : ℝ)
    simpa [ind] using h
  have hind_norm : ∀ c : ℝ, 0 ≤ c → lpNormPow 2 (ind c) = c ^ 2 := fun c hc ↦ by
    rw [lpNormPow_apply, norm_indicatorConstLp (by norm_num) ENNReal.ofReal_ne_top]
    have hvol : (volume : Measure ℝ).real (Set.Icc (0 : ℝ) 1) = 1 := by
      simp [Measure.real, Real.volume_Icc]
    rw [hvol, Real.one_rpow, mul_one, Real.norm_of_nonneg hc, Real.rpow_two]
  have hne : x ≠ y := by
    intro hxy
    have h0 : ind 2 = ind 3 := congr_fun hxy 0
    have hpow := congrArg (lpNormPow 2) h0
    rw [hind_norm 2 (by norm_num), hind_norm 3 (by norm_num)] at hpow
    norm_num at hpow
  have hx_nonneg : ∀ k : Fin 2, 0 ≤ x k := fun k ↦ by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simpa only [x, Matrix.cons_val_zero, ← hind_zero] using hind_le 0 2 (by norm_num)
    · simpa only [x, Matrix.cons_val_one, Matrix.cons_val_zero, ← hind_zero] using
        hind_le 0 1 (by norm_num)
  have hy_nonneg : ∀ k : Fin 2, 0 ≤ y k := fun k ↦ by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simpa only [y, Matrix.cons_val_zero, ← hind_zero] using hind_le 0 3 (by norm_num)
    · simp only [y, Matrix.cons_val_one, ← hind_zero]; exact le_rfl
  have hsum_eq : ∑ k : Fin 2, (1 / 2 : ℝ) • x k = ∑ k : Fin 2, (1 / 2 : ℝ) • y k := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [x, y, ind, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← TauCeti.indicatorConstLp_smul, smul_eq_mul, indicatorConstLp_add]
    congr 1; norm_num
  have hmaj : LDownMajorized (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) x y := by
    have hw : IsProbWeight (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
      isProbWeight_def _ |>.mpr ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
    have hanti : Antitone x := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact hind_le 1 2 (by norm_num)
      · exact absurd hij (by decide)
      · exact le_rfl
    refine ldownMajorized_def _ x y |>.mpr
      ⟨weakLDownMajorized_def _ x y |>.mpr ⟨hw, hanti, fun n ↦ ?_⟩, hsum_eq⟩
    fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [show Finset.Iic (0 : Fin 2) = {0} by decide, sum_singleton, sum_singleton]
      exact smul_le_smul_of_nonneg_left (hind_le 2 3 (by norm_num)) (by norm_num)
    · rw [show Finset.Iic (1 : Fin 2) = Finset.univ by decide, hsum_eq]
  have hthm4 : ∑ k : Fin 2, (1 / 2 : ℝ) * lpNormPow 2 (x k) ≤
      ∑ k : Fin 2, (1 / 2 : ℝ) * lpNormPow 2 (y k) := by
    simpa only [smul_eq_mul] using hmaj.convexOn_le (C := {f | 0 ≤ f}) hx_nonneg hy_nonneg
      ((convexOn_lpNormPow (by norm_num : (1 : ℝ) ≤ 2)).subset (subset_univ _)
        (fun f hf g hg a b ha hb _ ↦
          show 0 ≤ a • f + b • g from add_nonneg (smul_nonneg ha hf) (smul_nonneg hb hg)))
      (gateauxDifferentiableOn_lpNormPow 2 one_lt_two {f | 0 ≤ f})
      (isIsotoneDerivOn_lpNormPow 2 one_lt_two)
  have hstrict : ∑ k : Fin 2, (1 / 2 : ℝ) * lpNormPow 2 (x k) <
      ∑ k : Fin 2, (1 / 2 : ℝ) * lpNormPow 2 (y k) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      hind_norm 2 (by norm_num), hind_norm 1 (by norm_num),
      hind_norm 3 (by norm_num), hind_norm 0 (by norm_num)]
    norm_num
  exact ⟨x, y, hne, hx_nonneg, hy_nonneg, hmaj, hthm4, hstrict⟩

end LpNormPowExample

/-! ### 3. Negative Shannon entropy on the open positive orthant -/

section NegEntropyExample

/-- `Convex.negEntropy` (`x ↦ ∑ k, x k * log (x k)`) is `C^∞` on `posOrthant N = (0, ∞)^N`. -/
theorem contDiffOn_negEntropy_posOrthant (N : ℕ) :
    ContDiffOn ℝ ∞ (negEntropy (ι := Fin N)) (posOrthant N) := by
  intro x hx
  rw [mem_posOrthant_iff] at hx
  have hsum : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin N) ↦
      ∑ k : Fin N, z k * Real.log (z k)) x :=
    ContDiffAt.sum fun k _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt (x := x)).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt (x := x)).log (hx k).ne')
  exact (hsum.congr_of_eventuallyEq (Eventually.of_forall negEntropy_def)).contDiffWithinAt

private lemma convexOn_mul_log_sub_div_sq {M : ℝ} (hM : 0 < M) :
    ConvexOn ℝ (Set.Icc 0 M) (fun t ↦ t * Real.log t - ((1 / M) / 2) * t ^ 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 M)
    (f' := fun t ↦ Real.log t + 1 - t / M) (f'' := fun t ↦ t⁻¹ - M⁻¹)
    (Real.continuous_mul_log.continuousOn.sub (by fun_prop))
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact ((Real.hasDerivAt_mul_log ht.1.ne').sub
        (by convert (hasDerivAt_pow 2 t).const_mul ((1 / M) / 2) using 1; field_simp [hM.ne']; ring)
      ).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (((Real.hasDerivAt_log ht.1.ne').add_const 1).sub
        (by convert (hasDerivAt_id' t).div_const M using 1; simp)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact sub_nonneg.mpr (inv_anti₀ ht.1 ht.2.le))

private lemma strongConvexOn_negEntropy_Icc_box {N : ℕ} {M : ℝ} (hM : 0 < M) :
    StrongConvexOn {x : EuclideanSpace ℝ (Fin N) | ∀ k, x k ∈ Set.Icc 0 M} (1 / M)
      (negEntropy (ι := Fin N)) := by
  rw [strongConvexOn_iff_convex]
  have hB_conv : Convex ℝ {x : EuclideanSpace ℝ (Fin N) | ∀ k, x k ∈ Set.Icc 0 M} :=
    fun _ hx _ hy _ _ ha hb hab k ↦ convex_Icc 0 M (hx k) (hy k) ha hb hab
  refine ⟨hB_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have heq : ∀ z : EuclideanSpace ℝ (Fin N),
      negEntropy z - ((1 / M) / 2) * ‖z‖ ^ 2 =
        ∑ k : Fin N, (z k * Real.log (z k) - ((1 / M) / 2) * (z k) ^ 2) := fun z ↦ by
    rw [negEntropy_def, EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  simp only [smul_eq_mul, heq, PiLp.add_apply, PiLp.smul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa only [smul_eq_mul] using
    (convexOn_mul_log_sub_div_sq hM).2 (hx k) (hy k) ha hb hab

/-- For every compact subset `K ⊆ posOrthant N`, `convexHull ℝ K ⊆ posOrthant N` and there exists
`α > 0` such that `Convex.negEntropy` is `α`-strongly convex on `convexHull ℝ K`. -/
theorem exists_strongConvexOn_convexHull_negEntropy_of_isCompact {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hK_sub : K ⊆ posOrthant N) :
    convexHull ℝ K ⊆ posOrthant N ∧
      ∃ α > 0, StrongConvexOn (convexHull ℝ K) α (negEntropy (ι := Fin N)) := by
  have hhull_pos : convexHull ℝ K ⊆ posOrthant N :=
    convexHull_min hK_sub (convex_posOrthant N)
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  let M : ℝ := max C 1
  have hM : 0 < M := lt_max_of_lt_right zero_lt_one
  have hhull_ball : convexHull ℝ K ⊆ Metric.closedBall 0 M :=
    convexHull_min (hC.trans (Metric.closedBall_subset_closedBall (le_max_left C 1)))
      (convex_closedBall 0 M)
  have hhull_box : convexHull ℝ K ⊆ {x : EuclideanSpace ℝ (Fin N) | ∀ k, x k ∈ Set.Icc 0 M} :=
    fun x hx k ↦ by
      have hpos : 0 < x k := mem_posOrthant_iff.mp (hhull_pos hx) k
      have hnorm : ‖x‖ ≤ M := by simpa [Metric.mem_closedBall] using hhull_ball hx
      have hcoord : x k ≤ M := (le_abs_self (x k)).trans
        ((Real.norm_eq_abs (x k)).symm ▸ (PiLp.norm_apply_le x k).trans hnorm)
      exact ⟨hpos.le, hcoord⟩
  refine ⟨hhull_pos, 1 / M, one_div_pos.mpr hM, convex_convexHull ℝ K,
    fun x hx y hy a b ha hb hab ↦
      (strongConvexOn_negEntropy_Icc_box hM).2 (hhull_box hx) (hhull_box hy) ha hb hab⟩

/-- On every compact convex subset `K ⊆ posOrthant N`, there exists `α > 0` such that
`Convex.negEntropy` is `α`-strongly convex on `K`. -/
theorem exists_strongConvexOn_negEntropy_of_isCompact {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_sub : K ⊆ posOrthant N) :
    ∃ α > 0, StrongConvexOn K α (negEntropy (ι := Fin N)) := by
  obtain ⟨_, α, hα, hsc⟩ := exists_strongConvexOn_convexHull_negEntropy_of_isCompact hK hK_sub
  rw [hK_conv.convexHull_eq] at hsc
  exact ⟨α, hα, hsc⟩

/-- Explicit Fréchet derivative of `Convex.negEntropy` at every point `x ∈ posOrthant N`. -/
theorem hasFDerivAt_negEntropy_posOrthant {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ posOrthant N) :
    HasFDerivAt (negEntropy (ι := Fin N))
      (∑ k : Fin N, (1 + Real.log (x k)) • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
  rw [mem_posOrthant_iff] at hx
  have hterm : ∀ k : Fin N, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ z k * Real.log (z k))
      ((1 + Real.log (x k)) • EuclideanSpace.proj (𝕜 := ℝ) k) x := fun k ↦ by
    have hd := (Real.hasDerivAt_mul_log (hx k).ne').comp_hasFDerivAt x
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := x))
    refine hd.congr_fderiv ?_
    ext v; simp [smul_eq_mul, add_comm]
  have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall negEntropy_def)

/-- Explicit Gâteaux differential formula `dE(x)v = ∑ k, (1 + log (x k)) * v k` on
`posOrthant N`. -/
theorem gateauxDeriv_negEntropy_posOrthant {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ posOrthant N) (v : EuclideanSpace ℝ (Fin N)) :
    _root_.gateauxDeriv ℝ (negEntropy (ι := Fin N)) x v =
      ∑ k : Fin N, (1 + Real.log (x k)) * v k := by
  rw [(hasFDerivAt_negEntropy_posOrthant hx).hasGateauxDerivAt.gateauxDeriv]
  simp [smul_eq_mul]

/-- The Gâteaux differential of `Convex.negEntropy` is isotone on `posOrthant N`. -/
theorem isIsotoneDerivOn_negEntropy_posOrthant (N : ℕ) :
    IsIsotoneDerivOn (negEntropy (ι := Fin N)) (posOrthant N) := by
  refine isIsotoneDerivOn_def _ _ |>.mpr fun x hx y hy hxy ↦
    operatorConeLe_def _ _ |>.mpr fun v hv ↦ ?_
  rw [gateauxDeriv_negEntropy_posOrthant hx v, gateauxDeriv_negEntropy_posOrthant hy v]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlog : Real.log (x k) ≤ Real.log (y k) :=
    Real.log_le_log (mem_posOrthant_iff.mp hx k) (hxy k)
  exact mul_le_mul_of_nonneg_right (by linarith) (hv k)

end NegEntropyExample

/-! ### 4. Log-sum-exp, simplex Legendre–Fenchel conjugate, and strong smoothness -/

section LogSumExpExample

/-- Bridge identifying `logSumExp` on `EuclideanSpace ℝ (Fin N)` with `Finset.univ.logSumExp`. -/
theorem logSumExp_eq_finset_logSumExp {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    logSumExp x = Finset.univ.logSumExp (fun k ↦ x k) := by
  rw [logSumExp_apply, Finset.logSumExp_def]

/-- For `N ≠ 0`, `logSumExp` is globally monotone on `EuclideanSpace ℝ (Fin N)`. -/
theorem monotone_logSumExp {N : ℕ} [NeZero N] :
    Monotone (logSumExp (N := N)) := fun x y hxy ↦ by
  rw [logSumExp_eq_finset_logSumExp x, logSumExp_eq_finset_logSumExp y]
  exact Finset.logSumExp_mono Finset.univ_nonempty fun k _ ↦ hxy k

/-- For `N ≠ 0` and any `α > 0`, `logSumExp` is not `α`-strongly convex on
`EuclideanSpace ℝ (Fin N)` (witnessed along the affine diagonal `t ↦ t • 1`). -/
theorem not_strongConvexOn_univ_logSumExp {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α) :
    ¬ StrongConvexOn Set.univ α (logSumExp (N := N)) := by
  intro hsc
  let ones : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))
  have hmid := hsc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin N))) (mem_univ ones)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin N)) + (1 / 2 : ℝ) • ones =
      WithLp.toLp 2 (fun _ : Fin N ↦ (1 / 2 : ℝ)) := by
    ext k; simp [ones]
  have hlse_const : ∀ c : ℝ,
      logSumExp (WithLp.toLp 2 (fun _ : Fin N ↦ c)) = c + Real.log (N : ℝ) := fun c ↦ by
    rw [logSumExp_eq_finset_logSumExp, Finset.logSumExp_const Finset.univ_nonempty c,
      Finset.card_fin]
  have h0_eq : (0 : EuclideanSpace ℝ (Fin N)) = WithLp.toLp 2 (fun _ : Fin N ↦ (0 : ℝ)) := by
    ext k; simp
  have hnorm_sq : ‖(0 : EuclideanSpace ℝ (Fin N)) - ones‖ ^ 2 = (N : ℝ) := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq]
    simp [ones]
  rw [hcomb, hlse_const (1 / 2), h0_eq, hlse_const 0, hlse_const 1] at hmid
  dsimp only at hmid
  rw [← h0_eq, hnorm_sq] at hmid
  simp only [smul_eq_mul, zero_add] at hmid
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  nlinarith

/-- For `N ≠ 0`, the restricted Legendre–Fenchel conjugate of `Convex.negEntropy` over the
probability simplex `Convex.probSimplex (Fin N)` equals `logSumExp`. -/
theorem restrictedFenchelConjugate_probSimplex_negEntropy {N : ℕ} [NeZero N] :
    restrictedFenchelConjugate (probSimplex (Fin N)) (negEntropy (ι := Fin N)) =
      logSumExp (N := N) := by
  ext y
  have hne : (probSimplex (Fin N)).Nonempty :=
    ⟨simplexBarycenter (Fin N), simplexBarycenter_mem_probSimplex⟩
  have hspec := restrictedFenchelConjugate_finite_and_sSup hne zero_lt_one
    (strongConvexOn_negEntropy_probSimplex (Fin N)) y
  rw [hspec.2.2, logSumExp_eq_finset_logSumExp y]
  have hgreat := Finset.isGreatest_sum_mul_sub_entropy (s := (Finset.univ : Finset (Fin N)))
    Finset.univ_nonempty (fun k ↦ y k)
  have himg_eq : ((fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪y, x⟫_ℝ - negEntropy x) ''
        probSimplex (Fin N)) =
      ((fun p : Fin N → ℝ ↦ ∑ i ∈ Finset.univ, p i * y i -
        ∑ i ∈ Finset.univ, p i * Real.log (p i)) ''
        {p : Fin N → ℝ | Finset.univ.IsSimplexWeightOn p}) := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun i ↦ x i, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, Finset.isSimplexWeightOn_iff]
        exact ⟨fun i _ ↦ (mem_probSimplex_iff.mp hx).1 i, (mem_probSimplex_iff.mp hx).2⟩
      · simp [PiLp.inner_apply, negEntropy_def]
    · rintro ⟨p, hp, rfl⟩
      rw [Set.mem_ofPred_eq, Finset.isSimplexWeightOn_iff] at hp
      refine ⟨WithLp.toLp 2 p, mem_probSimplex_iff.mpr ⟨fun i ↦ hp.1 i (mem_univ i), hp.2⟩, ?_⟩
      simp [PiLp.inner_apply, negEntropy_def]
  rw [himg_eq]
  exact hgreat.csSup_eq

/-- For `N ≠ 0`, the restricted Legendre–Fenchel conjugate of `Convex.negEntropy` over the open
simplex interior `Convex.probSimplexInt (Fin N)` also equals `logSumExp` (since the Gibbs–softmax
maximizer has strictly positive coordinates). -/
theorem restrictedFenchelConjugate_probSimplexInt_negEntropy {N : ℕ} [NeZero N] :
    restrictedFenchelConjugate (probSimplexInt (Fin N)) (negEntropy (ι := Fin N)) =
      logSumExp (N := N) := by
  ext y
  have hne : (probSimplexInt (Fin N)).Nonempty :=
    ⟨simplexBarycenter (Fin N), simplexBarycenter_mem_probSimplexInt⟩
  have hsc_int : StrongConvexOn (probSimplexInt (Fin N)) 1 (negEntropy (ι := Fin N)) :=
    ⟨convex_probSimplexInt (Fin N), fun x hx y hy a b ha hb hab ↦
      (strongConvexOn_negEntropy_probSimplex (Fin N)).2
        (probSimplexInt_subset_probSimplex (Fin N) hx)
        (probSimplexInt_subset_probSimplex (Fin N) hy) ha hb hab⟩
  have hspec := restrictedFenchelConjugate_finite_and_sSup hne zero_lt_one hsc_int y
  rw [hspec.2.2, logSumExp_eq_finset_logSumExp y]
  let p_opt : Fin N → ℝ := Finset.univ.softmax (fun j ↦ y j)
  let x_opt : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 p_opt
  have hx_mem : x_opt ∈ probSimplexInt (Fin N) := by
    have hp_w := Finset.isSimplexWeightOn_softmax (s := (Finset.univ : Finset (Fin N)))
      Finset.univ_nonempty (fun j ↦ y j)
    rw [Finset.isSimplexWeightOn_iff] at hp_w
    exact mem_probSimplexInt_iff.mpr
      ⟨mem_probSimplex_iff.mpr ⟨fun i ↦ hp_w.1 i (mem_univ i), hp_w.2⟩,
        fun i ↦ Finset.softmax_pos Finset.univ_nonempty (fun j ↦ y j) i⟩
  have hx_val : ⟪y, x_opt⟫_ℝ - negEntropy x_opt = Finset.univ.logSumExp (fun k ↦ y k) := by
    have heq : ⟪y, x_opt⟫_ℝ - negEntropy x_opt =
        ∑ i ∈ Finset.univ, p_opt i * y i - ∑ i ∈ Finset.univ, p_opt i * Real.log (p_opt i) := by
      simp [x_opt, PiLp.inner_apply, negEntropy_def]
    rw [heq, Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
      (Finset.isSimplexWeightOn_softmax Finset.univ_nonempty (fun j ↦ y j)) (fun k ↦ y k)]
    exact fun _ _ ↦ rfl
  have hgreat : IsGreatest ((fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪y, x⟫_ℝ - negEntropy x) ''
      probSimplexInt (Fin N)) (Finset.univ.logSumExp (fun k ↦ y k)) := by
    refine ⟨⟨x_opt, hx_mem, hx_val⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_prob : x ∈ probSimplex (Fin N) := probSimplexInt_subset_probSimplex (Fin N) hx
    have hp_w : Finset.univ.IsSimplexWeightOn (fun i ↦ x i) :=
      Finset.isSimplexWeightOn_iff.mpr
        ⟨fun i _ ↦ (mem_probSimplex_iff.mp hx_prob).1 i, (mem_probSimplex_iff.mp hx_prob).2⟩
    have hle := Finset.sum_mul_sub_sum_mul_log_le_logSumExp hp_w (fun k ↦ y k)
    simpa [PiLp.inner_apply, negEntropy_def] using hle
  exact hgreat.csSup_eq

/-- For `N ≠ 0`, `logSumExp` is `1`-strongly smooth on `EuclideanSpace ℝ (Fin N)`, deduced from
`1`-strong convexity of `Convex.negEntropy` on `Convex.probSimplex (Fin N)` and strong smoothness of
restricted Legendre–Fenchel conjugates. -/
theorem isStronglySmoothOn_univ_logSumExp {N : ℕ} [NeZero N] :
    IsStronglySmoothOn Set.univ 1 (logSumExp (N := N)) := by
  have hne : (probSimplex (Fin N)).Nonempty :=
    ⟨simplexBarycenter (Fin N), simplexBarycenter_mem_probSimplex⟩
  have hconj := (isStronglySmoothOn_restrictedFenchelConjugate hne zero_lt_one
    (strongConvexOn_negEntropy_probSimplex (Fin N))).2.2.2
  rwa [div_one, restrictedFenchelConjugate_probSimplex_negEntropy] at hconj

end LogSumExpExample

end Papers.arxiv_2104_11605

end
