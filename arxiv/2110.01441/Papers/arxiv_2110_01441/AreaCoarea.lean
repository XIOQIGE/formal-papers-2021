/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Negro, "Sample distribution theory
   using Coarea Formula", arXiv:2110.01441v1, https://arxiv.org/abs/2110.01441v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01441.Jacobian
public import Papers.arxiv_2110_01441.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher
import PaperLib.Geometry.MeasureTheory.TangentialCalculus
import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Rademacher
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
import TauCeti.MeasureTheory.Function.Coarea.Integral
import TauCeti.MeasureTheory.Function.Coarea.Real
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Area Formula, Coarea Formula, and Polar Integration (Section 3)

This module formalizes Theorems 3.2 and 3.3 and their corollaries in Section 3
(`\label{Section AC}`) of Luigi Negro, *"Sample distribution theory using Coarea Formula"*
(`arXiv:2110.01441`), building on `mJacobianLinear` and `mJacobian` from `Jacobian.lean`:

1. **Rademacher & Lipschitz extension helpers**: `locallyLipschitz_ae_differentiableAt` and
   `exists_lipschitzWith_eqOn_closedBall`.
2. **Area formula (`\label{Area}`, Theorem 3.2) & parametrized manifolds (`\eqref{parametrized
   manifold}`)**: for any locally Lipschitz map `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ
   (Fin n)` with `k ≤ n`, both the counting-measure multiplicity formula (i), the weighted
   extended-nonnegative and Bochner `L¹` integral formulas (ii), and the injective manifold area /
   change-of-variables formulas `\eqref{parametrized manifold}`.
3. **Coarea formula (`\label{Coarea}`, Theorem 3.3), 1D coarea (`\eqref{1d-Coarea}`), and polar
   integration**: for any locally Lipschitz map `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ
   (Fin n)` with `k ≥ n`, both the `(k - n)`-dimensional Hausdorff fiber-measure formula (i), the
   weighted extended-nonnegative and Bochner `L¹` coarea formulas (ii), the one-dimensional gradient
   coarea formula `\eqref{1d-Coarea}`, orthogonal/coordinate projection Jacobians `J_n π = 1`,
   `J_1 ‖·‖ = 1` off `0`, and spherical polar integration (including `r^{k - 1}` unit-sphere
   reduction).

## Main declarations

* `Papers.arxiv_2110_01441.areaFormula_measure_of_locallyLipschitz`
* `Papers.arxiv_2110_01441.areaFormula_lintegral_of_locallyLipschitz`
* `Papers.arxiv_2110_01441.areaFormula_integral_of_locallyLipschitz`
* `Papers.arxiv_2110_01441.parametrizedManifold_integral_image`
* `Papers.arxiv_2110_01441.coareaFormula_measure_of_locallyLipschitz`
* `Papers.arxiv_2110_01441.coareaFormula_lintegral_of_locallyLipschitz`
* `Papers.arxiv_2110_01441.coareaFormula_integral_of_locallyLipschitz`
* `Papers.arxiv_2110_01441.mJacobian_coordProj`
* `Papers.arxiv_2110_01441.polar_coarea_integral_unitSphere`

## Source correspondence

* `SamplingDistrTheory.tex` (`\label{Section AC}`, lines 260–367:
  Rademacher's theorem, Theorem 3.2 `\label{Area}`, Eq. `\eqref{parametrized manifold}`,
  Theorem 3.3 `\label{Coarea}`, Eq. `\eqref{1d-Coarea}`, and spherical polar reduction).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Module Function
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2110_01441

/-! ### 1. Rademacher's Theorem and Local Lipschitz Extension Helpers -/

section RademacherAndExtension

/-- Rademacher's theorem (`SamplingDistrTheory.tex`, line 262): every locally Lipschitz map on a
finite-dimensional real normed space is Fréchet differentiable almost everywhere with respect to any
additive Haar measure. -/
theorem locallyLipschitz_ae_differentiableAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {φ : E → F} (hφ : LocallyLipschitz φ) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ φ x := by
  have hloc : LocallyLipschitzOn (univ : Set E) φ := fun x _ ↦
    let ⟨K, t, ht, hK⟩ := hφ x
    ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
  have hmem := hloc.ae_differentiableAt_of_mem (μ := μ) isOpen_univ
  filter_upwards [hmem] with x hx
  exact hx (mem_univ x)

/-- Any locally Lipschitz map `φ : E → F` between finite-dimensional real normed spaces agrees on
any closed ball `Metric.closedBall 0 R` with a globally Lipschitz map `ψ : E → F`, and their
Fréchet derivatives coincide on the open ball `Metric.ball 0 R`. -/
theorem exists_lipschitzWith_eqOn_closedBall {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {φ : E → F} (hφ : LocallyLipschitz φ) (R : ℝ) :
    ∃ (K : ℝ≥0) (ψ : E → F),
      LipschitzWith K ψ ∧
      EqOn ψ φ (Metric.closedBall 0 R) ∧
      ∀ x ∈ Metric.ball (0 : E) R, fderiv ℝ ψ x = fderiv ℝ φ x := by
  have hloc : LocallyLipschitzOn (Metric.closedBall (0 : E) R) φ := fun x _ ↦
    let ⟨K, t, ht, hK⟩ := hφ x
    ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
  obtain ⟨K₀, hLipOn⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 : E) R)
  obtain ⟨ψ, hLip, hEq⟩ := hLipOn.extend_finite_dimension
  refine ⟨lipschitzExtensionConstant F * K₀, ψ, hLip, hEq.symm, fun x hx ↦ ?_⟩
  have hpos : 0 < R - dist x 0 := sub_pos.mpr (Metric.mem_ball.mp hx)
  have hev : ψ =ᶠ[𝓝 x] φ := Filter.eventuallyEq_of_mem
    (Metric.ball_mem_nhds x hpos)
    fun y hy ↦ (hEq (Metric.ball_subset_closedBall (by
      rw [Metric.mem_ball] at hy ⊢
      have htri : dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
      linarith))).symm
  exact hev.fderiv_eq

private def ballExhaustion (k N : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  Metric.ball 0 (N + 1 : ℝ)

private theorem measurableSet_ballExhaustion (k N : ℕ) : MeasurableSet (ballExhaustion k N) :=
  Metric.isOpen_ball.measurableSet

private theorem monotone_ballExhaustion (k : ℕ) : Monotone (ballExhaustion k) := by
  intro i j hij x hx
  simp only [ballExhaustion, Metric.mem_ball] at hx ⊢
  exact hx.trans_le (by exact_mod_cast Nat.add_le_add_right hij 1)

private theorem iUnion_ballExhaustion (k : ℕ) : (⋃ N : ℕ, ballExhaustion k N) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true, ballExhaustion, Metric.mem_ball]
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  exact ⟨N, by simpa [dist_zero_right] using hN.trans (lt_add_one _)⟩

private theorem ballExhaustion_inter_preimage_eq {k n : ℕ}
    {φ ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    (hEq : EqOn ψ φ (Metric.closedBall 0 (N + 1 : ℝ))) (y : EuclideanSpace ℝ (Fin n)) :
    ballExhaustion k N ∩ ψ ⁻¹' {y} = ballExhaustion k N ∩ φ ⁻¹' {y} := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
  exact ⟨fun ⟨hxB, hψy⟩ ↦ ⟨hxB, (hEq (Metric.ball_subset_closedBall hxB)).symm.trans hψy⟩,
    fun ⟨hxB, hφy⟩ ↦ ⟨hxB, (hEq (Metric.ball_subset_closedBall hxB)).trans hφy⟩⟩

private theorem iSup_lintegral_ballExhaustion {k : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hf : Measurable f) :
    (⨆ N : ℕ, ∫⁻ x in ballExhaustion k N, f x) = ∫⁻ x, f x := by
  simp_rw [← lintegral_indicator (measurableSet_ballExhaustion k _)]
  rw [← lintegral_iSup (fun N ↦ hf.indicator (measurableSet_ballExhaustion k N))
    (fun i j hij x ↦
      indicator_le_indicator_of_subset (monotone_ballExhaustion k hij) (fun _ ↦ zero_le) x)]
  refine lintegral_congr fun x ↦ ?_
  obtain ⟨N, hN⟩ := mem_iUnion.1 (iUnion_ballExhaustion k ▸ mem_univ x)
  refine le_antisymm (iSup_le fun M ↦ indicator_le_self _ _ x) ?_
  calc f x = (ballExhaustion k N).indicator f x := (indicator_of_mem hN f).symm
    _ ≤ ⨆ M, (ballExhaustion k M).indicator f x :=
        le_iSup (fun M ↦ (ballExhaustion k M).indicator f x) N

end RademacherAndExtension

/-! ### 3. Area Formula (`\label{Area}`, Theorem 3.2) and Parametrized Manifolds -/

section AreaFormula

private theorem area_haem_piece {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u)
    {N : ℕ} {K : ℝ≥0} {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hLip : LipschitzWith K ψ) (hEq : EqOn ψ φ (Metric.closedBall 0 (N + 1 : ℝ))) :
    AEMeasurable (fun y ↦ ∑' x : ↥(ballExhaustion k N ∩ φ ⁻¹' {y}), u x) μHE[k] := by
  have haem := hLip.aemeasurable_tsum_fiber (measurableSet_ballExhaustion k N).nullMeasurableSet hu
  rw [finrank_euclideanSpace_fin] at haem
  refine haem.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  exact tsum_congr_set_coe u (ballExhaustion_inter_preimage_eq hEq y)

private theorem area_tsum_ballExhaustion_eq_lintegral {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞) (N : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    (∑' x : ↥(ballExhaustion k N ∩ φ ⁻¹' {y}), u x) =
      ∫⁻ x : ↥(φ ⁻¹' {y}), (ballExhaustion k N).indicator u x.1 ∂Measure.count := by
  rw [lintegral_count]
  let e : ↥(ballExhaustion k N ∩ φ ⁻¹' {y}) ≃ {x : ↥(φ ⁻¹' {y}) | x.1 ∈ ballExhaustion k N} :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub := tsum_subtype {x : ↥(φ ⁻¹' {y}) | x.1 ∈ ballExhaustion k N}
    (fun x : ↥(φ ⁻¹' {y}) ↦ u x.1)
  exact (e.tsum_eq (fun x : {x : ↥(φ ⁻¹' {y}) | x.1 ∈ ballExhaustion k N} ↦ u x.1.1)).trans hsub

private theorem area_iSup_fiber {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u)
    (y : EuclideanSpace ℝ (Fin n)) :
    (⨆ N : ℕ, ∑' x : ↥(ballExhaustion k N ∩ φ ⁻¹' {y}), u x) = ∑' x : ↥(φ ⁻¹' {y}), u x := by
  simp_rw [area_tsum_ballExhaustion_eq_lintegral φ u _ y]
  rw [← lintegral_iSup (f := fun N (x : ↥(φ ⁻¹' {y})) ↦ (ballExhaustion k N).indicator u x.1)
    (fun N ↦ (hu.indicator (measurableSet_ballExhaustion k N)).comp measurable_subtype_coe)
    (fun i j hij x ↦
      indicator_le_indicator_of_subset (monotone_ballExhaustion k hij) (fun _ ↦ zero_le) x.1),
    lintegral_count]
  refine tsum_congr fun x ↦ ?_
  obtain ⟨N, hN⟩ := mem_iUnion.1 (iUnion_ballExhaustion k ▸ mem_univ x.1)
  refine le_antisymm (iSup_le fun M ↦ indicator_le_self _ _ x.1) ?_
  calc u x.1 = (ballExhaustion k N).indicator u x.1 := (indicator_of_mem hN u).symm
    _ ≤ ⨆ M, (ballExhaustion k M).indicator u x.1 :=
        le_iSup (fun M ↦ (ballExhaustion k M).indicator u x.1) N

private theorem area_monotone_fiber {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞) :
    Monotone (fun N y ↦ ∑' x : ↥(ballExhaustion k N ∩ φ ⁻¹' {y}), u x) := by
  intro i j hij y
  simp_rw [area_tsum_ballExhaustion_eq_lintegral φ u _ y]
  exact lintegral_mono fun x ↦
    indicator_le_indicator_of_subset (monotone_ballExhaustion k hij) (fun _ ↦ zero_le) x.1

/-- **Theorem 3.2(ii) (`\label{Area}`, extended nonnegative weighted area formula)**: for any
locally Lipschitz map `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` with `k ≤ n` and
any Borel measurable weight `u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞`,
`∫⁻ x, ENNReal.ofReal (J_k φ(x)) * u x = ∫⁻ y, ∑' x : ↥(φ ⁻¹' {y}), u x ∂μHE[k]`. -/
theorem areaFormula_lintegral_of_locallyLipschitz {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, ENNReal.ofReal (mJacobian k φ x) * u x =
      ∫⁻ y, ∑' x : ↥(φ ⁻¹' {y}), u x ∂μHE[k] := by
  choose K ψ hLip hEqOn hfderiv using fun N : ℕ ↦
    exists_lipschitzWith_eqOn_closedBall hφ (N + 1 : ℝ)
  have hpiece (N : ℕ) :
      (∫⁻ x in ballExhaustion k N, ENNReal.ofReal (mJacobian k φ x) * u x) =
        ∫⁻ y, ∑' x : ↥(ballExhaustion k N ∩ φ ⁻¹' {y}), u x ∂μHE[k] := by
    have h1 := (hLip N).lintegral_normDet_fderiv_mul_eq_lintegral_tsum
      (measurableSet_ballExhaustion k N).nullMeasurableSet hu
    rw [finrank_euclideanSpace_fin] at h1
    have h_lhs : (∫⁻ x in ballExhaustion k N, ENNReal.ofReal (mJacobian k φ x) * u x) =
        ∫⁻ x in ballExhaustion k N, ENNReal.ofReal (fderiv ℝ (ψ N) x).normDet * u x := by
      refine setLIntegral_congr_fun (measurableSet_ballExhaustion k N) fun x hx ↦ ?_
      rw [mJacobian_fin_source_eq_normDet, hfderiv N x hx]
    have h_rhs : (∫⁻ y, ∑' x : ↥(ballExhaustion k N ∩ ψ N ⁻¹' {y}), u x ∂μHE[k]) =
        ∫⁻ y, ∑' x : ↥(ballExhaustion k N ∩ φ ⁻¹' {y}), u x ∂μHE[k] :=
      lintegral_congr fun y ↦ tsum_congr_set_coe u (ballExhaustion_inter_preimage_eq (hEqOn N) y)
    exact h_lhs.trans (h1.trans h_rhs)
  have hJ_meas : Measurable (fun x ↦ ENNReal.ofReal (mJacobian k φ x) * u x) := by
    have hJ : Measurable (fun x ↦ ENNReal.ofReal (mJacobian k φ x)) := by
      simp_rw [mJacobian_fin_source_eq_normDet]
      exact ENNReal.measurable_ofReal.comp
        (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ φ))
    exact hJ.mul hu
  have hlhs_sup := iSup_lintegral_ballExhaustion hJ_meas
  have hrhs_sup : (⨆ N : ℕ, ∫⁻ y, ∑' x : ↥(ballExhaustion k N ∩ φ ⁻¹' {y}), u x ∂μHE[k]) =
      ∫⁻ y, ∑' x : ↥(φ ⁻¹' {y}), u x ∂μHE[k] := by
    rw [← lintegral_iSup' (fun N ↦ area_haem_piece hu (hLip N) (hEqOn N))
      (Filter.Eventually.of_forall fun _ i j hij ↦ area_monotone_fiber φ u hij _)]
    simp_rw [area_iSup_fiber hu]
  calc (∫⁻ x, ENNReal.ofReal (mJacobian k φ x) * u x)
      = ⨆ N : ℕ, ∫⁻ x in ballExhaustion k N,
          ENNReal.ofReal (mJacobian k φ x) * u x := hlhs_sup.symm
    _ = ⨆ N : ℕ, ∫⁻ y, ∑' x : ↥(ballExhaustion k N ∩ φ ⁻¹' {y}), u x ∂μHE[k] := by
        simp_rw [hpiece]
    _ = ∫⁻ y, ∑' x : ↥(φ ⁻¹' {y}), u x ∂μHE[k] := hrhs_sup

/-- **Theorem 3.2(i) (`\label{Area}`, counting-measure multiplicity area formula)**: for any
locally Lipschitz map `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` with `k ≤ n` and
any Borel measurable set `E ⊆ EuclideanSpace ℝ (Fin k)`,
`∫⁻ x in E, ENNReal.ofReal (J_k φ(x)) = ∫⁻ y, μHE[0] (E ∩ φ ⁻¹' {y}) ∂μHE[k]`. -/
theorem areaFormula_measure_of_locallyLipschitz {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE : MeasurableSet E) :
    ∫⁻ x in E, ENNReal.ofReal (mJacobian k φ x) =
      ∫⁻ y, μHE[0] (E ∩ φ ⁻¹' {y}) ∂μHE[k] := by
  have h1 := areaFormula_lintegral_of_locallyLipschitz hφ (u := E.indicator 1)
    (measurable_one.indicator hE)
  rw [← lintegral_indicator hE]
  have hlhs_eq : (∫⁻ x, E.indicator (fun x ↦ ENNReal.ofReal (mJacobian k φ x)) x) =
      ∫⁻ x, ENNReal.ofReal (mJacobian k φ x) * E.indicator 1 x := by
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hlhs_eq, h1]
  refine lintegral_congr fun y ↦ ?_
  have hfib_m : MeasurableSet (E ∩ φ ⁻¹' {y}) :=
    hE.inter ((measurableSet_singleton y).preimage hφ.continuous.measurable)
  rw [euclideanHausdorffMeasure_zero_eq_count, Measure.count_apply hfib_m,
    ← ENNReal.tsum_set_one]
  set S : Set ↥(φ ⁻¹' {y}) := {x | x.1 ∈ E}
  let e : ↥(E ∩ φ ⁻¹' {y}) ≃ ↥S :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub := tsum_subtype S (fun _ : ↥(φ ⁻¹' {y}) ↦ (1 : ℝ≥0∞))
  change (∑' x : ↥(φ ⁻¹' {y}), S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) = _
  rw [← hsub]
  exact (e.tsum_eq (fun _ : ↥S ↦ (1 : ℝ≥0∞))).symm

/-- **Parametrized manifold area formula (`\eqref{parametrized manifold}` part 1)**: when `φ` is
locally Lipschitz and injective on a Borel set `E`, `μHE[k] (φ '' E) = ∫⁻ x in E, J_k φ(x)`. -/
theorem parametrizedManifold_measure_eq_lintegral {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE : MeasurableSet E) (hinj : InjOn φ E) :
    μHE[k] (φ '' E) = ∫⁻ x in E, ENNReal.ofReal (mJacobian k φ x) := by
  rw [areaFormula_measure_of_locallyLipschitz hφ hE]
  have hcongr : (∫⁻ y, μHE[0] (E ∩ φ ⁻¹' {y}) ∂μHE[k]) =
      ∫⁻ y, (φ '' E).indicator 1 y ∂μHE[k] := by
    refine lintegral_congr fun y ↦ ?_
    rw [euclideanHausdorffMeasure_zero_eq_count]
    by_cases hy : y ∈ φ '' E
    · rw [indicator_of_mem hy]
      obtain ⟨x₀, hx₀E, rfl⟩ := hy
      have hsing : E ∩ φ ⁻¹' {φ x₀} = {x₀} := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
        exact ⟨fun ⟨hxE, hfx⟩ ↦ hinj hxE hx₀E hfx, fun h ↦ h.symm ▸ ⟨hx₀E, rfl⟩⟩
      rw [hsing, Measure.count_singleton]
      rfl
    · rw [indicator_of_notMem hy]
      have hemp : E ∩ φ ⁻¹' {y} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hxE, rfl⟩
        exact hy ⟨x, hxE, rfl⟩
      rw [hemp, measure_empty]
  rw [hcongr, lintegral_indicator_one
    (hE.image_of_continuousOn_injOn hφ.continuous.continuousOn hinj)]

/-- **Parametrized manifold change-of-variables (`\eqref{parametrized manifold}` part 2)**: when
`φ` is locally Lipschitz and injective on a Borel set `E`,
`∫⁻ y in φ '' E, g y ∂μHE[k] = ∫⁻ x in E, ENNReal.ofReal (J_k φ(x)) * g (φ x)`. -/
theorem parametrizedManifold_lintegral_image {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE : MeasurableSet E) (hinj : InjOn φ E)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in φ '' E, g y ∂μHE[k] =
      ∫⁻ x in E, ENNReal.ofReal (mJacobian k φ x) * g (φ x) := by
  have himg_m : MeasurableSet (φ '' E) :=
    hE.image_of_continuousOn_injOn hφ.continuous.continuousOn hinj
  let u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ := E.indicator (g ∘ φ)
  have hu : Measurable u := (hg.comp hφ.continuous.measurable).indicator hE
  have h1 := areaFormula_lintegral_of_locallyLipschitz hφ hu
  have hlhs : (∫⁻ x, ENNReal.ofReal (mJacobian k φ x) * u x) =
      ∫⁻ x in E, ENNReal.ofReal (mJacobian k φ x) * g (φ x) := by
    rw [← lintegral_indicator hE]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ E <;> simp [u, hx]
  have hrhs : (∫⁻ y, ∑' x : ↥(φ ⁻¹' {y}), u x ∂μHE[k]) = ∫⁻ y in φ '' E, g y ∂μHE[k] := by
    rw [← lintegral_indicator himg_m]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ φ '' E
    · rw [indicator_of_mem hy]
      obtain ⟨x₀, hx₀E, rfl⟩ := hy
      have huniq : ∀ x : ↥(φ ⁻¹' {φ x₀}), x ≠ ⟨x₀, rfl⟩ → u x.1 = 0 := by
        intro x hxne
        apply indicator_of_notMem
        intro hxE
        apply hxne
        exact Subtype.ext (hinj hxE hx₀E x.2)
      rw [tsum_eq_single (⟨x₀, rfl⟩ : ↥(φ ⁻¹' {φ x₀})) huniq]
      simp [u, hx₀E]
    · rw [indicator_of_notMem hy]
      have hall0 : ∀ x : ↥(φ ⁻¹' {y}), u x.1 = 0 := fun x ↦
        indicator_of_notMem (fun hxE ↦ hy ⟨x.1, hxE, x.2⟩) _
      simp [hall0]
  rw [← hlhs, h1, hrhs]

/-- Measurability (up to `μHE[k]`-null sets) of the fiber sum `y ↦ ∑' x ∈ φ ⁻¹' {y}, u x` for a
locally Lipschitz map `φ` and measurable `u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞`. -/
theorem aemeasurable_tsum_fiber_of_locallyLipschitz {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    AEMeasurable (fun y ↦ ∑' x : ↥(φ ⁻¹' {y}), u x) μHE[k] := by
  choose K ψ hLip hEqOn _ using fun N : ℕ ↦
    exists_lipschitzWith_eqOn_closedBall hφ (N + 1 : ℝ)
  have hiSup := AEMeasurable.iSup (fun N ↦ area_haem_piece hu (hLip N) (hEqOn N))
  simpa only [area_iSup_fiber hu] using hiSup

private theorem measurable_mJacobian_fin_source {k n : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    Measurable (fun x ↦ mJacobian k φ x) := by
  simp_rw [mJacobian_fin_source_eq_normDet]
  exact ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ φ)

private theorem areaFormula_pos_neg_integrable {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin k) → ℝ}
    (hint : Integrable (fun x ↦ u x * mJacobian k φ x)) :
    Integrable (fun x ↦ max (u x) 0 * mJacobian k φ x) ∧
      Integrable (fun x ↦ max (-u x) 0 * mJacobian k φ x) := by
  have hJ_nn : ∀ x, 0 ≤ mJacobian k φ x := mJacobian_nonneg k φ
  constructor
  · have hmul : (fun x ↦ max (u x) 0 * mJacobian k φ x) =
        fun x ↦ max (u x * mJacobian k φ x) 0 := by
      ext x; rw [max_mul_of_nonneg _ _ (hJ_nn x), zero_mul]
    rw [hmul]; exact hint.pos_part
  · have hmul : (fun x ↦ max (-u x) 0 * mJacobian k φ x) =
        fun x ↦ max (-(u x * mJacobian k φ x)) 0 := by
      ext x; rw [max_mul_of_nonneg _ _ (hJ_nn x), zero_mul, neg_mul]
    rw [hmul]; exact hint.neg_part

private theorem areaFormula_integral_nonneg {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {v : EuclideanSpace ℝ (Fin k) → ℝ} (hv : Measurable v) (hv_nn : ∀ x, 0 ≤ v x)
    (hint : Integrable (fun x ↦ v x * mJacobian k φ x)) :
    (∀ᵐ y ∂μHE[k], IntegrableOn v (φ ⁻¹' {y}) μHE[0]) ∧
      Integrable (fun y ↦ ∑' x : ↥(φ ⁻¹' {y}), v x.1) μHE[k] ∧
      ∫ x, v x * mJacobian k φ x = ∫ y, (∑' x : ↥(φ ⁻¹' {y}), v x.1) ∂μHE[k] := by
  have hJ_nn : ∀ x, 0 ≤ mJacobian k φ x := mJacobian_nonneg k φ
  have hl_eq : (fun x ↦ ENNReal.ofReal (v x * mJacobian k φ x)) =
      fun x ↦ ENNReal.ofReal (mJacobian k φ x) * ENNReal.ofReal (v x) := by
    ext x
    rw [mul_comm, ENNReal.ofReal_mul (hJ_nn x)]
  have hl_ne_top :
      (∫⁻ y, ∑' x : ↥(φ ⁻¹' {y}), ENNReal.ofReal (v x.1) ∂μHE[k]) ≠ ⊤ := by
    have hco := areaFormula_lintegral_of_locallyLipschitz hφ (ENNReal.measurable_ofReal.comp hv)
    simp only [Function.comp_apply] at hco
    rw [← hco, ← hl_eq]
    have hnn : 0 ≤ᵐ[volume] fun x ↦ v x * mJacobian k φ x :=
      Filter.Eventually.of_forall fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)
    exact ((hasFiniteIntegral_iff_ofReal hnn).mp hint.2).ne
  have haem_tsum :
      AEMeasurable (fun y ↦ ∑' x : ↥(φ ⁻¹' {y}), ENNReal.ofReal (v x.1)) μHE[k] :=
    aemeasurable_tsum_fiber_of_locallyLipschitz hφ (ENNReal.measurable_ofReal.comp hv)
  have hae_fin : ∀ᵐ y ∂μHE[k], (∑' x : ↥(φ ⁻¹' {y}), ENNReal.ofReal (v x.1)) < ⊤ :=
    ae_lt_top' haem_tsum hl_ne_top
  have hae_int : ∀ᵐ y ∂μHE[k], IntegrableOn v (φ ⁻¹' {y}) μHE[0] := by
    filter_upwards [hae_fin] with y hy
    have hfib_m : MeasurableSet (φ ⁻¹' {y}) :=
      (measurableSet_singleton y).preimage hφ.continuous.measurable
    rw [IntegrableOn, euclideanHausdorffMeasure_zero_eq_count]
    change IntegrableOn v (φ ⁻¹' {y}) Measure.count
    rw [← integrable_indicator_iff hfib_m]
    refine ⟨(hv.indicator hfib_m).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_count]
    have hsub := tsum_subtype (φ ⁻¹' {y}) fun x ↦ ‖v x‖ₑ
    have h1 : (∑' x : EuclideanSpace ℝ (Fin k), ‖(φ ⁻¹' {y}).indicator v x‖ₑ) =
        ∑' x : EuclideanSpace ℝ (Fin k), (φ ⁻¹' {y}).indicator (fun z ↦ ‖v z‖ₑ) x := by
      refine tsum_congr fun x ↦ ?_
      by_cases hx : x ∈ φ ⁻¹' {y} <;> simp [hx]
    rw [h1, ← hsub]
    simpa [Real.eNorm_eq_ofReal (hv_nn _)] using hy
  have hae_ofReal :
      ∀ᵐ y ∂μHE[k],
        ENNReal.ofReal (∑' x : ↥(φ ⁻¹' {y}), v x.1) =
          ∑' x : ↥(φ ⁻¹' {y}), ENNReal.ofReal (v x.1) := by
    filter_upwards [hae_int] with y hy
    have hfib_m : MeasurableSet (φ ⁻¹' {y}) :=
      (measurableSet_singleton y).preimage hφ.continuous.measurable
    rw [← setIntegral_euclideanHausdorffMeasure_zero hfib_m hy,
      ofReal_integral_eq_lintegral_ofReal hy (Filter.Eventually.of_forall fun _ ↦ hv_nn _),
      euclideanHausdorffMeasure_zero_eq_count, ← lintegral_indicator hfib_m, lintegral_count]
    exact (tsum_subtype (φ ⁻¹' {y}) fun x ↦ ENNReal.ofReal (v x)).symm
  have hae_toReal :
      (fun y ↦ ∑' x : ↥(φ ⁻¹' {y}), v x.1) =ᵐ[μHE[k]]
        fun y ↦ (∑' x : ↥(φ ⁻¹' {y}), ENNReal.ofReal (v x.1)).toReal := by
    filter_upwards [hae_ofReal] with y hy
    rw [← hy, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ hv_nn _)]
  have haesm_rhs :
      AEStronglyMeasurable (fun y ↦ ∑' x : ↥(φ ⁻¹' {y}), v x.1) μHE[k] :=
    haem_tsum.ennreal_toReal.aestronglyMeasurable.congr hae_toReal.symm
  have hrhs_int : Integrable (fun y ↦ ∑' x : ↥(φ ⁻¹' {y}), v x.1) μHE[k] := by
    refine (lintegral_ofReal_ne_top_iff_integrable haesm_rhs
      (Filter.Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ hv_nn _)).mp ?_
    rwa [lintegral_congr_ae hae_ofReal]
  refine ⟨hae_int, hrhs_int, ?_⟩
  have hofReal_eq :
      ENNReal.ofReal (∫ x, v x * mJacobian k φ x) =
        ENNReal.ofReal (∫ y, (∑' x : ↥(φ ⁻¹' {y}), v x.1) ∂μHE[k]) := by
    have hco := areaFormula_lintegral_of_locallyLipschitz hφ (ENNReal.measurable_ofReal.comp hv)
    simp only [Function.comp_apply] at hco
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)),
      ofReal_integral_eq_lintegral_ofReal hrhs_int
        (Filter.Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ hv_nn _),
      lintegral_congr_ae hae_ofReal, hl_eq, hco]
  have hl_nn : 0 ≤ ∫ x, v x * mJacobian k φ x :=
    integral_nonneg fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)
  have hr_nn : 0 ≤ ∫ y, (∑' x : ↥(φ ⁻¹' {y}), v x.1) ∂μHE[k] :=
    integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ hv_nn _
  rw [← ENNReal.toReal_ofReal hl_nn, ← ENNReal.toReal_ofReal hr_nn, hofReal_eq]

/-- **Theorem 3.2(ii) (`\label{Area}`, `L¹` a.e. fiber integrability)**: if `u * J_k φ ∈ L¹`, then
for `μHE[k]`-almost every `y`, `u` is integrable on the fiber `φ ⁻¹' {y}` under `μHE[0]`. -/
theorem ae_integrableOn_fiber_of_locallyLipschitz {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian k φ x)) :
    ∀ᵐ y ∂μHE[k], IntegrableOn u (φ ⁻¹' {y}) μHE[0] := by
  obtain ⟨hint_p, hint_n⟩ := areaFormula_pos_neg_integrable hint
  have hp := (areaFormula_integral_nonneg hφ (hu.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_p).1
  have hn := (areaFormula_integral_nonneg hφ
    (show Measurable fun x ↦ max (-u x) 0 from hu.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_n).1
  filter_upwards [hp, hn] with y hyp hyn
  have hsub : u = (fun x ↦ max (u x) 0) - fun x ↦ max (-u x) 0 := by
    ext x
    simp [max_zero_sub_max_neg_zero_eq_self]
  rw [hsub]
  exact hyp.sub hyn

/-- **Theorem 3.2(ii) (`\label{Area}`, `L¹` a.e. fiber summability)**: if `u * J_k φ ∈ L¹`, then
for `μHE[k]`-almost every `y`, the fiber sum `∑' x : ↥(φ ⁻¹' {y}), u x.1` is `Summable`. -/
theorem ae_summable_fiber_of_locallyLipschitz {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian k φ x)) :
    ∀ᵐ y ∂μHE[k], Summable (fun x : ↥(φ ⁻¹' {y}) ↦ u x.1) := by
  filter_upwards [ae_integrableOn_fiber_of_locallyLipschitz hφ hu hint] with y hy
  have hfib_m : MeasurableSet (φ ⁻¹' {y}) :=
    (measurableSet_singleton y).preimage hφ.continuous.measurable
  rw [IntegrableOn, euclideanHausdorffMeasure_zero_eq_count] at hy
  change IntegrableOn u (φ ⁻¹' {y}) Measure.count at hy
  rw [← integrable_indicator_iff hfib_m] at hy
  have hsum : Summable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖(φ ⁻¹' {y}).indicator u x‖) :=
    hasFiniteIntegral_count_iff.mp hy.2
  refine Summable.of_norm ?_
  have hsub := hsum.comp_injective (Subtype.coe_injective (p := fun x ↦ x ∈ φ ⁻¹' {y}))
  refine hsub.congr fun x ↦ ?_
  simp

/-- **Theorem 3.2(ii) (`\label{Area}`, `L¹` outer integrability of the fiber sum)**: if
`u * J_k φ ∈ L¹`, then `y ↦ ∑' x : ↥(φ ⁻¹' {y}), u x.1` is `μHE[k]`-integrable. -/
theorem integrable_tsum_fiber_of_locallyLipschitz {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian k φ x)) :
    Integrable (fun y ↦ ∑' x : ↥(φ ⁻¹' {y}), u x.1) μHE[k] := by
  obtain ⟨hint_p, hint_n⟩ := areaFormula_pos_neg_integrable hint
  have hp := areaFormula_integral_nonneg hφ (hu.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_p
  have hn := areaFormula_integral_nonneg hφ
    (show Measurable fun x ↦ max (-u x) 0 from hu.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_n
  refine (hp.2.1.sub hn.2.1).congr ?_
  filter_upwards [hp.1, hn.1, ae_integrableOn_fiber_of_locallyLipschitz hφ hu hint]
    with y hyp hyn hy
  have hfib_m : MeasurableSet (φ ⁻¹' {y}) :=
    (measurableSet_singleton y).preimage hφ.continuous.measurable
  rw [Pi.sub_apply]
  rw [← setIntegral_euclideanHausdorffMeasure_zero hfib_m hyp,
    ← setIntegral_euclideanHausdorffMeasure_zero hfib_m hyn,
    ← setIntegral_euclideanHausdorffMeasure_zero hfib_m hy,
    ← integral_sub hyp hyn]
  refine setIntegral_congr_fun hfib_m fun x _ ↦ ?_
  simp [max_zero_sub_max_neg_zero_eq_self]

/-- **Theorem 3.2(ii) (`\label{Area}`, Bochner `L¹` area formula, `μHE[0]` fiber form)**: if
`u * J_k φ ∈ L¹`, then `∫ x, u x * J_k φ(x) = ∫ y, (∫ x in φ ⁻¹' {y}, u x ∂μHE[0]) ∂μHE[k]`. -/
theorem areaFormula_integral_of_locallyLipschitz {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian k φ x)) :
    ∫ x, u x * mJacobian k φ x =
      ∫ y, (∫ x in φ ⁻¹' {y}, u x ∂μHE[0]) ∂μHE[k] := by
  obtain ⟨hint_p, hint_n⟩ := areaFormula_pos_neg_integrable hint
  have hp := areaFormula_integral_nonneg hφ (hu.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_p
  have hn := areaFormula_integral_nonneg hφ
    (show Measurable fun x ↦ max (-u x) 0 from hu.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_n
  have hsub : (fun x ↦ u x * mJacobian k φ x) =
      fun x ↦ max (u x) 0 * mJacobian k φ x - max (-u x) 0 * mJacobian k φ x := by
    ext x
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  rw [hsub, integral_sub hint_p hint_n, hp.2.2, hn.2.2, ← integral_sub hp.2.1 hn.2.1]
  refine integral_congr_ae ?_
  filter_upwards [hp.1, hn.1] with y hyp hyn
  have hfib_m : MeasurableSet (φ ⁻¹' {y}) :=
    (measurableSet_singleton y).preimage hφ.continuous.measurable
  rw [← setIntegral_euclideanHausdorffMeasure_zero hfib_m hyp,
    ← setIntegral_euclideanHausdorffMeasure_zero hfib_m hyn,
    ← integral_sub hyp hyn]
  refine setIntegral_congr_fun hfib_m fun x _ ↦ ?_
  simp [max_zero_sub_max_neg_zero_eq_self]

/-- **Theorem 3.2(ii) (`\label{Area}`, Bochner `L¹` area formula, `tsum` fiber form)**: if
`u * J_k φ ∈ L¹`, then `∫ x, u x * J_k φ(x) = ∫ y, (∑' x : ↥(φ ⁻¹' {y}), u x.1) ∂μHE[k]`. -/
theorem areaFormula_integral_eq_integral_tsum_of_locallyLipschitz {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian k φ x)) :
    ∫ x, u x * mJacobian k φ x =
      ∫ y, (∑' x : ↥(φ ⁻¹' {y}), u x.1) ∂μHE[k] := by
  rw [areaFormula_integral_of_locallyLipschitz hφ hu hint]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrableOn_fiber_of_locallyLipschitz hφ hu hint] with y hy
  have hfib_m : MeasurableSet (φ ⁻¹' {y}) :=
    (measurableSet_singleton y).preimage hφ.continuous.measurable
  exact setIntegral_euclideanHausdorffMeasure_zero hfib_m hy

/-- **Parametrized manifold `L¹` integrability equivalence (`\eqref{parametrized manifold}`)**:
for locally Lipschitz `φ` injective on a Borel set `E` and measurable `g`,
`g ∈ L¹(φ '' E, μHE[k]) ↔ (g ∘ φ) * J_k φ ∈ L¹(E)`. -/
theorem parametrizedManifold_integrableOn_iff {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE : MeasurableSet E) (hinj : InjOn φ E)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g) :
    IntegrableOn g (φ '' E) μHE[k] ↔
      IntegrableOn (fun x ↦ g (φ x) * mJacobian k φ x) E := by
  have hmeas_l : Measurable (fun x ↦ g (φ x) * mJacobian k φ x) :=
    (hg.comp hφ.continuous.measurable).mul (measurable_mJacobian_fin_source φ)
  have hlint := parametrizedManifold_lintegral_image hφ hE hinj (g := fun y ↦ ‖g y‖ₑ) hg.eNorm
  have hlin_eq : (∫⁻ x in E, ENNReal.ofReal (mJacobian k φ x) * ‖g (φ x)‖ₑ) =
      ∫⁻ x in E, ‖g (φ x) * mJacobian k φ x‖ₑ := by
    refine setLIntegral_congr_fun hE fun x _ ↦ ?_
    simp_rw [Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_mul (mJacobian_nonneg k φ x), mul_comm (mJacobian k φ x),
      abs_mul, abs_of_nonneg (mJacobian_nonneg k φ x)]
  rw [hlin_eq] at hlint
  constructor
  · intro hint
    refine ⟨hmeas_l.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← hlint]
    exact hint.2
  · intro hint
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, hlint]
    exact hint.2

/-- **Parametrized manifold Bochner `L¹` change-of-variables (`\eqref{parametrized manifold}` part
2)**: when `φ` is locally Lipschitz and injective on a Borel set `E` and `g ∈ L¹(φ '' E, μHE[k])`,
`∫ y in φ '' E, g y ∂μHE[k] = ∫ x in E, g (φ x) * J_k φ(x)`. -/
theorem parametrizedManifold_integral_image {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE : MeasurableSet E) (hinj : InjOn φ E)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Measurable g)
    (hint : IntegrableOn g (φ '' E) μHE[k]) :
    ∫ y in φ '' E, g y ∂μHE[k] =
      ∫ x in E, g (φ x) * mJacobian k φ x := by
  have himg_m : MeasurableSet (φ '' E) :=
    hE.image_of_continuousOn_injOn hφ.continuous.continuousOn hinj
  let u : EuclideanSpace ℝ (Fin k) → ℝ := E.indicator (g ∘ φ)
  have hu : Measurable u := (hg.comp hφ.continuous.measurable).indicator hE
  have hint_E : IntegrableOn (fun x ↦ g (φ x) * mJacobian k φ x) E :=
    (parametrizedManifold_integrableOn_iff hφ hE hinj hg).1 hint
  have hint_u : Integrable (fun x ↦ u x * mJacobian k φ x) := by
    have heq : (fun x ↦ u x * mJacobian k φ x) =
        E.indicator (fun x ↦ g (φ x) * mJacobian k φ x) := by
      ext x
      by_cases hx : x ∈ E <;> simp [u, hx]
    rw [heq, integrable_indicator_iff hE]
    exact hint_E
  have h1 := areaFormula_integral_eq_integral_tsum_of_locallyLipschitz hφ hu hint_u
  have hlhs : (∫ x, u x * mJacobian k φ x) = ∫ x in E, g (φ x) * mJacobian k φ x := by
    rw [← integral_indicator hE]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ E <;> simp [u, hx]
  have hrhs : (∫ y, (∑' x : ↥(φ ⁻¹' {y}), u x.1) ∂μHE[k]) = ∫ y in φ '' E, g y ∂μHE[k] := by
    rw [← integral_indicator himg_m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ φ '' E
    · rw [indicator_of_mem hy]
      obtain ⟨x₀, hx₀E, rfl⟩ := hy
      have huniq : ∀ x : ↥(φ ⁻¹' {φ x₀}), x ≠ ⟨x₀, rfl⟩ → u x.1 = 0 := by
        intro x hxne
        apply indicator_of_notMem
        intro hxE
        exact hxne (Subtype.ext (hinj hxE hx₀E x.2))
      dsimp only
      rw [tsum_eq_single (⟨x₀, rfl⟩ : ↥(φ ⁻¹' {φ x₀})) huniq]
      simp [u, hx₀E]
    · rw [indicator_of_notMem hy]
      have hall0 : ∀ x : ↥(φ ⁻¹' {y}), u x.1 = 0 := fun x ↦
        indicator_of_notMem (fun hxE ↦ hy ⟨x.1, hxE, x.2⟩) _
      simp [hall0]
  rw [← hlhs, h1, hrhs]

end AreaFormula

/-! ### 4. Coarea Formula (`\label{Coarea}`, Theorem 3.3), 1D Coarea, and Polar Coarea -/

section CoareaFormula

private theorem coarea_haem_piece {k n : ℕ} (hkn : n ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u)
    {N : ℕ} {K : ℝ≥0} {ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hLip : LipschitzWith K ψ) (hEq : EqOn ψ φ (Metric.closedBall 0 (N + 1 : ℝ))) :
    AEMeasurable (fun y ↦ ∫⁻ x in ballExhaustion k N ∩ φ ⁻¹' {y}, u x ∂μHE[k - n]) volume := by
  have h_eq : (fun y ↦ ∫⁻ x in ballExhaustion k N ∩ φ ⁻¹' {y}, u x ∂μHE[k - n]) =
      fun y ↦ ∫⁻ x in ballExhaustion k N ∩ ψ ⁻¹' {y}, u x ∂μHE[k - n] := by
    ext y
    rw [ballExhaustion_inter_preimage_eq hEq y]
  rw [h_eq]
  refine Measurable.ennreal_induction ?_ ?_ ?_ hu
  · intro c t ht
    simp_rw [lintegral_indicator ht, Measure.restrict_restrict ht, setLIntegral_const]
    have hset (y : EuclideanSpace ℝ (Fin n)) :
        t ∩ (ballExhaustion k N ∩ ψ ⁻¹' {y}) = (ballExhaustion k N ∩ t) ∩ ψ ⁻¹' {y} := by ac_rfl
    simp_rw [hset]
    have hdim' : finrank ℝ (EuclideanSpace ℝ (Fin k)) ≤
        finrank ℝ (EuclideanSpace ℝ (Fin n)) + (k - n) := by
      simp only [finrank_euclideanSpace_fin]
      omega
    have hlip_bt : LipschitzOnWith K ψ (ballExhaustion k N ∩ t) := hLip.lipschitzOnWith
    have hloc_bt : LocallyLipschitzOn (ballExhaustion k N ∩ t) ψ :=
      fun _ _ ↦ ⟨K, ballExhaustion k N ∩ t, self_mem_nhdsWithin, hlip_bt⟩
    exact (hloc_bt.aemeasurable_euclideanHausdorffMeasure_inter_preimage
      volume ((measurableSet_ballExhaustion k N).inter ht).nullMeasurableSet hdim').const_mul c
  · intro g h _ hg _ ihg ihh
    simp_rw [Pi.add_apply, lintegral_add_left hg]
    exact ihg.add ihh
  · intro g hg hmono ih
    have heq (y : EuclideanSpace ℝ (Fin n)) :
        (∫⁻ x in ballExhaustion k N ∩ ψ ⁻¹' {y}, ⨆ m, g m x ∂μHE[k - n]) =
          ⨆ m, ∫⁻ x in ballExhaustion k N ∩ ψ ⁻¹' {y}, g m x ∂μHE[k - n] :=
      lintegral_iSup hg hmono
    simp_rw [heq]
    exact AEMeasurable.iSup ih

private theorem coarea_iSup_fiber {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u)
    (y : EuclideanSpace ℝ (Fin n)) :
    (⨆ N : ℕ, ∫⁻ x in ballExhaustion k N ∩ φ ⁻¹' {y}, u x ∂μHE[k - n]) =
      ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - n] := by
  have hBm_fib (N : ℕ) : MeasurableSet (ballExhaustion k N ∩ φ ⁻¹' {y}) :=
    (measurableSet_ballExhaustion k N).inter
      ((measurableSet_singleton y).preimage hφ.continuous.measurable)
  simp_rw [← lintegral_indicator (hBm_fib _)]
  rw [← lintegral_iSup (fun N ↦ hu.indicator (hBm_fib N))
    (fun i j hij x ↦ indicator_le_indicator_of_subset
      (inter_subset_inter_left _ (monotone_ballExhaustion k hij)) (fun _ ↦ zero_le) x),
    ← lintegral_indicator ((measurableSet_singleton y).preimage hφ.continuous.measurable)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ φ ⁻¹' {y}
  · rw [indicator_of_mem hx]
    obtain ⟨N, hN⟩ := mem_iUnion.1 (iUnion_ballExhaustion k ▸ mem_univ x)
    have hNx : x ∈ ballExhaustion k N ∩ φ ⁻¹' {y} := ⟨hN, hx⟩
    refine le_antisymm (iSup_le fun M ↦ indicator_le_self _ _ x) ?_
    calc u x = (ballExhaustion k N ∩ φ ⁻¹' {y}).indicator u x := (indicator_of_mem hNx u).symm
      _ ≤ ⨆ M, (ballExhaustion k M ∩ φ ⁻¹' {y}).indicator u x :=
          le_iSup (fun M ↦ (ballExhaustion k M ∩ φ ⁻¹' {y}).indicator u x) N
  · rw [indicator_of_notMem hx]
    simp [hx]

private def realEquivEuclideanFinOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    { toFun := fun t ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
    { toFun := fun x ↦ x.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by ext x i; simp [Subsingleton.elim (0 : Fin 1) i])
    (by ext; change (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)).ofLp 0 = 1; rfl)
  norm_map' := fun t ↦ by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private theorem mJacobian_one_comp_realEquiv {k : ℕ}
    (φ : EuclideanSpace ℝ (Fin k) → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    mJacobian 1 (realEquivEuclideanFinOne ∘ φ) x = ‖fderiv ℝ φ x‖ := by
  let e := realEquivEuclideanFinOne
  rw [← mJacobian_one_eq_norm_fderiv φ x, mJacobian_def, mJacobian_def,
    mJacobianLinear_def, mJacobianLinear_def]
  by_cases hd : DifferentiableAt ℝ φ x
  · have hfd : (fderiv ℝ (e ∘ φ) x).toLinearMap =
        e.toLinearIsometry.toLinearMap ∘ₗ (fderiv ℝ φ x).toLinearMap := by
      have hfd' : fderiv ℝ (e ∘ φ) x =
          e.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ φ x) :=
        (e.toContinuousLinearEquiv.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      rw [hfd']; rfl
    rw [hfd]; simp
  · have hnd : ¬ DifferentiableAt ℝ (e ∘ φ) x := fun hce ↦ by
      have hφ_eq : φ = e.symm ∘ (e ∘ φ) := funext fun z ↦ (e.symm_apply_apply (φ z)).symm
      rw [hφ_eq] at hd
      exact hd (e.symm.toContinuousLinearEquiv.differentiableAt.comp x hce)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
    simp

/-- **Theorem 3.3(ii) (`\label{Coarea}`, extended nonnegative weighted coarea formula)**:
for any locally Lipschitz map `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` with `k ≥ n`
and any Borel measurable weight `u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞`,
`∫⁻ x, ENNReal.ofReal (J_n φ(x)) * u x = ∫⁻ y, ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - n]`. -/
theorem coareaFormula_lintegral_of_locallyLipschitz {k n : ℕ} (hkn : n ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, ENNReal.ofReal (mJacobian n φ x) * u x =
      ∫⁻ y, ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - n] := by
  choose K ψ hLip hEqOn hfderiv using fun N : ℕ ↦
    exists_lipschitzWith_eqOn_closedBall hφ (N + 1 : ℝ)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    simpa only [finrank_euclideanSpace_fin] using hkn
  have hpiece (N : ℕ) :
      (∫⁻ x in ballExhaustion k N, ENNReal.ofReal (mJacobian n φ x) * u x) =
        ∫⁻ y, ∫⁻ x in ballExhaustion k N ∩ φ ⁻¹' {y}, u x ∂μHE[k - n] := by
    have hrect : TauCeti.CountablyRectifiable (finrank ℝ (EuclideanSpace ℝ (Fin k)))
        (univ : Set (EuclideanSpace ℝ (Fin k))) := by
      simpa only [finrank_euclideanSpace_fin] using
        (IsCountableLipschitzImage.euclidean
          (univ : Set (EuclideanSpace ℝ (Fin k)))).countablyRectifiable
    have hco := lintegral_approxTangentialCojacobian_mul_eq_lintegral_setLIntegral_fiber
      hdim MeasurableSet.univ hrect (hLip N).lipschitzOnWith
      (hu.indicator (measurableSet_ballExhaustion k N))
    simp only [finrank_euclideanSpace_fin] at hco
    rw [Measure.restrict_univ, euclideanHausdorffMeasure_fin_eq_volume] at hco
    have hae_coj : ∀ᵐ x ∂volume,
        approxTangentialCojacobian k (ψ N) univ x = (fderiv ℝ (ψ N) x).adjoint.normDet := by
      have : IsLocallyFiniteMeasure
          (μHE[k].restrict (univ : Set (EuclideanSpace ℝ (Fin k)))) := by
        rw [Measure.restrict_univ, euclideanHausdorffMeasure_fin_eq_volume]
        infer_instance
      have hae_tan : ∀ᵐ x ∂volume,
          ∀ L, IsApproxTangentialFDerivAt k (ψ N) univ L x →
            L = approxTangentialFDeriv k (ψ N) univ x := by
        have h1 := ae_isApproxTangentialFDerivAt_approxTangentialFDeriv
          (k := k) (M := univ)
          (IsCountableLipschitzImage.euclidean
            (univ : Set (EuclideanSpace ℝ (Fin k)))).countablyRectifiable
          MeasurableSet.univ.nullMeasurableSet (hLip N).lipschitzOnWith
        rw [euclideanHausdorffMeasure_fin_eq_volume] at h1
        filter_upwards [h1] with x hx
        exact (hx (mem_univ x)).2.1.2
      filter_upwards [(hLip N).ae_differentiableAt, hae_tan] with x hx hd_uniq
      have hP : IsApproximateTangentPlaneAt k univ x ⊤ :=
        isApproximateTangentPlaneAt_submodule ⊤ (by simp) (mem_univ x)
      have hL : IsApproxTangentialFDerivAt k (ψ N) univ (fderiv ℝ (ψ N) x) x := by
        have hL0 := hx.hasFDerivAt.isApproxTangentialFDerivAt hP
        have hcomp : (fderiv ℝ (ψ N) x).comp
            (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))).starProjection = fderiv ℝ (ψ N) x := by
          ext v i
          simp [Submodule.starProjection_eq_self_iff.mpr
            (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ _))]
        rwa [hcomp] at hL0
      rw [approxTangentialCojacobian_eq_normDet_adjoint, ← hd_uniq _ hL]
    have hlhs : (∫⁻ x in ballExhaustion k N, ENNReal.ofReal (mJacobian n φ x) * u x) =
        ∫⁻ x, ENNReal.ofReal (approxTangentialCojacobian k (ψ N) univ x) *
          (ballExhaustion k N).indicator u x := by
      rw [← lintegral_indicator (measurableSet_ballExhaustion k N)]
      refine lintegral_congr_ae (hae_coj.mono fun x hx ↦ ?_)
      by_cases hxB : x ∈ ballExhaustion k N
      · simp only [hxB, indicator_of_mem, hx, mJacobian_fin_target_eq_adjoint_normDet,
          hfderiv N x hxB]
      · simp [hxB]
    have hrhs : (∫⁻ y, ∫⁻ x in univ ∩ ψ N ⁻¹' {y},
          (ballExhaustion k N).indicator u x ∂μHE[k - n]) =
        ∫⁻ y, ∫⁻ x in ballExhaustion k N ∩ φ ⁻¹' {y}, u x ∂μHE[k - n] := by
      refine lintegral_congr fun y ↦ ?_
      rw [univ_inter, lintegral_indicator (measurableSet_ballExhaustion k N),
        Measure.restrict_restrict (measurableSet_ballExhaustion k N),
        ballExhaustion_inter_preimage_eq (hEqOn N) y]
    exact hlhs.trans (hco.trans hrhs)
  have hJ_meas : Measurable (fun x ↦ ENNReal.ofReal (mJacobian n φ x) * u x) := by
    have hJ : Measurable (fun x ↦ ENNReal.ofReal (mJacobian n φ x)) := by
      simp_rw [mJacobian_fin_target_eq_adjoint_normDet]
      exact ENNReal.measurable_ofReal.comp
        (ContinuousLinearMap.continuous_normDet.measurable.comp
          (ContinuousLinearMap.adjoint.continuous.measurable.comp (measurable_fderiv ℝ φ)))
    exact hJ.mul hu
  have hlhs_sup := iSup_lintegral_ballExhaustion hJ_meas
  have hmono_fib :
      Monotone (fun N y ↦ ∫⁻ x in ballExhaustion k N ∩ φ ⁻¹' {y}, u x ∂μHE[k - n]) :=
    fun _ _ hij _ ↦ lintegral_mono_set (inter_subset_inter_left _ (monotone_ballExhaustion k hij))
  have hrhs_sup :
      (⨆ N : ℕ, ∫⁻ y, ∫⁻ x in ballExhaustion k N ∩ φ ⁻¹' {y}, u x ∂μHE[k - n]) =
        ∫⁻ y, ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - n] := by
    rw [← lintegral_iSup' (fun N ↦ coarea_haem_piece hkn hu (hLip N) (hEqOn N))
      (Filter.Eventually.of_forall fun _ i j hij ↦ hmono_fib hij _)]
    simp_rw [coarea_iSup_fiber hφ hu]
  calc (∫⁻ x, ENNReal.ofReal (mJacobian n φ x) * u x)
      = ⨆ N : ℕ, ∫⁻ x in ballExhaustion k N,
          ENNReal.ofReal (mJacobian n φ x) * u x := hlhs_sup.symm
    _ = ⨆ N : ℕ, ∫⁻ y, ∫⁻ x in ballExhaustion k N ∩ φ ⁻¹' {y}, u x ∂μHE[k - n] := by
        simp_rw [hpiece]
    _ = ∫⁻ y, ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - n] := hrhs_sup

/-- **Theorem 3.3(i) (`\label{Coarea}`, `(k - n)`-dimensional Hausdorff fiber-measure coarea
formula)**: for any locally Lipschitz map `φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)`
with `k ≥ n` and any Borel measurable set `E ⊆ EuclideanSpace ℝ (Fin k)`,
`∫⁻ x in E, ENNReal.ofReal (J_n φ(x)) = ∫⁻ y, μHE[k - n] (E ∩ φ ⁻¹' {y})`. -/
theorem coareaFormula_measure_of_locallyLipschitz {k n : ℕ} (hkn : n ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {E : Set (EuclideanSpace ℝ (Fin k))} (hE : MeasurableSet E) :
    ∫⁻ x in E, ENNReal.ofReal (mJacobian n φ x) =
      ∫⁻ y, μHE[k - n] (E ∩ φ ⁻¹' {y}) := by
  have h1 := coareaFormula_lintegral_of_locallyLipschitz hkn hφ (u := E.indicator 1)
    (measurable_one.indicator hE)
  rw [← lintegral_indicator hE]
  have hlhs : (∫⁻ x, E.indicator (fun x ↦ ENNReal.ofReal (mJacobian n φ x)) x) =
      ∫⁻ x, ENNReal.ofReal (mJacobian n φ x) * E.indicator 1 x := by
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hlhs, h1]
  refine lintegral_congr fun y ↦ ?_
  rw [lintegral_indicator hE, Measure.restrict_restrict hE]
  simp

/-- **One-dimensional coarea formula (`\eqref{1d-Coarea}`, extended nonnegative version)**: for any
locally Lipschitz function `φ : EuclideanSpace ℝ (Fin k) → ℝ` with `k ≥ 1` and any Borel
measurable `u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞`,
`∫⁻ x, ENNReal.ofReal ‖fderiv ℝ φ x‖ * u x = ∫⁻ y : ℝ, ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - 1]`. -/
theorem coareaFormula_oneDim_lintegral {k : ℕ} (hk : 1 ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, ENNReal.ofReal ‖fderiv ℝ φ x‖ * u x =
      ∫⁻ y : ℝ, ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - 1] := by
  let e := realEquivEuclideanFinOne
  have hφ' : LocallyLipschitz (e ∘ φ) := fun x ↦ by
    obtain ⟨K, t, ht, hK⟩ := hφ x
    exact ⟨1 * K, t, ht, e.lipschitzWith.comp_lipschitzOnWith hK⟩
  have h1 := coareaFormula_lintegral_of_locallyLipschitz hk hφ' hu
  have hlhs : (∫⁻ x, ENNReal.ofReal ‖fderiv ℝ φ x‖ * u x) =
      ∫⁻ x, ENNReal.ofReal (mJacobian 1 (e ∘ φ) x) * u x := by
    refine lintegral_congr fun x ↦ ?_
    rw [mJacobian_one_comp_realEquiv]
  rw [hlhs, h1]
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  rw [← he_mp.lintegral_comp_emb e.toMeasurableEquiv.measurableEmbedding]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (e ∘ φ) ⁻¹' {e y} = φ ⁻¹' {y} := by
    ext x
    simp [e.injective.eq_iff]
  rw [hpre]

/-- **Spherical polar integration (`SamplingDistrTheory.tex`, line 365)**: for `k ≥ 1` and any
measurable `u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞`,
`∫⁻ x, u x = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x in Metric.sphere 0 r, u x ∂μHE[k - 1]`. -/
theorem polar_coarea_lintegral {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, u x =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) r,
        u x ∂μHE[k - 1] := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    omega
  have h := TauCeti.lintegral_eq_lintegral_Ioi_setLIntegral_sphere
    (0 : EuclideanSpace ℝ (Fin k)) hu
  rwa [finrank_euclideanSpace_fin] at h

/-- **Bochner spherical polar integration (`SamplingDistrTheory.tex`, line 365)**: for `k ≥ 1` and
any `volume`-integrable `u : EuclideanSpace ℝ (Fin k) → ℝ`,
`∫ x, u x = ∫ r in Ioi (0 : ℝ), ∫ x in Metric.sphere 0 r, u x ∂μHE[k - 1]`. -/
theorem polar_coarea_integral {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Integrable u) :
    ∫ x, u x =
      ∫ r in Ioi (0 : ℝ), ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) r,
        u x ∂μHE[k - 1] := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    omega
  have h := TauCeti.integral_eq_integral_Ioi_setIntegral_sphere
    (0 : EuclideanSpace ℝ (Fin k)) hu
  rwa [finrank_euclideanSpace_fin] at h

/-- Measurability (up to `volume`-null sets) of `y ↦ ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - n]` for a
locally Lipschitz map `φ` with `n ≤ k` and measurable `u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞`. -/
theorem aemeasurable_fiber_setLIntegral_of_locallyLipschitz {k n : ℕ} (hkn : n ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    AEMeasurable (fun y ↦ ∫⁻ x in φ ⁻¹' {y}, u x ∂μHE[k - n]) volume := by
  choose K ψ hLip hEqOn _ using fun N : ℕ ↦
    exists_lipschitzWith_eqOn_closedBall hφ (N + 1 : ℝ)
  simpa only [coarea_iSup_fiber hφ hu] using
    AEMeasurable.iSup (fun N ↦ coarea_haem_piece hkn hu (hLip N) (hEqOn N))

private theorem coareaFormula_pos_neg_integrable {k n : ℕ}
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin k) → ℝ}
    (hint : Integrable (fun x ↦ u x * mJacobian n φ x)) :
    Integrable (fun x ↦ max (u x) 0 * mJacobian n φ x) ∧
      Integrable (fun x ↦ max (-u x) 0 * mJacobian n φ x) := by
  have hJ_nn : ∀ x, 0 ≤ mJacobian n φ x := mJacobian_nonneg n φ
  constructor
  · have hmul : (fun x ↦ max (u x) 0 * mJacobian n φ x) =
        fun x ↦ max (u x * mJacobian n φ x) 0 := by
      ext x; rw [max_mul_of_nonneg _ _ (hJ_nn x), zero_mul]
    rw [hmul]; exact hint.pos_part
  · have hmul : (fun x ↦ max (-u x) 0 * mJacobian n φ x) =
        fun x ↦ max (-(u x * mJacobian n φ x)) 0 := by
      ext x; rw [max_mul_of_nonneg _ _ (hJ_nn x), zero_mul, neg_mul]
    rw [hmul]; exact hint.neg_part

private theorem coareaFormula_integral_nonneg {k n : ℕ} (hkn : n ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {v : EuclideanSpace ℝ (Fin k) → ℝ} (hv : Measurable v) (hv_nn : ∀ x, 0 ≤ v x)
    (hint : Integrable (fun x ↦ v x * mJacobian n φ x)) :
    (∀ᵐ y, IntegrableOn v (φ ⁻¹' {y}) μHE[k - n]) ∧
      Integrable (fun y ↦ ∫ x in φ ⁻¹' {y}, v x ∂μHE[k - n]) ∧
      ∫ x, v x * mJacobian n φ x = ∫ y, (∫ x in φ ⁻¹' {y}, v x ∂μHE[k - n]) := by
  have hJ_nn : ∀ x, 0 ≤ mJacobian n φ x := mJacobian_nonneg n φ
  have hl_eq : (fun x ↦ ENNReal.ofReal (v x * mJacobian n φ x)) =
      fun x ↦ ENNReal.ofReal (mJacobian n φ x) * ENNReal.ofReal (v x) := by
    ext x; rw [mul_comm, ENNReal.ofReal_mul (hJ_nn x)]
  have hl_ne_top :
      (∫⁻ y, ∫⁻ x in φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[k - n]) ≠ ⊤ := by
    have hco := coareaFormula_lintegral_of_locallyLipschitz hkn hφ
      (ENNReal.measurable_ofReal.comp hv)
    simp only [Function.comp_apply] at hco
    rw [← hco, ← hl_eq]
    have hnn : 0 ≤ᵐ[volume] fun x ↦ v x * mJacobian n φ x :=
      Filter.Eventually.of_forall fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)
    exact ((hasFiniteIntegral_iff_ofReal hnn).mp hint.2).ne
  have haem_fib :
      AEMeasurable (fun y ↦ ∫⁻ x in φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[k - n]) volume :=
    aemeasurable_fiber_setLIntegral_of_locallyLipschitz hkn hφ (ENNReal.measurable_ofReal.comp hv)
  have hae_fin :
      ∀ᵐ y, (∫⁻ x in φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[k - n]) < ⊤ :=
    ae_lt_top' haem_fib hl_ne_top
  have hae_int : ∀ᵐ y, IntegrableOn v (φ ⁻¹' {y}) μHE[k - n] := by
    filter_upwards [hae_fin] with y hy
    exact (lintegral_ofReal_ne_top_iff_integrable hv.aestronglyMeasurable
      (Filter.Eventually.of_forall hv_nn)).mp hy.ne
  have hae_ofReal :
      ∀ᵐ y, ENNReal.ofReal (∫ x in φ ⁻¹' {y}, v x ∂μHE[k - n]) =
        ∫⁻ x in φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[k - n] := by
    filter_upwards [hae_int] with y hy
    exact ofReal_integral_eq_lintegral_ofReal hy (Filter.Eventually.of_forall fun _ ↦ hv_nn _)
  have hae_toReal :
      (fun y ↦ ∫ x in φ ⁻¹' {y}, v x ∂μHE[k - n]) =ᵐ[volume]
        fun y ↦ (∫⁻ x in φ ⁻¹' {y}, ENNReal.ofReal (v x) ∂μHE[k - n]).toReal := by
    filter_upwards [hae_ofReal] with y hy
    rw [← hy, ENNReal.toReal_ofReal (setIntegral_nonneg
      ((measurableSet_singleton y).preimage hφ.continuous.measurable) fun x _ ↦ hv_nn x)]
  have haesm_rhs : AEStronglyMeasurable (fun y ↦ ∫ x in φ ⁻¹' {y}, v x ∂μHE[k - n]) volume :=
    haem_fib.ennreal_toReal.aestronglyMeasurable.congr hae_toReal.symm
  have hrhs_int : Integrable (fun y ↦ ∫ x in φ ⁻¹' {y}, v x ∂μHE[k - n]) := by
    refine (lintegral_ofReal_ne_top_iff_integrable haesm_rhs
      (Filter.Eventually.of_forall fun y ↦ setIntegral_nonneg
        ((measurableSet_singleton y).preimage hφ.continuous.measurable)
        fun x _ ↦ hv_nn x)).mp ?_
    rwa [lintegral_congr_ae hae_ofReal]
  refine ⟨hae_int, hrhs_int, ?_⟩
  have hofReal_eq :
      ENNReal.ofReal (∫ x, v x * mJacobian n φ x) =
        ENNReal.ofReal (∫ y, (∫ x in φ ⁻¹' {y}, v x ∂μHE[k - n])) := by
    have hco := coareaFormula_lintegral_of_locallyLipschitz hkn hφ
      (ENNReal.measurable_ofReal.comp hv)
    simp only [Function.comp_apply] at hco
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)),
      ofReal_integral_eq_lintegral_ofReal hrhs_int (Filter.Eventually.of_forall fun y ↦
        setIntegral_nonneg ((measurableSet_singleton y).preimage hφ.continuous.measurable)
          fun x _ ↦ hv_nn x),
      lintegral_congr_ae hae_ofReal, hl_eq, hco]
  have hl_nn : 0 ≤ ∫ x, v x * mJacobian n φ x :=
    integral_nonneg fun x ↦ mul_nonneg (hv_nn x) (hJ_nn x)
  have hr_nn : 0 ≤ ∫ y, (∫ x in φ ⁻¹' {y}, v x ∂μHE[k - n]) :=
    integral_nonneg fun y ↦ setIntegral_nonneg
      ((measurableSet_singleton y).preimage hφ.continuous.measurable) fun x _ ↦ hv_nn x
  rw [← ENNReal.toReal_ofReal hl_nn, ← ENNReal.toReal_ofReal hr_nn, hofReal_eq]

/-- **Theorem 3.3(ii) (`\label{Coarea}`, `L¹` a.e. fiber integrability)**: if `n ≤ k` and
`u * J_n φ ∈ L¹`, then for almost every `y`, `u` is integrable on `φ ⁻¹' {y}` under
`μHE[k - n]`. -/
theorem ae_integrableOn_fiber_coarea_of_locallyLipschitz {k n : ℕ} (hkn : n ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian n φ x)) :
    ∀ᵐ y, IntegrableOn u (φ ⁻¹' {y}) μHE[k - n] := by
  obtain ⟨hint_p, hint_n⟩ := coareaFormula_pos_neg_integrable hint
  have hp := (coareaFormula_integral_nonneg hkn hφ (hu.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_p).1
  have hn := (coareaFormula_integral_nonneg hkn hφ (hu.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_n).1
  filter_upwards [hp, hn] with y hyp hyn
  rw [show u = (fun x ↦ max (u x) 0) - fun x ↦ max (-u x) 0 by
    ext x; simp [max_zero_sub_max_neg_zero_eq_self]]
  exact hyp.sub hyn

/-- **Theorem 3.3(ii) (`\label{Coarea}`, `L¹` outer integrability of fiber integrals)**: if
`n ≤ k` and `u * J_n φ ∈ L¹`, then `y ↦ ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - n]` is integrable. -/
theorem integrable_fiber_setIntegral_coarea_of_locallyLipschitz {k n : ℕ} (hkn : n ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian n φ x)) :
    Integrable (fun y ↦ ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - n]) := by
  obtain ⟨hint_p, hint_n⟩ := coareaFormula_pos_neg_integrable hint
  have hp := coareaFormula_integral_nonneg hkn hφ (hu.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_p
  have hn := coareaFormula_integral_nonneg hkn hφ (hu.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_n
  refine (hp.2.1.sub hn.2.1).congr ?_
  filter_upwards [hp.1, hn.1] with y hyp hyn
  have hfib_m : MeasurableSet (φ ⁻¹' {y}) :=
    (measurableSet_singleton y).preimage hφ.continuous.measurable
  rw [Pi.sub_apply, ← integral_sub hyp hyn]
  refine setIntegral_congr_fun hfib_m fun x _ ↦ by simp [max_zero_sub_max_neg_zero_eq_self]

/-- **Theorem 3.3(ii) (`\label{Coarea}`, Bochner `L¹` weighted coarea formula)**: if `n ≤ k`,
`φ` is locally Lipschitz, `u` is Borel measurable, and `u * J_n φ ∈ L¹`, then
`∫ x, u x * J_n φ(x) = ∫ y, ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - n]`. -/
theorem coareaFormula_integral_of_locallyLipschitz {k n : ℕ} (hkn : n ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * mJacobian n φ x)) :
    ∫ x, u x * mJacobian n φ x = ∫ y, ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - n] := by
  obtain ⟨hint_p, hint_n⟩ := coareaFormula_pos_neg_integrable hint
  have hp := coareaFormula_integral_nonneg hkn hφ (hu.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_p
  have hn := coareaFormula_integral_nonneg hkn hφ
    (show Measurable fun x ↦ max (-u x) 0 from hu.neg.max measurable_const)
    (fun _ ↦ le_max_right _ _) hint_n
  have hsub : (fun x ↦ u x * mJacobian n φ x) =
      fun x ↦ max (u x) 0 * mJacobian n φ x - max (-u x) 0 * mJacobian n φ x := by
    ext x; rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  rw [hsub, integral_sub hint_p hint_n, hp.2.2, hn.2.2, ← integral_sub hp.2.1 hn.2.1]
  refine integral_congr_ae ?_
  filter_upwards [hp.1, hn.1] with y hyp hyn
  rw [← integral_sub hyp hyn]
  exact setIntegral_congr_fun ((measurableSet_singleton y).preimage hφ.continuous.measurable)
    fun x _ ↦ by simp [max_zero_sub_max_neg_zero_eq_self]

/-- **One-dimensional coarea formula (`\eqref{1d-Coarea}`, Bochner `L¹` version)**: for any locally
Lipschitz `φ : EuclideanSpace ℝ (Fin k) → ℝ` with `k ≥ 1` and measurable `u` with
`u * ‖fderiv ℝ φ‖ ∈ L¹`,
`∫ x, u x * ‖fderiv ℝ φ x‖ = ∫ y : ℝ, ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - 1]`. -/
theorem coareaFormula_oneDim_integral {k : ℕ} (hk : 1 ≤ k)
    {φ : EuclideanSpace ℝ (Fin k) → ℝ} (hφ : LocallyLipschitz φ)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Measurable u)
    (hint : Integrable (fun x ↦ u x * ‖fderiv ℝ φ x‖)) :
    ∫ x, u x * ‖fderiv ℝ φ x‖ = ∫ y : ℝ, ∫ x in φ ⁻¹' {y}, u x ∂μHE[k - 1] := by
  let e := realEquivEuclideanFinOne
  have hφ' : LocallyLipschitz (e ∘ φ) := fun x ↦
    let ⟨K, t, ht, hK⟩ := hφ x; ⟨1 * K, t, ht, e.lipschitzWith.comp_lipschitzOnWith hK⟩
  have hint' : Integrable (fun x ↦ u x * mJacobian 1 (e ∘ φ) x) := by
    simpa only [e, mJacobian_one_comp_realEquiv] using hint
  have h1 := coareaFormula_integral_of_locallyLipschitz hk hφ' hu hint'
  have hlhs : (∫ x, u x * ‖fderiv ℝ φ x‖) = ∫ x, u x * mJacobian 1 (e ∘ φ) x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp; rw [mJacobian_one_comp_realEquiv])
  let em : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := e.toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving em volume volume := e.measurePreserving
  rw [hlhs, h1, ← he_mp.integral_comp' (fun z ↦ ∫ x in (e ∘ φ) ⁻¹' {z}, u x ∂μHE[k - 1])]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hpre : (e ∘ φ) ⁻¹' {e y} = φ ⁻¹' {y} := by ext x; simp [e.injective.eq_iff]
  change (∫ x in (e ∘ φ) ⁻¹' {e y}, u x ∂μHE[k - 1]) = _
  rw [hpre]

/-- Orthogonal projection Jacobian (`SamplingDistrTheory.tex`, lines 354–356): if
`L ∘ₗ L.adjoint = LinearMap.id`, then `J_{dim F} L = 1`. -/
theorem mJacobianLinear_of_comp_adjoint_eq_id {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F)
    (hL : L ∘ₗ L.adjoint = LinearMap.id) :
    mJacobianLinear L (finrank ℝ F) = 1 := by
  have hsq := L.adjoint.normDet_sq_eq_det_gram (stdOrthonormalBasis ℝ F)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsq
  rw [mJacobianLinear_eq_adjoint_normDet, ← Real.sqrt_sq L.adjoint.normDet_nonneg, hsq]
  have hgram : Matrix.gram ℝ (fun i ↦ L.adjoint (stdOrthonormalBasis ℝ F i)) = 1 := by
    have hL' : ∀ y : F, L (L.adjoint y) = y := fun y ↦
      congrArg (fun f : F →ₗ[ℝ] F ↦ f y) hL
    ext i j
    rw [Matrix.gram_apply, LinearMap.adjoint_inner_right, hL',
      (stdOrthonormalBasis ℝ F).inner_eq_ite i j, Matrix.one_apply]
  simp [hgram]

/-- Coordinate projection Jacobian (`SamplingDistrTheory.tex`, lines 354–356): for any embedding
`ι : Fin n ↪ Fin k`, the coordinate projection `π(x) = (x_{ι(0)}, …, x_{ι(n-1)})` satisfies
`J_n π(x) = 1` at every point `x`. -/
theorem mJacobian_coordProj {k n : ℕ} (ι : Fin n ↪ Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    mJacobian n (fun y : EuclideanSpace ℝ (Fin k) ↦
      (WithLp.toLp 2 (fun j : Fin n ↦ y.ofLp (ι j)) : EuclideanSpace ℝ (Fin n))) x = 1 := by
  classical
  let πL : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ y.ofLp (ι j))
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  let π := πL.toContinuousLinearMap
  have hfd : (fderiv ℝ π x).toLinearMap = πL := by rw [π.fderiv]; rfl
  let embL : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, if ι j = i then z.ofLp j else 0)
      map_add' := fun u v ↦ by
        ext i
        change (∑ j : Fin n, if ι j = i then u.ofLp j + v.ofLp j else 0) =
          (∑ j : Fin n, if ι j = i then u.ofLp j else 0) +
            ∑ j : Fin n, if ι j = i then v.ofLp j else 0
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext i
        change (∑ j : Fin n, if ι j = i then c * u.ofLp j else 0) =
          c * ∑ j : Fin n, if ι j = i then u.ofLp j else 0
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp }
  have hπL_apply (y : EuclideanSpace ℝ (Fin k)) (j : Fin n) : (πL y).ofLp j = y.ofLp (ι j) := rfl
  have hembL_apply (z : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
      (embL z).ofLp i = ∑ j : Fin n, if ι j = i then z.ofLp j else 0 := rfl
  have hadj : πL.adjoint = embL := ((LinearMap.eq_adjoint_iff embL πL).mpr fun u v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, hembL_apply, hπL_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]).symm
  have hcomp : πL ∘ₗ πL.adjoint = LinearMap.id := by
    rw [hadj]; ext z j
    simp [LinearMap.comp_apply, hπL_apply, hembL_apply, ι.injective.eq_iff]
  change mJacobian n π x = 1
  rw [mJacobian_def, hfd]
  have h1 := mJacobianLinear_of_comp_adjoint_eq_id πL hcomp
  rwa [finrank_euclideanSpace_fin] at h1

/-- Radial norm Jacobian (`SamplingDistrTheory.tex`, line 363): for `x ≠ 0` in `ℝ^k`,
`J_1 (‖·‖)(x) = 1`. -/
theorem mJacobian_one_norm {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} (hx : x ≠ 0) :
    mJacobian 1 (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖) x = 1 := by
  have hx_pos : 0 < ⟪x, x⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hinner : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪z, z⟫)
      ((2 : ℝ) • innerSL ℝ x) x := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv ?_
    ext v
    simp [fderivInnerCLM_apply, two_smul, real_inner_comm]
  have hnorm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖)
      ((1 / ‖x‖) • innerSL ℝ x) x := by
    have hsqrt := (Real.hasDerivAt_sqrt hx_pos.ne').comp_hasFDerivAt
      (f := fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪z, z⟫) x hinner
    refine (hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · simp only [Function.comp_def, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
    · ext v
      simp only [smul_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg x), one_div]
      ring
  rw [mJacobian_one_eq_norm_fderiv, hnorm.fderiv, norm_smul,
    Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg x)), innerSL_apply_norm,
    one_div_mul_cancel (norm_ne_zero_iff.mpr hx)]

/-- **Unit-sphere spherical polar integration (`SamplingDistrTheory.tex`, line 365)**: for `k ≥ 1`
and any measurable `u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞`,
`∫⁻ x, u x = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r ^ (k - 1) * ∫⁻ z in sphere 0 1, u (r • z)`. -/
theorem polar_coarea_lintegral_unitSphere {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, u x =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal r ^ (k - 1) *
          ∫⁻ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1, u (r • z) ∂μHE[k - 1] := by
  rw [polar_coarea_lintegral hk hu]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [TauCeti.setLIntegral_sphere_eq_mul_setLIntegral_sphere_zero_one (k - 1) 0 hr u]
  simp

/-- **Bochner unit-sphere spherical polar integration (`SamplingDistrTheory.tex`, line 365)**: for
`k ≥ 1` and any `volume`-integrable `u : EuclideanSpace ℝ (Fin k) → ℝ`,
`∫ x, u x = ∫ r in Ioi (0 : ℝ), r ^ (k - 1) * ∫ z in sphere 0 1, u (r • z)`. -/
theorem polar_coarea_integral_unitSphere {k : ℕ} (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin k) → ℝ} (hu : Integrable u) :
    ∫ x, u x =
      ∫ r in Ioi (0 : ℝ),
        r ^ (k - 1) *
          ∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1, u (r • z) ∂μHE[k - 1] := by
  rw [polar_coarea_integral hk hu]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (k - 1) 0 hr u]
  simp

end CoareaFormula

end Papers.arxiv_2110_01441
