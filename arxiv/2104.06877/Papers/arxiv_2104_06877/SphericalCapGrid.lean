/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhi Li, Hongyu Liu, Lan Tang, Jiangwen
   Wang, "Boundary homogenization of a class of obstacle problems", arXiv:2104.06877v1,
   https://arxiv.org/abs/2104.06877. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06877.HalfBallAndPoincare

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.GraphFlattening
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# Spherical Cap Chart, Volume-Preserving Shear, and Perforation Grid Super-Slabs

Geometric parameterization of the upper spherical cap on the inner sphere `S_1(0)` of
`annulusDomain3`, the volume-preserving boundary-flattening shear homeomorphism `capShear`, the
limit surface density `limitDensity`, and the separated perforation grid and super-slabs used in
the constructive analysis of `arXiv:2104.06877v1`:

1. **Patch square, spherical cap height, chart, and shear (`patchSquare`, `capHeight`, `capChart`,
   `capShear`)**:
   Smooth graph parameterization over `patchSquare = [-1/4, 1/4]^2`, volume-preserving shear
   `capShear : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3)`, derivative bounds in
   coordinate directions, and boundary surface integral identity via the area formula for
   `TauCeti.normalGraphEmbedding`.
2. **Limit density (`limitDensity`)**:
   Measurable bounded surface density supported on `capChart '' patchSquare` with exact surface
   integral `π / 18` on `S_1(0)`.
3. **Separated perforation grid and super-slabs (`gridN`, `gridH`, `gridEps`, `gridCenter2`,
   `gridCenter3`, `gridTile`, `superSlab`)**:
   Uniform `gridN m × gridN m` grid partitioning `patchSquare`, pairwise disjoint `gridEps m`-balls
   around `gridCenter3 m k`, half-ball-to-super-slab inclusion inside `annulusDomain3`, and
   exact super-slab volume and integral partition identities.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2104_06877

open EllipticPDE TauCeti TauCeti.PDE

/-! ### 1. Spherical Cap Chart, Shear Homeomorphism, and Limit Density -/

section SphericalCapChart

/-- Reference parameter square `[-1/4, 1/4]^2 ⊆ ℝ^2` over which the upper spherical cap is
parameterized as a smooth graph. -/
def patchSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | |y 0| ≤ 1 / 4 ∧ |y 1| ≤ 1 / 4}

/-- Definitional unfolding of `patchSquare`. -/
theorem patchSquare_def :
    patchSquare = {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ 1 / 4 ∧ |y 1| ≤ 1 / 4} := by rfl

/-- Membership characterization for `patchSquare`. -/
@[simp] theorem mem_patchSquare {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ patchSquare ↔ |y 0| ≤ 1 / 4 ∧ |y 1| ≤ 1 / 4 := by rfl

private lemma patchSquare_eq_rect2_Icc :
    patchSquare =
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc (-1 / 4 : ℝ) (1 / 4) ∧
        y 1 ∈ Icc (-1 / 4 : ℝ) (1 / 4)} := by
  ext y
  simp only [mem_patchSquare, mem_Icc, mem_ofPred_eq, abs_le]
  constructor
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    exact ⟨⟨by linarith, h0u⟩, ⟨by linarith, h1u⟩⟩
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    exact ⟨⟨by linarith, h0u⟩, ⟨by linarith, h1u⟩⟩

/-- Squared Euclidean norm bound `‖y‖^2 ≤ 1 / 8` for `y ∈ patchSquare`. -/
theorem norm_sq_le_of_mem_patchSquare {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ patchSquare) :
    ‖y‖ ^ 2 ≤ 1 / 8 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0 : y 0 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs (y 0)]
    exact sq_le_sq' (by linarith [abs_nonneg (y 0)]) hy.1
  have h1 : y 1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs (y 1)]
    exact sq_le_sq' (by linarith [abs_nonneg (y 1)]) hy.2
  linarith

/-- Compactness of `patchSquare` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_patchSquare : IsCompact patchSquare := by
  have hclosed : IsClosed patchSquare := by
    have h0 : IsClosed {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ (1 / 4 : ℝ)} :=
      isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs) continuous_const
    have h1 : IsClosed {y : EuclideanSpace ℝ (Fin 2) | |y 1| ≤ (1 / 4 : ℝ)} :=
      isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs) continuous_const
    rw [patchSquare_def]
    exact h0.inter h1
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset hclosed ?_
  intro y hy
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
  exact (norm_sq_le_of_mem_patchSquare hy).trans (by norm_num)

/-- Measurability of `patchSquare`. -/
theorem measurableSet_patchSquare : MeasurableSet patchSquare :=
  isCompact_patchSquare.measurableSet

/-- Lebesgue area `volume.real patchSquare = 1 / 4`. -/
theorem volume_real_patchSquare : volume.real patchSquare = 1 / 4 := by
  rw [patchSquare_eq_rect2_Icc, volume_real_rect2_Icc (by norm_num) (by norm_num)]
  norm_num

/-- Upper hemisphere height function `√(1 - ‖y‖^2)` over `ℝ^2`. -/
def capHeight (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (1 - ‖y‖ ^ 2)

/-- Definitional unfolding of `capHeight`. -/
theorem capHeight_def (y : EuclideanSpace ℝ (Fin 2)) :
    capHeight y = Real.sqrt (1 - ‖y‖ ^ 2) := by rfl

/-- Continuity of `capHeight` on `ℝ^2`. -/
theorem continuous_capHeight : Continuous capHeight := by
  have hfn : capHeight = fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 - ‖y‖ ^ 2) :=
    funext capHeight_def
  rw [hfn]
  exact (continuous_const.sub (continuous_norm.pow 2)).sqrt

/-- Height bounds `√(7 / 8) ≤ capHeight y ≤ 1` for `y ∈ patchSquare`. -/
theorem capHeight_ge_of_mem_patchSquare {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ patchSquare) :
    Real.sqrt (7 / 8) ≤ capHeight y ∧ capHeight y ≤ 1 := by
  have hsq : ‖y‖ ^ 2 ≤ 1 / 8 := norm_sq_le_of_mem_patchSquare hy
  rw [capHeight_def]
  refine ⟨Real.sqrt_le_sqrt (by linarith), ?_⟩
  calc Real.sqrt (1 - ‖y‖ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y‖])
    _ = 1 := Real.sqrt_one

/-- Smoothness of `capHeight` on the open unit disk `ball 0 1 ⊆ ℝ^2`. -/
theorem contDiffOn_capHeight_ball :
    ContDiffOn ℝ ∞ capHeight (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hfn : capHeight = fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 - ‖y‖ ^ 2) :=
    funext capHeight_def
  rw [hfn]
  have hrad : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ 2)
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  refine hrad.sqrt fun y hy ↦ ?_
  rw [mem_ball_zero_iff] at hy
  have hsq : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
  linarith

private lemma hasFDerivAt_capHeight {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ < 1) :
    HasFDerivAt capHeight (-(capHeight y)⁻¹ • innerSL ℝ y) y := by
  have hfn : capHeight = fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 - ‖z‖ ^ 2) :=
    funext capHeight_def
  rw [hfn]
  have hpos : 0 < 1 - ‖y‖ ^ 2 := by
    have hsq : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
    linarith
  have hrad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖z‖ ^ 2)
      (-(2 • innerSL ℝ y)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1
  have hsqrt := hrad.sqrt hpos.ne'
  refine hsqrt.congr_fderiv ?_
  ext v
  have hcap_pos : 0 < capHeight y := Real.sqrt_pos.mpr hpos
  simp only [smul_apply, smul_eq_mul, neg_apply, innerSL_apply_apply]
  field_simp [hcap_pos.ne']
  ring

/-- Directional Fréchet derivative of `capHeight` inside the open unit disk `‖y‖ < 1`. -/
theorem fderiv_capHeight_apply {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ < 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ capHeight y v = -⟪y, v⟫_ℝ / capHeight y := by
  rw [(hasFDerivAt_capHeight hy).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- Gradient identity `‖fderiv ℝ capHeight y‖^2 + 1 = (capHeight y)⁻¹ ^ 2` for `‖y‖ < 1`. -/
theorem norm_fderiv_capHeight_sq_add_one {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ < 1) :
    ‖fderiv ℝ capHeight y‖ ^ 2 + 1 = (capHeight y)⁻¹ ^ 2 := by
  have hpos : 0 < 1 - ‖y‖ ^ 2 := by
    have hsq : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
    linarith
  have hcap_pos : 0 < capHeight y := Real.sqrt_pos.mpr hpos
  have hcap_sq : capHeight y ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt hpos.le
  rw [(hasFDerivAt_capHeight hy).fderiv, norm_smul, norm_neg, norm_inv,
    Real.norm_of_nonneg hcap_pos.le, innerSL_apply_norm]
  field_simp [hcap_pos.ne']
  linarith

/-- Area factor identity `√(1 + ‖fderiv ℝ capHeight y‖^2) = (capHeight y)⁻¹` for `‖y‖ < 1`. -/
theorem sqrt_one_add_norm_fderiv_capHeight_sq {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ < 1) :
    Real.sqrt (1 + ‖fderiv ℝ capHeight y‖ ^ 2) = (capHeight y)⁻¹ := by
  have hpos : 0 < 1 - ‖y‖ ^ 2 := by
    have hsq : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
    linarith
  have hcap_pos : 0 < capHeight y := Real.sqrt_pos.mpr hpos
  rw [add_comm, norm_fderiv_capHeight_sq_add_one hy, Real.sqrt_sq (inv_nonneg.mpr hcap_pos.le)]

/-- Graph chart `y ↦ (y, √(1 - ‖y‖^2))` mapping the unit disk onto the upper hemisphere in
`ℝ^3`. -/
def capChart (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  euclideanSplitJoin y (capHeight y)

/-- Definitional unfolding of `capChart`. -/
theorem capChart_def (y : EuclideanSpace ℝ (Fin 2)) :
    capChart y = euclideanSplitJoin y (capHeight y) := by rfl

/-- Last coordinate of `capChart y` equals `capHeight y`. -/
@[simp] theorem capChart_two (y : EuclideanSpace ℝ (Fin 2)) :
    capChart y 2 = capHeight y := by
  change (capChart y) ⟨3 - 1, by decide⟩ = capHeight y
  rw [capChart_def, ← verticalCoord_apply_of_pos (by decide : 0 < 3),
    verticalCoord_euclideanSplitJoin (by decide : 0 < 3)]

/-- Volume-preserving graph-shear homeomorphism `(y, t) ↦ (y, capHeight y + t)` mapping
`ℝ^2 × ℝ` onto `ℝ^3`. -/
def capShear : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  ((Homeomorph.prodComm (EuclideanSpace ℝ (Fin 2)) ℝ).trans
    (WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin 2))).symm).trans
    ((TauCeti.graphFlattening capHeight continuous_capHeight).symm.trans
      (euclideanSplitEquiv (by decide : 0 < 3)).symm.toHomeomorph)

/-- Pointwise evaluation of `capShear`. -/
@[simp] theorem capShear_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    capShear p = euclideanSplitJoin p.1 (capHeight p.1 + p.2) := by
  change (euclideanSplitEquiv (by decide : 0 < 3)).symm
      ((TauCeti.graphFlattening capHeight continuous_capHeight).symm
        (WithLp.toLp 2 (p.2, p.1))) =
    euclideanSplitJoin p.1 (capHeight p.1 + p.2)
  rw [TauCeti.graphFlattening_symm_apply, euclideanSplitEquiv_symm_apply]
  simp [add_comm]

/-- Pointwise evaluation of `capShear.symm`. -/
@[simp] theorem capShear_symm_apply (x : EuclideanSpace ℝ (Fin 3)) :
    capShear.symm x = (tangentialCoord x, verticalCoord x - capHeight (tangentialCoord x)) := by
  rw [capShear.symm_apply_eq, capShear_apply]
  dsimp only
  rw [add_sub_cancel, euclideanSplitJoin_tangentialCoord_verticalCoord]

/-- Continuity of `capChart`. -/
theorem continuous_capChart : Continuous capChart := by
  have hfn : capChart = fun y ↦ capShear (y, 0) := by
    funext y
    rw [capChart_def, capShear_apply, add_zero]
  rw [hfn]
  exact capShear.continuous.comp (continuous_id.prodMk continuous_const)

/-- Every point `capChart y` with `‖y‖ ≤ 1` lies on the unit sphere `S_1(0) ⊆ ℝ^3`. -/
theorem capChart_mem_sphere {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    capChart y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    capChart_def, norm_sq_euclideanSplitJoin (by decide : 0 < 3), capHeight_def,
    Real.sq_sqrt (by nlinarith [norm_nonneg y])]
  ring

/-- `capShear` preserves Lebesgue volume between `EuclideanSpace ℝ (Fin 2) × ℝ` and
`EuclideanSpace ℝ (Fin 3)`. -/
theorem measurePreserving_capShear : MeasurePreserving capShear volume volume := by
  have h1 : MeasurePreserving (Homeomorph.prodComm (EuclideanSpace ℝ (Fin 2)) ℝ) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have h2 : MeasurePreserving
      (WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin 2))).symm volume volume :=
    WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin 2))
  have h3 : MeasurePreserving (TauCeti.graphFlattening capHeight continuous_capHeight).symm
      volume volume :=
    TauCeti.measurePreserving_graphFlattening_symm capHeight continuous_capHeight
  have h4 : MeasurePreserving (euclideanSplitEquiv (by decide : 0 < 3)).symm.toHomeomorph
      volume volume :=
    (euclideanSplitEquiv (by decide : 0 < 3)).symm.measurePreserving
  exact ((h4.comp h3).comp h2).comp h1

private def capShearLin :
    (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (euclideanSplitEquiv (by decide : 0 < 3)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap

private lemma capShear_eq_capShearLin (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    capShear p = capShearLin (capHeight p.1 + p.2, p.1) := by
  rw [capShear_apply]
  change euclideanSplitJoin p.1 (capHeight p.1 + p.2) =
    (euclideanSplitEquiv (by decide : 0 < 3)).symm (WithLp.toLp 2 (capHeight p.1 + p.2, p.1))
  rw [euclideanSplitEquiv_symm_apply]
  rfl

/-- Smoothness of `capShear` on the cylinder `{y | ‖y‖ < 1} ×ˢ univ`. -/
theorem contDiffOn_capShear :
    ContDiffOn ℝ ∞ capShear ({y : EuclideanSpace ℝ (Fin 2) | ‖y‖ < 1} ×ˢ (univ : Set ℝ)) := by
  have hfn : (capShear : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun p ↦ capShearLin (capHeight p.1 + p.2, p.1) := funext capShear_eq_capShearLin
  rw [hfn]
  have hmap : MapsTo (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
      ({y : EuclideanSpace ℝ (Fin 2) | ‖y‖ < 1} ×ˢ (univ : Set ℝ))
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun p hp ↦ mem_ball_zero_iff.mpr hp.1
  have hcap : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ capHeight p.1)
      ({y : EuclideanSpace ℝ (Fin 2) | ‖y‖ < 1} ×ˢ (univ : Set ℝ)) :=
    contDiffOn_capHeight_ball.comp contDiff_fst.contDiffOn hmap
  exact capShearLin.contDiff.comp_contDiffOn
    ((hcap.add contDiff_snd.contDiffOn).prodMk contDiff_fst.contDiffOn)

/-- Fréchet derivative of `capShear` at points with `‖p.1‖ < 1`. -/
theorem fderiv_capShear_apply {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : ‖p.1‖ < 1)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    fderiv ℝ capShear p v = euclideanSplitJoin v.1 (fderiv ℝ capHeight p.1 v.1 + v.2) := by
  have hfn : (capShear : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)) =
      ⇑capShearLin ∘ fun q ↦ (capHeight q.1 + q.2, q.1) := funext capShear_eq_capShearLin
  let fstL : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  let sndL : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  have hcap : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ capHeight q.1)
      ((fderiv ℝ capHeight p.1).comp fstL) p := by
    rw [(hasFDerivAt_capHeight hp).fderiv]
    exact (hasFDerivAt_capHeight hp).comp p fstL.hasFDerivAt
  have hsum : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (capHeight q.1 + q.2, q.1))
      (((fderiv ℝ capHeight p.1).comp fstL + sndL).prod fstL) p :=
    (hcap.add sndL.hasFDerivAt).prodMk fstL.hasFDerivAt
  have hfd := (capShearLin.hasFDerivAt.comp p hsum).fderiv
  rw [← hfn] at hfd
  rw [hfd]
  change (euclideanSplitEquiv (by decide : 0 < 3)).symm
      (WithLp.toLp 2 (fderiv ℝ capHeight p.1 v.1 + v.2, v.1)) =
    euclideanSplitJoin v.1 (fderiv ℝ capHeight p.1 v.1 + v.2)
  rw [euclideanSplitEquiv_symm_apply]
  rfl

private lemma norm_sq_fderiv_capShear_basis {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : p.1 ∈ patchSquare) (j : Fin 2) :
    ‖fderiv ℝ capShear p (EuclideanSpace.single j 1, 0)‖ ^ 2 ≤ 2 := by
  have hp_norm : ‖p.1‖ < 1 := by
    have hsq := norm_sq_le_of_mem_patchSquare hp
    nlinarith [norm_nonneg p.1]
  rw [fderiv_capShear_apply hp_norm]
  dsimp only
  rw [add_zero, norm_sq_euclideanSplitJoin (by decide : 0 < 3), PiLp.norm_single, norm_one,
    one_pow, fderiv_capHeight_apply hp_norm]
  have hcoord : |⟪p.1, EuclideanSpace.single j (1 : ℝ)⟫_ℝ| ≤ 1 / 4 := by
    rw [EuclideanSpace.inner_single_right]
    simp only [one_mul, conj_trivial]
    fin_cases j
    · exact hp.1
    · exact hp.2
  have hcap := (capHeight_ge_of_mem_patchSquare hp).1
  have hcap_pos : 0 < capHeight p.1 := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hcap
  have hdiv : (-⟪p.1, EuclideanSpace.single j (1 : ℝ)⟫_ℝ / capHeight p.1) ^ 2 ≤ 1 := by
    rw [div_pow, neg_sq, ← sq_abs, div_le_one (sq_pos_of_pos hcap_pos)]
    have hnum : |⟪p.1, EuclideanSpace.single j (1 : ℝ)⟫_ℝ| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg ⟪p.1, EuclideanSpace.single j (1 : ℝ)⟫_ℝ]) hcoord
    have hden : (7 / 8 : ℝ) ≤ capHeight p.1 ^ 2 := by
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg (7 / 8 : ℝ)]) hcap
      rwa [Real.sq_sqrt (by norm_num)] at this
    linarith
  linarith

/-- Directional derivative norm-square bound for `capShear` along coordinate `0`. -/
theorem fderiv_capShear_dir0 {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p.1 ∈ patchSquare) :
    ‖fderiv ℝ capShear p (EuclideanSpace.single 0 1, 0)‖ ^ 2 ≤ 2 :=
  norm_sq_fderiv_capShear_basis hp 0

/-- Directional derivative norm-square bound for `capShear` along coordinate `1`. -/
theorem fderiv_capShear_dir1 {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p.1 ∈ patchSquare) :
    ‖fderiv ℝ capShear p (EuclideanSpace.single 1 1, 0)‖ ^ 2 ≤ 2 :=
  norm_sq_fderiv_capShear_basis hp 1

/-- Directional derivative unit-norm identity for `capShear` along the normal direction `(0, 1)`. -/
theorem fderiv_capShear_dir2 {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p.1 ∈ patchSquare) :
    ‖fderiv ℝ capShear p (0, 1)‖ = 1 := by
  have hp_norm : ‖p.1‖ < 1 := by
    have hsq := norm_sq_le_of_mem_patchSquare hp
    nlinarith [norm_nonneg p.1]
  rw [fderiv_capShear_apply hp_norm]
  dsimp only
  rw [map_zero, zero_add, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    norm_sq_euclideanSplitJoin (by decide : 0 < 3), norm_zero]
  norm_num

/-- Limit surface density `μ(x) = (2π / 9) x_2` on the cap patch `capChart '' patchSquare` and
`0` elsewhere. -/
def limitDensity (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (capChart '' patchSquare).indicator (fun z ↦ (2 * Real.pi / 9) * z 2) x

/-- Definitional unfolding of `limitDensity`. -/
theorem limitDensity_def (x : EuclideanSpace ℝ (Fin 3)) :
    limitDensity x =
      (capChart '' patchSquare).indicator (fun z ↦ (2 * Real.pi / 9) * z 2) x := by rfl

/-- Pointwise value of `limitDensity` on the cap patch `capChart '' patchSquare`. -/
@[simp] theorem limitDensity_of_mem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ capChart '' patchSquare) : limitDensity x = (2 * Real.pi / 9) * x 2 := by
  rw [limitDensity_def, Set.indicator_of_mem hx]

/-- Pointwise vanishing of `limitDensity` off the cap patch `capChart '' patchSquare`. -/
@[simp] theorem limitDensity_of_notMem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ capChart '' patchSquare) : limitDensity x = 0 := by
  rw [limitDensity_def, Set.indicator_of_notMem hx]

/-- Measurability of `limitDensity`. -/
theorem measurable_limitDensity : Measurable limitDensity := by
  have hcpt : IsCompact (capChart '' patchSquare) :=
    isCompact_patchSquare.image continuous_capChart
  have hfun : limitDensity =
      (capChart '' patchSquare).indicator
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ (2 * Real.pi / 9) * z 2) :=
    funext limitDensity_def
  rw [hfun]
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin 3) ↦ (2 * Real.pi / 9) * z 2 :=
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)).measurable
  exact hm.indicator hcpt.isClosed.measurableSet

/-- Pointwise bounds `0 ≤ limitDensity x ≤ 2 * π / 9`. -/
theorem limitDensity_bounds (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ limitDensity x ∧ limitDensity x ≤ 2 * Real.pi / 9 := by
  by_cases hx : x ∈ capChart '' patchSquare
  · rw [limitDensity_of_mem hx]
    rcases hx with ⟨y, hy, rfl⟩
    rw [capChart_two]
    have hcap := capHeight_ge_of_mem_patchSquare hy
    have h0 : 0 ≤ capHeight y := (Real.sqrt_nonneg _).trans hcap.1
    have hpi : 0 ≤ 2 * Real.pi / 9 := by positivity
    exact ⟨mul_nonneg hpi h0, mul_le_of_le_one_right hpi hcap.2⟩
  · rw [limitDensity_of_notMem hx]
    exact ⟨le_rfl, by positivity⟩

/-- `limitDensity` vanishes off the unit sphere `S_1(0) ⊆ ℝ^3`. -/
theorem limitDensity_eq_zero_of_notMem_sphere {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : limitDensity x = 0 := by
  refine limitDensity_of_notMem fun hmem ↦ ?_
  rcases hmem with ⟨y, hy, rfl⟩
  have hsq := norm_sq_le_of_mem_patchSquare hy
  exact hx (capChart_mem_sphere (by nlinarith [norm_nonneg y]))

private lemma measurePreserving_euclideanSplitEquiv_annulus_surface :
    MeasurePreserving (euclideanSplitEquiv (by decide : 0 < 3))
      (euclideanSurfaceMeasure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))))
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).restrict
        (frontier ((euclideanSplitEquiv (by decide : 0 < 3)) ''
          (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))))) := by
  let e := euclideanSplitEquiv (by decide : 0 < 3)
  have hmp_all : MeasurePreserving e
      (μHE[3 - 1] : Measure (EuclideanSpace ℝ (Fin 3)))
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) := by
    refine ⟨e.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply e.continuous.measurable hs, finrank_euclideanSpace_fin]
    have hpre : e ⁻¹' s = e.symm '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, mem_preimage, e.apply_symm_apply]; exact hy⟩
    rw [hpre]
    exact e.symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : e ⁻¹' frontier (e '' (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) =
      frontier (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) := by
    change e ⁻¹' frontier (e.toHomeomorph '' (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) =
      frontier (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
    rw [← e.toHomeomorph.image_frontier]
    exact e.injective.preimage_image _
  rw [euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

/-- Exact surface integral of `limitDensity * f` over the inner sphere `S_1(0)` of
`annulusDomain3` for continuous `f`. -/
theorem integral_limitDensity_mul {f : EuclideanSpace ℝ (Fin 3) → ℝ} (_hf : Continuous f) :
    ∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        limitDensity x * f x ∂euclideanSurfaceMeasure
          (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) =
      (2 * Real.pi / 9) * ∫ y in patchSquare, f (capChart y) := by
  let D := (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
  let σ := euclideanSurfaceMeasure D
  let S := capChart '' patchSquare
  have hS_cpt : IsCompact S := isCompact_patchSquare.image continuous_capChart
  have hS_meas : MeasurableSet S := hS_cpt.isClosed.measurableSet
  have hS_sub_sphere : S ⊆ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hsq := norm_sq_le_of_mem_patchSquare hy
    exact capChart_mem_sphere (by nlinarith [norm_nonneg y])
  have hfr_D : frontier D = sphere (0 : EuclideanSpace ℝ (Fin 3)) 2 ∪ sphere 0 1 := by
    change frontier (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) = _
    rw [annulusDomain3_def]
    exact EllipticPDE.frontier_openAnnulus (by decide : 0 < 3) 0 zero_lt_one (by norm_num)
  have hS_sub_fr : S ⊆ frontier D :=
    hS_sub_sphere.trans (by rw [hfr_D]; exact subset_union_right)
  have h_sphere_eq :
      ∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, limitDensity x * f x ∂σ =
        ∫ x in S, limitDensity x * f x ∂σ := by
    have hcongr : EqOn (fun x ↦ limitDensity x * f x)
        (S.indicator fun x ↦ limitDensity x * f x) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      intro x _
      by_cases hxS : x ∈ S
      · simp [Set.indicator_of_mem hxS]
      · dsimp only
        rw [Set.indicator_of_notMem hxS, limitDensity_of_notMem hxS, zero_mul]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr,
      setIntegral_indicator hS_meas, inter_eq_right.mpr hS_sub_sphere]
  rw [h_sphere_eq]
  let e := euclideanSplitEquiv (by decide : 0 < 3)
  have hmp := measurePreserving_euclideanSplitEquiv_annulus_surface
  have heS_eq : e '' S = TauCeti.normalGraphEmbedding capHeight '' patchSquare := by
    rw [image_image]
    refine image_congr fun y _ ↦ ?_
    apply (WithLp.ext_iff 2).2
    ext1
    · rw [WithLp.ofLp_fst, fst_euclideanSplitEquiv, capChart_def,
        verticalCoord_euclideanSplitJoin (by decide : 0 < 3),
        WithLp.ofLp_fst, TauCeti.normalGraphEmbedding_fst]
    · rw [WithLp.ofLp_snd, snd_euclideanSplitEquiv, capChart_def,
        tangentialCoord_euclideanSplitJoin, WithLp.ofLp_snd, TauCeti.normalGraphEmbedding_snd]
  have heS_meas : MeasurableSet (e '' S) :=
    (hS_cpt.image e.continuous).isClosed.measurableSet
  have heS_sub_fr : e '' S ⊆ frontier (e '' D) := by
    change e '' S ⊆ frontier (e.toHomeomorph '' D)
    rw [← e.toHomeomorph.image_frontier]
    exact image_mono hS_sub_fr
  have hchg := hmp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun z ↦ limitDensity (e.symm z) * f (e.symm z)) (e '' S)
  have hpre : e ⁻¹' (e '' S) = S := e.injective.preimage_image S
  have hLHS :
      ∫ x in S, limitDensity x * f x ∂σ =
        ∫ z in e '' S, limitDensity (e.symm z) * f (e.symm z)
          ∂((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))] :
            Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).restrict (frontier (e '' D))) := by
    rw [← hchg, hpre]
    exact setIntegral_congr_fun hS_meas fun x _ ↦ by rw [e.symm_apply_apply]
  have hrestr :
      ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).restrict
          (frontier (e '' D))).restrict (e '' S) =
        (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))] :
          Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).restrict (e '' S) := by
    rw [Measure.restrict_restrict heS_meas, inter_eq_self_of_subset_left heS_sub_fr]
  have hLHS' :
      ∫ x in S, limitDensity x * f x ∂σ =
        ∫ z in TauCeti.normalGraphEmbedding capHeight '' patchSquare,
          limitDensity (e.symm z) * f (e.symm z)
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))] := by
    rw [hLHS, ← heS_eq]
    exact congrArg (fun ν ↦ ∫ z, limitDensity (e.symm z) * f (e.symm z) ∂ν) hrestr
  rw [hLHS']
  have hdiff_cap : ∀ y ∈ patchSquare, DifferentiableAt ℝ capHeight y := fun y hy ↦ by
    have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff]
      have hsq := norm_sq_le_of_mem_patchSquare hy
      nlinarith [norm_nonneg y]
    exact (contDiffOn_capHeight_ball.contDiffAt (isOpen_ball.mem_nhds hy_ball)).differentiableAt
      (by simp)
  rw [TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
    measurableSet_patchSquare hdiff_cap]
  have hcongr :
      ∫ y in patchSquare,
          Real.sqrt (1 + ‖fderiv ℝ capHeight y‖ ^ 2) •
            (limitDensity (e.symm (TauCeti.normalGraphEmbedding capHeight y)) *
              f (e.symm (TauCeti.normalGraphEmbedding capHeight y))) =
        ∫ y in patchSquare, (2 * Real.pi / 9) * f (capChart y) := by
    refine setIntegral_congr_fun measurableSet_patchSquare fun y hy ↦ ?_
    have hy_lt : ‖y‖ < 1 := by
      have hsq := norm_sq_le_of_mem_patchSquare hy
      nlinarith [norm_nonneg y]
    have he_ng : e.symm (TauCeti.normalGraphEmbedding capHeight y) = capChart y := by
      rw [euclideanSplitEquiv_symm_apply, TauCeti.normalGraphEmbedding_snd,
        TauCeti.normalGraphEmbedding_fst, capChart_def]
    have hcap_pos : 0 < capHeight y := by
      have hge := (capHeight_ge_of_mem_patchSquare hy).1
      exact lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hge
    have hlim : limitDensity (capChart y) = (2 * Real.pi / 9) * capHeight y := by
      rw [limitDensity_of_mem ⟨y, hy, rfl⟩, capChart_two]
    rw [he_ng, sqrt_one_add_norm_fderiv_capHeight_sq hy_lt, smul_eq_mul, hlim]
    field_simp [hcap_pos.ne']
  rw [hcongr, integral_const_mul]

/-- Exact total mass `∫_{S_1(0)} limitDensity = π / 18`. -/
theorem integral_limitDensity_eq :
    ∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        limitDensity x ∂euclideanSurfaceMeasure
          (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) =
      Real.pi / 18 := by
  have h := integral_limitDensity_mul (f := fun _ ↦ (1 : ℝ)) continuous_const
  simp only [mul_one, setIntegral_const, smul_eq_mul, volume_real_patchSquare] at h
  rw [h]
  ring

/-- Positivity of the limit surface measure mass `∫_{S_1(0)} limitDensity`. -/
theorem integral_limitDensity_pos :
    0 < ∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        limitDensity x ∂euclideanSurfaceMeasure
          (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [integral_limitDensity_eq]
  positivity

end SphericalCapChart

/-! ### 2. Separated Perforation Grid and Super-Slabs -/

section PerforationGrid

/-- Grid subdivisions per axis: `N_m = 2 * (m + 2)`. -/
def gridN (m : ℕ) : ℕ := 2 * (m + 2)

/-- Definitional unfolding of `gridN`. -/
theorem gridN_def (m : ℕ) : gridN m = 2 * (m + 2) := by rfl

/-- Positivity of `gridN m`. -/
theorem gridN_pos (m : ℕ) : 0 < gridN m := by
  rw [gridN_def]
  omega

/-- Grid cell width `h_m = 1 / (2 * N_m)`. -/
def gridH (m : ℕ) : ℝ := 1 / (2 * (gridN m : ℝ))

/-- Definitional unfolding of `gridH`. -/
theorem gridH_def (m : ℕ) : gridH m = 1 / (2 * (gridN m : ℝ)) := by rfl

/-- Positivity of `gridH m`. -/
theorem gridH_pos (m : ℕ) : 0 < gridH m := by
  rw [gridH_def]
  have hn : (0 : ℝ) < gridN m := Nat.cast_pos.mpr (gridN_pos m)
  positivity

private lemma gridN_mul_gridH (m : ℕ) : (gridN m : ℝ) * gridH m = 1 / 2 := by
  rw [gridH_def]
  have hn : (gridN m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (gridN_pos m)).ne'
  field_simp

/-- Perforation ball radius scale `ε_m = h_m / 3`. -/
def gridEps (m : ℕ) : ℝ := gridH m / 3

/-- Definitional unfolding of `gridEps`. -/
theorem gridEps_def (m : ℕ) : gridEps m = gridH m / 3 := by rfl

/-- Closed-form expression `gridEps m = 1 / (12 * (m + 2))`. -/
theorem gridEps_eq (m : ℕ) : gridEps m = 1 / (12 * ((m : ℝ) + 2)) := by
  rw [gridEps_def, gridH_def, gridN_def]
  push_cast
  have hne : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Positivity of `gridEps m`. -/
theorem gridEps_pos (m : ℕ) : 0 < gridEps m := by
  rw [gridEps_def]
  exact div_pos (gridH_pos m) (by norm_num)

/-- Uniform upper bound `gridEps m ≤ 1 / 24`. -/
theorem gridEps_le (m : ℕ) : gridEps m ≤ 1 / 24 := by
  rw [gridEps_eq]
  have hge : (24 : ℝ) ≤ 12 * ((m : ℝ) + 2) := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  exact one_div_le_one_div_of_le (by norm_num) hge

/-- `gridEps m → 0` as `m → ∞`. -/
theorem tendsto_gridEps_zero : Tendsto gridEps atTop (𝓝 0) := by
  have hfn : gridEps = fun m : ℕ ↦ (1 / 12 : ℝ) * ((m : ℝ) + 2)⁻¹ := by
    funext m
    rw [gridEps_eq]
    have hne : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rw [hfn]
  have ht : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using ht.const_mul (1 / 12 : ℝ)

/-- Index set `Fin (gridN m) × Fin (gridN m)` for the perforation grid. -/
abbrev gridIndex (m : ℕ) : Type := Fin (gridN m) × Fin (gridN m)

/-- Exact scaling identity `|gridIndex m| * (gridEps m)^2 = 1 / 36`. -/
theorem card_gridIndex_mul_gridEps_sq (m : ℕ) :
    (Fintype.card (Fin (gridN m) × Fin (gridN m)) : ℝ) * (gridEps m) ^ 2 = 1 / 36 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  push_cast
  rw [gridEps_def]
  have hnh := gridN_mul_gridH m
  calc ((gridN m : ℝ) * gridN m) * (gridH m / 3) ^ 2
      = ((gridN m : ℝ) * gridH m) ^ 2 / 9 := by ring
    _ = (1 / 2 : ℝ) ^ 2 / 9 := by rw [hnh]
    _ = 1 / 36 := by norm_num

/-- Center coordinate along one axis of the `i`-th grid cell in `[-1/4, 1/4]`. -/
def gridCoord (m : ℕ) (i : Fin (gridN m)) : ℝ :=
  -1 / 4 + ((i : ℝ) + 1 / 2) * gridH m

/-- Definitional unfolding of `gridCoord`. -/
theorem gridCoord_def (m : ℕ) (i : Fin (gridN m)) :
    gridCoord m i = -1 / 4 + ((i : ℝ) + 1 / 2) * gridH m := by rfl

/-- 2D grid center in `patchSquare` for index `k`. -/
def gridCenter2 (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![gridCoord m k.1, gridCoord m k.2]

/-- Definitional unfolding of `gridCenter2`. -/
theorem gridCenter2_def (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    gridCenter2 m k = WithLp.toLp 2 ![gridCoord m k.1, gridCoord m k.2] := by rfl

/-- First coordinate of `gridCenter2 m k`. -/
@[simp] theorem gridCenter2_zero (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    gridCenter2 m k 0 = gridCoord m k.1 := by
  rw [gridCenter2_def]
  rfl

/-- Second coordinate of `gridCenter2 m k`. -/
@[simp] theorem gridCenter2_one (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    gridCenter2 m k 1 = gridCoord m k.2 := by
  rw [gridCenter2_def]
  rfl

/-- 3D perforation center `capChart (gridCenter2 m k)` on the inner sphere `S_1(0)`. -/
def gridCenter3 (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) : EuclideanSpace ℝ (Fin 3) :=
  capChart (gridCenter2 m k)

/-- Definitional unfolding of `gridCenter3`. -/
theorem gridCenter3_def (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    gridCenter3 m k = capChart (gridCenter2 m k) := by rfl

/-- Open 2D grid tile in `patchSquare` indexed by `k`. -/
def gridTile (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y |
    y 0 ∈ Ioo (-1 / 4 + (k.1 : ℝ) * gridH m) (-1 / 4 + ((k.1 : ℝ) + 1) * gridH m) ∧
    y 1 ∈ Ioo (-1 / 4 + (k.2 : ℝ) * gridH m) (-1 / 4 + ((k.2 : ℝ) + 1) * gridH m)}

/-- Definitional unfolding of `gridTile`. -/
theorem gridTile_def (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    gridTile m k = {y : EuclideanSpace ℝ (Fin 2) |
      y 0 ∈ Ioo (-1 / 4 + (k.1 : ℝ) * gridH m) (-1 / 4 + ((k.1 : ℝ) + 1) * gridH m) ∧
      y 1 ∈ Ioo (-1 / 4 + (k.2 : ℝ) * gridH m) (-1 / 4 + ((k.2 : ℝ) + 1) * gridH m)} := by rfl

/-- Membership characterization for `gridTile`. -/
@[simp] theorem mem_gridTile {m : ℕ} {k : Fin (gridN m) × Fin (gridN m)}
    {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ gridTile m k ↔
      y 0 ∈ Ioo (-1 / 4 + (k.1 : ℝ) * gridH m) (-1 / 4 + ((k.1 : ℝ) + 1) * gridH m) ∧
      y 1 ∈ Ioo (-1 / 4 + (k.2 : ℝ) * gridH m) (-1 / 4 + ((k.2 : ℝ) + 1) * gridH m) := by rfl

/-- Curved 3D super-slab `capShear '' (gridTile m k ×ˢ Ioo 0 (2 * gridEps m))` containing
`B_{ε_m}(x_k) ∩ D`. -/
def superSlab (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  capShear '' (gridTile m k ×ˢ Ioo 0 (2 * gridEps m))

/-- Definitional unfolding of `superSlab`. -/
theorem superSlab_def (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    superSlab m k = capShear '' (gridTile m k ×ˢ Ioo 0 (2 * gridEps m)) := by rfl

private lemma gridCoord_abs_le (m : ℕ) (i : Fin (gridN m)) : |gridCoord m i| ≤ 1 / 4 := by
  rw [gridCoord_def, abs_le]
  have hh : 0 < gridH m := gridH_pos m
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i.1
  have hiN : (i : ℝ) + 1 ≤ gridN m := by exact_mod_cast i.isLt
  have hnh := gridN_mul_gridH m
  constructor <;> nlinarith

/-- Every 2D grid center lies in `patchSquare`. -/
theorem gridCenter2_mem_patchSquare (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    gridCenter2 m k ∈ patchSquare := by
  rw [mem_patchSquare, gridCenter2_zero, gridCenter2_one]
  exact ⟨gridCoord_abs_le m k.1, gridCoord_abs_le m k.2⟩

/-- Every 3D perforation center lies on the inner unit sphere `S_1(0)`. -/
theorem gridCenter3_mem_sphere (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    gridCenter3 m k ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [gridCenter3_def]
  have hsq := norm_sq_le_of_mem_patchSquare (gridCenter2_mem_patchSquare m k)
  exact capChart_mem_sphere (by nlinarith [norm_nonneg (gridCenter2 m k)])

/-- Adjacent grid centers are separated by at least `gridH m`. -/
theorem gridH_le_dist_gridCenter3 {m : ℕ} {k₁ k₂ : Fin (gridN m) × Fin (gridN m)}
    (hne : k₁ ≠ k₂) : gridH m ≤ dist (gridCenter3 m k₁) (gridCenter3 m k₂) := by
  have htan : tangentialCoord (gridCenter3 m k₁ - gridCenter3 m k₂) =
      gridCenter2 m k₁ - gridCenter2 m k₂ := by
    ext j
    rw [tangentialCoord_apply]
    change (gridCenter3 m k₁ - gridCenter3 m k₂) ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩ = _
    simp only [PiLp.sub_apply, gridCenter3_def, capChart_def, euclideanSplitJoin_apply]
    have hj : j.1 < 3 - 1 := j.isLt
    simp [hj]
  have htan_le : dist (gridCenter2 m k₁) (gridCenter2 m k₂) ≤
      dist (gridCenter3 m k₁) (gridCenter3 m k₂) := by
    rw [dist_eq_norm, dist_eq_norm, ← htan]
    exact norm_tangentialCoord_le _
  have hsep : ∀ {i₁ i₂ : Fin (gridN m)}, i₁ ≠ i₂ →
      gridH m ≤ |gridCoord m i₁ - gridCoord m i₂| := by
    intro i₁ i₂ hi
    rw [gridCoord_def, gridCoord_def]
    have hdiff : (-1 / 4 + ((i₁ : ℝ) + 1 / 2) * gridH m) -
        (-1 / 4 + ((i₂ : ℝ) + 1 / 2) * gridH m) = ((i₁ : ℝ) - i₂) * gridH m := by ring
    rw [hdiff, abs_mul, abs_of_pos (gridH_pos m)]
    have h1 : (1 : ℝ) ≤ |(i₁ : ℝ) - i₂| := by
      have hne_val : i₁.1 ≠ i₂.1 := fun h ↦ hi (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hle : (i₁ : ℝ) + 1 ≤ i₂ := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (i₂ : ℝ) + 1 ≤ i₁ := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]
        linarith
    nlinarith [gridH_pos m]
  refine htan_le.trans' ?_
  rw [dist_eq_norm]
  by_cases h1 : k₁.1 ≠ k₂.1
  · have hcoord := PiLp.norm_apply_le (gridCenter2 m k₁ - gridCenter2 m k₂) 0
    simp only [PiLp.sub_apply, gridCenter2_zero, Real.norm_eq_abs] at hcoord
    exact (hsep h1).trans hcoord
  · push Not at h1
    have h2 : k₁.2 ≠ k₂.2 := fun h ↦ hne (Prod.ext h1 h)
    have hcoord := PiLp.norm_apply_le (gridCenter2 m k₁ - gridCenter2 m k₂) 1
    simp only [PiLp.sub_apply, gridCenter2_one, Real.norm_eq_abs] at hcoord
    exact (hsep h2).trans hcoord

/-- Perforation centers satisfy `2 * gridEps m ≤ dist (gridCenter3 m k₁) (gridCenter3 m k₂)` for
`k₁ ≠ k₂`. -/
theorem dist_gridCenter3_ge {m : ℕ} {k₁ k₂ : Fin (gridN m) × Fin (gridN m)} (hne : k₁ ≠ k₂) :
    2 * gridEps m ≤ dist (gridCenter3 m k₁) (gridCenter3 m k₂) := by
  have h1 := gridH_le_dist_gridCenter3 hne
  rw [gridEps_def]
  linarith [gridH_pos m]

/-- The open perforation balls `ball (gridCenter3 m k) (gridEps m)` are pairwise disjoint. -/
theorem pairwiseDisjoint_ball_gridCenter3 (m : ℕ) :
    (univ : Set (Fin (gridN m) × Fin (gridN m))).PairwiseDisjoint
      fun k ↦ ball (gridCenter3 m k) (gridEps m) := by
  intro k₁ _ k₂ _ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have htri : dist (gridCenter3 m k₁) (gridCenter3 m k₂) < 2 * gridEps m := by
    calc dist (gridCenter3 m k₁) (gridCenter3 m k₂)
        ≤ dist (gridCenter3 m k₁) x + dist x (gridCenter3 m k₂) := dist_triangle _ _ _
      _ = dist x (gridCenter3 m k₁) + dist x (gridCenter3 m k₂) := by rw [dist_comm]
      _ < gridEps m + gridEps m := add_lt_add (mem_ball.mp hx₁) (mem_ball.mp hx₂)
      _ = 2 * gridEps m := by ring
  linarith [dist_gridCenter3_ge hne]

/-- Every grid tile `gridTile m k` is contained in `patchSquare`. -/
theorem gridTile_subset_patchSquare (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    gridTile m k ⊆ patchSquare := by
  have hax : ∀ (i : Fin (gridN m)) {t : ℝ},
      t ∈ Ioo (-1 / 4 + (i : ℝ) * gridH m) (-1 / 4 + ((i : ℝ) + 1) * gridH m) →
      |t| ≤ 1 / 4 := fun i t ht ↦ by
    have hh : 0 < gridH m := gridH_pos m
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i.1
    have hiN : (i : ℝ) + 1 ≤ gridN m := by exact_mod_cast i.isLt
    have hnh := gridN_mul_gridH m
    rw [abs_le]
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  intro y hy
  rw [mem_gridTile] at hy
  exact ⟨hax k.1 hy.1, hax k.2 hy.2⟩

/-- The grid tiles `gridTile m k` are pairwise disjoint. -/
theorem pairwiseDisjoint_gridTile (m : ℕ) :
    (univ : Set (Fin (gridN m) × Fin (gridN m))).PairwiseDisjoint (gridTile m) := by
  have hdisj_ax : ∀ {i₁ i₂ : Fin (gridN m)} {t : ℝ}, i₁ ≠ i₂ →
      t ∈ Ioo (-1 / 4 + (i₁ : ℝ) * gridH m) (-1 / 4 + ((i₁ : ℝ) + 1) * gridH m) →
      t ∈ Ioo (-1 / 4 + (i₂ : ℝ) * gridH m) (-1 / 4 + ((i₂ : ℝ) + 1) * gridH m) → False := by
    intro i₁ i₂ t hi ht₁ ht₂
    have hh : 0 < gridH m := gridH_pos m
    rcases lt_or_gt_of_ne (fun h ↦ hi (Fin.ext h)) with hlt | hgt
    · have hle : (i₁ : ℝ) + 1 ≤ i₂ := by exact_mod_cast hlt
      nlinarith [ht₁.2, ht₂.1]
    · have hle : (i₂ : ℝ) + 1 ≤ i₁ := by exact_mod_cast hgt
      nlinarith [ht₂.2, ht₁.1]
  intro k₁ _ k₂ _ hne
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  rw [mem_gridTile] at hy₁ hy₂
  by_cases h1 : k₁.1 ≠ k₂.1
  · exact hdisj_ax h1 hy₁.1 hy₂.1
  · push Not at h1
    exact hdisj_ax (fun h ↦ hne (Prod.ext h1 h)) hy₁.2 hy₂.2

private lemma isOpen_gridTile (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    IsOpen (gridTile m k) := by
  rw [gridTile_def]
  exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private lemma measurableSet_gridTile (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    MeasurableSet (gridTile m k) :=
  (isOpen_gridTile m k).measurableSet

/-- Every super-slab `superSlab m k` is measurable (in fact open). -/
theorem measurableSet_superSlab (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    MeasurableSet (superSlab m k) := by
  rw [superSlab_def]
  exact (capShear.isOpenMap _ ((isOpen_gridTile m k).prod isOpen_Ioo)).measurableSet

/-- The super-slabs `superSlab m k` are pairwise disjoint. -/
theorem pairwiseDisjoint_superSlab (m : ℕ) :
    (univ : Set (Fin (gridN m) × Fin (gridN m))).PairwiseDisjoint (superSlab m) := by
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [superSlab_def, superSlab_def]
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases hx₁ with ⟨p₁, hp₁, rfl⟩
  rcases hx₂ with ⟨p₂, hp₂, heq⟩
  have hp : p₁ = p₂ := capShear.injective heq.symm
  subst hp
  exact Set.disjoint_left.mp (pairwiseDisjoint_gridTile m (mem_univ k₁) (mem_univ k₂) hne)
    hp₁.1 hp₂.1

/-- Exact volume `volume.real (superSlab m k) = 18 * (gridEps m) ^ 3`. -/
theorem volume_real_superSlab (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    volume.real (superSlab m k) = 18 * (gridEps m) ^ 3 := by
  rw [superSlab_def]
  have hopen_box : IsOpen (gridTile m k ×ˢ Ioo (0 : ℝ) (2 * gridEps m)) :=
    (isOpen_gridTile m k).prod isOpen_Ioo
  have hmeas_img : MeasurableSet
      (capShear '' (gridTile m k ×ˢ Ioo (0 : ℝ) (2 * gridEps m))) :=
    (capShear.isOpenMap _ hopen_box).measurableSet
  have hvol : volume (capShear '' (gridTile m k ×ˢ Ioo (0 : ℝ) (2 * gridEps m))) =
      volume (gridTile m k ×ˢ Ioo (0 : ℝ) (2 * gridEps m)) := by
    rw [← measurePreserving_capShear.measure_preimage hmeas_img.nullMeasurableSet,
      capShear.injective.preimage_image]
  rw [measureReal_def, hvol, ← measureReal_def, gridTile_def]
  have h0 : -1 / 4 + (k.1 : ℝ) * gridH m ≤ -1 / 4 + ((k.1 : ℝ) + 1) * gridH m := by
    linarith [gridH_pos m]
  have h1 : -1 / 4 + (k.2 : ℝ) * gridH m ≤ -1 / 4 + ((k.2 : ℝ) + 1) * gridH m := by
    linarith [gridH_pos m]
  have h2 : (0 : ℝ) ≤ 2 * gridEps m := by linarith [gridEps_pos m]
  rw [volume_real_box3 h0 h1 h2]
  have hh : gridH m = 3 * gridEps m := by rw [gridEps_def]; ring
  rw [hh]
  ring

/-- Every perforation half-ball `ball (gridCenter3 m k) (gridEps m) ∩ annulusDomain3` is
contained in the corresponding super-slab `superSlab m k`. -/
theorem ball_inter_annulus3_subset_superSlab (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    ball (gridCenter3 m k) (gridEps m) ∩ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      superSlab m k := by
  intro x ⟨hx_ball, hx_ann⟩
  have hx_dist : ‖x - gridCenter3 m k‖ < gridEps m := mem_ball.mp hx_ball
  have htan : tangentialCoord (x - gridCenter3 m k) = tangentialCoord x - gridCenter2 m k := by
    ext j
    rw [tangentialCoord_apply]
    change (x - gridCenter3 m k) ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩ = _
    simp only [PiLp.sub_apply, tangentialCoord_apply, gridCenter3_def, capChart_def,
      euclideanSplitJoin_apply]
    have hj : j.1 < 3 - 1 := j.isLt
    simp [hj]
  have htan_lt : ‖tangentialCoord x - gridCenter2 m k‖ < gridEps m := by
    rw [← htan]
    exact (norm_tangentialCoord_le _).trans_lt hx_dist
  have hy_mem : tangentialCoord x ∈ gridTile m k := by
    have hcoord_lt : ∀ j : Fin 2, |tangentialCoord x j - gridCenter2 m k j| < gridEps m :=
      fun j ↦ (PiLp.norm_apply_le _ j).trans_lt htan_lt
    have heps_lt : gridEps m < gridH m / 2 := by
      rw [gridEps_def]
      linarith [gridH_pos m]
    have h0 := abs_lt.mp ((hcoord_lt 0).trans heps_lt)
    have h1 := abs_lt.mp ((hcoord_lt 1).trans heps_lt)
    rw [gridCenter2_zero, gridCoord_def] at h0
    rw [gridCenter2_one, gridCoord_def] at h1
    rw [mem_gridTile]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [superSlab_def]
  refine ⟨capShear.symm x, ⟨?_, ?_⟩, capShear.apply_symm_apply x⟩
  · rw [capShear_symm_apply]
    exact hy_mem
  · have hy_patch : tangentialCoord x ∈ patchSquare := gridTile_subset_patchSquare m k hy_mem
    have hyk_patch : gridCenter2 m k ∈ patchSquare := gridCenter2_mem_patchSquare m k
    have hcap_y := capHeight_ge_of_mem_patchSquare hy_patch
    have hcap_yk := capHeight_ge_of_mem_patchSquare hyk_patch
    have hy_sq : ‖tangentialCoord x‖ ^ 2 ≤ 1 / 8 := norm_sq_le_of_mem_patchSquare hy_patch
    have hyk_sq : ‖gridCenter2 m k‖ ^ 2 ≤ 1 / 8 := norm_sq_le_of_mem_patchSquare hyk_patch
    have hx_gt1 : 1 < ‖x‖ := by
      rw [annulusDomain3_def, Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hx_ann
      exact hx_ann.2
    have hx_norm_sq : 1 < ‖tangentialCoord x‖ ^ 2 + verticalCoord x ^ 2 := by
      have hsq := norm_sq_euclideanSplitJoin (by decide : 0 < 3) (tangentialCoord x)
        (verticalCoord x)
      rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
      have h1_lt : 1 < ‖x‖ ^ 2 := by nlinarith only [hx_gt1]
      linarith
    have hcap_y_sq : capHeight (tangentialCoord x) ^ 2 = 1 - ‖tangentialCoord x‖ ^ 2 := by
      rw [capHeight_def, Real.sq_sqrt (by linarith)]
    have hcap_yk_sq : capHeight (gridCenter2 m k) ^ 2 = 1 - ‖gridCenter2 m k‖ ^ 2 := by
      rw [capHeight_def, Real.sq_sqrt (by linarith)]
    have hx2_diff : |verticalCoord x - capHeight (gridCenter2 m k)| < gridEps m := by
      have h := (PiLp.norm_apply_le (x - gridCenter3 m k) 2).trans_lt hx_dist
      simp only [PiLp.sub_apply, Real.norm_eq_abs, gridCenter3_def, capChart_two] at h
      simpa [verticalCoord_apply_of_pos (by decide : 0 < 3)] using h
    have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (7 / 8) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hx2_pos : 0 < verticalCoord x := by
      have heps_le := gridEps_le m
      linarith [(abs_lt.mp hx2_diff).1, hcap_yk.1]
    have hcap_y_pos : 0 < capHeight (tangentialCoord x) :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hcap_y.1
    have hlo : 0 < verticalCoord x - capHeight (tangentialCoord x) := by
      have hsq_lt : capHeight (tangentialCoord x) ^ 2 < verticalCoord x ^ 2 := by linarith
      nlinarith only [hx2_pos, hcap_y_pos, hsq_lt]
    have hsum_cap_ge : 1 ≤ capHeight (gridCenter2 m k) + capHeight (tangentialCoord x) := by
      linarith [hsqrt_gt, hcap_yk.1, hcap_y.1]
    have hsum_norm_le : ‖tangentialCoord x‖ + ‖gridCenter2 m k‖ ≤ 1 := by
      have hy_le : ‖tangentialCoord x‖ ≤ 1 / 2 := by
        nlinarith only [norm_nonneg (tangentialCoord x), hy_sq]
      have hyk_le : ‖gridCenter2 m k‖ ≤ 1 / 2 := by
        nlinarith only [norm_nonneg (gridCenter2 m k), hyk_sq]
      linarith
    have hcap_diff : capHeight (gridCenter2 m k) - capHeight (tangentialCoord x) < gridEps m := by
      have hsum_pos : 0 < capHeight (gridCenter2 m k) + capHeight (tangentialCoord x) := by
        linarith
      have hprod : (capHeight (gridCenter2 m k) - capHeight (tangentialCoord x)) *
          (capHeight (gridCenter2 m k) + capHeight (tangentialCoord x)) =
          (‖tangentialCoord x‖ - ‖gridCenter2 m k‖) *
            (‖tangentialCoord x‖ + ‖gridCenter2 m k‖) := by
        calc (capHeight (gridCenter2 m k) - capHeight (tangentialCoord x)) *
              (capHeight (gridCenter2 m k) + capHeight (tangentialCoord x))
            = capHeight (gridCenter2 m k) ^ 2 - capHeight (tangentialCoord x) ^ 2 := by ring
          _ = (1 - ‖gridCenter2 m k‖ ^ 2) - (1 - ‖tangentialCoord x‖ ^ 2) := by
              rw [hcap_yk_sq, hcap_y_sq]
          _ = (‖tangentialCoord x‖ - ‖gridCenter2 m k‖) *
              (‖tangentialCoord x‖ + ‖gridCenter2 m k‖) := by ring
      have hdiv : capHeight (gridCenter2 m k) - capHeight (tangentialCoord x) =
          (‖tangentialCoord x‖ - ‖gridCenter2 m k‖) *
            (‖tangentialCoord x‖ + ‖gridCenter2 m k‖) /
            (capHeight (gridCenter2 m k) + capHeight (tangentialCoord x)) := by
        rw [← hprod]
        field_simp [hsum_pos.ne']
      have hle1 : |‖tangentialCoord x‖ - ‖gridCenter2 m k‖| ≤
          ‖tangentialCoord x - gridCenter2 m k‖ := abs_norm_sub_norm_le _ _
      have hbd : capHeight (gridCenter2 m k) - capHeight (tangentialCoord x) ≤
          ‖tangentialCoord x - gridCenter2 m k‖ := by
        rw [hdiv, div_le_iff₀ hsum_pos]
        have hnorm_pos : 0 ≤ ‖tangentialCoord x‖ + ‖gridCenter2 m k‖ := by positivity
        have h1 : (‖tangentialCoord x‖ - ‖gridCenter2 m k‖) *
            (‖tangentialCoord x‖ + ‖gridCenter2 m k‖) ≤
            ‖tangentialCoord x - gridCenter2 m k‖ * 1 := by
          calc (‖tangentialCoord x‖ - ‖gridCenter2 m k‖) *
                (‖tangentialCoord x‖ + ‖gridCenter2 m k‖)
              ≤ |‖tangentialCoord x‖ - ‖gridCenter2 m k‖| *
                  (‖tangentialCoord x‖ + ‖gridCenter2 m k‖) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) hnorm_pos
            _ ≤ ‖tangentialCoord x - gridCenter2 m k‖ * 1 :=
                mul_le_mul hle1 hsum_norm_le hnorm_pos (norm_nonneg _)
        calc (‖tangentialCoord x‖ - ‖gridCenter2 m k‖) *
              (‖tangentialCoord x‖ + ‖gridCenter2 m k‖)
            ≤ ‖tangentialCoord x - gridCenter2 m k‖ * 1 := h1
          _ ≤ ‖tangentialCoord x - gridCenter2 m k‖ *
                (capHeight (gridCenter2 m k) + capHeight (tangentialCoord x)) :=
              mul_le_mul_of_nonneg_left hsum_cap_ge (norm_nonneg _)
      exact hbd.trans_lt htan_lt
    have hhi : verticalCoord x - capHeight (tangentialCoord x) < 2 * gridEps m := by
      have h1 : verticalCoord x - capHeight (gridCenter2 m k) < gridEps m := (abs_lt.mp hx2_diff).2
      linarith
    rw [capShear_symm_apply]
    exact ⟨hlo, hhi⟩

/-- The sheared patch slab `capShear '' (patchSquare ×ˢ Ioo 0 (2 * gridEps m))` lies inside
`annulusDomain3`. -/
theorem capShear_patchSquare_slab_subset_annulus3 (m : ℕ) :
    capShear '' (patchSquare ×ˢ Ioo 0 (2 * gridEps m)) ⊆
      (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  rintro _ ⟨⟨y, t⟩, ⟨hy, ht0, ht1⟩, rfl⟩
  rw [capShear_apply]
  let x : EuclideanSpace ℝ (Fin 3) := euclideanSplitJoin y (capHeight y + t)
  change x ∈ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
  have hy_sq : ‖y‖ ^ 2 ≤ 1 / 8 := norm_sq_le_of_mem_patchSquare hy
  have hcap := capHeight_ge_of_mem_patchSquare hy
  have hcap_pos : 0 < capHeight y := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hcap.1
  have hcap_sq : capHeight y ^ 2 = 1 - ‖y‖ ^ 2 := by
    rw [capHeight_def, Real.sq_sqrt (by linarith)]
  have hnorm_sq : ‖x‖ ^ 2 = 1 + 2 * capHeight y * t + t ^ 2 := by
    dsimp only [x]
    rw [norm_sq_euclideanSplitJoin (by decide : 0 < 3) y (capHeight y + t)]
    nlinarith only [hcap_sq]
  have ht_lt : t < 1 / 12 := ht1.trans_le (by linarith [gridEps_le m])
  have hgt1 : 1 < ‖x‖ := by
    rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), one_pow, hnorm_sq]
    nlinarith only [hcap_pos, ht0]
  have hlt2 : ‖x‖ < 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), hnorm_sq]
    nlinarith only [hcap.2, ht0, ht_lt]
  rw [annulusDomain3_def, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
  exact ⟨hlt2, hgt1⟩

/-- Every super-slab `superSlab m k` is contained in `annulusDomain3`. -/
theorem superSlab_subset_annulus3 (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    superSlab m k ⊆ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [superSlab_def]
  exact (image_mono (prod_mono (gridTile_subset_patchSquare m k) Subset.rfl)).trans
    (capShear_patchSquare_slab_subset_annulus3 m)

private lemma volume_patchSquare_sdiff_biUnion_gridTile (m : ℕ) :
    volume (patchSquare \ ⋃ k ∈ (Finset.univ : Finset (Fin (gridN m) × Fin (gridN m))),
        gridTile m k) = 0 := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ k ∈ (Finset.univ : Finset (Fin (gridN m) × Fin (gridN m))), gridTile m k
  have hU_sub : U ⊆ patchSquare :=
    iUnion₂_subset fun k _ ↦ gridTile_subset_patchSquare m k
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_gridTile m k
  have hpatch_ne_top : volume patchSquare ≠ ⊤ := isCompact_patchSquare.measure_lt_top.ne
  have hU_ne_top : volume U ≠ ⊤ := (measure_mono hU_sub |>.trans_lt hpatch_ne_top.lt_top).ne
  have hvol_U : volume U = ∑ k : Fin (gridN m) × Fin (gridN m), volume (gridTile m k) :=
    measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ pairwiseDisjoint_gridTile m
      (mem_univ k₁) (mem_univ k₂) hne) (fun k _ ↦ measurableSet_gridTile m k)
  have htile_real : ∀ k : Fin (gridN m) × Fin (gridN m), volume.real (gridTile m k) =
      gridH m ^ 2 := fun k ↦ by
    rw [gridTile_def, volume_real_rect2_Ioo (by linarith [gridH_pos m])
      (by linarith [gridH_pos m])]
    ring
  have hU_real : volume.real U = 1 / 4 := by
    rw [measureReal_def, hvol_U, ENNReal.toReal_sum (fun k _ ↦
      ((measure_mono (gridTile_subset_patchSquare m k)).trans_lt
        hpatch_ne_top.lt_top).ne)]
    simp_rw [← measureReal_def, htile_real, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hnh := gridN_mul_gridH m
    calc ((gridN m : ℝ) * gridN m) * gridH m ^ 2
        = ((gridN m : ℝ) * gridH m) ^ 2 := by ring
      _ = (1 / 2 : ℝ) ^ 2 := by rw [hnh]
      _ = 1 / 4 := by norm_num
  have hU_eq : volume U = volume patchSquare := by
    rw [← ofReal_measureReal hU_ne_top, ← ofReal_measureReal hpatch_ne_top,
      hU_real, volume_real_patchSquare]
  rw [measure_sdiff hU_sub hU_meas.nullMeasurableSet hU_ne_top, hU_eq, tsub_self]

/-- Set-integral partition of `patchSquare` into the open grid tiles `gridTile m k`. -/
theorem integral_patchSquare_eq_sum_gridTile (m : ℕ) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : IntegrableOn F patchSquare) :
    ∫ y in patchSquare, F y = ∑ k : Fin (gridN m) × Fin (gridN m), ∫ y in gridTile m k, F y := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ k ∈ (Finset.univ : Finset (Fin (gridN m) × Fin (gridN m))), gridTile m k
  have hU_sub : U ⊆ patchSquare :=
    iUnion₂_subset fun k _ ↦ gridTile_subset_patchSquare m k
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_gridTile m k
  have hsplit : patchSquare = U ∪ (patchSquare \ U) := (Set.union_sdiff_cancel hU_sub).symm
  have hdiff_zero : ∫ y in patchSquare \ U, F y = 0 :=
    setIntegral_measure_zero _ (volume_patchSquare_sdiff_biUnion_gridTile m)
  have hU_int : IntegrableOn F U := hF.mono_set hU_sub
  have hdiff_int : IntegrableOn F (patchSquare \ U) := hF.mono_set Set.sdiff_subset
  rw [hsplit, setIntegral_union disjoint_sdiff_self_right (measurableSet_patchSquare.diff hU_meas)
    hU_int hdiff_int, hdiff_zero, add_zero]
  exact integral_biUnion_finset Finset.univ (fun k _ ↦ measurableSet_gridTile m k)
    (fun k₁ _ k₂ _ hne ↦ pairwiseDisjoint_gridTile m (mem_univ k₁) (mem_univ k₂) hne)
    (fun k _ ↦ hF.mono_set (gridTile_subset_patchSquare m k))

/-- Equality between the sum of integrals over `superSlab m k` and the pulled-back integral over
`patchSquare ×ˢ Ioo 0 (2 * gridEps m)` under `capShear`. -/
theorem integral_sum_superSlab_eq_capShear (m : ℕ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IntegrableOn f (capShear '' (patchSquare ×ˢ Ioo 0 (2 * gridEps m)))) :
    ∑ k : Fin (gridN m) × Fin (gridN m), ∫ x in superSlab m k, f x =
      ∫ p in patchSquare ×ˢ Ioo 0 (2 * gridEps m), f (capShear p) := by
  let I : Set ℝ := Ioo 0 (2 * gridEps m)
  let B : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := patchSquare ×ˢ I
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ k ∈ (Finset.univ : Finset (Fin (gridN m) × Fin (gridN m))), gridTile m k
  let UB : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    ⋃ k ∈ (Finset.univ : Finset (Fin (gridN m) × Fin (gridN m))), (gridTile m k ×ˢ I)
  have hB_int : IntegrableOn (fun p ↦ f (capShear p)) B := by
    have hpre : capShear ⁻¹' (capShear '' B) = B := capShear.injective.preimage_image B
    change IntegrableOn (f ∘ ⇑capShear) B
    rw [← hpre, measurePreserving_capShear.integrableOn_comp_preimage
      capShear.isClosedEmbedding.measurableEmbedding]
    exact hf
  have hUB_sub : UB ⊆ B :=
    iUnion₂_subset fun k _ ↦ prod_mono (gridTile_subset_patchSquare m k) Subset.rfl
  have hUB_meas : MeasurableSet UB :=
    Finset.measurableSet_biUnion _ fun k _ ↦ (measurableSet_gridTile m k).prod measurableSet_Ioo
  have hB_meas : MeasurableSet B := measurableSet_patchSquare.prod measurableSet_Ioo
  have hdiff_eq : B \ UB = (patchSquare \ U) ×ˢ I := by
    ext ⟨y, t⟩
    simp only [B, UB, U, Set.mem_sdiff, mem_prod, mem_iUnion, exists_prop]
    exact ⟨fun ⟨⟨hy, ht⟩, h⟩ ↦ ⟨⟨hy, fun ⟨k, hk, hyk⟩ ↦ h ⟨k, hk, hyk, ht⟩⟩, ht⟩,
      fun ⟨⟨hy, h⟩, ht⟩ ↦ ⟨⟨hy, ht⟩, fun ⟨k, hk, hyk, _⟩ ↦ h ⟨k, hk, hyk⟩⟩⟩
  have hdiff_vol : volume (B \ UB) = 0 := by
    rw [hdiff_eq, Measure.volume_eq_prod, Measure.prod_prod,
      volume_patchSquare_sdiff_biUnion_gridTile m, zero_mul]
  have hsplit : B = UB ∪ (B \ UB) := (Set.union_sdiff_cancel hUB_sub).symm
  have hB_sum : ∫ p in B, f (capShear p) =
      ∑ k : Fin (gridN m) × Fin (gridN m), ∫ p in gridTile m k ×ˢ I, f (capShear p) := by
    have hdiff_zero : ∫ p in B \ UB, f (capShear p) = 0 :=
      setIntegral_measure_zero _ hdiff_vol
    rw [hsplit, setIntegral_union disjoint_sdiff_self_right (hB_meas.diff hUB_meas)
      (hB_int.mono_set hUB_sub) (hB_int.mono_set Set.sdiff_subset), hdiff_zero, add_zero]
    exact integral_biUnion_finset Finset.univ
      (fun k _ ↦ (measurableSet_gridTile m k).prod measurableSet_Ioo)
      (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦
        Set.disjoint_left.mp (pairwiseDisjoint_gridTile m (mem_univ k₁) (mem_univ k₂) hne)
          hp₁.1 hp₂.1)
      (fun k _ ↦ hB_int.mono_set (prod_mono (gridTile_subset_patchSquare m k) Subset.rfl))
  rw [hB_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [superSlab_def]
  have hchg := measurePreserving_capShear.setIntegral_preimage_emb
    capShear.isClosedEmbedding.measurableEmbedding f (capShear '' (gridTile m k ×ˢ I))
  rw [capShear.injective.preimage_image] at hchg
  exact hchg.symm

/-- Nonnegative integral upper bound on `patchSquare ×ˢ Ioo 0 (2 * gridEps m)` pulled back via
`capShear` inside `annulusDomain3`. -/
theorem integral_capShear_patchSquare_slab_le (m : ℕ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf0 : ∀ x ∈ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), 0 ≤ f x)
    (hf : IntegrableOn f (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∫ p in patchSquare ×ˢ Ioo 0 (2 * gridEps m), f (capShear p) ≤
      ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), f x := by
  have hchg := measurePreserving_capShear.setIntegral_preimage_emb
    capShear.isClosedEmbedding.measurableEmbedding f
    (capShear '' (patchSquare ×ˢ Ioo 0 (2 * gridEps m)))
  rw [capShear.injective.preimage_image] at hchg
  rw [hchg]
  exact setIntegral_mono_set hf (ae_restrict_of_forall_mem annulusDomain3.isOpen.measurableSet hf0)
    (Filter.EventuallySubset.of_subset (capShear_patchSquare_slab_subset_annulus3 m))

/-- Sum of integrals of a nonnegative function over the super-slabs `superSlab m k` is bounded
above by its integral over `annulusDomain3`. -/
theorem integral_set_sum_superSlab_le (m : ℕ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf0 : ∀ x ∈ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), 0 ≤ f x)
    (hf : IntegrableOn f (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∑ k : Fin (gridN m) × Fin (gridN m), ∫ x in superSlab m k, f x ≤
      ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), f x := by
  rw [integral_sum_superSlab_eq_capShear m
    (hf.mono_set (capShear_patchSquare_slab_subset_annulus3 m))]
  exact integral_capShear_patchSquare_slab_le m hf0 hf

end PerforationGrid

end Papers.arxiv_2104_06877
