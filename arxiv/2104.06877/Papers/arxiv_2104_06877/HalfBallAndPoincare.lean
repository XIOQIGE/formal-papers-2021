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

public import Papers.arxiv_2104_06877.Refutation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Half-Ball Volume Estimate and Box Poincaré Inequalities

Geometric volume estimates and Poincaré inequalities on intervals and 3D open boxes used for the
boundary homogenization analysis of `arXiv:2104.06877v1`:

1. **Half-ball intersection volume bound (`ball_inter_annulus3_volume_bound`)**:
   For `x₀` on the unit sphere `S_1(0) ⊆ ℝ^3` and `0 < ε ≤ 1/2`, the volume of
   `B_ε(x₀) ∩ (B_2(0) \ \overline{B_1(0)})` exceeds `(2/3) π ε^3` by a nonnegative discrepancy
   bounded above by `2 ε^4`.
2. **Rectangle and 3D box volumes (`volume_real_rect2_Ioo`, `volume_real_rect2_Icc`,
   `volume_real_box3`)**:
   Explicit formulas for the real Lebesgue measure of 2D rectangles in `EuclideanSpace ℝ (Fin 2)`
   and 3D boxes in `EuclideanSpace ℝ (Fin 2) × ℝ`.
3. **1D FTC difference bound and Poincaré inequality (`interval_sq_sub_le_mul_integral_deriv_sq`,
   `interval_poincare_sq`)**:
   Cauchy–Schwarz difference estimate and 1D Poincaré inequality for `C^1` functions on bounded
   intervals.
4. **3D open-box Poincaré inequality (`box3_poincare_sq`)**:
   Mean-square Poincaré inequality on an open box in `EuclideanSpace ℝ (Fin 2) × ℝ` in terms of
   the directional partial derivatives `fderiv ℝ g p (EuclideanSpace.single 0 1, 0)`,
   `fderiv ℝ g p (EuclideanSpace.single 1 1, 0)`, and `fderiv ℝ g p (0, 1)`.

## Main declarations

* `Papers.arxiv_2104_06877.ball_inter_annulus3_volume_bound`
* `Papers.arxiv_2104_06877.volume_real_rect2_Ioo`
* `Papers.arxiv_2104_06877.volume_real_rect2_Icc`
* `Papers.arxiv_2104_06877.volume_real_box3`
* `Papers.arxiv_2104_06877.interval_sq_sub_le_mul_integral_deriv_sq`
* `Papers.arxiv_2104_06877.interval_poincare_sq`
* `Papers.arxiv_2104_06877.box3_poincare_sq`
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2104_06877

/-! ### 1. Half-Ball Intersection Volume Bound on `annulusDomain3` -/

section HalfBallVolume

private def reflectFirstCoord3 :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then -y i else y i)
  invFun y := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then -y i else y i)
  left_inv y := by
    ext i
    fin_cases i <;> simp
  right_inv y := by
    ext i
    fin_cases i <;> simp
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]

/-- For a point `x₀` on the unit sphere in `ℝ^3` and `0 < ε ≤ 1 / 2`, the intersection of the
open ball `ball x₀ ε` with the spherical shell `annulusDomain3` has Lebesgue volume between
`(2 / 3) * π * ε ^ 3` and `(2 / 3) * π * ε ^ 3 + 2 * ε ^ 4`. -/
theorem ball_inter_annulus3_volume_bound
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    0 ≤ volume.real (ball x₀ ε ∩ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) -
          (2 / 3 : ℝ) * Real.pi * ε ^ 3 ∧
    volume.real (ball x₀ ε ∩ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) -
          (2 / 3 : ℝ) * Real.pi * ε ^ 3 ≤ 2 * ε ^ 4 := by
  have hx₀_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀
  let s : Set (Fin 3) := {0}
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ x₀
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa [s, v] using hx₀_norm
    · exfalso
      apply hij
      exact Subtype.ext ((Set.mem_singleton_iff.mp i.2).trans (Set.mem_singleton_iff.mp j.2).symm)
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = x₀ := hb 0 (Set.mem_singleton 0)
  let Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦ b.repr.symm y + x₀
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (measurePreserving_add_right volume x₀).comp b.repr.symm.measurePreserving
  let S₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    ball x₀ ε ∩ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
  have hS₀_meas : MeasurableSet S₀ :=
    (isOpen_ball.inter annulusDomain3.isOpen).measurableSet
  have hvol_eq : volume S₀ = volume (Ψ ⁻¹' S₀) :=
    (hΨ_mp.measure_preimage hS₀_meas.nullMeasurableSet).symm
  let A : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y : EuclideanSpace ℝ (Fin 3) |
      y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ε ∧ -(‖y‖ ^ 2 / 2) < y 0}
  have hpre_eq : Ψ ⁻¹' S₀ = A := by
    ext y
    simp only [Set.mem_preimage, S₀, Set.mem_inter_iff, mem_ball, dist_eq_norm,
      annulusDomain3_def, Set.mem_sdiff, mem_closedBall, not_le, A, Set.mem_ofPred_eq,
      sub_zero]
    constructor
    · rintro ⟨hy_ball, _, hy_gt1⟩
      have hy_lt : ‖y‖ < ε := by
        have hsub : Ψ y - x₀ = b.repr.symm y := by dsimp [Ψ]; abel
        rwa [hsub, b.repr.symm.norm_map] at hy_ball
      have hinner : ⟪b.repr.symm y, x₀⟫_ℝ = y 0 := by
        rw [← hb0, real_inner_comm, ← b.repr_apply_apply (b.repr.symm y) 0,
          b.repr.apply_symm_apply]
      have hnorm_sq : ‖Ψ y‖ ^ 2 = ‖y‖ ^ 2 + 2 * y 0 + 1 := by
        dsimp [Ψ]
        rw [norm_add_sq_real, b.repr.symm.norm_map, hx₀_norm, one_pow, hinner]
      have hsq_gt : 1 < ‖Ψ y‖ ^ 2 := by
        have h1 : (1 : ℝ) ^ 2 < ‖Ψ y‖ ^ 2 := sq_lt_sq' (by linarith) hy_gt1
        simpa using h1
      refine ⟨hy_lt, ?_⟩
      linarith
    · rintro ⟨hy_lt, hy0_gt⟩
      have hsub : Ψ y - x₀ = b.repr.symm y := by dsimp [Ψ]; abel
      have hy_ball : ‖Ψ y - x₀‖ < ε := by rwa [hsub, b.repr.symm.norm_map]
      have hy_lt2 : ‖Ψ y‖ < 2 := by
        calc ‖Ψ y‖ = ‖b.repr.symm y + x₀‖ := rfl
          _ ≤ ‖b.repr.symm y‖ + ‖x₀‖ := norm_add_le _ _
          _ = ‖y‖ + 1 := by rw [b.repr.symm.norm_map, hx₀_norm]
          _ < 1 / 2 + 1 := by linarith
          _ < 2 := by norm_num
      have hinner : ⟪b.repr.symm y, x₀⟫_ℝ = y 0 := by
        rw [← hb0, real_inner_comm, ← b.repr_apply_apply (b.repr.symm y) 0,
          b.repr.apply_symm_apply]
      have hnorm_sq : ‖Ψ y‖ ^ 2 = ‖y‖ ^ 2 + 2 * y 0 + 1 := by
        dsimp [Ψ]
        rw [norm_add_sq_real, b.repr.symm.norm_map, hx₀_norm, one_pow, hinner]
      have hsq_gt : 1 < ‖Ψ y‖ ^ 2 := by linarith
      have hy_gt1 : 1 < ‖Ψ y‖ := by
        nlinarith [norm_nonneg (Ψ y)]
      exact ⟨hy_ball, hy_lt2, hy_gt1⟩
  let Hpos : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ε ∧ 0 < y 0}
  let Hneg : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ε ∧ y 0 < 0}
  let Hzero : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ε ∧ y 0 = 0}
  let E : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ε ∧ -(‖y‖ ^ 2 / 2) < y 0 ∧ y 0 ≤ 0}
  have hmeas_y0 : Measurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable
  have hHpos_meas : MeasurableSet Hpos :=
    isOpen_ball.measurableSet.inter (hmeas_y0 measurableSet_Ioi)
  have hHneg_meas : MeasurableSet Hneg :=
    isOpen_ball.measurableSet.inter (hmeas_y0 measurableSet_Iio)
  have hHzero_meas : MeasurableSet Hzero :=
    isOpen_ball.measurableSet.inter (hmeas_y0 (measurableSet_singleton 0))
  have hE_meas : MeasurableSet E := by
    have hm1 : Measurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + ‖y‖ ^ 2 / 2) :=
      hmeas_y0.add ((continuous_norm.pow 2).div_const 2).measurable
    have hE_eq : E = ball 0 ε ∩ ((fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + ‖y‖ ^ 2 / 2) ⁻¹' Ioi 0) ∩
        ((fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) ⁻¹' Iic 0) := by
      ext y
      simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iic,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, by linarith⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, by linarith, h3⟩
    rw [hE_eq]
    exact (isOpen_ball.measurableSet.inter (hm1 measurableSet_Ioi)).inter
      (hmeas_y0 measurableSet_Iic)
  have hA_eq : A = Hpos ∪ E := by
    ext y
    simp only [A, Hpos, E, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hyb, hy0⟩
      rcases lt_or_ge 0 (y 0) with hlt | hle
      · exact Or.inl ⟨hyb, hlt⟩
      · exact Or.inr ⟨hyb, hy0, hle⟩
    · rintro (⟨hyb, hlt⟩ | ⟨hyb, hy0, _⟩)
      · exact ⟨hyb, lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) hlt⟩
      · exact ⟨hyb, hy0⟩
  have hA_disj : Disjoint Hpos E := Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
    linarith [hy1.2, hy2.2.2]
  have hvol_A : volume.real A = volume.real Hpos + volume.real E := by
    have hfin1 : volume Hpos ≠ ⊤ :=
      (measure_mono (fun _ hy ↦ hy.1 : Hpos ⊆ ball 0 ε)).trans_lt measure_ball_lt_top |>.ne
    have hfin2 : volume E ≠ ⊤ :=
      (measure_mono (fun _ hy ↦ hy.1 : E ⊆ ball 0 ε)).trans_lt measure_ball_lt_top |>.ne
    rw [hA_eq, measureReal_union hA_disj hE_meas hfin1 hfin2]
  have hR_mp : MeasurePreserving reflectFirstCoord3 volume volume :=
    reflectFirstCoord3.measurePreserving
  have hR_pre : reflectFirstCoord3 ⁻¹' Hpos = Hneg := by
    ext y
    simp only [Set.mem_preimage, Hpos, Hneg, Set.mem_ofPred_eq, mem_ball, dist_zero_right,
      reflectFirstCoord3.norm_map]
    change ‖y‖ < ε ∧ 0 < -y 0 ↔ ‖y‖ < ε ∧ y 0 < 0
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hvol_symm : volume Hneg = volume Hpos := by
    rw [← hR_pre, hR_mp.measure_preimage hHpos_meas.nullMeasurableSet]
  have hHzero_vol : volume Hzero = 0 := by
    let P0 : Set (Fin 3 → ℝ) := Set.univ.pi fun i : Fin 3 ↦ if i = 0 then ({0} : Set ℝ) else univ
    have hsub : Hzero ⊆ WithLp.ofLp ⁻¹' P0 := fun y hy ↦ by
      simp only [Set.mem_preimage, P0, Set.mem_univ_pi]
      intro i
      fin_cases i
      · simpa using hy.2
      · simp
      · simp
    have hP0_meas : MeasurableSet P0 :=
      MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> simp
    have hofLp := PiLp.volume_preserving_ofLp (Fin 3)
    have hP0_vol : volume (WithLp.ofLp (p := 2) ⁻¹' P0) = 0 := by
      rw [hofLp.measure_preimage hP0_meas.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
      simp
    exact measure_mono_null hsub hP0_vol
  have hball_eq : ball (0 : EuclideanSpace ℝ (Fin 3)) ε = Hpos ∪ (Hneg ∪ Hzero) := by
    ext y
    simp only [Hpos, Hneg, Hzero, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hy
      rcases lt_trichotomy (y 0) 0 with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hy, hlt⟩)
      · exact Or.inr (Or.inr ⟨hy, heq⟩)
      · exact Or.inl ⟨hy, hgt⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have hdisj1 : Disjoint Hpos (Hneg ∪ Hzero) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
      rcases hy2 with hy2 | hy2 <;> linarith [hy1.2, hy2.2]
  have hdisj2 : Disjoint Hneg Hzero :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ by linarith [hy1.2, hy2.2]
  have hball_vol : volume (ball (0 : EuclideanSpace ℝ (Fin 3)) ε) = 2 * volume Hpos := by
    rw [hball_eq, measure_union hdisj1 (hHneg_meas.union hHzero_meas),
      measure_union hdisj2 hHzero_meas, hvol_symm, hHzero_vol, add_zero, two_mul]
  have hHpos_real : volume.real Hpos = (2 / 3 : ℝ) * Real.pi * ε ^ 3 := by
    have h1 : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) ε) = 2 * volume.real Hpos := by
      rw [measureReal_def, hball_vol, ENNReal.toReal_mul, ENNReal.toReal_ofNat, measureReal_def]
    have h2 : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) ε) =
        ε ^ 3 * (Real.pi * 4 / 3) := by
      rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hε0.le,
        ENNReal.toReal_ofReal (by positivity)]
    linarith
  have hdiff_eq :
      volume.real S₀ - (2 / 3 : ℝ) * Real.pi * ε ^ 3 = volume.real E := by
    have hS0_real : volume.real S₀ = volume.real A := by
      rw [measureReal_def, hvol_eq, hpre_eq, measureReal_def]
    linarith [hS0_real, hvol_A, hHpos_real]
  rw [hdiff_eq]
  refine ⟨measureReal_nonneg, ?_⟩
  let Box : Set (Fin 3 → ℝ) :=
    Set.univ.pi fun i : Fin 3 ↦ if i = 0 then Ioc (-(ε ^ 2 / 2)) 0 else Ioo (-ε) ε
  have hE_sub : E ⊆ WithLp.ofLp ⁻¹' Box := fun y hy ↦ by
    simp only [Set.mem_preimage, Box, Set.mem_univ_pi]
    have hnorm : ‖y‖ < ε := by simpa [mem_ball, dist_zero_right] using hy.1
    have hsq : ‖y‖ ^ 2 < ε ^ 2 := sq_lt_sq' (by linarith [norm_nonneg y]) hnorm
    intro i
    have hi : |y i| ≤ ‖y‖ := by
      simpa using PiLp.norm_apply_le y i
    have hi_lt : |y i| < ε := hi.trans_lt hnorm
    fin_cases i
    · change -(ε ^ 2 / 2) < y 0 ∧ y 0 ≤ 0
      exact ⟨by linarith [hy.2.1], hy.2.2⟩
    · exact abs_lt.mp hi_lt
    · exact abs_lt.mp hi_lt
  have hBox_meas : MeasurableSet Box :=
    MeasurableSet.univ_pi fun i ↦ by
      fin_cases i <;> simp [measurableSet_Ioc, measurableSet_Ioo]
  have hofLp := PiLp.volume_preserving_ofLp (Fin 3)
  have hBox_vol : volume (WithLp.ofLp (p := 2) ⁻¹' Box) =
      ENNReal.ofReal (ε ^ 2 / 2) * ENNReal.ofReal (2 * ε) * ENNReal.ofReal (2 * ε) := by
    rw [hofLp.measure_preimage hBox_meas.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
    have h2ε : ε + ε = 2 * ε := by ring
    simp only [ite_true, Fin.reduceEq, ite_false, Real.volume_Ioc, Real.volume_Ioo,
      sub_neg_eq_add, zero_add, h2ε]
  have hBox_ne_top : volume (WithLp.ofLp (p := 2) ⁻¹' Box) ≠ ⊤ := by
    rw [hBox_vol]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  calc volume.real E ≤ volume.real (WithLp.ofLp (p := 2) ⁻¹' Box) :=
        measureReal_mono hE_sub hBox_ne_top
    _ = (ε ^ 2 / 2) * (2 * ε) * (2 * ε) := by
        rw [measureReal_def, hBox_vol, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    _ = 2 * ε ^ 4 := by ring

end HalfBallVolume

/-! ### 2. Rectangle and 3D Box Volumes -/

section BoxVolumes

private theorem volume_real_rect2_pi (s₀ s₁ : Set ℝ) (hs₀ : MeasurableSet s₀)
    (hs₁ : MeasurableSet s₁) :
    volume.real {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s₀ ∧ y 1 ∈ s₁} =
      volume.real s₀ * volume.real s₁ := by
  let P : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦ if i = 0 then s₀ else s₁
  have hset : {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s₀ ∧ y 1 ∈ s₁} = WithLp.ofLp ⁻¹' P := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, P, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · simpa using h0
      · simpa using h1
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1⟩
  have hP_meas : MeasurableSet P :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> simpa using ‹_›
  have hofLp := PiLp.volume_preserving_ofLp (Fin 2)
  have hvol : volume (WithLp.ofLp (p := 2) ⁻¹' P) = volume s₀ * volume s₁ := by
    rw [hofLp.measure_preimage hP_meas.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_two]
    simp
  rw [hset, measureReal_def, hvol, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

/-- Lebesgue measure of an open rectangle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_real_rect2_Ioo {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    volume.real {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo a₀ b₀ ∧ y 1 ∈ Ioo a₁ b₁} =
      (b₀ - a₀) * (b₁ - a₁) := by
  rw [volume_real_rect2_pi (Ioo a₀ b₀) (Ioo a₁ b₁) measurableSet_Ioo measurableSet_Ioo]
  simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h₀),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h₁)]

/-- Lebesgue measure of a closed rectangle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_real_rect2_Icc {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    volume.real {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} =
      (b₀ - a₀) * (b₁ - a₁) := by
  rw [volume_real_rect2_pi (Icc a₀ b₀) (Icc a₁ b₁) measurableSet_Icc measurableSet_Icc]
  simp [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h₀),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h₁)]

/-- Lebesgue measure of an open 3D box in `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem volume_real_box3 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    volume.real
      ({y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo a₀ b₀ ∧ y 1 ∈ Ioo a₁ b₁} ×ˢ Ioo a₂ b₂) =
      (b₀ - a₀) * (b₁ - a₁) * (b₂ - a₂) := by
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, volume_real_rect2_Ioo h₀ h₁]
  simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h₂)]

end BoxVolumes

/-! ### 3. 1D Difference Estimate and Interval Poincaré Inequality -/

section IntervalPoincare

/-- Squared oscillation of a `C^1` function on `[a, b]` bounded by `(b - a)` times the integral
of `(deriv g)^2`. -/
theorem interval_sq_sub_le_mul_integral_deriv_sq {a b : ℝ} (hab : a ≤ b)
    {U : Set ℝ} (hU : IsOpen U) (hIU : Icc a b ⊆ U)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g U)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (g x - g y) ^ 2 ≤ (b - a) * ∫ t in Ioo a b, (deriv g t) ^ 2 := by
  wlog hyx : y ≤ x generalizing x y
  · have hxy : x ≤ y := le_of_not_ge hyx
    simpa [sub_sq_comm] using this hy hx hxy
  have hderiv_at : ∀ t ∈ U, HasDerivAt g (deriv g t) t := fun t ht ↦
    ((hg.contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hcont_deriv : ContinuousOn (deriv g) (Icc a b) :=
    (hg.continuousOn_deriv_of_isOpen hU le_rfl).mono hIU
  have hcont_sq : ContinuousOn (fun t ↦ (deriv g t) ^ 2) (Icc a b) :=
    hcont_deriv.pow 2
  have hint_Icc : IntegrableOn (fun t ↦ (deriv g t) ^ 2) (Icc a b) :=
    hcont_sq.integrableOn_Icc
  have hint_yx : IntervalIntegrable (deriv g) volume y x :=
    (hcont_deriv.mono (Set.uIcc_subset_Icc hy hx)).intervalIntegrable
  have hftc : g x - g y = ∫ t in y..x, deriv g t := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv_at t (hIU (Set.uIcc_subset_Icc hy hx ht))) hint_yx
  have hIoc_sub : Ioc y x ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hy.1 hx.2)
  have hcs :
      (∫ t in Ioc y x, deriv g t) ^ 2 ≤
        volume.real (Ioc y x) * ∫ t in Ioc y x, (deriv g t) ^ 2 :=
    TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
      (deriv g) (Ioc y x) measure_Ioc_lt_top.ne (hint_Icc.mono_set hIoc_sub)
  have hvol_le : volume.real (Ioc y x) ≤ b - a := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hyx)]
    linarith [hx.2, hy.1]
  have hint_mono :
      ∫ t in Ioc y x, (deriv g t) ^ 2 ≤ ∫ t in Ioo a b, (deriv g t) ^ 2 := by
    have h1 : ∫ t in Ioc y x, (deriv g t) ^ 2 ≤ ∫ t in Icc a b, (deriv g t) ^ 2 :=
      setIntegral_mono_set hint_Icc (ae_of_all _ fun t ↦ sq_nonneg (deriv g t))
        hIoc_sub.eventuallySubset
    have h2 : ∫ t in Icc a b, (deriv g t) ^ 2 = ∫ t in Ioo a b, (deriv g t) ^ 2 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact h1.trans_eq h2
  have hint_sq_nonneg : 0 ≤ ∫ t in Ioc y x, (deriv g t) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  rw [hftc, intervalIntegral.integral_of_le hyx]
  calc (∫ t in Ioc y x, deriv g t) ^ 2
      ≤ volume.real (Ioc y x) * ∫ t in Ioc y x, (deriv g t) ^ 2 := hcs
    _ ≤ (b - a) * ∫ t in Ioc y x, (deriv g t) ^ 2 :=
        mul_le_mul_of_nonneg_right hvol_le hint_sq_nonneg
    _ ≤ (b - a) * ∫ t in Ioo a b, (deriv g t) ^ 2 :=
        mul_le_mul_of_nonneg_left hint_mono (sub_nonneg.mpr hab)

/-- 1D Poincaré inequality on an open interval `Ioo a b` for `C^1` functions. -/
theorem interval_poincare_sq {a b : ℝ} (hab : a < b)
    {U : Set ℝ} (hU : IsOpen U) (hIU : Icc a b ⊆ U)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    let L := b - a
    let avg := L⁻¹ * ∫ t in Ioo a b, g t
    ∫ t in Ioo a b, (g t - avg) ^ 2 ≤ L ^ 2 * ∫ t in Ioo a b, (deriv g t) ^ 2 := by
  intro L avg
  have hL_pos : 0 < L := sub_pos.mpr hab
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hvol_L : volume.real (Ioo a b) = L := by
    simp [measureReal_def, Real.volume_Ioo, L, ENNReal.toReal_ofReal hL_pos.le]
  have hcont_g : ContinuousOn g (Icc a b) := hg.continuousOn.mono hIU
  have hint_g : IntegrableOn g (Ioo a b) :=
    hcont_g.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpt : ∀ t ∈ Ioo a b,
      (g t - avg) ^ 2 ≤ L * ∫ u in Ioo a b, (deriv g u) ^ 2 := fun t ht ↦ by
    have hsq_int : IntegrableOn (fun s ↦ (g t - g s) ^ 2) (Ioo a b) :=
      (((continuousOn_const.sub hcont_g).pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hid : g t - avg = L⁻¹ * ∫ s in Ioo a b, (g t - g s) := by
      rw [integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hint_g,
        setIntegral_const, smul_eq_mul, hvol_L, mul_sub, ← mul_assoc, inv_mul_cancel₀ hL_ne,
        one_mul]
    have hcs :
        (∫ s in Ioo a b, (g t - g s)) ^ 2 ≤
          L * ∫ s in Ioo a b, (g t - g s) ^ 2 := by
      rw [← hvol_L]
      exact TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
        (fun s ↦ g t - g s) (Ioo a b) measure_Ioo_lt_top.ne hsq_int
    have hbound_s : ∀ s ∈ Ioo a b,
        (g t - g s) ^ 2 ≤ L * ∫ u in Ioo a b, (deriv g u) ^ 2 := fun s hs ↦
      interval_sq_sub_le_mul_integral_deriv_sq hab.le hU hIU hg
        (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)
    have hint_s :
        ∫ s in Ioo a b, (g t - g s) ^ 2 ≤
          L * (L * ∫ u in Ioo a b, (deriv g u) ^ 2) := by
      calc ∫ s in Ioo a b, (g t - g s) ^ 2
          ≤ ∫ _s in Ioo a b, (L * ∫ u in Ioo a b, (deriv g u) ^ 2) :=
            setIntegral_mono_on hsq_int (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              measurableSet_Ioo hbound_s
        _ = L * (L * ∫ u in Ioo a b, (deriv g u) ^ 2) := by
            rw [setIntegral_const, smul_eq_mul, hvol_L]
    calc (g t - avg) ^ 2
        = (L⁻¹) ^ 2 * (∫ s in Ioo a b, (g t - g s)) ^ 2 := by rw [hid, mul_pow]
      _ ≤ (L⁻¹) ^ 2 * (L * ∫ s in Ioo a b, (g t - g s) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ (L⁻¹) ^ 2 * (L * (L * (L * ∫ u in Ioo a b, (deriv g u) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_s hL_pos.le) (sq_nonneg _)
      _ = L * ∫ u in Ioo a b, (deriv g u) ^ 2 := by
          field_simp [hL_ne]
  have hint_lhs : IntegrableOn (fun t ↦ (g t - avg) ^ 2) (Ioo a b) :=
    (((hcont_g.sub continuousOn_const).pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  calc ∫ t in Ioo a b, (g t - avg) ^ 2
      ≤ ∫ _t in Ioo a b, (L * ∫ u in Ioo a b, (deriv g u) ^ 2) :=
        setIntegral_mono_on hint_lhs (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          measurableSet_Ioo hpt
    _ = L ^ 2 * ∫ u in Ioo a b, (deriv g u) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, hvol_L]
        ring

end IntervalPoincare

/-! ### 4. 3D Open-Box Poincaré Inequality on `EuclideanSpace ℝ (Fin 2) × ℝ` -/

section Box3Poincare

private def box3CoordEquiv : (ℝ × ℝ) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) × ℝ :=
  let eLp : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    { toFun := WithLp.toLp 2
      invFun := WithLp.ofLp
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
      measurable_invFun := (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable }
  ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans eLp).prodCongr
    (MeasurableEquiv.refl ℝ)

private lemma box3CoordEquiv_apply (x₀ x₁ x₂ : ℝ) :
    box3CoordEquiv ((x₀, x₁), x₂) = (WithLp.toLp 2 ![x₀, x₁], x₂) := rfl

private lemma continuous_box3CoordEquiv : Continuous box3CoordEquiv := by
  have hpi : Continuous (fun p : ℝ × ℝ ↦ ![p.1, p.2]) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have h1 : Continuous (fun x : (ℝ × ℝ) × ℝ ↦ WithLp.toLp 2 ![x.1.1, x.1.2]) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (hpi.comp continuous_fst)
  change Continuous (fun x : (ℝ × ℝ) × ℝ ↦ (WithLp.toLp 2 ![x.1.1, x.1.2], x.2))
  exact h1.prodMk continuous_snd

private lemma measurePreserving_box3CoordEquiv :
    MeasurePreserving box3CoordEquiv volume volume := by
  let eLp : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    { toFun := WithLp.toLp 2
      invFun := WithLp.ofLp
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
      measurable_invFun := (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable }
  have heLp : MeasurePreserving eLp volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have hpi : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm volume volume :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (heLp.comp hpi).prod (MeasurePreserving.id volume)

private lemma box3CoordEquiv_preimage_box {s₀ s₁ s₂ : Set ℝ} :
    box3CoordEquiv ⁻¹' ({y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s₀ ∧ y 1 ∈ s₁} ×ˢ s₂) =
      (s₀ ×ˢ s₁) ×ˢ s₂ := by
  ext ⟨⟨x₀, x₁⟩, x₂⟩
  simp [box3CoordEquiv_apply]

private lemma box3CoordEquiv_image_box {s₀ s₁ s₂ : Set ℝ} :
    box3CoordEquiv '' ((s₀ ×ˢ s₁) ×ˢ s₂) =
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s₀ ∧ y 1 ∈ s₁} ×ˢ s₂ := by
  rw [← box3CoordEquiv_preimage_box (s₀ := s₀) (s₁ := s₁) (s₂ := s₂)]
  exact box3CoordEquiv.toEquiv.image_preimage _

private def rot120Equiv : (ℝ × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × ℝ :=
  (((MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm)).trans
    MeasurableEquiv.prodAssoc.symm).trans
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)))

private lemma rot120Equiv_apply (x₁ x₂ x₀ : ℝ) :
    rot120Equiv ((x₁, x₂), x₀) = ((x₀, x₁), x₂) := rfl

private lemma measurePreserving_rot120Equiv (ν₀ ν₁ ν₂ : Measure ℝ)
    [SFinite ν₀] [SFinite ν₁] [SFinite ν₂] :
    MeasurePreserving rot120Equiv ((ν₁.prod ν₂).prod ν₀) ((ν₀.prod ν₁).prod ν₂) := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
      ((ν₁.prod ν₂).prod ν₀) (ν₁.prod (ν₂.prod ν₀)) :=
    measurePreserving_prodAssoc ν₁ ν₂ ν₀
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ))
      (ν₁.prod (ν₂.prod ν₀)) (ν₁.prod (ν₀.prod ν₂)) :=
    (MeasurePreserving.id ν₁).prod Measure.measurePreserving_swap
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : ℝ × ℝ × ℝ ≃ᵐ (ℝ × ℝ) × ℝ)
      (ν₁.prod (ν₀.prod ν₂)) ((ν₁.prod ν₀).prod ν₂) :=
    (measurePreserving_prodAssoc ν₁ ν₀ ν₂).symm
  have h4 : MeasurePreserving
      ((MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).prodCongr (MeasurableEquiv.refl ℝ))
      ((ν₁.prod ν₀).prod ν₂) ((ν₀.prod ν₁).prod ν₂) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id ν₂)
  exact ((h4.comp h3).comp h2).comp h1

private lemma box3_integrable_coord {s₀ s₁ s₂ : Set ℝ} {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hF : IntegrableOn F ({y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s₀ ∧ y 1 ∈ s₁} ×ˢ s₂)) :
    Integrable (fun x : (ℝ × ℝ) × ℝ ↦ F (box3CoordEquiv x))
      (((volume.restrict s₀).prod (volume.restrict s₁)).prod (volume.restrict s₂)) := by
  have he : IntegrableOn (fun x ↦ F (box3CoordEquiv x)) ((s₀ ×ˢ s₁) ×ˢ s₂) := by
    rw [← box3CoordEquiv_preimage_box (s₀ := s₀) (s₁ := s₁) (s₂ := s₂)]
    exact (measurePreserving_box3CoordEquiv.integrableOn_comp_preimage
      box3CoordEquiv.measurableEmbedding).mpr hF
  simpa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using he

private lemma box3_integrableOn_of_coord {s₀ s₁ s₂ : Set ℝ} {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hF : Integrable (fun x : (ℝ × ℝ) × ℝ ↦ F (box3CoordEquiv x))
      (((volume.restrict s₀).prod (volume.restrict s₁)).prod (volume.restrict s₂))) :
    IntegrableOn F ({y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s₀ ∧ y 1 ∈ s₁} ×ˢ s₂) := by
  have hbox : IntegrableOn (fun x ↦ F (box3CoordEquiv x)) ((s₀ ×ˢ s₁) ×ˢ s₂) := by
    simpa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hF
  rw [← box3CoordEquiv_preimage_box (s₀ := s₀) (s₁ := s₁) (s₂ := s₂)] at hbox
  exact (measurePreserving_box3CoordEquiv.integrableOn_comp_preimage
    box3CoordEquiv.measurableEmbedding).mp hbox

private lemma box3_integral_eq_prod (s₀ s₁ s₂ : Set ℝ) (F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    ∫ p in {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s₀ ∧ y 1 ∈ s₁} ×ˢ s₂, F p =
      ∫ x : (ℝ × ℝ) × ℝ, F (box3CoordEquiv x)
        ∂(((volume.restrict s₀).prod (volume.restrict s₁)).prod (volume.restrict s₂)) := by
  have hpre := measurePreserving_box3CoordEquiv.setIntegral_preimage_emb
    box3CoordEquiv.measurableEmbedding F
    ({y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s₀ ∧ y 1 ∈ s₁} ×ˢ s₂)
  rw [box3CoordEquiv_preimage_box, Measure.volume_eq_prod, Measure.volume_eq_prod,
    ← Measure.prod_restrict, ← Measure.prod_restrict] at hpre
  exact hpre.symm

private lemma box3_integral_eq_equiv {s₀ s₁ s₂ t₀ t₁ t₂ : Set ℝ}
    {e : (ℝ × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × ℝ}
    (hmp : MeasurePreserving e
      (((volume.restrict t₀).prod (volume.restrict t₁)).prod (volume.restrict t₂))
      (((volume.restrict s₀).prod (volume.restrict s₁)).prod (volume.restrict s₂)))
    {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hF : IntegrableOn F ({y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s₀ ∧ y 1 ∈ s₁} ×ˢ s₂)) :
    ∫ p in {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ s₀ ∧ y 1 ∈ s₁} ×ˢ s₂, F p =
      ∫ y₀ in t₀, ∫ y₁ in t₁, ∫ y₂ in t₂, F (box3CoordEquiv (e ((y₀, y₁), y₂))) := by
  have he : Integrable (fun y : (ℝ × ℝ) × ℝ ↦ F (box3CoordEquiv (e y)))
      (((volume.restrict t₀).prod (volume.restrict t₁)).prod (volume.restrict t₂)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr (box3_integrable_coord hF)
  rw [box3_integral_eq_prod, ← hmp.integral_comp' (fun x ↦ F (box3CoordEquiv x)),
    integral_prod _ he, integral_prod _ he.integral_prod_left]

private lemma box3_integral_eq_012 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hF : IntegrableOn F
      ({y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo a₀ b₀ ∧ y 1 ∈ Ioo a₁ b₁} ×ˢ Ioo a₂ b₂)) :
    ∫ p in {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo a₀ b₀ ∧ y 1 ∈ Ioo a₁ b₁} ×ˢ Ioo a₂ b₂,
        F p =
      ∫ x₀ in Ioo a₀ b₀, ∫ x₁ in Ioo a₁ b₁, ∫ x₂ in Ioo a₂ b₂,
        F (box3CoordEquiv ((x₀, x₁), x₂)) :=
  box3_integral_eq_equiv (e := MeasurableEquiv.refl _) (MeasurePreserving.id _) hF

private lemma box3_integral_eq_120 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hF : IntegrableOn F
      ({y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo a₀ b₀ ∧ y 1 ∈ Ioo a₁ b₁} ×ˢ Ioo a₂ b₂)) :
    ∫ p in {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo a₀ b₀ ∧ y 1 ∈ Ioo a₁ b₁} ×ˢ Ioo a₂ b₂,
        F p =
      ∫ x₁ in Ioo a₁ b₁, ∫ x₂ in Ioo a₂ b₂, ∫ x₀ in Ioo a₀ b₀,
        F (box3CoordEquiv ((x₀, x₁), x₂)) :=
  box3_integral_eq_equiv (measurePreserving_rot120Equiv _ _ _) hF

private lemma box3_integral_eq_201 {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hF : IntegrableOn F
      ({y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo a₀ b₀ ∧ y 1 ∈ Ioo a₁ b₁} ×ˢ Ioo a₂ b₂)) :
    ∫ p in {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo a₀ b₀ ∧ y 1 ∈ Ioo a₁ b₁} ×ˢ Ioo a₂ b₂,
        F p =
      ∫ x₂ in Ioo a₂ b₂, ∫ x₀ in Ioo a₀ b₀, ∫ x₁ in Ioo a₁ b₁,
        F (box3CoordEquiv ((x₀, x₁), x₂)) :=
  box3_integral_eq_equiv (e := rot120Equiv.trans rot120Equiv)
    ((measurePreserving_rot120Equiv _ _ _).comp (measurePreserving_rot120Equiv _ _ _)) hF

private lemma segment_sq_sub_le_mul_integral_fderiv_sq {a b : ℝ} (hab : a ≤ b)
    {U : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g U)
    (p₀ v₀ : EuclideanSpace ℝ (Fin 2) × ℝ) (hseg : ∀ t ∈ Icc a b, p₀ + t • v₀ ∈ U)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (g (p₀ + x • v₀) - g (p₀ + y • v₀)) ^ 2 ≤
      (b - a) * ∫ t in Ioo a b, (fderiv ℝ g (p₀ + t • v₀) v₀) ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun t ↦ p₀ + t • v₀
  have hγ_cd : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  let U₀ : Set ℝ := γ ⁻¹' U
  have hU₀ : IsOpen U₀ := hU.preimage hγ_cd.continuous
  have hIU₀ : Icc a b ⊆ U₀ := hseg
  have hgγ : ContDiffOn ℝ 1 (g ∘ γ) U₀ := hg.comp hγ_cd.contDiffOn (Set.mapsTo_preimage γ U)
  have hderiv_eq : ∀ t ∈ Ioo a b, deriv (g ∘ γ) t = fderiv ℝ g (γ t) v₀ := fun t ht ↦ by
    have hγt : γ t ∈ U := hseg t (Ioo_subset_Icc_self ht)
    have hfd : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t) :=
      ((hg.contDiffAt (hU.mem_nhds hγt)).differentiableAt one_ne_zero).hasFDerivAt
    have hdγ : HasDerivAt γ v₀ t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v₀).const_add p₀
    exact (hfd.comp_hasDerivAt t hdγ).deriv
  have hcongr :
      ∫ t in Ioo a b, (deriv (g ∘ γ) t) ^ 2 = ∫ t in Ioo a b, (fderiv ℝ g (γ t) v₀) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hderiv_eq t ht]
  simpa [γ, hcongr] using interval_sq_sub_le_mul_integral_deriv_sq hab hU₀ hIU₀ hgγ hx hy

/-- 3D open-box Poincaré inequality on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem box3_poincare_sq {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {U : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hU : IsOpen U)
    (hBU : {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} ×ˢ
      Icc a₂ b₂ ⊆ U)
    {g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ∈ Ioo a₀ b₀ ∧ y 1 ∈ Ioo a₁ b₁}
    let B : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := Q ×ˢ Ioo a₂ b₂
    let avg : ℝ := (volume.real B)⁻¹ * ∫ p in B, g p
    ∫ p in B, (g p - avg) ^ 2 ≤
      3 * ((b₀ - a₀) ^ 2 * (∫ p in B, (fderiv ℝ g p (EuclideanSpace.single 0 1, 0)) ^ 2) +
           (b₁ - a₁) ^ 2 * (∫ p in B, (fderiv ℝ g p (EuclideanSpace.single 1 1, 0)) ^ 2) +
           (b₂ - a₂) ^ 2 * (∫ p in B, (fderiv ℝ g p (0, 1)) ^ 2)) := by
  intro Q B avg
  let I₀ := Ioo a₀ b₀
  let I₁ := Ioo a₁ b₁
  let I₂ := Ioo a₂ b₂
  let J₀ := Icc a₀ b₀
  let J₁ := Icc a₁ b₁
  let J₂ := Icc a₂ b₂
  let B_cl : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ J₀ ∧ y 1 ∈ J₁} ×ˢ J₂
  let L₀ := b₀ - a₀
  let L₁ := b₁ - a₁
  let L₂ := b₂ - a₂
  let V := L₀ * L₁ * L₂
  have hL₀ : 0 < L₀ := sub_pos.mpr h₀
  have hL₁ : 0 < L₁ := sub_pos.mpr h₁
  have hL₂ : 0 < L₂ := sub_pos.mpr h₂
  have hV_pos : 0 < V := mul_pos (mul_pos hL₀ hL₁) hL₂
  have hV_ne : V ≠ 0 := hV_pos.ne'
  have hvol_I₀ : volume.real I₀ = L₀ := by
    simp [measureReal_def, Real.volume_Ioo, I₀, L₀, ENNReal.toReal_ofReal hL₀.le]
  have hvol_I₁ : volume.real I₁ = L₁ := by
    simp [measureReal_def, Real.volume_Ioo, I₁, L₁, ENNReal.toReal_ofReal hL₁.le]
  have hvol_I₂ : volume.real I₂ = L₂ := by
    simp [measureReal_def, Real.volume_Ioo, I₂, L₂, ENNReal.toReal_ofReal hL₂.le]
  have hvol_B : volume.real B = V := volume_real_box3 h₀.le h₁.le h₂.le
  have hB_sub : B ⊆ B_cl := fun ⟨y, z⟩ hyz ↦
    ⟨⟨Ioo_subset_Icc_self hyz.1.1, Ioo_subset_Icc_self hyz.1.2⟩, Ioo_subset_Icc_self hyz.2⟩
  have hB_cl_compact : IsCompact B_cl := by
    dsimp only [B_cl]
    rw [← box3CoordEquiv_image_box (s₀ := J₀) (s₁ := J₁) (s₂ := J₂)]
    exact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image continuous_box3CoordEquiv
  have hB_ne_top : volume B ≠ ⊤ :=
    (measure_mono hB_sub |>.trans_lt hB_cl_compact.measure_lt_top).ne
  have hB_meas : MeasurableSet B :=
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).measurableSet.inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).measurableSet).prod
      measurableSet_Ioo
  have hfin_I₀ : IsFiniteMeasure (volume.restrict I₀) := ⟨by simp [I₀]⟩
  have hfin_I₁ : IsFiniteMeasure (volume.restrict I₁) := ⟨by simp [I₁]⟩
  have hfin_I₂ : IsFiniteMeasure (volume.restrict I₂) := ⟨by simp [I₂]⟩
  have hfin_B : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB_ne_top.lt_top⟩
  have hg_cont : ContinuousOn g B_cl := hg.continuousOn.mono hBU
  have hg_int : IntegrableOn g B := (hg_cont.integrableOn_compact hB_cl_compact).mono_set hB_sub
  have hg_avg_int : IntegrableOn (fun p ↦ (g p - avg) ^ 2) B :=
    (((hg_cont.sub continuousOn_const).pow 2).integrableOn_compact hB_cl_compact).mono_set hB_sub
  let D₀ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun p ↦ (fderiv ℝ g p (EuclideanSpace.single 0 1, 0)) ^ 2
  let D₁ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun p ↦ (fderiv ℝ g p (EuclideanSpace.single 1 1, 0)) ^ 2
  let D₂ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun p ↦ (fderiv ℝ g p (0, 1)) ^ 2
  have hfd_cont : ContinuousOn (fderiv ℝ g) B_cl :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hBU
  have hD_cont (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
      ContinuousOn (fun p ↦ (fderiv ℝ g p v) ^ 2) B_cl :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hfd_cont).pow 2
  have hD_int (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
      IntegrableOn (fun p ↦ (fderiv ℝ g p v) ^ 2) B :=
    ((hD_cont v).integrableOn_compact hB_cl_compact).mono_set hB_sub
  have hD₀_int : IntegrableOn D₀ B := hD_int (EuclideanSpace.single 0 1, 0)
  have hD₁_int : IntegrableOn D₁ B := hD_int (EuclideanSpace.single 1 1, 0)
  have hD₂_int : IntegrableOn D₂ B := hD_int (0, 1)
  have hcs_pt : ∀ p ∈ B, (g p - avg) ^ 2 ≤ V⁻¹ * ∫ q in B, (g p - g q) ^ 2 := fun p _ ↦ by
    have hsq_int : IntegrableOn (fun q ↦ (g p - g q) ^ 2) B :=
      (((continuousOn_const.sub hg_cont).pow 2).integrableOn_compact hB_cl_compact).mono_set
        hB_sub
    have hid : g p - avg = V⁻¹ * ∫ q in B, (g p - g q) := by
      dsimp only [avg]
      rw [integral_sub (integrableOn_const (hs := hB_ne_top)) hg_int,
        setIntegral_const, smul_eq_mul, hvol_B, mul_sub, ← mul_assoc, inv_mul_cancel₀ hV_ne,
        one_mul]
    have hcs : (∫ q in B, (g p - g q)) ^ 2 ≤ V * ∫ q in B, (g p - g q) ^ 2 := by
      rw [← hvol_B]
      exact TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
        (fun q ↦ g p - g q) B hB_ne_top hsq_int
    calc (g p - avg) ^ 2
        = (V⁻¹) ^ 2 * (∫ q in B, (g p - g q)) ^ 2 := by rw [hid, mul_pow]
      _ ≤ (V⁻¹) ^ 2 * (V * ∫ q in B, (g p - g q) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = V⁻¹ * ∫ q in B, (g p - g q) ^ 2 := by
          field_simp [hV_ne]
  let T₀ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun p ↦ L₀ * ∫ t in I₀, D₀ (WithLp.toLp 2 ![t, p.1 1], p.2)
  let T₁ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun p q ↦ L₁ * ∫ t in I₁, D₁ (WithLp.toLp 2 ![q.1 0, t], p.2)
  let T₂ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun q ↦ L₂ * ∫ t in I₂, D₂ (q.1, t)
  have hpt_pq : ∀ p ∈ B, ∀ q ∈ B, (g p - g q) ^ 2 ≤ 3 * (T₀ p + T₁ p q + T₂ q) :=
    fun p hp q hq ↦ by
      let m₁ : EuclideanSpace ℝ (Fin 2) × ℝ := (WithLp.toLp 2 ![q.1 0, p.1 1], p.2)
      let m₂ : EuclideanSpace ℝ (Fin 2) × ℝ := (q.1, p.2)
      have hseg0 : ∀ t ∈ J₀,
          (WithLp.toLp 2 ![0, p.1 1], p.2) + t • (EuclideanSpace.single 0 1, 0) =
            (WithLp.toLp 2 ![t, p.1 1], p.2) := fun t _ ↦ by
        ext i
        · fin_cases i <;> simp
        · simp
      have hm0_in : ∀ t ∈ J₀,
          (WithLp.toLp 2 ![0, p.1 1], p.2) + t • (EuclideanSpace.single 0 1, 0) ∈ U :=
        fun t ht ↦ by
          rw [hseg0 t ht]
          exact hBU ⟨⟨ht, Ioo_subset_Icc_self hp.1.2⟩, Ioo_subset_Icc_self hp.2⟩
      have hbd0 : (g p - g m₁) ^ 2 ≤ T₀ p := by
        have hp_eq : (WithLp.toLp 2 ![0, p.1 1], p.2) + p.1 0 • (EuclideanSpace.single 0 1, 0) =
            p := by
          rw [hseg0 (p.1 0) (Ioo_subset_Icc_self hp.1.1)]
          ext i
          · fin_cases i <;> simp
          · rfl
        have hm1_eq : (WithLp.toLp 2 ![0, p.1 1], p.2) + q.1 0 • (EuclideanSpace.single 0 1, 0) =
            m₁ := hseg0 (q.1 0) (Ioo_subset_Icc_self hq.1.1)
        have hseg_bd := segment_sq_sub_le_mul_integral_fderiv_sq h₀.le hU hg
          (WithLp.toLp 2 ![0, p.1 1], p.2) (EuclideanSpace.single 0 1, 0) hm0_in
          (Ioo_subset_Icc_self hp.1.1) (Ioo_subset_Icc_self hq.1.1)
        rw [hp_eq, hm1_eq] at hseg_bd
        refine hseg_bd.trans_eq ?_
        dsimp only [T₀, L₀, D₀]
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          rw [hseg0 t (Ioo_subset_Icc_self ht)]
      have hseg1 : ∀ t ∈ J₁,
          (WithLp.toLp 2 ![q.1 0, 0], p.2) + t • (EuclideanSpace.single 1 1, 0) =
            (WithLp.toLp 2 ![q.1 0, t], p.2) := fun t _ ↦ by
        ext i
        · fin_cases i <;> simp
        · simp
      have hm1_in : ∀ t ∈ J₁,
          (WithLp.toLp 2 ![q.1 0, 0], p.2) + t • (EuclideanSpace.single 1 1, 0) ∈ U :=
        fun t ht ↦ by
          rw [hseg1 t ht]
          exact hBU ⟨⟨Ioo_subset_Icc_self hq.1.1, ht⟩, Ioo_subset_Icc_self hp.2⟩
      have hbd1 : (g m₁ - g m₂) ^ 2 ≤ T₁ p q := by
        have hm1_eq : (WithLp.toLp 2 ![q.1 0, 0], p.2) + p.1 1 • (EuclideanSpace.single 1 1, 0) =
            m₁ := hseg1 (p.1 1) (Ioo_subset_Icc_self hp.1.2)
        have hm2_eq : (WithLp.toLp 2 ![q.1 0, 0], p.2) + q.1 1 • (EuclideanSpace.single 1 1, 0) =
            m₂ := by
          rw [hseg1 (q.1 1) (Ioo_subset_Icc_self hq.1.2)]
          ext i
          · fin_cases i <;> simp [m₂]
          · rfl
        have hseg_bd := segment_sq_sub_le_mul_integral_fderiv_sq h₁.le hU hg
          (WithLp.toLp 2 ![q.1 0, 0], p.2) (EuclideanSpace.single 1 1, 0) hm1_in
          (Ioo_subset_Icc_self hp.1.2) (Ioo_subset_Icc_self hq.1.2)
        rw [hm1_eq, hm2_eq] at hseg_bd
        refine hseg_bd.trans_eq ?_
        dsimp only [T₁, L₁, D₁]
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          rw [hseg1 t (Ioo_subset_Icc_self ht)]
      have hseg2 : ∀ t ∈ J₂, (q.1, (0 : ℝ)) + t • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) =
          (q.1, t) := fun t _ ↦ by
        ext i <;> simp
      have hm2_in : ∀ t ∈ J₂,
          (q.1, (0 : ℝ)) + t • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∈ U := fun t ht ↦ by
        rw [hseg2 t ht]
        exact hBU ⟨⟨Ioo_subset_Icc_self hq.1.1, Ioo_subset_Icc_self hq.1.2⟩, ht⟩
      have hbd2 : (g m₂ - g q) ^ 2 ≤ T₂ q := by
        have hm2_eq : (q.1, (0 : ℝ)) + p.2 • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = m₂ :=
          hseg2 p.2 (Ioo_subset_Icc_self hp.2)
        have hq_eq : (q.1, (0 : ℝ)) + q.2 • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = q :=
          hseg2 q.2 (Ioo_subset_Icc_self hq.2)
        have hseg_bd := segment_sq_sub_le_mul_integral_fderiv_sq h₂.le hU hg
          (q.1, (0 : ℝ)) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) hm2_in
          (Ioo_subset_Icc_self hp.2) (Ioo_subset_Icc_self hq.2)
        rw [hm2_eq, hq_eq] at hseg_bd
        refine hseg_bd.trans_eq ?_
        dsimp only [T₂, L₂, D₂]
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          rw [hseg2 t (Ioo_subset_Icc_self ht)]
      have htri : (g p - g q) ^ 2 ≤
          3 * ((g p - g m₁) ^ 2 + (g m₁ - g m₂) ^ 2 + (g m₂ - g q) ^ 2) := by
        have hdecomp : g p - g q = (g p - g m₁) + (g m₁ - g m₂) + (g m₂ - g q) := by ring
        rw [hdecomp]
        nlinarith [sq_nonneg ((g p - g m₁) - (g m₁ - g m₂)),
          sq_nonneg ((g m₁ - g m₂) - (g m₂ - g q)),
          sq_nonneg ((g m₂ - g q) - (g p - g m₁))]
      linarith
  have hT₀_int : IntegrableOn T₀ B := by
    have hmp := measurePreserving_rot120Equiv (volume.restrict I₀) (volume.restrict I₁)
      (volume.restrict I₂)
    have hrot : Integrable (fun y : (ℝ × ℝ) × ℝ ↦ D₀ (box3CoordEquiv (rot120Equiv y)))
        (((volume.restrict I₁).prod (volume.restrict I₂)).prod (volume.restrict I₀)) :=
      (hmp.integrable_comp_emb rot120Equiv.measurableEmbedding).mpr
        (box3_integrable_coord hD₀_int)
    have hprod : Integrable
        (fun x : ℝ × (ℝ × ℝ) ↦ ∫ t in I₀, D₀ (box3CoordEquiv ((t, x.2.1), x.2.2)))
        ((volume.restrict I₀).prod ((volume.restrict I₁).prod (volume.restrict I₂))) :=
      hrot.integral_prod_left.comp_snd (volume.restrict I₀)
    have hassoc : Integrable
        (fun x : (ℝ × ℝ) × ℝ ↦ L₀ * ∫ t in I₀, D₀ (box3CoordEquiv ((t, x.1.2), x.2)))
        (((volume.restrict I₀).prod (volume.restrict I₁)).prod (volume.restrict I₂)) :=
      (((measurePreserving_prodAssoc (volume.restrict I₀) (volume.restrict I₁)
        (volume.restrict I₂)).integrable_comp_emb
        MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hprod).const_mul L₀
    exact box3_integrableOn_of_coord (hassoc.congr (ae_of_all _ fun ⟨⟨_, _⟩, _⟩ ↦ rfl))
  have hT₀_eval : ∫ p in B, T₀ p = L₀ ^ 2 * ∫ p in B, D₀ p := by
    rw [box3_integral_eq_012 hT₀_int]
    have hinner : ∀ x₀ x₁ x₂ : ℝ,
        T₀ (box3CoordEquiv ((x₀, x₁), x₂)) =
          L₀ * ∫ t in I₀, D₀ (box3CoordEquiv ((t, x₁), x₂)) := fun x₀ x₁ x₂ ↦ rfl
    simp_rw [hinner]
    have hconst : ∫ x₀ in I₀, ∫ x₁ in I₁, ∫ x₂ in I₂,
          L₀ * ∫ t in I₀, D₀ (box3CoordEquiv ((t, x₁), x₂)) =
        L₀ * ∫ x₁ in I₁, ∫ x₂ in I₂, L₀ * ∫ t in I₀, D₀ (box3CoordEquiv ((t, x₁), x₂)) := by
      rw [setIntegral_const, smul_eq_mul, hvol_I₀]
    rw [hconst]
    have hpull :
        ∫ x₁ in I₁, ∫ x₂ in I₂, L₀ * ∫ t in I₀, D₀ (box3CoordEquiv ((t, x₁), x₂)) =
          L₀ * ∫ x₁ in I₁, ∫ x₂ in I₂, ∫ t in I₀, D₀ (box3CoordEquiv ((t, x₁), x₂)) := by
      simp_rw [integral_const_mul]
    rw [hpull, ← box3_integral_eq_120 hD₀_int]
    ring
  have hT₂_int : IntegrableOn T₂ B := by
    have hslice := (box3_integrable_coord hD₂_int).integral_prod_left
    have hprod := (hslice.comp_fst (volume.restrict I₂)).const_mul L₂
    exact box3_integrableOn_of_coord (hprod.congr (ae_of_all _ fun ⟨⟨_, _⟩, _⟩ ↦ rfl))
  have hT₂_eval : ∫ q in B, T₂ q = L₂ ^ 2 * ∫ q in B, D₂ q := by
    rw [box3_integral_eq_012 hT₂_int]
    have hinner : ∀ y₀ y₁ y₂ : ℝ,
        T₂ (box3CoordEquiv ((y₀, y₁), y₂)) =
          L₂ * ∫ t in I₂, D₂ (box3CoordEquiv ((y₀, y₁), t)) := fun y₀ y₁ y₂ ↦ rfl
    simp_rw [hinner]
    change ∫ x₀ in I₀, ∫ x₁ in I₁, ∫ _x₂ in I₂,
        L₂ * ∫ t in I₂, D₂ (box3CoordEquiv ((x₀, x₁), t)) = _
    have hconst : ∀ y₀ y₁ : ℝ,
        ∫ _y₂ in I₂, L₂ * ∫ t in I₂, D₂ (box3CoordEquiv ((y₀, y₁), t)) =
          L₂ * (L₂ * ∫ t in I₂, D₂ (box3CoordEquiv ((y₀, y₁), t))) := fun y₀ y₁ ↦ by
      rw [setIntegral_const, smul_eq_mul, hvol_I₂]
    simp_rw [hconst, integral_const_mul]
    rw [← box3_integral_eq_012 hD₂_int]
    ring
  let S₁ : ℝ → ℝ :=
    fun x₂ ↦ L₁ ^ 2 * L₂ * ∫ y₀ in I₀, ∫ t in I₁, D₁ (box3CoordEquiv ((y₀, t), x₂))
  have hT₁_int : ∀ p ∈ B, IntegrableOn (T₁ p) B := fun p hp ↦ by
    have h2d : IntegrableOn (fun yt : ℝ × ℝ ↦ D₁ (box3CoordEquiv (yt, p.2))) (I₀ ×ˢ I₁) := by
      have hcont_yt : ContinuousOn
          (fun yt : ℝ × ℝ ↦ D₁ (box3CoordEquiv (yt, p.2))) (J₀ ×ˢ J₁) := by
        have hmap : Continuous (fun yt : ℝ × ℝ ↦ box3CoordEquiv (yt, p.2)) :=
          continuous_box3CoordEquiv.comp (continuous_id.prodMk continuous_const)
        refine (hD_cont (EuclideanSpace.single 1 1, 0)).comp hmap.continuousOn fun yt hyt ↦ ?_
        exact ⟨⟨hyt.1, hyt.2⟩, Ioo_subset_Icc_self hp.2⟩
      exact (hcont_yt.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have h2d' : Integrable (fun yt : ℝ × ℝ ↦ D₁ (box3CoordEquiv (yt, p.2)))
        ((volume.restrict I₀).prod (volume.restrict I₁)) := by
      simpa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using h2d
    have hprod :=
      ((h2d'.integral_prod_left.comp_fst (volume.restrict I₁)).comp_fst
        (volume.restrict I₂)).const_mul L₁
    exact box3_integrableOn_of_coord (hprod.congr (ae_of_all _ fun ⟨⟨_, _⟩, _⟩ ↦ rfl))
  have hT₁_eval_q : ∀ p ∈ B, ∫ q in B, T₁ p q = S₁ p.2 := fun p hp ↦ by
    rw [box3_integral_eq_012 (hT₁_int p hp)]
    have hinner : ∀ y₀ y₁ y₂ : ℝ,
        T₁ p (box3CoordEquiv ((y₀, y₁), y₂)) =
          L₁ * ∫ t in I₁, D₁ (box3CoordEquiv ((y₀, t), p.2)) := fun y₀ y₁ y₂ ↦ rfl
    simp_rw [hinner]
    change ∫ y₀ in I₀, ∫ _y₁ in I₁, ∫ _y₂ in I₂,
        L₁ * ∫ t in I₁, D₁ (box3CoordEquiv ((y₀, t), p.2)) = _
    have hc2 : ∀ y₀ : ℝ,
        ∫ _y₁ in I₁, ∫ _y₂ in I₂, L₁ * ∫ t in I₁, D₁ (box3CoordEquiv ((y₀, t), p.2)) =
          L₁ * L₂ * L₁ * ∫ t in I₁, D₁ (box3CoordEquiv ((y₀, t), p.2)) := fun y₀ ↦ by
      rw [setIntegral_const, smul_eq_mul, hvol_I₁, setIntegral_const, smul_eq_mul, hvol_I₂]
      ring
    simp_rw [hc2, integral_const_mul]
    dsimp only [S₁]
    ring
  have hS₁_int : IntegrableOn (fun p ↦ S₁ p.2) B := by
    have hslice := (box3_integrable_coord hD₁_int).integral_prod_right
    have hslice_eq : IntegrableOn S₁ I₂ := by
      refine IntegrableOn.congr_fun (hslice.const_mul (L₁ ^ 2 * L₂)) ?_ measurableSet_Ioo
      intro x₂ hx₂
      have h2d : IntegrableOn (fun xy : ℝ × ℝ ↦ D₁ (box3CoordEquiv (xy, x₂))) (I₀ ×ˢ I₁) := by
        have hcont_xy : ContinuousOn (fun xy : ℝ × ℝ ↦ D₁ (box3CoordEquiv (xy, x₂)))
            (J₀ ×ˢ J₁) := by
          have hmap : Continuous (fun xy : ℝ × ℝ ↦ box3CoordEquiv (xy, x₂)) :=
            continuous_box3CoordEquiv.comp (continuous_id.prodMk continuous_const)
          refine (hD_cont (EuclideanSpace.single 1 1, 0)).comp hmap.continuousOn fun xy hxy ↦ ?_
          exact ⟨⟨hxy.1, hxy.2⟩, Ioo_subset_Icc_self hx₂⟩
        exact (hcont_xy.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      have h2d' : Integrable (fun xy : ℝ × ℝ ↦ D₁ (box3CoordEquiv (xy, x₂)))
          ((volume.restrict I₀).prod (volume.restrict I₁)) := by
        simpa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using h2d
      dsimp only [S₁]
      rw [integral_prod _ h2d']
    have hprod := hslice_eq.integrable.comp_snd ((volume.restrict I₀).prod (volume.restrict I₁))
    exact box3_integrableOn_of_coord (hprod.congr (ae_of_all _ fun ⟨⟨_, _⟩, _⟩ ↦ rfl))
  have hS₁_eval : ∫ p in B, S₁ p.2 = V * L₁ ^ 2 * ∫ p in B, D₁ p := by
    rw [box3_integral_eq_012 hS₁_int]
    have hinner : ∀ x₀ x₁ x₂ : ℝ, S₁ (box3CoordEquiv ((x₀, x₁), x₂)).2 = S₁ x₂ :=
      fun _ _ _ ↦ rfl
    simp_rw [hinner]
    have hc :
        ∫ _x₀ in I₀, ∫ _x₁ in I₁, ∫ x₂ in I₂, S₁ x₂ =
          L₀ * L₁ * ∫ x₂ in I₂, S₁ x₂ := by
      rw [setIntegral_const, smul_eq_mul, hvol_I₀, setIntegral_const, smul_eq_mul, hvol_I₁]
      ring
    rw [hc]
    dsimp only [S₁]
    rw [integral_const_mul, ← box3_integral_eq_201 hD₁_int]
    dsimp only [V]
    ring
  have hp_bound : ∀ p ∈ B,
      ∫ q in B, (g p - g q) ^ 2 ≤ 3 * (V * T₀ p + S₁ p.2 + L₂ ^ 2 * ∫ q in B, D₂ q) :=
    fun p hp ↦ by
      have hsq_int : IntegrableOn (fun q ↦ (g p - g q) ^ 2) B :=
        (((continuousOn_const.sub hg_cont).pow 2).integrableOn_compact hB_cl_compact).mono_set
          hB_sub
      have hrhs_int : IntegrableOn (fun q ↦ 3 * (T₀ p + T₁ p q + T₂ q)) B :=
        (((integrableOn_const (hs := hB_ne_top)).add (hT₁_int p hp)).add hT₂_int).const_mul 3
      calc ∫ q in B, (g p - g q) ^ 2
          ≤ ∫ q in B, 3 * (T₀ p + T₁ p q + T₂ q) :=
            setIntegral_mono_on hsq_int hrhs_int hB_meas fun q hq ↦ hpt_pq p hp q hq
        _ = 3 * ((∫ _q in B, T₀ p) + (∫ q in B, T₁ p q) + ∫ q in B, T₂ q) := by
            have hadd1 := integral_add
              ((integrableOn_const (C := T₀ p) (hs := hB_ne_top)).add (hT₁_int p hp)) hT₂_int
            have hadd2 :=
              integral_add (integrableOn_const (C := T₀ p) (hs := hB_ne_top)) (hT₁_int p hp)
            dsimp only [Pi.add_apply] at hadd1 hadd2
            rw [integral_const_mul, hadd1, hadd2]
        _ = 3 * (V * T₀ p + S₁ p.2 + L₂ ^ 2 * ∫ q in B, D₂ q) := by
            rw [setIntegral_const, smul_eq_mul, hvol_B, hT₁_eval_q p hp, hT₂_eval]
  have houter_lhs_int : IntegrableOn (fun p ↦ V⁻¹ * ∫ q in B, (g p - g q) ^ 2) B := by
    have h2 : Integrable (fun pq : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
          (g pq.1 - g pq.2) ^ 2) ((volume.restrict B).prod (volume.restrict B)) := by
      have hcont_pq : ContinuousOn
          (fun pq : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
            (g pq.1 - g pq.2) ^ 2) (B_cl ×ˢ B_cl) :=
        ((hg_cont.comp (continuous_fst.continuousOn : ContinuousOn _ (B_cl ×ˢ B_cl))
            fun _ h ↦ h.1).sub
          (hg_cont.comp (continuous_snd.continuousOn : ContinuousOn _ (B_cl ×ˢ B_cl))
            fun _ h ↦ h.2)).pow 2
      have hprod_int : IntegrableOn
          (fun pq : (EuclideanSpace ℝ (Fin 2) × ℝ) × (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
            (g pq.1 - g pq.2) ^ 2) (B ×ˢ B) :=
        (hcont_pq.integrableOn_compact (hB_cl_compact.prod hB_cl_compact)).mono_set
          (Set.prod_mono hB_sub hB_sub)
      simpa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hprod_int
    exact h2.integral_prod_left.const_mul V⁻¹
  have houter_rhs_int :
      IntegrableOn (fun p ↦ V⁻¹ * (3 * (V * T₀ p + S₁ p.2 + L₂ ^ 2 * ∫ q in B, D₂ q))) B :=
    (((hT₀_int.const_mul V).add hS₁_int).add
      (integrableOn_const (hs := hB_ne_top))).const_mul 3 |>.const_mul V⁻¹
  calc ∫ p in B, (g p - avg) ^ 2
      ≤ ∫ p in B, V⁻¹ * ∫ q in B, (g p - g q) ^ 2 :=
        setIntegral_mono_on hg_avg_int houter_lhs_int hB_meas hcs_pt
    _ ≤ ∫ p in B, V⁻¹ * (3 * (V * T₀ p + S₁ p.2 + L₂ ^ 2 * ∫ q in B, D₂ q)) :=
        setIntegral_mono_on houter_lhs_int houter_rhs_int hB_meas fun p hp ↦
          mul_le_mul_of_nonneg_left (hp_bound p hp) (inv_nonneg.mpr hV_pos.le)
    _ = V⁻¹ * (3 * ((V * ∫ p in B, T₀ p) + (∫ p in B, S₁ p.2) +
          V * (L₂ ^ 2 * ∫ q in B, D₂ q))) := by
        have hadd1 := integral_add ((hT₀_int.const_mul V).add hS₁_int)
          (integrableOn_const (C := L₂ ^ 2 * ∫ q in B, D₂ q) (hs := hB_ne_top))
        have hadd2 := integral_add (hT₀_int.const_mul V) hS₁_int
        dsimp only [Pi.add_apply] at hadd1 hadd2
        rw [integral_const_mul, integral_const_mul, hadd1, hadd2, integral_const_mul,
          setIntegral_const, smul_eq_mul, hvol_B]
    _ = 3 * (L₀ ^ 2 * (∫ p in B, D₀ p) + L₁ ^ 2 * (∫ p in B, D₁ p) +
          L₂ ^ 2 * (∫ p in B, D₂ p)) := by
        rw [hT₀_eval, hS₁_eval]
        field_simp [hV_ne]

end Box3Poincare

end Papers.arxiv_2104_06877
