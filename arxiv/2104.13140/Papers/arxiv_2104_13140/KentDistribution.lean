module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanti V. Mardia, Stuart Barber, Philippa M.
   Burdett, John T. Kent, Thomas Hamelryck, "Mixture models for spherical data with applications
   to protein bioinformatics", arXiv:2104.13140, https://arxiv.org/abs/2104.13140. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2104_13140.KentNormalizingConstant
public import Papers.arxiv_2104_13140.SphericalKinematics
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

/-!
# The Kent (`FB₅`) Distribution on `S²`

Formalization of the 5-parameter Fisher–Bingham / Kent (`FB₅`) spherical distribution on `S² ⊂ ℝ³`
(Eq. (2)), exact spherical normalization with respect to the surface area measure on `S²`,
rotational equivariance under `O(3)` and `SO(3)`, and the probability measure `kentMeasure` from
Mardia, Barber, Burdett, Kent, and Hamelryck (*Mixture models for spherical data with applications
to protein bioinformatics*, `arXiv:2104.13140`, §§2.1–2.2).

## Main declarations

* `Papers.arxiv_2104_13140.kentKernel`, `Papers.arxiv_2104_13140.kentPDF`: unnormalized Kent
  exponential kernel and normalized probability density `f(x)` (Eq. (2)).
* `Papers.arxiv_2104_13140.kentPDF_transpose_mulVec`: rotational equivariance
  `f(x; κ, β, Γ) = f(Γᵀ x; κ, β, I)` (`§2.2`).
* `Papers.arxiv_2104_13140.integral_toSphere_kentKernel_eq_kentNormConst`,
  `Papers.arxiv_2104_13140.integral_toSphere_kentPDF_eq_one`: exact spherical normalization
  `∫_{S²} f(x) dσ(x) = 1` for every orientation matrix `Γ ∈ O(3)` (`§2.1`).
* `Papers.arxiv_2104_13140.kentMeasure`,
  `Papers.arxiv_2104_13140.isProbabilityMeasure_kentMeasure`,
  `Papers.arxiv_2104_13140.kentMeasure_zero_zero_eq_uniformSphereMeasure`,
  `Papers.arxiv_2104_13140.map_kentMeasure_transpose_mulVec`: the Kent probability measure on
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, its reduction to `uniformSphereMeasure` at
  `κ = β = 0`, and its pushforward invariance under `y = Γᵀ x`.

## Source correspondence

* `d23-for-arxiv.tex`, §2.1 (Eq. (2), lines 252–342):
  `kentKernel`, `kentPDF`, `integral_toSphere_kentKernel_eq_kentNormConst`,
  `integral_toSphere_kentPDF_eq_one`, `kentMeasure`, `isProbabilityMeasure_kentMeasure`,
  `kentMeasure_zero_zero_eq_uniformSphereMeasure`.
* `d23-for-arxiv.tex`, §2.2 (lines 350–353):
  `kentPDF_transpose_mulVec`, `map_kentMeasure_transpose_mulVec`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_13140

/-! ### 1. Kent Density (Eq. (2)) and Rotation Equivariance (`§2.1`, `§2.2`) -/

/-- Unnormalized Kent exponential kernel
`exp(κ γ_{(3)}ᵀ x + β ((γ_{(1)}ᵀ x)² - (γ_{(2)}ᵀ x)²))` (Eq. (2)). -/
noncomputable def kentKernel (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (κ * (Γ.col 2 ⬝ᵥ x.ofLp) +
    β * ((Γ.col 0 ⬝ᵥ x.ofLp) ^ 2 - (Γ.col 1 ⬝ᵥ x.ofLp) ^ 2))

/-- Definitional unfolding of `kentKernel`. -/
theorem kentKernel_def (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kentKernel κ β Γ x = Real.exp (κ * (Γ.col 2 ⬝ᵥ x.ofLp) +
      β * ((Γ.col 0 ⬝ᵥ x.ofLp) ^ 2 - (Γ.col 1 ⬝ᵥ x.ofLp) ^ 2)) := rfl

/-- Normalized Kent (`FB₅`) density `f(x) = kentKernel κ β Γ x / c(κ, β)` (Eq. (2)). -/
noncomputable def kentPDF (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  kentKernel κ β Γ x / kentNormConst κ β

/-- Definitional unfolding of `kentPDF`. -/
theorem kentPDF_def (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kentPDF κ β Γ x = kentKernel κ β Γ x / kentNormConst κ β := rfl

/-- `kentKernel κ β Γ x` is strictly positive for all parameters and points. -/
theorem kentKernel_pos (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < kentKernel κ β Γ x :=
  Real.exp_pos _

/-- `kentPDF κ β Γ x` is strictly positive for all parameters and points. -/
theorem kentPDF_pos (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < kentPDF κ β Γ x :=
  div_pos (kentKernel_pos κ β Γ x) (kentNormConst_pos κ β)

/-- Continuity of `x ↦ kentKernel κ β Γ x` on `ℝ³`. -/
theorem continuous_kentKernel (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (kentKernel κ β Γ) := by
  unfold kentKernel
  fun_prop

/-- Continuity of `x ↦ kentPDF κ β Γ x` on `ℝ³`. -/
theorem continuous_kentPDF (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (kentPDF κ β Γ) :=
  (continuous_kentKernel κ β Γ).div_const _

/-- Measurability of `x ↦ kentKernel κ β Γ x`. -/
@[fun_prop]
theorem measurable_kentKernel (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Measurable (kentKernel κ β Γ) :=
  (continuous_kentKernel κ β Γ).measurable

/-- Measurability of `x ↦ kentPDF κ β Γ x`. -/
@[fun_prop]
theorem measurable_kentPDF (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Measurable (kentPDF κ β Γ) :=
  (continuous_kentPDF κ β Γ).measurable

/-- At `κ = 0` and `β = 0`, the Kent density equals the constant spherical uniform density
`1 / (4π)`. -/
@[simp]
theorem kentPDF_zero_zero (Γ : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    kentPDF 0 0 Γ x = (4 * Real.pi)⁻¹ := by
  simp [kentPDF_def, kentKernel_def, kentNormConst_zero_zero, one_div]

/-- **Rotation covariance identity (`§2.2`)**: evaluating `kentKernel κ β Γ` at `x` equals
evaluating the canonical kernel `kentKernel κ β 1` at `y = Γᵀ x`. -/
theorem kentKernel_transpose_mulVec (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kentKernel κ β Γ x = kentKernel κ β 1 (WithLp.toLp 2 (Γᵀ *ᵥ x.ofLp)) := by
  have hcol (j : Fin 3) :
      (1 : Matrix (Fin 3) (Fin 3) ℝ).col j ⬝ᵥ (Γᵀ *ᵥ x.ofLp) = Γ.col j ⬝ᵥ x.ofLp := by
    fin_cases j <;>
      simp [Matrix.col_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_three]
  simp only [kentKernel_def, hcol]

/-- **Rotation covariance of `kentPDF` (`§2.2`)**: `f(x; κ, β, Γ) = f(Γᵀ x; κ, β, I)`. -/
theorem kentPDF_transpose_mulVec (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kentPDF κ β Γ x = kentPDF κ β 1 (WithLp.toLp 2 (Γᵀ *ᵥ x.ofLp)) := by
  rw [kentPDF_def, kentPDF_def, kentKernel_transpose_mulVec]

/-! ### 2. Trigonometric and Beta-Type Integral Identities (`§2.1`) -/

private lemma transpose_mem_orthogonalGroup {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    Γᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr
    (by simpa using (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hΓ)

private noncomputable def orthLinearIsometryEquiv {Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Γᵀ, transpose_mem_orthogonalGroup hΓ⟩

private lemma integral_toSphere_kentKernel_eq_one_ident (κ β : ℝ)
    {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      kentKernel κ β Γ (x : EuclideanSpace ℝ (Fin 3)) ∂MeasureTheory.volume.toSphere =
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      kentKernel κ β 1 (y : EuclideanSpace ℝ (Fin 3)) ∂MeasureTheory.volume.toSphere := by
  let e := orthLinearIsometryEquiv hΓ
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Subtype.map e fun x hx ↦ by simpa using hx
  have hmap : Measure.map φ MeasureTheory.volume.toSphere = MeasureTheory.volume.toSphere := by
    simpa [φ, e.measurePreserving.map_eq] using
      (e.map_toSphere (μ := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3)))))
  have hcont : Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      kentKernel κ β 1 (y : EuclideanSpace ℝ (Fin 3))) :=
    (continuous_kentKernel κ β 1).comp continuous_subtype_val
  have hmeas : Measurable φ :=
    (e.continuous.comp continuous_subtype_val).measurable.subtype_mk
  conv_rhs => rw [← hmap]
  rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hcoe : (φ x : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 (Γᵀ *ᵥ (x : EuclideanSpace ℝ (Fin 3)).ofLp) := by
    change (Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨Γᵀ, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr
        (by simpa using (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hΓ)⟩)
      (x : EuclideanSpace ℝ (Fin 3)) = _
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  simp_rw [hcoe]
  exact kentKernel_transpose_mulVec κ β Γ (x : EuclideanSpace ℝ (Fin 3))

private lemma integral_cos_pow_two_mul_half_pi (j : ℕ) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.cos u) ^ (2 * j) =
      (Real.sqrt Real.pi / 2) *
        (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) := by
  induction j with
  | zero =>
    have hg : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
    simp only [mul_zero, pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one, Nat.cast_zero, zero_add, hg, Real.Gamma_one, div_one]
    have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    linarith
  | succ k ih =>
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t ↦ Real.sin t * (Real.cos t) ^ (2 * k + 1))
          ((2 * (k : ℝ) + 2) * (Real.cos u) ^ (2 * (k + 1)) -
            (2 * (k : ℝ) + 1) * (Real.cos u) ^ (2 * k)) u := fun u _ ↦ by
      have hd := (Real.hasDerivAt_sin u).mul ((Real.hasDerivAt_cos u).pow (2 * k + 1))
      refine hd.congr_deriv ?_
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]
      have hsq : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
      have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      have hpow : (Real.cos u) ^ (2 * (k + 1)) = (Real.cos u) ^ (2 * k) * Real.cos u ^ 2 := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      change Real.cos u * (Real.cos u) ^ (2 * k + 1) +
        Real.sin u * (((2 * k + 1 : ℕ) : ℝ) * (Real.cos u) ^ (2 * k) * -Real.sin u) = _
      rw [hcast, hpow, pow_succ]
      linear_combination -(2 * (k : ℝ) + 1) * (Real.cos u) ^ (2 * k) * hsq
    have hint1 : IntervalIntegrable (fun u ↦ (2 * (k : ℝ) + 2) * (Real.cos u) ^ (2 * (k + 1)))
        volume 0 (Real.pi / 2) :=
      ((Real.continuous_cos.pow (2 * (k + 1))).const_mul _).intervalIntegrable 0 (Real.pi / 2)
    have hint2 : IntervalIntegrable (fun u ↦ (2 * (k : ℝ) + 1) * (Real.cos u) ^ (2 * k))
        volume 0 (Real.pi / 2) :=
      ((Real.continuous_cos.pow (2 * k)).const_mul _).intervalIntegrable 0 (Real.pi / 2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    simp only [Real.sin_zero, zero_mul, Real.cos_pi_div_two, zero_pow (by omega : 2 * k + 1 ≠ 0),
      mul_zero, sub_self] at hftc
    rw [intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hstep : ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.cos u) ^ (2 * (k + 1)) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
          ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.cos u) ^ (2 * k) := by
      have hne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hne]
      linarith
    rw [hstep, ih]
    have hk1 : 0 < (k : ℝ) + 1 / 2 := by positivity
    have hk2 : 0 < (k : ℝ) + 1 := by positivity
    have hcast1 : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
    have hcast2 : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast1, hcast2, Real.Gamma_add_one hk1.ne', Real.Gamma_add_one hk2.ne']
    have hne1 : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hk2).ne'
    have hne2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hne1, hne2]

private lemma integral_cos_two_mul_pow_two_pi (k : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.cos (2 * φ)) ^ k =
      if Even k then
        2 * Real.sqrt Real.pi *
          (Real.Gamma (((k / 2 : ℕ) : ℝ) + 1 / 2) / Real.Gamma (((k / 2 : ℕ) : ℝ) + 1))
      else 0 := by
  have hcomp : ∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.cos (2 * φ)) ^ k =
      (2 : ℝ)⁻¹ * ∫ u in (0 : ℝ)..(4 * Real.pi), (Real.cos u) ^ k := by
    have h : ∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.cos (2 * φ)) ^ k =
        (2 : ℝ)⁻¹ • ∫ u in ((2 : ℝ) * 0)..((2 : ℝ) * (2 * Real.pi)), (Real.cos u) ^ k :=
      intervalIntegral.integral_comp_mul_left (fun u ↦ (Real.cos u) ^ k) (by norm_num)
    simpa [mul_zero, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring, smul_eq_mul] using h
  have hper : Function.Periodic (fun u : ℝ ↦ (Real.cos u) ^ k) (2 * Real.pi) := fun u ↦ by
    simp [Real.cos_add_two_pi]
  have h4pi : ∫ u in (0 : ℝ)..(4 * Real.pi), (Real.cos u) ^ k =
      2 * ∫ u in (0 : ℝ)..(2 * Real.pi), (Real.cos u) ^ k := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_cos.pow k).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      ((Real.continuous_cos.pow k).intervalIntegrable
        (μ := volume) (2 * Real.pi) (4 * Real.pi))).symm
    have hshift : ∫ u in (2 * Real.pi)..(4 * Real.pi), (Real.cos u) ^ k =
        ∫ u in (0 : ℝ)..(2 * Real.pi), (Real.cos u) ^ k := by
      have h := intervalIntegral.integral_comp_mul_deriv'
        (f := fun u : ℝ ↦ u + 2 * Real.pi) (f' := fun _ ↦ 1)
        (g := fun u : ℝ ↦ (Real.cos u) ^ k)
        (a := 0) (b := 2 * Real.pi)
        (fun u _ ↦ (hasDerivAt_id' u).add_const (2 * Real.pi))
        continuous_const.continuousOn
        (Real.continuous_cos.pow k).continuousOn
      simp only [zero_add, mul_one, Function.comp_apply, Real.cos_add_two_pi] at h
      rw [show 2 * Real.pi + 2 * Real.pi = 4 * Real.pi by ring] at h
      exact h.symm
    dsimp only [Pi.pow_apply] at hsplit
    rw [hsplit, hshift]; ring
  have h2pi : ∫ u in (0 : ℝ)..(2 * Real.pi), (Real.cos u) ^ k =
      (∫ u in (0 : ℝ)..Real.pi, (Real.cos u) ^ k) +
        (∫ u in Real.pi..(2 * Real.pi), (Real.cos u) ^ k) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_cos.pow k).intervalIntegrable (μ := volume) 0 Real.pi)
      ((Real.continuous_cos.pow k).intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))).symm
  have hpi2 : ∫ u in Real.pi..(2 * Real.pi), (Real.cos u) ^ k =
      (-1 : ℝ) ^ k * ∫ u in (0 : ℝ)..Real.pi, (Real.cos u) ^ k := by
    have hshift : ∫ u in Real.pi..(2 * Real.pi), (Real.cos u) ^ k =
        ∫ u in (0 : ℝ)..Real.pi, (Real.cos (u + Real.pi)) ^ k := by
      have h := intervalIntegral.integral_comp_add_right (fun u ↦ (Real.cos u) ^ k) Real.pi
        (a := 0) (b := Real.pi)
      simpa [zero_add, two_mul] using h.symm
    rw [hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [Real.cos_add_pi, neg_eq_neg_one_mul, mul_pow]
  have hpi_half : ∫ u in (0 : ℝ)..Real.pi, (Real.cos u) ^ k =
      (∫ u in (0 : ℝ)..(Real.pi / 2), (Real.cos u) ^ k) +
        (-1 : ℝ) ^ k * ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.cos u) ^ k := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_cos.pow k).intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      ((Real.continuous_cos.pow k).intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
    have hrefl : ∫ u in (Real.pi / 2)..Real.pi, (Real.cos u) ^ k =
        (-1 : ℝ) ^ k * ∫ u in (0 : ℝ)..(Real.pi / 2), (Real.cos u) ^ k := by
      have h := intervalIntegral.integral_comp_sub_left (fun u ↦ (Real.cos u) ^ k) Real.pi
        (a := Real.pi / 2) (b := Real.pi)
      simp only [sub_self, sub_half] at h
      rw [← h, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [Real.cos_pi_sub, neg_eq_neg_one_mul, mul_pow]
      simp [← mul_pow]
    dsimp only [Pi.pow_apply] at hsplit
    rw [hsplit, hrefl]
  rw [hcomp, h4pi, h2pi, hpi2, hpi_half]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hev : Even (j + j) := ⟨j, rfl⟩
    simp only [hev, ↓reduceIte]
    rw [show (j + j) / 2 = j by omega, hev.neg_one_pow,
      show j + j = 2 * j by omega, integral_cos_pow_two_mul_half_pi j]
    ring
  · have hodd : ¬Even (2 * j + 1) := Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
    split_ifs with hev
    · exact False.elim (hodd hev)
    · rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow]
      ring

private lemma integral_exp_neg_mul_cos_two_mul (a : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.exp (-a * Real.cos (2 * φ)) =
      ∑' j : ℕ, 2 * Real.sqrt Real.pi *
        (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
        (a ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
  let f : ℕ → ℝ → ℝ := fun k φ ↦ (-a * Real.cos (2 * φ)) ^ k / (k.factorial : ℝ)
  have hf_int : ∀ k : ℕ, IntervalIntegrable (f k) volume 0 (2 * Real.pi) := fun k ↦ by
    have hcont : Continuous (f k) := by dsimp only [f]; fun_prop
    exact hcont.intervalIntegrable 0 (2 * Real.pi)
  have hsum_pt : ∀ φ ∈ uIoc (0 : ℝ) (2 * Real.pi),
      HasSum (fun k ↦ f k φ) (Real.exp (-a * Real.cos (2 * φ))) := fun φ _ ↦ by
    simpa [f, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-a * Real.cos (2 * φ))
  have hu : Summable (fun k : ℕ ↦ |a| ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial |a|
  have hbound : ∀ (k : ℕ) (φ : ℝ), φ ∈ uIoc (0 : ℝ) (2 * Real.pi) →
      ‖f k φ‖ ≤ |a| ^ k / (k.factorial : ℝ) := fun k φ _ ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k.factorial)]
    have hcos : |Real.cos (2 * φ)| ≤ 1 := Real.abs_cos_le_one _
    have hpow : (|a| * |Real.cos (2 * φ)|) ^ k ≤ |a| ^ k := by
      simpa using pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg a) hcos) k
    exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
  have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (fun k (_ : ℝ) ↦ |a| ^ k / (k.factorial : ℝ))
    (fun k ↦ by
      rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact (hf_int k).1.aestronglyMeasurable)
    (fun k ↦ ae_of_all _ fun φ hφ ↦ hbound k φ hφ)
    (ae_of_all _ fun _ _ ↦ hu)
    intervalIntegrable_const
    (ae_of_all _ hsum_pt)
  rw [← hswap.tsum_eq]
  have hterm : ∀ k : ℕ, ∫ φ in (0 : ℝ)..(2 * Real.pi), f k φ =
      if Even k then
        2 * Real.sqrt Real.pi *
          (Real.Gamma (((k / 2 : ℕ) : ℝ) + 1 / 2) / Real.Gamma (((k / 2 : ℕ) : ℝ) + 1)) *
          (a ^ k / (k.factorial : ℝ))
      else 0 := fun k ↦ by
    have hrew : (fun φ ↦ f k φ) = fun φ ↦
        ((-a) ^ k / (k.factorial : ℝ)) * (Real.cos (2 * φ)) ^ k := by
      ext φ; dsimp only [f]; rw [mul_pow]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_two_mul_pow_two_pi k]
    split_ifs with hk
    · rw [hk.neg_pow]; ring
    · ring
  simp_rw [hterm]
  rw [← tsum_even_add_odd]
  · have hodd0 : (∑' j : ℕ, (if Even (2 * j + 1) then
        2 * Real.sqrt Real.pi *
          (Real.Gamma ((((2 * j + 1) / 2 : ℕ) : ℝ) + 1 / 2) /
            Real.Gamma ((((2 * j + 1) / 2 : ℕ) : ℝ) + 1)) *
          (a ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
        else 0)) = 0 := by
      have hfn : (fun j : ℕ ↦ if Even (2 * j + 1) then
          2 * Real.sqrt Real.pi *
            (Real.Gamma ((((2 * j + 1) / 2 : ℕ) : ℝ) + 1 / 2) /
              Real.Gamma ((((2 * j + 1) / 2 : ℕ) : ℝ) + 1)) *
            (a ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
          else 0) = fun _ ↦ 0 := by
        ext j
        have hodd : ¬Even (2 * j + 1) := Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
        simp only [hodd, ↓reduceIte]
      rw [hfn, tsum_zero]
    rw [hodd0, add_zero]
    refine tsum_congr fun j ↦ ?_
    simp only [even_two_mul j, ↓reduceIte, Nat.mul_div_right j two_pos]
  · have hp : ∀ n : ℕ, 0 < Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1) := fun n ↦
      div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity))
    refine (((Real.summable_pow_div_factorial |a|).mul_left (2 * Real.pi)).comp_injective
      (i := fun j : ℕ ↦ 2 * j) (fun j₁ j₂ h ↦ by dsimp at h; omega)).of_nonneg_of_le
      (fun j ↦ by
        simp only [even_two_mul j, ↓reduceIte]
        have ha : 0 ≤ a ^ (2 * j) := (even_two_mul j).pow_nonneg a
        exact mul_nonneg (mul_nonneg (by positivity) (hp _).le)
          (div_nonneg ha (Nat.cast_nonneg _))) fun j ↦ ?_
    simp only [even_two_mul j, ↓reduceIte, Function.comp_apply]
    rw [← (even_two_mul j).pow_abs a]
    have hpi : 2 * Real.sqrt Real.pi * Real.sqrt Real.pi = 2 * Real.pi := by
      have := Real.mul_self_sqrt Real.pi_pos.le; linarith
    calc 2 * Real.sqrt Real.pi *
          (Real.Gamma (((2 * j / 2 : ℕ) : ℝ) + 1 / 2) /
            Real.Gamma (((2 * j / 2 : ℕ) : ℝ) + 1)) *
          (|a| ^ (2 * j) / ((2 * j).factorial : ℝ))
        ≤ 2 * Real.sqrt Real.pi * Real.sqrt Real.pi *
            (|a| ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
          gcongr
          induction (2 * j / 2) with
          | zero =>
            rw [Nat.cast_zero, zero_add, zero_add, Real.Gamma_one_half_eq, Real.Gamma_one, div_one]
          | succ m ihm =>
            have hm1 : 0 < (m : ℝ) + 1 / 2 := by positivity
            have hm2 : 0 < (m : ℝ) + 1 := by positivity
            have hc1 : ((m + 1 : ℕ) : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 := by push_cast; ring
            have hc2 : ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 := by push_cast; ring
            rw [hc1, hc2, Real.Gamma_add_one hm1.ne', Real.Gamma_add_one hm2.ne']
            calc ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) /
                  (((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1))
                = (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) *
                    (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + 1)) :=
                  (div_mul_div_comm _ _ _ _).symm
              _ ≤ 1 * Real.sqrt Real.pi := by
                  gcongr
                  rw [div_le_one hm2]; linarith
              _ = Real.sqrt Real.pi := one_mul _
      _ = 2 * Real.pi * (|a| ^ (2 * j) / ((2 * j).factorial : ℝ)) := by rw [hpi]
  · refine (((Real.summable_pow_div_factorial |a|).mul_left (2 * Real.pi)).comp_injective
      (i := fun j : ℕ ↦ 2 * j + 1) (fun j₁ j₂ h ↦ by dsimp at h; omega)).of_nonneg_of_le
      (fun j ↦ by
        have hodd : ¬Even (2 * j + 1) := Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
        rw [ite_eq_right hodd])
      (fun j ↦ by
        have hodd : ¬Even (2 * j + 1) := Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
        refine le_trans ?_ (by dsimp only [Function.comp_apply]; positivity :
          (0 : ℝ) ≤ ((fun i ↦ 2 * Real.pi * (|a| ^ i / (i.factorial : ℝ))) ∘ fun j ↦ 2 * j + 1) j)
        simp [hodd])

private lemma integral_zero_one_one_sub_sq_pow_mul_pow (n k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ n * t ^ (2 * k) =
      (n.factorial : ℝ) * Real.Gamma ((k : ℝ) + 1 / 2) /
        (2 * Real.Gamma ((n : ℝ) + (k : ℝ) + 3 / 2)) := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
    rw [Nat.cast_zero, zero_add, integral_pow, one_pow, zero_pow (by omega), sub_zero]
    have hk : 0 < (k : ℝ) + 1 / 2 := by positivity
    have hcast : ((2 * k : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1 / 2) := by push_cast; ring
    have hg : (k : ℝ) + 3 / 2 = ((k : ℝ) + 1 / 2) + 1 := by ring
    rw [hg, Real.Gamma_add_one hk.ne', hcast]
    have hne : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
    have hk2 : 2 * ((k : ℝ) + 1 / 2) ≠ 0 := by positivity
    field_simp [hne, hk2]
  | succ n ih =>
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ (n + 1) * (s ^ (2 * k + 1) / (2 * (k : ℝ) + 1)))
          ((1 - t ^ 2) ^ (n + 1) * t ^ (2 * k) -
            (2 * ((n + 1 : ℕ) : ℝ) / (2 * (k : ℝ) + 1)) *
              ((1 - t ^ 2) ^ n * t ^ (2 * (k + 1)))) t := fun t _ ↦ by
      have hu : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (1 - t ^ 2) ^ n * (-(2 * t))) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * t)) t := by
          simpa using ((hasDerivAt_id' t).pow 2).const_sub 1
        exact (h1.pow (n + 1)).congr_deriv (by simp)
      have hv : HasDerivAt (fun s : ℝ ↦ s ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
          (t ^ (2 * k)) t := by
        have h1 := (hasDerivAt_id' t).pow (2 * k + 1)
        have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
        have hne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
        refine (h1.div_const (2 * (k : ℝ) + 1)).congr_deriv ?_
        simp only [Nat.add_sub_cancel, hcast]
        field_simp [hne]
      refine (hu.mul hv).congr_deriv ?_
      have hpow : t ^ (2 * k + 1) * t = t ^ (2 * (k + 1)) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']; ring
      calc (((n + 1 : ℕ) : ℝ) * (1 - t ^ 2) ^ n * -(2 * t)) *
              (t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) +
            (1 - t ^ 2) ^ (n + 1) * t ^ (2 * k)
          = (1 - t ^ 2) ^ (n + 1) * t ^ (2 * k) -
              (2 * ((n + 1 : ℕ) : ℝ) / (2 * (k : ℝ) + 1)) *
                ((1 - t ^ 2) ^ n * (t ^ (2 * k + 1) * t)) := by ring
        _ = _ := by rw [hpow]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (n + 1) * t ^ (2 * k))
        volume 0 1 := by
      have hc : Continuous (fun t : ℝ ↦ (1 - t ^ 2) ^ (n + 1) * t ^ (2 * k)) := by fun_prop
      exact hc.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t : ℝ ↦
        (2 * ((n + 1 : ℕ) : ℝ) / (2 * (k : ℝ) + 1)) *
          ((1 - t ^ 2) ^ n * t ^ (2 * (k + 1)))) volume 0 1 := by
      have hc : Continuous (fun t : ℝ ↦
          (2 * ((n + 1 : ℕ) : ℝ) / (2 * (k : ℝ) + 1)) *
            ((1 - t ^ 2) ^ n * t ^ (2 * (k + 1)))) := by fun_prop
      exact hc.intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero n), zero_mul,
      zero_pow (by omega : 2 * k + 1 ≠ 0), zero_div, mul_zero] at hftc
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    have hstep : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (n + 1) * t ^ (2 * k) =
        (2 * ((n + 1 : ℕ) : ℝ) / (2 * (k : ℝ) + 1)) *
          ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ n * t ^ (2 * (k + 1)) := by linarith
    rw [hstep, ih (k + 1)]
    have hk1 : 0 < (k : ℝ) + 1 / 2 := by positivity
    have hnk : 0 < (n : ℝ) + (k : ℝ) + 3 / 2 := by positivity
    have hc1 : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
    have hc2 : ((n + 1 : ℕ) : ℝ) + (k : ℝ) + 3 / 2 = ((n : ℝ) + (k : ℝ) + 3 / 2) + 1 := by
      push_cast; ring
    have hc3 : (n : ℝ) + ((k + 1 : ℕ) : ℝ) + 3 / 2 = ((n : ℝ) + (k : ℝ) + 3 / 2) + 1 := by
      push_cast; ring
    rw [hc1, hc2, hc3, Real.Gamma_add_one hk1.ne', Real.Gamma_add_one hnk.ne',
      Nat.factorial_succ, Nat.cast_mul]
    have hne1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have hne2 : Real.Gamma (((n : ℝ) + (k : ℝ) + 3 / 2) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hne1, hne2]

private lemma gamma_add_one_half_div_two_mul_factorial (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) / ((2 * k).factorial : ℝ) =
      Real.sqrt Real.pi * ((1 / 2 : ℝ) ^ (2 * k) / (k.factorial : ℝ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_zero, mul_one, Real.Gamma_one_half_eq]
  | succ k ih =>
    have hk : 0 < (k : ℝ) + 1 / 2 := by positivity
    have hc1 : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
    have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [hc1, Real.Gamma_add_one hk.ne', hfac, Nat.factorial_succ]
    push_cast
    calc ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) /
          ((2 * (k : ℝ) + 2) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ)))
        = (((k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1))) *
            (Real.Gamma ((k : ℝ) + 1 / 2) / ((2 * k).factorial : ℝ)) := by
          rw [← mul_assoc (2 * (k : ℝ) + 2), ← div_mul_div_comm]
      _ = (((k : ℝ) + 1 / 2) / ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1))) *
            (Real.sqrt Real.pi * ((1 / 2 : ℝ) ^ (2 * k) / (k.factorial : ℝ))) := by rw [ih]
      _ = Real.sqrt Real.pi *
            ((1 / 2 : ℝ) ^ (2 * (k + 1)) / (((k : ℝ) + 1) * (k.factorial : ℝ))) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
          have hne1 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
          have hne2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
          have hne3 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          field_simp [hne1, hne2, hne3]

private lemma integral_neg_one_one_one_sub_sq_pow_mul_exp (j : ℕ) (κ : ℝ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (2 * j) * Real.exp (κ * t) =
      Real.sqrt Real.pi * ((2 * j).factorial : ℝ) *
        (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)}
          ((κ / 2) ^ 2 : ℝ)).re := by
  let f : ℕ → ℝ → ℝ := fun m t ↦ (1 - t ^ 2) ^ (2 * j) * ((κ * t) ^ m / (m.factorial : ℝ))
  have hf_int : ∀ m : ℕ, IntervalIntegrable (f m) volume (-1) 1 := fun m ↦ by
    have hc : Continuous (f m) := by dsimp only [f]; fun_prop
    exact hc.intervalIntegrable (-1) 1
  have hsum_pt : ∀ t ∈ uIoc (-1 : ℝ) 1,
      HasSum (fun m ↦ f m t) ((1 - t ^ 2) ^ (2 * j) * Real.exp (κ * t)) := fun t _ ↦ by
    have hexp : HasSum (fun m : ℕ ↦ (κ * t) ^ m / (m.factorial : ℝ)) (Real.exp (κ * t)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (κ * t)
    exact hexp.mul_left ((1 - t ^ 2) ^ (2 * j))
  have hu : Summable (fun m : ℕ ↦ |κ| ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial |κ|
  have hbound : ∀ (m : ℕ) (t : ℝ), t ∈ uIoc (-1 : ℝ) 1 →
      ‖f m t‖ ≤ |κ| ^ m / (m.factorial : ℝ) := fun m t ht ↦ by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have htsq_le : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have htsq : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr htsq_le
    have htsq1 : 1 - t ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg t)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg htsq, abs_div, abs_pow, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial)]
    have h1 : (1 - t ^ 2) ^ (2 * j) ≤ 1 := pow_le_one₀ htsq htsq1
    have h2 : (|κ| * |t|) ^ m ≤ |κ| ^ m := by
      simpa using pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg κ) ht1) m
    calc (1 - t ^ 2) ^ (2 * j) * ((|κ| * |t|) ^ m / (m.factorial : ℝ))
        ≤ 1 * (|κ| ^ m / (m.factorial : ℝ)) := by gcongr
      _ = |κ| ^ m / (m.factorial : ℝ) := one_mul _
  have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (fun m (_ : ℝ) ↦ |κ| ^ m / (m.factorial : ℝ))
    (fun m ↦ by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (hf_int m).1.aestronglyMeasurable)
    (fun m ↦ ae_of_all _ fun t ht ↦ hbound m t ht)
    (ae_of_all _ fun _ _ ↦ hu)
    intervalIntegrable_const
    (ae_of_all _ hsum_pt)
  rw [← hswap.tsum_eq]
  have hterm : ∀ m : ℕ, ∫ t in (-1 : ℝ)..1, f m t =
      if Even m then
        Real.sqrt Real.pi * ((2 * j).factorial : ℝ) *
          (((κ / 2) ^ 2) ^ (m / 2) / (((m / 2).factorial : ℝ) *
            Real.Gamma (2 * (j : ℝ) + 3 / 2 + ((m / 2 : ℕ) : ℝ))))
      else 0 := fun m ↦ by
    have hrew : (fun t ↦ f m t) = fun t ↦
        (κ ^ m / (m.factorial : ℝ)) * ((1 - t ^ 2) ^ (2 * j) * t ^ m) := by
      ext t; dsimp only [f]; rw [mul_pow]; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (by
        have hc : Continuous (fun t : ℝ ↦ (1 - t ^ 2) ^ (2 * j) * t ^ m) := by fun_prop
        exact hc.intervalIntegrable (μ := volume) (-1) 0)
      (by
        have hc : Continuous (fun t : ℝ ↦ (1 - t ^ 2) ^ (2 * j) * t ^ m) := by fun_prop
        exact hc.intervalIntegrable (μ := volume) 0 1)).symm
    have hneg : ∫ t in (-1 : ℝ)..0, (1 - t ^ 2) ^ (2 * j) * t ^ m =
        (-1 : ℝ) ^ m * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (2 * j) * t ^ m := by
      have hsub : ∫ t in (-1 : ℝ)..0, (1 - (-t) ^ 2) ^ (2 * j) * (-t) ^ m =
          ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (2 * j) * t ^ m := by
        have h := intervalIntegral.integral_comp_neg
          (fun t : ℝ ↦ (1 - t ^ 2) ^ (2 * j) * t ^ m) (a := -1) (b := 0)
        simpa only [neg_zero, neg_neg] using h
      rw [← hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [neg_sq, neg_eq_neg_one_mul t, mul_pow]
      calc (1 - t ^ 2) ^ (2 * j) * t ^ m
          = ((-1 : ℝ) * -1) ^ m * (1 - t ^ 2) ^ (2 * j) * t ^ m := by norm_num
        _ = (-1 : ℝ) ^ m * ((1 - t ^ 2) ^ (2 * j) * ((-1) ^ m * t ^ m)) := by
            rw [mul_pow]; ring
    rw [hsplit, hneg]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : Even (k + k) := ⟨k, rfl⟩
      simp only [hev, ↓reduceIte]
      rw [hev.neg_one_pow,
        show k + k = 2 * k by omega, Nat.mul_div_right k two_pos,
        integral_zero_one_one_sub_sq_pow_mul_pow (2 * j) k]
      have hgam := gamma_add_one_half_div_two_mul_factorial k
      have hcast : ((2 * j : ℕ) : ℝ) + (k : ℝ) + 3 / 2 = 2 * (j : ℝ) + 3 / 2 + (k : ℝ) := by
        push_cast; ring
      rw [hcast]
      have hfac2k : ((2 * k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
      have hgam_eq : Real.Gamma ((k : ℝ) + 1 / 2) =
          Real.sqrt Real.pi * ((1 / 2 : ℝ) ^ (2 * k) / (k.factorial : ℝ)) *
            ((2 * k).factorial : ℝ) :=
        (div_eq_iff hfac2k).mp hgam
      rw [hgam_eq, pow_mul]
      have hgam_pos : Real.Gamma (2 * (j : ℝ) + 3 / 2 + (k : ℝ)) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hfac2k, hgam_pos, hk_fac]
      rw [pow_mul (1 / 2 : ℝ) 2 k, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num,
        ← mul_pow, div_eq_mul_inv]
      ring
    · have hodd : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
      simp only [hodd, ↓reduceIte]
      rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow]
      ring
  simp_rw [hterm]
  have hsum_hg := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re
    (2 * (j : ℝ) + 3 / 2) ((κ / 2) ^ 2)
  rw [← hsum_hg.tsum_eq, ← tsum_mul_left, ← tsum_even_add_odd]
  · have hodd0 : (∑' k : ℕ, (if Even (2 * k + 1) then
        Real.sqrt Real.pi * ((2 * j).factorial : ℝ) *
          (((κ / 2) ^ 2) ^ ((2 * k + 1) / 2) / ((((2 * k + 1) / 2).factorial : ℝ) *
            Real.Gamma (2 * (j : ℝ) + 3 / 2 + (((2 * k + 1) / 2 : ℕ) : ℝ))))
        else 0)) = 0 := by
      have hfn : (fun k : ℕ ↦ if Even (2 * k + 1) then
          Real.sqrt Real.pi * ((2 * j).factorial : ℝ) *
            (((κ / 2) ^ 2) ^ ((2 * k + 1) / 2) / ((((2 * k + 1) / 2).factorial : ℝ) *
              Real.Gamma (2 * (j : ℝ) + 3 / 2 + (((2 * k + 1) / 2 : ℕ) : ℝ))))
          else 0) = fun _ ↦ 0 := by
        ext k
        have hodd : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
        simp only [hodd, ↓reduceIte]
      rw [hfn, tsum_zero]
    rw [hodd0, add_zero]
    refine tsum_congr fun k ↦ ?_
    simp only [even_two_mul k, ↓reduceIte, Nat.mul_div_right k two_pos]
  · refine (hsum_hg.summable.mul_left (Real.sqrt Real.pi * ((2 * j).factorial : ℝ))).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
    split_ifs
    · rw [Nat.mul_div_right k two_pos]
    · have := Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (j : ℝ) + 3 / 2 + (k : ℝ))
      positivity
  · refine (hsum_hg.summable.mul_left (Real.sqrt Real.pi * ((2 * j).factorial : ℝ))).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
    have hodd : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp only [hodd, ↓reduceIte]
    have := Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (j : ℝ) + 3 / 2 + (k : ℝ))
    positivity

private lemma integral_sin_pow_mul_exp_cos (j : ℕ) (κ : ℝ) :
    ∫ ψ in (0 : ℝ)..Real.pi,
      Real.sin ψ * (Real.sin ψ) ^ (4 * j) * Real.exp (κ * Real.cos ψ) =
      Real.sqrt Real.pi * ((2 * j).factorial : ℝ) *
        (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)}
          ((κ / 2) ^ 2 : ℝ)).re := by
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (f := Real.cos) (f' := fun ψ ↦ -Real.sin ψ)
    (g := fun t ↦ (1 - t ^ 2) ^ (2 * j) * Real.exp (κ * t))
    (a := 0) (b := Real.pi)
    (fun ψ _ ↦ Real.hasDerivAt_cos ψ)
    (Real.continuous_sin.neg.continuousOn)
    (by
      have hc : Continuous (fun t : ℝ ↦ (1 - t ^ 2) ^ (2 * j) * Real.exp (κ * t)) := by fun_prop
      exact hc.continuousOn)
  simp only [Real.cos_zero, Real.cos_pi, Function.comp_apply] at hcomp
  rw [intervalIntegral.integral_symm (-1) 1] at hcomp
  have hrew : (fun ψ ↦ (1 - Real.cos ψ ^ 2) ^ (2 * j) * Real.exp (κ * Real.cos ψ) * -Real.sin ψ) =
      fun ψ ↦ -(Real.sin ψ * (Real.sin ψ) ^ (4 * j) * Real.exp (κ * Real.cos ψ)) := by
    ext ψ
    have hsq : 1 - Real.cos ψ ^ 2 = Real.sin ψ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ψ]
    rw [hsq, ← pow_mul, show 2 * (2 * j) = 4 * j by omega]
    ring
  rw [hrew, intervalIntegral.integral_neg] at hcomp
  linarith [integral_neg_one_one_one_sub_sq_pow_mul_exp j κ]

/-! ### 3. Exact Spherical Normalization and Kent Probability Measure (`§2.1`) -/

private lemma hausdorffMeasure_two_singleton (p : EuclideanSpace ℝ (Fin 3)) :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) {p} = 0 := by
  let g : WithLp 2 (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ p + WithLp.toLp 2 ![q.ofLp.1, q.ofLp.2, 0]
  let dg : WithLp 2 (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v : WithLp 2 (ℝ × ℝ) ↦ WithLp.toLp 2 ![v.ofLp.1, v.ofLp.2, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  have himg : g '' ({0} : Set (WithLp 2 (ℝ × ℝ))) = {p} := by
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left, g]
    constructor
    · rintro rfl; ext i; fin_cases i <;> simp
    · rintro rfl; ext i; fin_cases i <;> simp
  have hhas : ∀ q : WithLp 2 (ℝ × ℝ), HasFDerivAt g dg q := fun q ↦ by
    rw [hasFDerivAt_iff_tendsto]
    have hdiff_eq : ∀ q' : WithLp 2 (ℝ × ℝ),
        g q' - g q - dg (q' - q) = 0 := fun q' ↦ by
      ext i; fin_cases i <;> simp [g, dg]
    simp only [hdiff_eq, norm_zero, mul_zero]
    exact tendsto_const_nhds
  have hinj_dg : Function.Injective dg := by
    intro u v huv
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0) huv
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1) huv
    simp only [dg, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact WithLp.ofLp_injective (p := 2) (Prod.ext h0 h1)
  have hfin : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have harea := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
    (f := g) (measurableSet_singleton 0)
    (fun q _ ↦ (hhas q).differentiableAt)
    (fun q _ ↦ by rw [(hhas q).fderiv]; exact hinj_dg)
    (fun q₁ hq₁ q₂ hq₂ _ ↦ by
      simp only [Set.mem_singleton_iff] at hq₁ hq₂
      exact hq₁.trans hq₂.symm)
    (fun _ ↦ 1)
  rw [himg, hfin, MeasureTheory.setLIntegral_measure_zero {0} _ (measure_singleton 0)] at harea
  simpa using harea

private lemma hausdorff_sphere_diff_sphericalBondMap_eq_zero :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \
        (sphericalBondMap '' (WithLp.toLp 2 '' (Ioo (0 : ℝ) Real.pi ×ˢ Ioo 0 (2 * Real.pi))))) =
      0 := by
  let S₀ : Set (WithLp 2 (ℝ × ℝ)) :=
    WithLp.toLp 2 '' (Ioo (0 : ℝ) Real.pi ×ˢ Ioo 0 (2 * Real.pi))
  let L₀ : Set (WithLp 2 (ℝ × ℝ)) :=
    WithLp.toLp 2 '' (Ioo (0 : ℝ) Real.pi ×ˢ {0})
  have hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \ (sphericalBondMap '' S₀) ⊆
      ({WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, -1]} :
        Set (EuclideanSpace ℝ (Fin 3))) ∪ (sphericalBondMap '' L₀) := by
    intro z hz
    obtain ⟨⟨ψ, χ⟩, ⟨hψ, hχ⟩, hpt⟩ :=
      surjOn_sphericalBondPoint
        (a := (⟨z, hz.1⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (mem_univ _)
    have hz_eq : z = sphericalBondVec ψ χ := congrArg Subtype.val hpt.symm
    rcases eq_or_lt_of_le hψ.1 with rfl | hψ0
    · left; left
      ext i; fin_cases i <;> simp [hz_eq, sphericalBondVec_apply]
    · rcases eq_or_lt_of_le hψ.2 with rfl | hψπ
      · left; right
        ext i; fin_cases i <;> simp [hz_eq, sphericalBondVec_apply]
      · rcases eq_or_lt_of_le hχ.1 with rfl | hχ0
        · right
          exact ⟨WithLp.toLp 2 (ψ, 0), ⟨(ψ, 0), ⟨⟨hψ0, hψπ⟩, rfl⟩, rfl⟩, hz_eq.symm⟩
        · exfalso
          exact hz.2 ⟨WithLp.toLp 2 (ψ, χ),
            ⟨(ψ, χ), ⟨⟨hψ0, hψπ⟩, ⟨hχ0, hχ.2⟩⟩, rfl⟩, hz_eq.symm⟩
  have hpair_zero : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3)))
      ({WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, -1]} :
        Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
    have hunion : ({WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, -1]} :
        Set (EuclideanSpace ℝ (Fin 3))) =
        {WithLp.toLp 2 ![0, 0, 1]} ∪ {WithLp.toLp 2 ![0, 0, -1]} := rfl
    rw [hunion]
    exact measure_union_null (hausdorffMeasure_two_singleton _) (hausdorffMeasure_two_singleton _)
  have hL₀_pre : (@WithLp.ofLp 2 (ℝ × ℝ)) ⁻¹' (Ioo (0 : ℝ) Real.pi ×ˢ {0}) = L₀ := by
    ext p
    constructor
    · intro hp
      exact ⟨WithLp.ofLp p, hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq
  have hL₀_meas : MeasurableSet L₀ := by
    rw [← hL₀_pre]
    exact (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable
      (measurableSet_Ioo.prod (measurableSet_singleton 0))
  have hL₀_vol : (volume : Measure (WithLp 2 (ℝ × ℝ))) L₀ = 0 := by
    have hmp := (WithLp.volume_preserving_ofLp (U := ℝ) (V := ℝ))
    rw [← hL₀_pre, hmp.measure_preimage
      (measurableSet_Ioo.prod (measurableSet_singleton 0)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hL₀_img_zero :
      (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (sphericalBondMap '' L₀) = 0 := by
    have hfin : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
    have harea := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
      (f := sphericalBondMap) hL₀_meas
      (fun p _ ↦ differentiableAt_sphericalBondMap p)
      (fun p hp ↦ by
        obtain ⟨⟨ψ, χ⟩, ⟨hψ, _⟩, rfl⟩ := hp
        exact injective_fderiv_sphericalBondMap hψ)
      (fun p hp q hq hpq ↦ by
        obtain ⟨⟨ψ₁, χ₁⟩, ⟨hψ₁, hχ₁⟩, rfl⟩ := hp
        obtain ⟨⟨ψ₂, χ₂⟩, ⟨hψ₂, hχ₂⟩, rfl⟩ := hq
        simp only [Set.mem_singleton_iff] at hχ₁ hχ₂
        subst hχ₁; subst hχ₂
        have heq := injOn_sphericalBondPoint
          (x₁ := (ψ₁, 0)) ⟨hψ₁, left_mem_Ico.mpr (by positivity)⟩
          (x₂ := (ψ₂, 0)) ⟨hψ₂, left_mem_Ico.mpr (by positivity)⟩ (Subtype.ext hpq)
        exact congrArg (WithLp.toLp 2) heq)
      (fun _ ↦ 1)
    rw [hfin, MeasureTheory.setLIntegral_measure_zero L₀ _ hL₀_vol] at harea
    simpa using harea
  exact measure_mono_null hsub (by simp [measure_union_null, hpair_zero, hL₀_img_zero])

/-- **Spherical-coordinate integration formula on `S²`**: for any continuous function
`f : EuclideanSpace ℝ (Fin 3) → ℝ`,
`∫ y : S², f y dσ(y) = ∫ ψ in 0..π, ∫ χ in 0..2π, sin ψ * f (sphericalBondVec ψ χ)`. -/
theorem integral_toSphere_eq_double_integral
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : Continuous f) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      f (y : EuclideanSpace ℝ (Fin 3)) ∂MeasureTheory.volume.toSphere =
    ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
      Real.sin ψ * f (sphericalBondVec ψ χ) := by
  have hfin3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  have h_eq_haus :
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f (y : EuclideanSpace ℝ (Fin 3)) ∂MeasureTheory.volume.toSphere =
      ∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f z ∂(μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) := by
    rw [← integral_subtype_comap Metric.isClosed_sphere.measurableSet f]
    have hcomap : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
        (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).comap (↑) := by
      have h := TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure
        (E := EuclideanSpace ℝ (Fin 3))
      rwa [hfin3] at h
    rw [hcomap]
  let S₀ : Set (WithLp 2 (ℝ × ℝ)) :=
    WithLp.toLp 2 '' (Ioo (0 : ℝ) Real.pi ×ˢ Ioo 0 (2 * Real.pi))
  have hS₀_pre : (@WithLp.ofLp 2 (ℝ × ℝ)) ⁻¹'
      (Ioo (0 : ℝ) Real.pi ×ˢ Ioo 0 (2 * Real.pi)) = S₀ := by
    ext p
    constructor
    · intro hp; exact ⟨WithLp.ofLp p, hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact hq
  have hS₀_meas : MeasurableSet S₀ := by
    rw [← hS₀_pre]
    exact (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have h_sub_sphere : sphericalBondMap '' S₀ ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rintro z ⟨p, _, rfl⟩
    exact sphericalBondVec_mem_sphere _ _
  have h_ae_set : (sphericalBondMap '' S₀ : Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[μHE[2]]
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr h_sub_sphere],
      hausdorff_sphere_diff_sphericalBondMap_eq_zero⟩
  have hfin2 : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have h_area := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    (f := sphericalBondMap) hS₀_meas
    (fun p _ ↦ differentiableAt_sphericalBondMap p)
    (fun p hp ↦ by
      obtain ⟨⟨ψ, χ⟩, ⟨hψ, _⟩, rfl⟩ := hp
      exact injective_fderiv_sphericalBondMap hψ)
    (fun p hp q hq hpq ↦ by
      obtain ⟨⟨ψ₁, χ₁⟩, ⟨hψ₁, hχ₁⟩, rfl⟩ := hp
      obtain ⟨⟨ψ₂, χ₂⟩, ⟨hψ₂, hχ₂⟩, rfl⟩ := hq
      have heq := injOn_sphericalBondPoint
        (x₁ := (ψ₁, χ₁)) ⟨hψ₁, ⟨hχ₁.1.le, hχ₁.2⟩⟩
        (x₂ := (ψ₂, χ₂)) ⟨hψ₂, ⟨hχ₂.1.le, hχ₂.2⟩⟩ (Subtype.ext hpq)
      exact congrArg (WithLp.toLp 2) heq)
    f
  rw [hfin2] at h_area
  have h_chart :
      ∫ p in S₀, (fderiv ℝ sphericalBondMap p).normDet • f (sphericalBondMap p) =
      ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
        Real.sin ψ * f (sphericalBondVec ψ χ) := by
    have hmp := (WithLp.volume_preserving_ofLp (U := ℝ) (V := ℝ))
    let eLp : WithLp 2 (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toEquiv := WithLp.equiv 2 (ℝ × ℝ)
        continuous_toFun := WithLp.prod_continuous_ofLp 2 ℝ ℝ
        continuous_invFun := WithLp.prod_continuous_toLp 2 ℝ ℝ }
    have h_emb : MeasurableEmbedding (@WithLp.ofLp 2 (ℝ × ℝ)) := eLp.measurableEmbedding
    have h_pull : ∫ p in S₀,
          (fderiv ℝ sphericalBondMap p).normDet • f (sphericalBondMap p) =
        ∫ q in Ioo (0 : ℝ) Real.pi ×ˢ Ioo 0 (2 * Real.pi),
          |Real.sin q.1| * f (sphericalBondVec q.1 q.2) := by
      have h1 := hmp.setIntegral_preimage_emb h_emb
        (fun q : ℝ × ℝ ↦ |Real.sin q.1| * f (sphericalBondVec q.1 q.2))
        (Ioo (0 : ℝ) Real.pi ×ˢ Ioo 0 (2 * Real.pi))
      rw [hS₀_pre] at h1
      refine Eq.trans ?_ h1
      refine setIntegral_congr_fun hS₀_meas fun p _ ↦ ?_
      rw [normDet_fderiv_sphericalBondMap, smul_eq_mul, sphericalBondMap_apply]
    rw [h_pull, Measure.volume_eq_prod, setIntegral_prod]
    · simp_rw [← integral_Ioc_eq_integral_Ioo]
      rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
      refine intervalIntegral.integral_congr fun ψ hψ ↦ ?_
      rw [uIcc_of_le Real.pi_pos.le] at hψ
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine intervalIntegral.integral_congr fun χ _ ↦ ?_
      rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hψ)]
    · have hcont_prod : Continuous (fun q : ℝ × ℝ ↦
          |Real.sin q.1| * f (sphericalBondVec q.1 q.2)) := by
        have hvec : Continuous (fun q : ℝ × ℝ ↦ sphericalBondVec q.1 q.2) := by
          simp_rw [sphericalBondVec_def]
          fun_prop
        exact (Real.continuous_sin.abs.comp continuous_fst).mul (hf.comp hvec)
      have hsub_icc : Ioo (0 : ℝ) Real.pi ×ˢ Ioo 0 (2 * Real.pi) ⊆
          Icc ((0 : ℝ), (0 : ℝ)) (Real.pi, 2 * Real.pi) := by
        rw [← Set.Icc_prod_Icc]
        exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      exact hcont_prod.integrableOn_Icc.mono_set hsub_icc
  rw [h_eq_haus, ← setIntegral_congr_set h_ae_set, h_area, h_chart]

/-- **Exact spherical integral of the Kent kernel (`§2.1`)**:
`∫_{S²} exp(κ γ_{(3)}ᵀ x + β ((γ_{(1)}ᵀ x)² - (γ_{(2)}ᵀ x)²)) dσ(x) = c(κ, β)`
for every orthogonal matrix `Γ ∈ O(3)`. -/
theorem integral_toSphere_kentKernel_eq_kentNormConst (κ β : ℝ)
    {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      kentKernel κ β Γ (x : EuclideanSpace ℝ (Fin 3)) ∂MeasureTheory.volume.toSphere =
      kentNormConst κ β := by
  rw [integral_toSphere_kentKernel_eq_one_ident κ β hΓ,
    integral_toSphere_eq_double_integral _ (continuous_kentKernel κ β 1)]
  have hchart :
      ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
        Real.sin ψ * kentKernel κ β 1 (sphericalBondVec ψ χ) =
      ∫ ψ in (0 : ℝ)..Real.pi, ∫ χ in (0 : ℝ)..(2 * Real.pi),
        Real.sin ψ * Real.exp (κ * Real.cos ψ) *
          Real.exp (-(β * Real.sin ψ ^ 2) * Real.cos (2 * χ)) := by
    refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    refine intervalIntegral.integral_congr fun χ _ ↦ ?_
    rw [kentKernel_def]
    have hd0 : (1 : Matrix (Fin 3) (Fin 3) ℝ).col 0 ⬝ᵥ (sphericalBondVec ψ χ).ofLp =
        Real.sin ψ * Real.sin χ := by
      simp [Matrix.col_apply, dotProduct, Fin.sum_univ_three, sphericalBondVec_apply]
    have hd1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).col 1 ⬝ᵥ (sphericalBondVec ψ χ).ofLp =
        Real.sin ψ * Real.cos χ := by
      simp [Matrix.col_apply, dotProduct, Fin.sum_univ_three, sphericalBondVec_apply]
    have hd2 : (1 : Matrix (Fin 3) (Fin 3) ℝ).col 2 ⬝ᵥ (sphericalBondVec ψ χ).ofLp =
        Real.cos ψ := by
      simp [Matrix.col_apply, dotProduct, Fin.sum_univ_three, sphericalBondVec_apply]
    rw [hd0, hd1, hd2, Real.exp_add, ← mul_assoc]
    congr 2
    rw [Real.cos_two_mul']
    ring
  rw [hchart]
  let g : ℕ → ℝ → ℝ := fun j ψ ↦
    2 * Real.sqrt Real.pi *
      (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
      (β ^ (2 * j) / ((2 * j).factorial : ℝ)) *
      (Real.sin ψ * (Real.sin ψ) ^ (4 * j) * Real.exp (κ * Real.cos ψ))
  have hinner : ∀ ψ : ℝ,
      HasSum (fun j : ℕ ↦ g j ψ)
        (∫ χ in (0 : ℝ)..(2 * Real.pi),
          Real.sin ψ * Real.exp (κ * Real.cos ψ) *
            Real.exp (-(β * Real.sin ψ ^ 2) * Real.cos (2 * χ))) := fun ψ ↦ by
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_cos_two_mul]
    have hsum_χ : Summable (fun j : ℕ ↦
        2 * Real.sqrt Real.pi *
          (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
          ((β * Real.sin ψ ^ 2) ^ (2 * j) / ((2 * j).factorial : ℝ))) := by
      have h := (integral_exp_neg_mul_cos_two_mul (β * Real.sin ψ ^ 2))
      by_contra hns
      rw [tsum_eq_zero_of_not_summable hns] at h
      have hpos : 0 < ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.exp (-(β * Real.sin ψ ^ 2) * Real.cos (2 * φ)) := by
        refine intervalIntegral.integral_pos (by positivity)
          (by fun_prop) (fun _ _ ↦ (Real.exp_pos _).le)
          ⟨0, ⟨le_rfl, by positivity⟩, Real.exp_pos _⟩
      linarith
    refine (hsum_χ.hasSum.mul_left (Real.sin ψ * Real.exp (κ * Real.cos ψ))).congr_fun fun j ↦ ?_
    dsimp only [g]
    rw [mul_pow, ← pow_mul, show 2 * (2 * j) = 4 * j by omega]
    ring
  have hg_int : ∀ j : ℕ, IntervalIntegrable (g j) volume 0 Real.pi := fun j ↦ by
    have hc : Continuous (g j) := by dsimp only [g]; fun_prop
    exact hc.intervalIntegrable 0 Real.pi
  let M : ℕ → ℝ := fun j ↦
    2 * Real.pi * Real.exp |κ| * ((β ^ 2) ^ j / (j.factorial : ℝ))
  have hM_sum : Summable M :=
    (Real.summable_pow_div_factorial (β ^ 2)).mul_left (2 * Real.pi * Real.exp |κ|)
  have hg_bound : ∀ (j : ℕ) (ψ : ℝ), ψ ∈ uIoc (0 : ℝ) Real.pi → ‖g j ψ‖ ≤ M j := fun j ψ hψ ↦ by
    rw [uIoc_of_le Real.pi_pos.le] at hψ
    have hsin_nn : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_mem_Icc ⟨hψ.1.le, hψ.2⟩
    have hsin_le : Real.sin ψ ≤ 1 := Real.sin_le_one ψ
    have hcos_le : κ * Real.cos ψ ≤ |κ| := by
      calc κ * Real.cos ψ ≤ |κ * Real.cos ψ| := le_abs_self _
        _ = |κ| * |Real.cos ψ| := abs_mul κ _
        _ ≤ |κ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ψ) (abs_nonneg κ)
        _ = |κ| := mul_one _
    have hgam : Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1) ≤ Real.sqrt Real.pi := by
      induction j with
      | zero =>
        rw [Nat.cast_zero, zero_add, zero_add, Real.Gamma_one_half_eq, Real.Gamma_one, div_one]
      | succ m ihm =>
        have hm1 : 0 < (m : ℝ) + 1 / 2 := by positivity
        have hm2 : 0 < (m : ℝ) + 1 := by positivity
        have hc1 : ((m + 1 : ℕ) : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 := by push_cast; ring
        have hc2 : ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 := by push_cast; ring
        rw [hc1, hc2, Real.Gamma_add_one hm1.ne', Real.Gamma_add_one hm2.ne']
        calc ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) /
              (((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1))
            = (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) *
                (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + 1)) :=
              (div_mul_div_comm _ _ _ _).symm
          _ ≤ 1 * Real.sqrt Real.pi := by gcongr; rw [div_le_one hm2]; linarith
          _ = Real.sqrt Real.pi := one_mul _
    have hfac_le : (j.factorial : ℝ) ≤ ((2 * j).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    have hβ_nn : 0 ≤ β ^ (2 * j) := (even_two_mul j).pow_nonneg β
    have hg_nn : 0 ≤ g j ψ := by
      dsimp only [g]
      have h1 : 0 < Real.Gamma ((j : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
      have h2 : 0 < Real.Gamma ((j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nn]
    dsimp only [g, M]
    have hpi : 2 * Real.sqrt Real.pi * Real.sqrt Real.pi = 2 * Real.pi := by
      have := Real.mul_self_sqrt Real.pi_pos.le; linarith
    calc 2 * Real.sqrt Real.pi *
          (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
          (β ^ (2 * j) / ((2 * j).factorial : ℝ)) *
          (Real.sin ψ * Real.sin ψ ^ (4 * j) * Real.exp (κ * Real.cos ψ))
        ≤ 2 * Real.sqrt Real.pi * Real.sqrt Real.pi *
            ((β ^ 2) ^ j / (j.factorial : ℝ)) *
            (1 * 1 ^ (4 * j) * Real.exp |κ|) := by
          rw [pow_mul β 2 j]
          gcongr
      _ = 2 * Real.pi * Real.exp |κ| * ((β ^ 2) ^ j / (j.factorial : ℝ)) := by
          rw [hpi]; ring
  have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (fun j (_ : ℝ) ↦ M j)
    (fun j ↦ by rw [uIoc_of_le Real.pi_pos.le]; exact (hg_int j).1.aestronglyMeasurable)
    (fun j ↦ ae_of_all _ fun ψ hψ ↦ hg_bound j ψ hψ)
    (ae_of_all _ fun _ _ ↦ hM_sum)
    intervalIntegrable_const
    (ae_of_all _ fun ψ _ ↦ hinner ψ)
  rw [← hswap.tsum_eq, kentNormConst_def]
  refine tsum_congr fun j ↦ ?_
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul, integral_sin_pow_mul_exp_cos j κ, kentNormConstTerm_def]
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hfac2j : ((2 * j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * j))
  calc 2 * Real.sqrt Real.pi *
        (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
        (β ^ (2 * j) / ((2 * j).factorial : ℝ)) *
        (Real.sqrt Real.pi * ((2 * j).factorial : ℝ) *
          (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)}
            ((κ / 2) ^ 2 : ℝ)).re)
      = 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) *
          (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * β ^ (2 * j) *
          (((2 * j).factorial : ℝ) / ((2 * j).factorial : ℝ)) *
          (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)}
            ((κ / 2) ^ 2 : ℝ)).re := by ring
    _ = 2 * Real.pi * (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * β ^ (2 * j) *
          (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)}
            ((κ / 2) ^ 2 : ℝ)).re := by
        rw [hpi, div_self hfac2j, mul_one]

/-- **Normalization of the Kent probability density on `S²` (`§2.1`)**:
`∫_{S²} f(x; κ, β, Γ) dσ(x) = 1` for every orthogonal matrix `Γ ∈ O(3)`. -/
theorem integral_toSphere_kentPDF_eq_one (κ β : ℝ)
    {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      kentPDF κ β Γ (x : EuclideanSpace ℝ (Fin 3)) ∂MeasureTheory.volume.toSphere = 1 := by
  simp only [kentPDF_def, integral_div, integral_toSphere_kentKernel_eq_kentNormConst κ β hΓ]
  exact div_self (kentNormConst_pos κ β).ne'

/-- The Kent (`FB₅`) probability measure on `S² = Metric.sphere 0 1` with density `kentPDF κ β Γ`
with respect to the spherical surface measure `MeasureTheory.volume.toSphere` (`§2.1`). -/
noncomputable def kentMeasure (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  MeasureTheory.volume.toSphere.withDensity fun x ↦
    ENNReal.ofReal (kentPDF κ β Γ (x : EuclideanSpace ℝ (Fin 3)))

/-- Definitional unfolding of `kentMeasure`. -/
theorem kentMeasure_def (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    kentMeasure κ β Γ = MeasureTheory.volume.toSphere.withDensity fun x ↦
      ENNReal.ofReal (kentPDF κ β Γ (x : EuclideanSpace ℝ (Fin 3))) := rfl

/-- For every orthogonal orientation matrix `Γ ∈ O(3)` and any `κ, β : ℝ`, `kentMeasure κ β Γ`
is a probability measure on `S²`. -/
theorem isProbabilityMeasure_kentMeasure (κ β : ℝ)
    {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    IsProbabilityMeasure (kentMeasure κ β Γ) := by
  refine ⟨?_⟩
  rw [kentMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      kentPDF κ β Γ (x : EuclideanSpace ℝ (Fin 3))) MeasureTheory.volume.toSphere :=
    ((continuous_kentPDF κ β Γ).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ (kentPDF_pos κ β Γ _).le),
    integral_toSphere_kentPDF_eq_one κ β hΓ, ENNReal.ofReal_one]

/-- At `κ = 0` and `β = 0`, `kentMeasure 0 0 Γ` coincides with `uniformSphereMeasure` on `S²`. -/
theorem kentMeasure_zero_zero_eq_uniformSphereMeasure
    {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    kentMeasure 0 0 Γ =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  have : IsProbabilityMeasure (kentMeasure 0 0 Γ) := isProbabilityMeasure_kentMeasure 0 0 hΓ
  ext s hs
  rw [kentMeasure_def, withDensity_apply _ hs, TauCeti.Probability.uniformSphereMeasure_apply]
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  have hγ : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    have h32 : (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hπ32 : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    have h32 : (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) := by norm_num
    rw [h32, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have harea : 2 * Real.pi ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) /
      Real.Gamma ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) = 4 * Real.pi := by
    rw [hdim, hπ32, hγ]
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hne]
    ring
  rw [harea]
  have hconst : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ENNReal.ofReal (kentPDF 0 0 Γ (x : EuclideanSpace ℝ (Fin 3)))) =
      fun _ ↦ ENNReal.ofReal ((4 * Real.pi)⁻¹) := by
    ext x; simp [kentPDF_zero_zero]
  rw [hconst, setLIntegral_const, ENNReal.ofReal_inv_of_pos (by positivity),
    div_eq_mul_inv, mul_comm]

/-- **Rotational pushforward invariance of `kentMeasure` (`§2.2`)**: if `x ~ Kent(κ, β, Γ)` with
`Γ ∈ O(3)`, then `y = Γᵀ x` has law `Kent(κ, β, I)`. -/
theorem map_kentMeasure_transpose_mulVec (κ β : ℝ)
    {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (kentMeasure κ β Γ).map
      (Subtype.map (Matrix.UnitaryGroup.toLinearIsometryEquiv
        ⟨Γᵀ, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr
          (by simpa using (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hΓ)⟩)
        fun x hx ↦ by
          rw [mem_sphere_zero_iff_norm] at hx ⊢
          rw [LinearIsometryEquiv.norm_map]
          exact hx) = kentMeasure κ β 1 := by
  let e := orthLinearIsometryEquiv hΓ
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Subtype.map e fun x hx ↦ by simpa using hx
  have hφ_meas : Measurable φ :=
    (e.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have hmap0 : Measure.map φ MeasureTheory.volume.toSphere = MeasureTheory.volume.toSphere := by
    simpa [φ, e.measurePreserving.map_eq] using
      (e.map_toSphere (μ := (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3)))))
  change (kentMeasure κ β Γ).map φ = kentMeasure κ β 1
  ext s hs
  rw [Measure.map_apply hφ_meas hs, kentMeasure_def, withDensity_apply _ (hφ_meas hs),
    kentMeasure_def, withDensity_apply _ hs]
  have hdens : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ENNReal.ofReal (kentPDF κ β Γ (x : EuclideanSpace ℝ (Fin 3))) =
        ENNReal.ofReal (kentPDF κ β 1 ((φ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))) := fun x ↦ by
    congr 1
    have hcoe : (φ x : EuclideanSpace ℝ (Fin 3)) =
        WithLp.toLp 2 (Γᵀ *ᵥ (x : EuclideanSpace ℝ (Fin 3)).ofLp) := by
      change (Matrix.UnitaryGroup.toLinearIsometryEquiv
        ⟨Γᵀ, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr
          (by simpa using (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hΓ)⟩)
        (x : EuclideanSpace ℝ (Fin 3)) = _
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rw [hcoe]
    exact kentPDF_transpose_mulVec κ β Γ (x : EuclideanSpace ℝ (Fin 3))
  simp_rw [hdens]
  have hmeas_g : Measurable (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ENNReal.ofReal (kentPDF κ β 1 (y : EuclideanSpace ℝ (Fin 3)))) :=
    ENNReal.measurable_ofReal.comp ((measurable_kentPDF κ β 1).comp measurable_subtype_coe)
  conv_rhs => rw [← hmap0]
  rw [setLIntegral_map hs hmeas_g hφ_meas]

end Papers.arxiv_2104_13140
