module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Nishimura, "Hyperplane families
   creating envelopes", arXiv:2104.01574, https://arxiv.org/abs/2104.01574, DOI:
   https://doi.org/10.1088/1361-6544/ac61a0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01574.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Planar rotations, unit circle parametrization, and smooth angle lifts

This module provides planar rotation operators on `ℝ²`, the angle parametrization of `S¹`, and
local and global smooth angle-lift theorems supporting the planar (`n = 1`) results of Takashi
Nishimura's paper *Hyperplane families creating envelopes* (`arXiv:2104.01574`, Nonlinearity 2022),
in Lean with standard Lean axioms.

## Main declarations

* `rotAngle`, `rotQuarter`: planar rotations on `AmbientSpace 1` and quarter-turn `R_{π/2}`.
* `unitVecAngle`, `tauVecAngle`: the unit vector `(cos θ, sin θ) ∈ S¹` and tangent unit vector
  `(sin θ, -cos θ) = -rotQuarter (unitVecAngle θ)`.
* `ambientSpace_one_eq_tau_add_unitVecAngle`, `exists_angle_eq_unitSphere`: orthonormal frame
  expansion in `ℝ²` and surjectivity of `unitVecAngle`.
* `exists_smooth_angle_lift`, `exists_global_smooth_angle_lift_real`,
  `exists_global_smooth_angle_lift_euclidean`: local and global smooth angle lifts of smooth maps
  into `S¹`.
* `unitTangent1`, `tangentSpace_one_eq_smul`, `mvfderiv_unitVecAngle_comp`: canonical `1`-manifold
  tangent basis and chain rule for smooth angle lifts.

## Source correspondence

* Planar rotation operators, `S¹` angle coordinates, and local/global angle lifts: used in
  Section 2.3, Section 4, and Section 5 (Appendix).
-/

public section

open Bundle Filter Manifold Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_01574

/-! ### Planar rotations and angle parametrization -/

section PlanarRotations

private def rotAngleLM (θ : ℝ) : AmbientSpace 1 →ₗ[ℝ] AmbientSpace 1 where
  toFun x := WithLp.toLp 2 ![x 0 * Real.cos θ - x 1 * Real.sin θ,
    x 0 * Real.sin θ + x 1 * Real.cos θ]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

private theorem rotAngleLM_norm (θ : ℝ) (x : AmbientSpace 1) : ‖rotAngleLM θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin 2, ‖rotAngleLM θ x i‖ ^ 2 = ∑ i : Fin 2, ‖x i‖ ^ 2
  simp [Fin.sum_univ_two, rotAngleLM]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

private theorem rotAngleLM_comp (θ₁ θ₂ : ℝ) (x : AmbientSpace 1) :
    rotAngleLM θ₁ (rotAngleLM θ₂ x) = rotAngleLM (θ₁ + θ₂) x := by
  ext i
  fin_cases i <;>
    simp [rotAngleLM, Real.cos_add, Real.sin_add] <;>
    ring

private theorem rotAngleLM_zero (x : AmbientSpace 1) : rotAngleLM 0 x = x := by
  ext i
  fin_cases i <;> simp [rotAngleLM]

/-- Counterclockwise rotation by angle `θ` on `AmbientSpace 1`. -/
def rotAngle (θ : ℝ) : AmbientSpace 1 ≃ₗᵢ[ℝ] AmbientSpace 1 where
  toLinearMap := rotAngleLM θ
  invFun := rotAngleLM (-θ)
  left_inv x := by
    change rotAngleLM (-θ) (rotAngleLM θ x) = x
    rw [rotAngleLM_comp, neg_add_cancel, rotAngleLM_zero]
  right_inv x := by
    change rotAngleLM θ (rotAngleLM (-θ) x) = x
    rw [rotAngleLM_comp, add_neg_cancel, rotAngleLM_zero]
  norm_map' := rotAngleLM_norm θ

/-- First coordinate of a planar rotation by angle `θ`. -/
@[simp]
theorem rotAngle_apply_zero (θ : ℝ) (x : AmbientSpace 1) :
    rotAngle θ x 0 = x 0 * Real.cos θ - x 1 * Real.sin θ := by
  simp [rotAngle, rotAngleLM]

/-- Second coordinate of a planar rotation by angle `θ`. -/
@[simp]
theorem rotAngle_apply_one (θ : ℝ) (x : AmbientSpace 1) :
    rotAngle θ x 1 = x 0 * Real.sin θ + x 1 * Real.cos θ := by
  simp [rotAngle, rotAngleLM]

/-- Rotation by angle `0` is the identity isometry. -/
@[simp]
theorem rotAngle_zero : rotAngle 0 = LinearIsometryEquiv.refl ℝ (AmbientSpace 1) := by
  ext x i
  fin_cases i <;> simp

/-- Composition of planar rotations adds their angles. -/
theorem rotAngle_add (θ₁ θ₂ : ℝ) :
    rotAngle (θ₁ + θ₂) = (rotAngle θ₁).trans (rotAngle θ₂) := by
  ext x i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Applying two planar rotations consecutively rotates by the sum of angles. -/
theorem rotAngle_apply_rotAngle (θ₁ θ₂ : ℝ) (x : AmbientSpace 1) :
    rotAngle θ₁ (rotAngle θ₂ x) = rotAngle (θ₁ + θ₂) x := by
  ext i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Negating the angle gives the inverse planar rotation. -/
theorem rotAngle_neg (θ : ℝ) : rotAngle (-θ) = (rotAngle θ).symm := by
  ext x i
  rfl

/-- The inverse of `rotAngle θ` is `rotAngle (-θ)`. -/
@[simp]
theorem rotAngle_symm (θ : ℝ) : (rotAngle θ).symm = rotAngle (-θ) :=
  (rotAngle_neg θ).symm

/-- Joint smoothness of planar rotation in the angle and vector variables. -/
theorem contDiff_rotAngle :
    ContDiff ℝ ∞ (fun p : ℝ × AmbientSpace 1 ↦ rotAngle p.1 p.2) := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] AmbientSpace 1 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hcomp : (fun p : ℝ × AmbientSpace 1 ↦ rotAngle p.1 p.2) =
      fun p ↦ e ![p.2 0 * Real.cos p.1 - p.2 1 * Real.sin p.1,
        p.2 0 * Real.sin p.1 + p.2 1 * Real.cos p.1] := by
    ext p i
    fin_cases i <;> simp [e]
  rw [hcomp]
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have hc0 : ContDiff ℝ ∞ (fun p : ℝ × AmbientSpace 1 ↦ p.2 0) :=
    (EuclideanSpace.proj (0 : Fin (1 + 1)) : AmbientSpace 1 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × AmbientSpace 1 ↦ p.2 1) :=
    (EuclideanSpace.proj (1 : Fin (1 + 1)) : AmbientSpace 1 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hcos : ContDiff ℝ ∞ (fun p : ℝ × AmbientSpace 1 ↦ Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hsin : ContDiff ℝ ∞ (fun p : ℝ × AmbientSpace 1 ↦ Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  fin_cases i
  · exact (hc0.mul hcos).sub (hc1.mul hsin)
  · exact (hc0.mul hsin).add (hc1.mul hcos)

/-- Counterclockwise rotation by `π / 2` on `AmbientSpace 1`. -/
def rotQuarter : AmbientSpace 1 ≃ₗᵢ[ℝ] AmbientSpace 1 :=
  rotAngle (Real.pi / 2)

/-- First coordinate of `rotQuarter x`. -/
@[simp]
theorem rotQuarter_apply_zero (x : AmbientSpace 1) : rotQuarter x 0 = -x 1 := by
  simp [rotQuarter]

/-- Second coordinate of `rotQuarter x`. -/
@[simp]
theorem rotQuarter_apply_one (x : AmbientSpace 1) : rotQuarter x 1 = x 0 := by
  simp [rotQuarter]

/-- `rotQuarter x` is orthogonal to `x`. -/
@[simp]
theorem inner_rotQuarter_self (x : AmbientSpace 1) : ⟪rotQuarter x, x⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `x` is orthogonal to `rotQuarter x`. -/
@[simp]
theorem inner_self_rotQuarter (x : AmbientSpace 1) : ⟪x, rotQuarter x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_rotQuarter_self]

/-- `rotQuarter` is skew-symmetric with respect to the Euclidean inner product. -/
theorem inner_rotQuarter_left (x y : AmbientSpace 1) :
    ⟪rotQuarter x, y⟫_ℝ = -⟪x, rotQuarter y⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- Applying `rotQuarter` twice negates every vector. -/
@[simp]
theorem rotQuarter_rotQuarter (x : AmbientSpace 1) : rotQuarter (rotQuarter x) = -x := by
  ext i
  fin_cases i <;> simp

/-- Unit vector on `UnitSphere 1` at angle `θ`: `(cos θ, sin θ)`. -/
def unitVecAngle (θ : ℝ) : UnitSphere 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩

/-- First coordinate of `(unitVecAngle θ : AmbientSpace 1)`. -/
@[simp]
theorem coe_unitVecAngle_apply_zero (θ : ℝ) :
    (unitVecAngle θ : AmbientSpace 1) 0 = Real.cos θ := by
  simp [unitVecAngle]

/-- Second coordinate of `(unitVecAngle θ : AmbientSpace 1)`. -/
@[simp]
theorem coe_unitVecAngle_apply_one (θ : ℝ) :
    (unitVecAngle θ : AmbientSpace 1) 1 = Real.sin θ := by
  simp [unitVecAngle]

/-- Rotating `unitVecAngle φ` by angle `θ` shifts the angle by `θ`. -/
theorem rotAngle_unitVecAngle (θ φ : ℝ) :
    rotAngle θ (unitVecAngle φ : AmbientSpace 1) = (unitVecAngle (θ + φ) : AmbientSpace 1) := by
  ext i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Rotating `unitVecAngle θ` by `π / 2` shifts the angle by `π / 2`. -/
theorem rotQuarter_unitVecAngle (θ : ℝ) :
    rotQuarter (unitVecAngle θ : AmbientSpace 1) =
      (unitVecAngle (θ + Real.pi / 2) : AmbientSpace 1) := by
  rw [rotQuarter, rotAngle_unitVecAngle, add_comm]

/-- Tangent unit vector `(sin θ, -cos θ) = -rotQuarter (unitVecAngle θ)` along `S¹`. -/
def tauVecAngle (θ : ℝ) : AmbientSpace 1 :=
  -rotQuarter (unitVecAngle θ : AmbientSpace 1)

/-- `tauVecAngle θ` equals `-rotQuarter (unitVecAngle θ)`. -/
theorem tauVecAngle_eq_neg_rotQuarter (θ : ℝ) :
    tauVecAngle θ = -rotQuarter (unitVecAngle θ : AmbientSpace 1) := by
  rw [tauVecAngle]

/-- First coordinate of `tauVecAngle θ`. -/
@[simp]
theorem tauVecAngle_apply_zero (θ : ℝ) : tauVecAngle θ 0 = Real.sin θ := by
  simp [tauVecAngle]

/-- Second coordinate of `tauVecAngle θ`. -/
@[simp]
theorem tauVecAngle_apply_one (θ : ℝ) : tauVecAngle θ 1 = -Real.cos θ := by
  simp [tauVecAngle]

/-- `tauVecAngle θ` has unit squared norm. -/
theorem tauVecAngle_inner_self (θ : ℝ) : ⟪tauVecAngle θ, tauVecAngle θ⟫_ℝ = 1 := by
  rw [tauVecAngle_eq_neg_rotQuarter, inner_neg_left, inner_neg_right, neg_neg,
    LinearIsometryEquiv.inner_map_map, unitSphere_inner_self]

/-- `tauVecAngle θ` has unit norm. -/
@[simp]
theorem norm_tauVecAngle (θ : ℝ) : ‖tauVecAngle θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
    tauVecAngle_inner_self]

/-- `tauVecAngle θ` is orthogonal to `unitVecAngle θ`. -/
@[simp]
theorem inner_tauVecAngle_unitVecAngle (θ : ℝ) :
    ⟪tauVecAngle θ, (unitVecAngle θ : AmbientSpace 1)⟫_ℝ = 0 := by
  simp [tauVecAngle, inner_neg_left]

/-- `unitVecAngle θ` is orthogonal to `tauVecAngle θ`. -/
@[simp]
theorem inner_unitVecAngle_tauVecAngle (θ : ℝ) :
    ⟪(unitVecAngle θ : AmbientSpace 1), tauVecAngle θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_tauVecAngle_unitVecAngle]

/-- Inner product of `unitVecAngle θ₁` and `unitVecAngle θ₂`. -/
theorem inner_unitVecAngle_unitVecAngle (θ₁ θ₂ : ℝ) :
    ⟪(unitVecAngle θ₁ : AmbientSpace 1), (unitVecAngle θ₂ : AmbientSpace 1)⟫_ℝ =
      Real.cos (θ₂ - θ₁) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]

/-- Inner product of `tauVecAngle θ₁` and `unitVecAngle θ₂`. -/
theorem inner_tauVecAngle_unitVecAngle_diff (θ₁ θ₂ : ℝ) :
    ⟪tauVecAngle θ₁, (unitVecAngle θ₂ : AmbientSpace 1)⟫_ℝ = -Real.sin (θ₂ - θ₁) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, Real.sin_sub]
  ring

private def ambBasis0 : AmbientSpace 1 := WithLp.toLp 2 ![1, 0]
private def ambBasis1 : AmbientSpace 1 := WithLp.toLp 2 ![0, 1]

private theorem coe_unitVecAngle_eq_linear_comb (θ : ℝ) :
    (unitVecAngle θ : AmbientSpace 1) = Real.cos θ • ambBasis0 + Real.sin θ • ambBasis1 := by
  ext i
  fin_cases i <;> simp [ambBasis0, ambBasis1]

private theorem tauVecAngle_eq_linear_comb (θ : ℝ) :
    tauVecAngle θ = Real.sin θ • ambBasis0 + (-Real.cos θ) • ambBasis1 := by
  ext i
  fin_cases i <;> simp [ambBasis0, ambBasis1]

/-- Derivative of `θ ↦ (unitVecAngle θ : AmbientSpace 1)` is `-tauVecAngle θ`. -/
theorem hasDerivAt_coe_unitVecAngle (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (unitVecAngle s : AmbientSpace 1)) (-tauVecAngle θ) θ := by
  have hfun : (fun s : ℝ ↦ (unitVecAngle s : AmbientSpace 1)) =
      fun s ↦ Real.cos s • ambBasis0 + Real.sin s • ambBasis1 :=
    funext coe_unitVecAngle_eq_linear_comb
  rw [hfun]
  have hd := ((Real.hasDerivAt_cos θ).smul_const ambBasis0).add
    ((Real.hasDerivAt_sin θ).smul_const ambBasis1)
  refine hd.congr_deriv ?_
  ext i
  fin_cases i <;> simp [ambBasis0, ambBasis1]

/-- Derivative of `θ ↦ tauVecAngle θ` is `(unitVecAngle θ : AmbientSpace 1)`. -/
theorem hasDerivAt_tauVecAngle (θ : ℝ) :
    HasDerivAt tauVecAngle (unitVecAngle θ : AmbientSpace 1) θ := by
  have hfun : tauVecAngle = fun s ↦ Real.sin s • ambBasis0 + (-Real.cos s) • ambBasis1 :=
    funext tauVecAngle_eq_linear_comb
  rw [hfun]
  have hd := ((Real.hasDerivAt_sin θ).smul_const ambBasis0).add
    (((Real.hasDerivAt_cos θ).neg).smul_const ambBasis1)
  refine hd.congr_deriv ?_
  ext i
  fin_cases i <;> simp [ambBasis0, ambBasis1]

/-- Smoothness of `θ ↦ (unitVecAngle θ : AmbientSpace 1)`. -/
theorem contDiff_coe_unitVecAngle :
    ContDiff ℝ ∞ (fun θ : ℝ ↦ (unitVecAngle θ : AmbientSpace 1)) := by
  rw [show (fun θ : ℝ ↦ (unitVecAngle θ : AmbientSpace 1)) =
    fun θ ↦ Real.cos θ • ambBasis0 + Real.sin θ • ambBasis1 from
      funext coe_unitVecAngle_eq_linear_comb]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- Smoothness of `unitVecAngle : ℝ → UnitSphere 1`. -/
theorem contMDiff_unitVecAngle : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ unitVecAngle := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  have hcod : unitVecAngle = Set.codRestrict (fun θ : ℝ ↦ (unitVecAngle θ : AmbientSpace 1))
      (UnitSphere 1) fun θ ↦ (unitVecAngle θ).2 := rfl
  rw [hcod]
  exact contDiff_coe_unitVecAngle.contMDiff.codRestrict_sphere _

/-- Smoothness of `tauVecAngle : ℝ → AmbientSpace 1`. -/
theorem contDiff_tauVecAngle : ContDiff ℝ ∞ tauVecAngle := by
  rw [show tauVecAngle = fun θ ↦ Real.sin θ • ambBasis0 + (-Real.cos θ) • ambBasis1 from
    funext tauVecAngle_eq_linear_comb]
  exact (Real.contDiff_sin.smul contDiff_const).add ((Real.contDiff_cos.neg).smul contDiff_const)

/-- Orthonormal expansion of any planar vector in `{tauVecAngle θ, unitVecAngle θ}`. -/
theorem ambientSpace_one_eq_tau_add_unitVecAngle (x : AmbientSpace 1) (θ : ℝ) :
    x = ⟪x, tauVecAngle θ⟫_ℝ • tauVecAngle θ +
      ⟪x, (unitVecAngle θ : AmbientSpace 1)⟫_ℝ • (unitVecAngle θ : AmbientSpace 1) := by
  ext i
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two]
  · linear_combination x 0 * (Real.sin_sq_add_cos_sq θ).symm
  · linear_combination x 1 * (Real.sin_sq_add_cos_sq θ).symm

/-- Every point of `UnitSphere 1` equals `unitVecAngle θ` for some `θ : ℝ`. -/
theorem exists_angle_eq_unitSphere (v : UnitSphere 1) :
    ∃ θ : ℝ, (unitVecAngle θ : AmbientSpace 1) = v := by
  let z : ℂ := ⟨(v : AmbientSpace 1) 0, (v : AmbientSpace 1) 1⟩
  have hnorm : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    have hv := unitSphere_inner_self v
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hv
    change ∑ i : Fin 2, (v : AmbientSpace 1) i * (v : AmbientSpace 1) i = 1 at hv
    rw [Fin.sum_univ_two] at hv
    simpa [z, sq] using hv
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ one_ne_zero)
  refine ⟨Complex.arg z, ?_⟩
  ext i
  fin_cases i
  · simp [Complex.cos_arg hz0, hnorm, z]
  · simp [Complex.sin_arg z, hnorm, z]

/-- Local smooth angle lift for any smooth map into `UnitSphere 1`. -/
theorem exists_smooth_angle_lift {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    {ν : N → UnitSphere 1} (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν) (t₀ : N) :
    ∃ (U : Set N) (Θ : N → ℝ), IsOpen U ∧ t₀ ∈ U ∧
      ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ U ∧
      ∀ t ∈ U, (ν t : AmbientSpace 1) = unitVecAngle (Θ t) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  obtain ⟨θ₀, hθ₀⟩ := exists_angle_eq_unitSphere (ν t₀)
  let c : N → ℝ := fun t ↦ ⟪(ν t : AmbientSpace 1), (ν t₀ : AmbientSpace 1)⟫_ℝ
  let s : N → ℝ := fun t ↦ ⟪(ν t : AmbientSpace 1), rotQuarter (ν t₀ : AmbientSpace 1)⟫_ℝ
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, AmbientSpace 1) ∞ (fun t ↦ (ν t : AmbientSpace 1)) :=
    contMDiff_coe_sphere.comp hν
  have hc_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ c :=
    ((innerSL ℝ (ν t₀ : AmbientSpace 1)).contDiff.contMDiff.comp hcoe).congr fun t ↦ by
      simp [c, real_inner_comm]
  have hs_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ s :=
    ((innerSL ℝ (rotQuarter (ν t₀ : AmbientSpace 1))).contDiff.contMDiff.comp hcoe).congr
      fun t ↦ by simp [s, real_inner_comm]
  let U : Set N := {t : N | 0 < c t}
  have hU_open : IsOpen U := isOpen_lt continuous_const hc_smooth.continuous
  have ht₀U : t₀ ∈ U := by
    change 0 < ⟪(ν t₀ : AmbientSpace 1), (ν t₀ : AmbientSpace 1)⟫_ℝ
    rw [unitSphere_inner_self]
    exact zero_lt_one
  let Θ : N → ℝ := fun t ↦ θ₀ + Real.arctan (s t / c t)
  have hΘ_smooth : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ U := by
    have hdiv : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t ↦ s t / c t) U :=
      hs_smooth.contMDiffOn.div₀ hc_smooth.contMDiffOn fun t ht ↦ (ht : 0 < c t).ne'
    exact contMDiffOn_const.add (Real.contDiff_arctan.contMDiff.comp_contMDiffOn hdiv)
  refine ⟨U, Θ, hU_open, ht₀U, hΘ_smooth, fun t ht ↦ ?_⟩
  have hct_pos : 0 < c t := ht
  have hcs_sq : c t ^ 2 + s t ^ 2 = 1 := by
    have hdecomp := ambientSpace_one_eq_tau_add_unitVecAngle (ν t : AmbientSpace 1) θ₀
    have hc_eq : c t = ⟪(ν t : AmbientSpace 1), (unitVecAngle θ₀ : AmbientSpace 1)⟫_ℝ := by
      simp only [c, hθ₀]
    have hs_eq : s t = -⟪(ν t : AmbientSpace 1), tauVecAngle θ₀⟫_ℝ := by
      simp only [s, ← hθ₀, tauVecAngle, inner_neg_right, neg_neg]
    have h1 := congrArg (fun w : AmbientSpace 1 ↦ ⟪w, w⟫_ℝ) hdecomp
    rw [unitSphere_inner_self] at h1
    have h2 : ⟪⟪(ν t : AmbientSpace 1), tauVecAngle θ₀⟫_ℝ • tauVecAngle θ₀ +
        ⟪(ν t : AmbientSpace 1), (unitVecAngle θ₀ : AmbientSpace 1)⟫_ℝ •
          (unitVecAngle θ₀ : AmbientSpace 1),
        ⟪(ν t : AmbientSpace 1), tauVecAngle θ₀⟫_ℝ • tauVecAngle θ₀ +
        ⟪(ν t : AmbientSpace 1), (unitVecAngle θ₀ : AmbientSpace 1)⟫_ℝ •
          (unitVecAngle θ₀ : AmbientSpace 1)⟫_ℝ =
        (-s t) ^ 2 + c t ^ 2 := by
      rw [← hc_eq, show ⟪(ν t : AmbientSpace 1), tauVecAngle θ₀⟫_ℝ = -s t by linarith [hs_eq]]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        tauVecAngle_inner_self, inner_tauVecAngle_unitVecAngle, inner_unitVecAngle_tauVecAngle,
        unitSphere_inner_self, mul_one, mul_zero, add_zero, zero_add]
      ring
    linarith [h1, h2]
  have hsqrt : √(1 + (s t / c t) ^ 2) = (c t)⁻¹ := by
    have h1 : 1 + (s t / c t) ^ 2 = ((c t)⁻¹) ^ 2 := by
      field_simp [hct_pos.ne']
      linarith
    rw [h1, Real.sqrt_sq (inv_nonneg.mpr hct_pos.le)]
  have hcos_φ : Real.cos (Real.arctan (s t / c t)) = c t := by
    rw [Real.cos_arctan, hsqrt, one_div, inv_inv]
  have hsin_φ : Real.sin (Real.arctan (s t / c t)) = s t := by
    rw [Real.sin_arctan, hsqrt, div_inv_eq_mul, div_mul_cancel₀ _ hct_pos.ne']
  have hdecomp := ambientSpace_one_eq_tau_add_unitVecAngle (ν t : AmbientSpace 1) θ₀
  have hcoe_t : (ν t : AmbientSpace 1) =
      c t • (unitVecAngle θ₀ : AmbientSpace 1) +
        s t • rotQuarter (unitVecAngle θ₀ : AmbientSpace 1) := by
    calc (ν t : AmbientSpace 1)
        = ⟪(ν t : AmbientSpace 1), tauVecAngle θ₀⟫_ℝ • tauVecAngle θ₀ +
          ⟪(ν t : AmbientSpace 1), (unitVecAngle θ₀ : AmbientSpace 1)⟫_ℝ •
            (unitVecAngle θ₀ : AmbientSpace 1) := hdecomp
      _ = (-s t) • (-rotQuarter (unitVecAngle θ₀ : AmbientSpace 1)) +
          c t • (unitVecAngle θ₀ : AmbientSpace 1) := by
          simp only [c, s, hθ₀, tauVecAngle, inner_neg_right]
      _ = c t • (unitVecAngle θ₀ : AmbientSpace 1) +
          s t • rotQuarter (unitVecAngle θ₀ : AmbientSpace 1) := by
          rw [smul_neg, neg_smul, neg_neg, add_comm]
  rw [hcoe_t]
  ext i
  fin_cases i <;>
    simp [Θ, Real.cos_add, Real.sin_add, hcos_φ, hsin_φ] <;>
    ring

/-- Global smooth angle lift for any smooth map `ℝ → UnitSphere 1`. -/
theorem exists_global_smooth_angle_lift_real {ν : ℝ → UnitSphere 1}
    (hν : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ ν) :
    ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧ ∀ t : ℝ, (ν t : AmbientSpace 1) = unitVecAngle (Θ t) := by
  let _ : Fact (Module.finrank ℝ (AmbientSpace 1) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  obtain ⟨θ₀, hθ₀⟩ := exists_angle_eq_unitSphere (ν 0)
  have hcoe : ContDiff ℝ ∞ (fun t : ℝ ↦ (ν t : AmbientSpace 1)) :=
    contMDiff_iff_contDiff.mp (contMDiff_coe_sphere.comp hν)
  let angVel : ℝ → ℝ := fun s ↦
    ⟪deriv (fun u : ℝ ↦ (ν u : AmbientSpace 1)) s, rotQuarter (ν s : AmbientSpace 1)⟫_ℝ
  have hangVel : ContDiff ℝ ∞ angVel := by
    have hd : ContDiff ℝ ∞ (deriv (fun u : ℝ ↦ (ν u : AmbientSpace 1))) :=
      (contDiff_infty_iff_deriv.mp hcoe).2
    have hrot : ContDiff ℝ ∞ (fun s : ℝ ↦ rotQuarter (ν s : AmbientSpace 1)) :=
      rotQuarter.toContinuousLinearEquiv.contDiff.comp hcoe
    exact hd.inner ℝ hrot
  let Θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in (0 : ℝ)..t, angVel s
  have hΘ_deriv (t : ℝ) : HasDerivAt Θ (angVel t) t := by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hangVel.continuous.intervalIntegrable 0 t)
      (hangVel.continuous.stronglyMeasurableAtFilter _ _) hangVel.continuous.continuousAt
    simpa [Θ] using hint.const_add θ₀
  have hΘ_smooth : ContDiff ℝ ∞ Θ := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hΘ_deriv t).differentiableAt, ?_⟩
    have hdeq : deriv Θ = angVel := funext fun t ↦ (hΘ_deriv t).deriv
    rw [hdeq]
    exact hangVel
  have hν_deriv (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ (ν u : AmbientSpace 1))
        (angVel t • rotQuarter (ν t : AmbientSpace 1)) t := by
    have hdt : DifferentiableAt ℝ (fun u : ℝ ↦ (ν u : AmbientSpace 1)) t :=
      (hcoe.differentiable (by simp)).differentiableAt
    have hinner_const : (fun u : ℝ ↦ ⟪(ν u : AmbientSpace 1), (ν u : AmbientSpace 1)⟫_ℝ) =
        fun _ ↦ (1 : ℝ) := funext fun u ↦ unitSphere_inner_self (ν u)
    have hinner_d := hdt.hasDerivAt.inner ℝ hdt.hasDerivAt
    have h0 : ⟪deriv (fun u : ℝ ↦ (ν u : AmbientSpace 1)) t, (ν t : AmbientSpace 1)⟫_ℝ = 0 := by
      have hderiv0 :
          deriv (fun u : ℝ ↦ ⟪(ν u : AmbientSpace 1), (ν u : AmbientSpace 1)⟫_ℝ) t = 0 := by
        rw [hinner_const, deriv_const]
      rw [hinner_d.deriv, real_inner_comm (ν t : AmbientSpace 1), ← two_mul,
        real_inner_comm] at hderiv0
      linarith
    obtain ⟨θt, hθt⟩ := exists_angle_eq_unitSphere (ν t)
    have hdecomp := ambientSpace_one_eq_tau_add_unitVecAngle
      (deriv (fun u : ℝ ↦ (ν u : AmbientSpace 1)) t) θt
    have hdeq : deriv (fun u : ℝ ↦ (ν u : AmbientSpace 1)) t =
        angVel t • rotQuarter (ν t : AmbientSpace 1) := by
      calc deriv (fun u : ℝ ↦ (ν u : AmbientSpace 1)) t
          = ⟪deriv (fun u : ℝ ↦ (ν u : AmbientSpace 1)) t, tauVecAngle θt⟫_ℝ • tauVecAngle θt +
            ⟪deriv (fun u : ℝ ↦ (ν u : AmbientSpace 1)) t,
                (unitVecAngle θt : AmbientSpace 1)⟫_ℝ •
              (unitVecAngle θt : AmbientSpace 1) := hdecomp
        _ = ⟪deriv (fun u : ℝ ↦ (ν u : AmbientSpace 1)) t,
              -rotQuarter (ν t : AmbientSpace 1)⟫_ℝ • (-rotQuarter (ν t : AmbientSpace 1)) +
            ⟪deriv (fun u : ℝ ↦ (ν u : AmbientSpace 1)) t, (ν t : AmbientSpace 1)⟫_ℝ •
              (ν t : AmbientSpace 1) := by
            simp only [hθt, tauVecAngle]
        _ = angVel t • rotQuarter (ν t : AmbientSpace 1) := by
            rw [h0, zero_smul, add_zero, inner_neg_right, smul_neg, neg_smul, neg_neg]
    rw [← hdeq]
    exact hdt.hasDerivAt
  let φ_dot : ℝ → ℝ := fun t ↦ ⟪(ν t : AmbientSpace 1), (unitVecAngle (Θ t) : AmbientSpace 1)⟫_ℝ
  have hφ_dot_deriv (t : ℝ) : HasDerivAt φ_dot 0 t := by
    have h1 := hν_deriv t
    have h2 : HasDerivAt (fun u : ℝ ↦ (unitVecAngle (Θ u) : AmbientSpace 1))
        (angVel t • rotQuarter (unitVecAngle (Θ t) : AmbientSpace 1)) t := by
      have hc := (hasDerivAt_coe_unitVecAngle (Θ t)).scomp t (hΘ_deriv t)
      refine hc.congr_deriv ?_
      simp [tauVecAngle]
    have hi := h1.inner ℝ h2
    refine hi.congr_deriv ?_
    simp only [real_inner_smul_left, real_inner_smul_right,
      inner_rotQuarter_left (ν t : AmbientSpace 1) (unitVecAngle (Θ t) : AmbientSpace 1)]
    ring
  have hφ_const : ∀ t : ℝ, φ_dot t = 1 := by
    intro t
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hφ_dot_deriv s).differentiableAt)
      (fun s ↦ (hφ_dot_deriv s).deriv) t 0
    rw [hc]
    simp [φ_dot, Θ, ← hθ₀]
  refine ⟨Θ, hΘ_smooth, fun t ↦ ?_⟩
  have hdot1 : ⟪(ν t : AmbientSpace 1), (unitVecAngle (Θ t) : AmbientSpace 1)⟫_ℝ = 1 :=
    hφ_const t
  have hdot2 : ⟪(unitVecAngle (Θ t) : AmbientSpace 1), (ν t : AmbientSpace 1)⟫_ℝ = 1 := by
    rw [real_inner_comm]
    exact hφ_const t
  have hnorm_sq : ‖(ν t : AmbientSpace 1) - (unitVecAngle (Θ t) : AmbientSpace 1)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      unitSphere_inner_self, unitSphere_inner_self, hdot1, hdot2]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

/-- Global smooth angle lift for any smooth map `EuclideanSpace ℝ (Fin 1) → UnitSphere 1`. -/
theorem exists_global_smooth_angle_lift_euclidean
    {ν : EuclideanSpace ℝ (Fin 1) → UnitSphere 1} (hν : ContMDiff (𝓡 1) (𝓡 1) ∞ ν) :
    ∃ Θ : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ ∧
      ∀ t : EuclideanSpace ℝ (Fin 1), (ν t : AmbientSpace 1) = unitVecAngle (Θ t) := by
  let ι : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 fun _ ↦ r
  have hι : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ ι := by
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (1 : ℝ →L[ℝ] ℝ).smulRight (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
    have hL : ι = L := by
      ext r i
      fin_cases i
      simp [ι, L]
    rw [hL]
    exact L.contDiff.contMDiff
  obtain ⟨Θ₀, hΘ₀_smooth, hΘ₀_eq⟩ := exists_global_smooth_angle_lift_real (hν.comp hι)
  let Θ : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ Θ₀ (t 0)
  have hproj : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contMDiff
  refine ⟨Θ, hΘ₀_smooth.contMDiff.comp hproj, fun t ↦ ?_⟩
  have ht : ι (t 0) = t := by
    ext i
    fin_cases i
    rfl
  simpa [Θ, ht] using hΘ₀_eq (t 0)

/-- Canonical unit basis vector of the model space `EuclideanSpace ℝ (Fin 1)`. -/
@[expose]
def unitTangent1 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

/-- Every vector in `EuclideanSpace ℝ (Fin 1)` is a scalar multiple of `unitTangent1`. -/
theorem eq_smul_unitTangent1 (v : EuclideanSpace ℝ (Fin 1)) :
    v = (v 0) • unitTangent1 := by
  ext i
  fin_cases i
  simp [unitTangent1]

/-- Every tangent vector on a `1`-manifold is a scalar multiple of `unitTangent1` (under the model
identification). -/
theorem tangentSpace_one_eq_smul {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] (t : N) (v : TangentSpace (𝓡 1) t) :
    ∃ c : ℝ, v = c • (unitTangent1 : TangentSpace (𝓡 1) t) := by
  let vE : EuclideanSpace ℝ (Fin 1) := v
  exact ⟨vE 0, eq_smul_unitTangent1 vE⟩

/-- Manifold derivative of a smooth map into `S¹` along a local smooth angle lift `Θ`. -/
theorem mvfderiv_unitVecAngle_comp {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {ν : N → UnitSphere 1}
    {U : Set N} {Θ : N → ℝ} (hU : IsOpen U) (hΘ : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ Θ U)
    (hνU : ∀ t ∈ U, (ν t : AmbientSpace 1) = unitVecAngle (Θ t)) {t : N} (ht : t ∈ U)
    (v : TangentSpace (𝓡 1) t) :
    mvfderiv (𝓡 1) (fun y ↦ (ν y : AmbientSpace 1)) t v =
      (mvfderiv (𝓡 1) Θ t v) • (-tauVecAngle (Θ t)) := by
  have hev : (fun y ↦ (ν y : AmbientSpace 1)) =ᶠ[𝓝 t]
      fun y ↦ (unitVecAngle (Θ y) : AmbientSpace 1) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds ht) fun y hy ↦ hνU y hy
  rw [hev.mvfderiv_eq]
  have hΘd : MDiffAt Θ t :=
    (hΘ.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun θ : ℝ ↦ (unitVecAngle θ : AmbientSpace 1)) (Θ t) :=
    (hasDerivAt_coe_unitVecAngle (Θ t)).differentiableAt
  rw [show (fun y ↦ (unitVecAngle (Θ y) : AmbientSpace 1)) =
    (fun θ : ℝ ↦ (unitVecAngle θ : AmbientSpace 1)) ∘ Θ from rfl,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hd hΘd v,
    (hasDerivAt_coe_unitVecAngle (Θ t)).hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply]

end PlanarRotations

end Papers.arxiv_2104_01574

end
