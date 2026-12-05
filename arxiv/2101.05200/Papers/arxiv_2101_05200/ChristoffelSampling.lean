/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "On the power of
   standard information for tractability for $L_2$-approximation in the average case setting",
   arXiv:2101.05200v1, https://arxiv.org/abs/2101.05200, DOI:
   https://doi.org/10.1016/j.jco.2021.101618. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixChernoff
public import Papers.arxiv_2101_05200.Defs

import Mathlib.Probability.Independence.Integration

/-!
# Christoffel Sampling and Empirical Gram Matrix Concentration

This module formalizes the Christoffel weight function, Christoffel sampling density and
probability measure, rescaled orthonormal system, random design and empirical Gram matrices,
spectral concentration via Matrix Chernoff, and the spectral inverse norm bound from Section 3 of
Lu and Wang, *On the power of standard information for tractability for `L_2`-approximation in the
average case setting* (`arXiv:2101.05200`).

## Main declarations

- **Christoffel weight, density, measure, and rescaled basis**:
  `Papers.«arxiv-2101.05200».christoffelWeight`,
  `Papers.«arxiv-2101.05200».christoffelDensity`,
  `Papers.«arxiv-2101.05200».isProbDensityOn_christoffelDensity`,
  `Papers.«arxiv-2101.05200».christoffelMeasure`,
  `Papers.«arxiv-2101.05200».isProbabilityMeasure_christoffelMeasure`,
  `Papers.«arxiv-2101.05200».christoffelMeasure_eq_withDensity`,
  `Papers.«arxiv-2101.05200».christoffelMeasure_absolutelyContinuous`,
  `Papers.«arxiv-2101.05200».rescaledBasisFun`,
  `Papers.«arxiv-2101.05200».integral_rescaledBasisFun_mul`,
  `Papers.«arxiv-2101.05200».integral_rescaledBasisFun_mul_of_orthonormal`,
  `Papers.«arxiv-2101.05200».sum_rescaledBasisFun_sq_le`.
- **Design and Gram matrices and Matrix Chernoff concentration**:
  `Papers.«arxiv-2101.05200».wlsDesignMatrix`,
  `Papers.«arxiv-2101.05200».wlsGramMatrix`,
  `Papers.«arxiv-2101.05200».wlsGramMatrix_norm_sub_one_gt_prob_le`,
  `Papers.«arxiv-2101.05200».isUnit_transpose_mul_wlsDesignMatrix`,
  `Papers.«arxiv-2101.05200».norm_inv_transpose_mul_wlsDesignMatrix_le`,
  `Papers.«arxiv-2101.05200».wlsGramMatrix_norm_sub_one_le_prob_ge`.

## Source correspondence

`main.tex` (Section 3, lines 798–853):

- Section 3 (lines 800–814, 828–829):
  `Papers.«arxiv-2101.05200».christoffelWeight`,
  `Papers.«arxiv-2101.05200».christoffelDensity`,
  `Papers.«arxiv-2101.05200».isProbDensityOn_christoffelDensity`,
  `Papers.«arxiv-2101.05200».christoffelMeasure`,
  `Papers.«arxiv-2101.05200».isProbabilityMeasure_christoffelMeasure`,
  `Papers.«arxiv-2101.05200».christoffelMeasure_eq_withDensity`,
  `Papers.«arxiv-2101.05200».rescaledBasisFun`,
  `Papers.«arxiv-2101.05200».integral_rescaledBasisFun_mul`,
  `Papers.«arxiv-2101.05200».integral_rescaledBasisFun_mul_of_orthonormal`,
  `Papers.«arxiv-2101.05200».sum_rescaledBasisFun_sq_le`.
- Section 3, `\label{3.1}`, `\label{3.3}` (lines 815–845):
  `Papers.«arxiv-2101.05200».wlsDesignMatrix`, `Papers.«arxiv-2101.05200».wlsGramMatrix`,
  `Papers.«arxiv-2101.05200».wlsGramMatrix_norm_sub_one_gt_prob_le`,
  `Papers.«arxiv-2101.05200».isUnit_transpose_mul_wlsDesignMatrix`,
  `Papers.«arxiv-2101.05200».norm_inv_transpose_mul_wlsDesignMatrix_le`.
- Section 3, `\label{3.2}`, `\label{3.4}` (lines 847–853):
  `Papers.«arxiv-2101.05200».wlsGramMatrix_norm_sub_one_le_prob_ge`.
-/

public section

namespace Papers.arxiv_2101_05200

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap Matrix ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory
  MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Christoffel Weight, Sampling Density, Probability Measure & Rescaled System -/

section ChristoffelSampling

variable {d : ℕ}

/-- Christoffel weight function `h_{m,d}(x) = m⁻¹ ∑_{j < m} |η_j(x)|^2` associated with the first
`m` elements of a sequence `η : ℕ → L_2(D, ρ(x) dx)`. -/
noncomputable def christoffelWeight (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) (x : D) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ((η j : D → ℝ) x) ^ 2

theorem christoffelWeight_def (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) (x : D) :
    christoffelWeight D ρ η m x =
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ((η j : D → ℝ) x) ^ 2 := (rfl)

@[simp, grind =]
theorem christoffelWeight_zero (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (x : D) :
    christoffelWeight D ρ η 0 x = 0 := by
  simp [christoffelWeight_def]

/-- The Christoffel weight function is pointwise nonnegative on `D`. -/
theorem christoffelWeight_nonneg (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) (x : D) :
    0 ≤ christoffelWeight D ρ η m x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The Christoffel weight function is Borel measurable on `D`. -/
theorem measurable_christoffelWeight (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) :
    Measurable (christoffelWeight D ρ η m) := by
  unfold christoffelWeight
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum (Finset.range m) fun j _ ↦
    ((Lp.stronglyMeasurable (η j)).measurable).pow_const 2

/-- Christoffel sampling density `ω_{m,d}(x) = h_{m,d}(x) ρ(x)` on `D`. -/
noncomputable def christoffelDensity (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) (x : D) : ℝ :=
  christoffelWeight D ρ η m x * ρ x

theorem christoffelDensity_def (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) (x : D) :
    christoffelDensity D ρ η m x = christoffelWeight D ρ η m x * ρ x := (rfl)

@[simp, grind =]
theorem christoffelDensity_zero (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (x : D) :
    christoffelDensity D ρ η 0 x = 0 := by
  simp [christoffelDensity_def]

/-- Under `IsProbDensityOn D ρ`, `christoffelDensity` is pointwise nonnegative on `D`. -/
theorem christoffelDensity_nonneg {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    [IsProbDensityOn D ρ] (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) (x : D) :
    0 ≤ christoffelDensity D ρ η m x :=
  mul_nonneg (christoffelWeight_nonneg D ρ η m x) (IsProbDensityOn.density_nonneg x)

/-- Under `IsProbDensityOn D ρ`, `christoffelDensity` is Borel measurable on `D`. -/
theorem measurable_christoffelDensity {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    [IsProbDensityOn D ρ] (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) :
    Measurable (christoffelDensity D ρ η m) :=
  (measurable_christoffelWeight D ρ η m).mul IsProbDensityOn.measurable_density

/-- Inner-product integral formula `∫ u(x) v(x) dμ = ⟪u, v⟫` in weighted real `L_2`. -/
theorem integral_Lp_mul_eq_inner {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    (u v : Lp ℝ 2 (weightedL2Measure D ρ)) :
    ∫ x, (u : D → ℝ) x * (v : D → ℝ) x ∂(weightedL2Measure D ρ) = ⟪u, v⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [mul_comm]

/-- Squared-norm integral formula `∫ (u(x))^2 dμ = ‖u‖^2` in weighted real `L_2`. -/
theorem integral_Lp_sq_eq_norm_sq {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    (u : Lp ℝ 2 (weightedL2Measure D ρ)) :
    ∫ x, ((u : D → ℝ) x) ^ 2 ∂(weightedL2Measure D ρ) = ‖u‖ ^ 2 := by
  simp_rw [sq ((u : D → ℝ) _)]
  rw [integral_Lp_mul_eq_inner, real_inner_self_eq_norm_sq]

/-- For an orthonormal sequence `η` in `L_2(D, ρ(x) dx)` and `1 ≤ m`, `christoffelWeight`
integrates to `1` against `weightedL2Measure D ρ`. -/
theorem integral_christoffelWeight_eq_one {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x, christoffelWeight D ρ η m x ∂(weightedL2Measure D ρ) = 1 := by
  rw [funext (christoffelWeight_def D ρ η m), integral_const_mul,
    integral_finsetSum (Finset.range m) fun j _ ↦ (Lp.memLp (η j)).integrable_sq]
  have hsq (j : ℕ) : ∫ x, ((η j : D → ℝ) x) ^ 2 ∂(weightedL2Measure D ρ) = 1 := by
    rw [integral_Lp_sq_eq_norm_sq, hη.norm_eq_one j, one_pow]
  simp_rw [hsq]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [hm_ne]

/-- When `ρ` is a probability density on `D`, `η` is orthonormal in `L_2(D, ρ(x) dx)`, and
`1 ≤ m`, `christoffelDensity D ρ η m` is a probability density on `D`. -/
theorem isProbDensityOn_christoffelDensity {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    [IsProbDensityOn D ρ] {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η)
    {m : ℕ} (hm : 1 ≤ m) :
    IsProbDensityOn D (christoffelDensity D ρ η m) where
  measurableSet_domain := IsProbDensityOn.measurableSet_domain (D := D) (ρ := ρ)
  measurable_density := measurable_christoffelDensity η m
  density_nonneg := christoffelDensity_nonneg η m
  integral_density_eq_one := by
    have hρ_meas : Measurable (fun x : D ↦ ENNReal.ofReal (ρ x)) :=
      IsProbDensityOn.measurable_density.ennreal_ofReal
    have hρ_lt : ∀ᵐ x ∂(lebesgueSubtypeMeasure D), ENNReal.ofReal (ρ x) < ∞ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    have hrew : ∫ x, christoffelWeight D ρ η m x ∂(weightedL2Measure D ρ) =
        ∫ x, christoffelDensity D ρ η m x ∂(lebesgueSubtypeMeasure D) := by
      rw [weightedL2Measure_def, integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (IsProbDensityOn.density_nonneg x), smul_eq_mul, mul_comm,
        christoffelDensity_def]
    rw [← hrew]
    exact integral_christoffelWeight_eq_one hη hm

/-- Christoffel sampling measure `μ_{m,d}` on `D` with density `ω_{m,d}(x) = h_{m,d}(x) ρ(x)`
relative to `lebesgueSubtypeMeasure D`. -/
noncomputable def christoffelMeasure (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) : Measure D :=
  weightedL2Measure D (christoffelDensity D ρ η m)

theorem christoffelMeasure_def (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) :
    christoffelMeasure D ρ η m = weightedL2Measure D (christoffelDensity D ρ η m) := (rfl)

/-- Under `IsProbDensityOn D ρ`, `christoffelMeasure D ρ η m` equals `weightedL2Measure D ρ`
reweighted by `christoffelWeight D ρ η m`. -/
theorem christoffelMeasure_eq_withDensity (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    [IsProbDensityOn D ρ] (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) :
    christoffelMeasure D ρ η m =
      (weightedL2Measure D ρ).withDensity
        (fun x ↦ ENNReal.ofReal (christoffelWeight D ρ η m x)) := by
  rw [christoffelMeasure_def, weightedL2Measure_def, weightedL2Measure_def,
    ← withDensity_mul (lebesgueSubtypeMeasure D)
      IsProbDensityOn.measurable_density.ennreal_ofReal
      (measurable_christoffelWeight D ρ η m).ennreal_ofReal]
  congr 1
  ext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (IsProbDensityOn.density_nonneg x), mul_comm,
    christoffelDensity_def]

/-- Under `IsProbDensityOn D ρ`, `christoffelMeasure D ρ η m` is absolutely continuous with
respect to `weightedL2Measure D ρ`. -/
theorem christoffelMeasure_absolutelyContinuous (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    [IsProbDensityOn D ρ] (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) :
    christoffelMeasure D ρ η m ≪ weightedL2Measure D ρ := by
  rw [christoffelMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- When `ρ` is a probability density on `D`, `η` is orthonormal in `L_2(D, ρ(x) dx)`, and
`1 ≤ m`, `christoffelMeasure D ρ η m` is a probability measure on `D`. -/
theorem isProbabilityMeasure_christoffelMeasure {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    [IsProbDensityOn D ρ] {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η)
    {m : ℕ} (hm : 1 ≤ m) :
    IsProbabilityMeasure (christoffelMeasure D ρ η m) := by
  have := isProbDensityOn_christoffelDensity hη hm
  rw [christoffelMeasure_def]
  exact inferInstance

/-- Rescaled basis function `η̃_{j,d}(x) = η_j(x) / √(h_{m,d}(x))` on `D`, taking the value `0`
whenever `h_{m,d}(x) = 0` via real division by zero (`0 / 0 = 0`). -/
noncomputable def rescaledBasisFun (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m j : ℕ) (x : D) : ℝ :=
  ((η j : D → ℝ) x) / √(christoffelWeight D ρ η m x)

theorem rescaledBasisFun_def (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m j : ℕ) (x : D) :
    rescaledBasisFun D ρ η m j x = ((η j : D → ℝ) x) / √(christoffelWeight D ρ η m x) := (rfl)

@[simp, grind =]
theorem rescaledBasisFun_zero_left (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (j : ℕ) (x : D) :
    rescaledBasisFun D ρ η 0 j x = 0 := by
  simp [rescaledBasisFun_def]

/-- Every rescaled basis function `rescaledBasisFun D ρ η m j` is Borel measurable on `D`. -/
theorem measurable_rescaledBasisFun (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m j : ℕ) :
    Measurable (rescaledBasisFun D ρ η m j) :=
  (Lp.stronglyMeasurable (η j)).measurable.div
    (Real.continuous_sqrt.measurable.comp (measurable_christoffelWeight D ρ η m))

/-- For `j < m`, vanishing of `christoffelWeight D ρ η m x` forces `(η j : D → ℝ) x = 0`. -/
theorem eta_apply_eq_zero_of_christoffelWeight_eq_zero {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} {m j : ℕ} (hj : j < m) {x : D}
    (hx : christoffelWeight D ρ η m x = 0) :
    (η j : D → ℝ) x = 0 := by
  rw [christoffelWeight_def, mul_eq_zero] at hx
  have hm_ne : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by omega))
  have hsum : ∑ k ∈ Finset.range m, ((η k : D → ℝ) x) ^ 2 = 0 := hx.resolve_left hm_ne
  have hsq : ((η j : D → ℝ) x) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum j (Finset.mem_range.2 hj)
  exact sq_eq_zero_iff.1 hsq

/-- For `j < m`, `rescaledBasisFun D ρ η m j x * √(christoffelWeight D ρ η m x) = η_j(x)` holds
pointwise at every `x : D`, including where `christoffelWeight` vanishes. -/
theorem rescaledBasisFun_mul_sqrt_christoffelWeight {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) {m j : ℕ} (hj : j < m) (x : D) :
    rescaledBasisFun D ρ η m j x * √(christoffelWeight D ρ η m x) = (η j : D → ℝ) x := by
  rw [rescaledBasisFun_def]
  rcases (christoffelWeight_nonneg D ρ η m x).eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, div_zero, zero_mul,
      eta_apply_eq_zero_of_christoffelWeight_eq_zero hj h0.symm]
  · exact div_mul_cancel₀ _ (Real.sqrt_pos.2 hpos).ne'

/-- Pointwise identity `(η̃_j x * η̃_k x) * h_{m,d}(x) = η_j x * η_k x` for `j, k < m`. -/
theorem rescaledBasisFun_mul_mul_christoffelWeight {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) {m j k : ℕ} (hj : j < m) (hk : k < m)
    (x : D) :
    rescaledBasisFun D ρ η m j x * rescaledBasisFun D ρ η m k x * christoffelWeight D ρ η m x =
      (η j : D → ℝ) x * (η k : D → ℝ) x := by
  have hsq : √(christoffelWeight D ρ η m x) * √(christoffelWeight D ρ η m x) =
      christoffelWeight D ρ η m x :=
    Real.mul_self_sqrt (christoffelWeight_nonneg D ρ η m x)
  calc rescaledBasisFun D ρ η m j x * rescaledBasisFun D ρ η m k x * christoffelWeight D ρ η m x
      = rescaledBasisFun D ρ η m j x * rescaledBasisFun D ρ η m k x *
          (√(christoffelWeight D ρ η m x) * √(christoffelWeight D ρ η m x)) := by rw [hsq]
    _ = (rescaledBasisFun D ρ η m j x * √(christoffelWeight D ρ η m x)) *
          (rescaledBasisFun D ρ η m k x * √(christoffelWeight D ρ η m x)) := by ring
    _ = (η j : D → ℝ) x * (η k : D → ℝ) x := by
        rw [rescaledBasisFun_mul_sqrt_christoffelWeight η hj,
          rescaledBasisFun_mul_sqrt_christoffelWeight η hk]

/-- For `j, k < m`, the product `rescaledBasisFun D ρ η m j * rescaledBasisFun D ρ η m k` is
Bochner integrable with respect to `christoffelMeasure D ρ η m`. -/
theorem integrable_rescaledBasisFun_mul {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    [IsProbDensityOn D ρ] (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) {m j k : ℕ} (hj : j < m)
    (hk : k < m) :
    Integrable (fun x ↦ rescaledBasisFun D ρ η m j x * rescaledBasisFun D ρ η m k x)
      (christoffelMeasure D ρ η m) := by
  rw [christoffelMeasure_eq_withDensity,
    integrable_withDensity_iff (measurable_christoffelWeight D ρ η m).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint : Integrable (fun x : D ↦ (η j : D → ℝ) x * (η k : D → ℝ) x)
      (weightedL2Measure D ρ) := by
    simpa [mul_comm] using L2.integrable_inner (𝕜 := ℝ) (η j) (η k)
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (christoffelWeight_nonneg D ρ η m x),
    rescaledBasisFun_mul_mul_christoffelWeight η hj hk x]

/-- For `j, k < m`, the inner-product integral of `rescaledBasisFun` against `christoffelMeasure`
recovers the `L_2(D, ρ(x) dx)` inner product `⟪η j, η k⟫_ℝ`. -/
theorem integral_rescaledBasisFun_mul {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    [IsProbDensityOn D ρ] (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) {m j k : ℕ} (hj : j < m)
    (hk : k < m) :
    ∫ x, rescaledBasisFun D ρ η m j x * rescaledBasisFun D ρ η m k x
        ∂(christoffelMeasure D ρ η m) = ⟪η j, η k⟫_ℝ := by
  rw [christoffelMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_christoffelWeight D ρ η m).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_Lp_mul_eq_inner]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (christoffelWeight_nonneg D ρ η m x), smul_eq_mul, mul_comm,
    rescaledBasisFun_mul_mul_christoffelWeight η hj hk x]

/-- When `η` is orthonormal in `L_2(D, ρ(x) dx)`, the first `m` rescaled functions
`rescaledBasisFun D ρ η m j` (`j < m`) are orthonormal in `L_2(D, christoffelMeasure D ρ η m)`. -/
theorem integral_rescaledBasisFun_mul_of_orthonormal {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} [IsProbDensityOn D ρ] {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)}
    (hη : Orthonormal ℝ η) {m j k : ℕ} (hj : j < m) (hk : k < m) :
    ∫ x, rescaledBasisFun D ρ η m j x * rescaledBasisFun D ρ η m k x
        ∂(christoffelMeasure D ρ η m) = if j = k then 1 else 0 := by
  rw [integral_rescaledBasisFun_mul η hj hk, orthonormal_iff_ite.1 hη j k]

/-- Wherever `0 < christoffelWeight D ρ η m x`, the sum of squares of the first `m` rescaled
functions equals `m`. -/
theorem sum_rescaledBasisFun_sq_eq_of_pos {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) {m : ℕ} {x : D}
    (hx : 0 < christoffelWeight D ρ η m x) :
    ∑ j ∈ Finset.range m, (rescaledBasisFun D ρ η m j x) ^ 2 = (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := by
    intro hm0
    have hm_zero : m = 0 := Nat.cast_eq_zero.1 hm0
    subst hm_zero
    simp at hx
  have hsq : √(christoffelWeight D ρ η m x) ^ 2 = christoffelWeight D ρ η m x :=
    Real.sq_sqrt hx.le
  simp_rw [rescaledBasisFun_def, div_pow, hsq, ← Finset.sum_div]
  have hsum : ∑ j ∈ Finset.range m, ((η j : D → ℝ) x) ^ 2 =
      (m : ℝ) * christoffelWeight D ρ η m x := by
    rw [christoffelWeight_def, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  rw [hsum, mul_div_cancel_right₀ _ hx.ne']

/-- Pointwise Christoffel sum-of-squares bound `∑_{j < m} |η̃_j(x)|^2 ≤ m` for every `x ∈ D`. -/
theorem sum_rescaledBasisFun_sq_le (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) (x : D) :
    ∑ j ∈ Finset.range m, (rescaledBasisFun D ρ η m j x) ^ 2 ≤ (m : ℝ) := by
  rcases (christoffelWeight_nonneg D ρ η m x).eq_or_lt with h0 | hpos
  · simp_rw [rescaledBasisFun_def, ← h0, Real.sqrt_zero, div_zero]
    simp
  · exact (sum_rescaledBasisFun_sq_eq_of_pos η hpos).le

end ChristoffelSampling

/-! ### 2. Design & Gram Matrices, Matrix Chernoff Concentration & Spectral Inverse Bound -/

section DesignAndGramMatrices

variable {d : ℕ}

/-- Rescaled `n × m` design matrix `L̃_m(X)_{i, j} = η̃_j(X_i)` evaluated at `X : Fin n → D`. -/
noncomputable def wlsDesignMatrix (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun i j ↦ rescaledBasisFun D ρ η m j.1 (X i)

theorem wlsDesignMatrix_def (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    wlsDesignMatrix D ρ η m n X = fun i j ↦ rescaledBasisFun D ρ η m j.1 (X i) := (rfl)

@[simp, grind =]
theorem wlsDesignMatrix_apply (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) (i : Fin n) (j : Fin m) :
    wlsDesignMatrix D ρ η m n X i j = rescaledBasisFun D ρ η m j.1 (X i) := (rfl)

/-- Empirical `m × m` Gram matrix `H̃_m(X) = n⁻¹ L̃_m(X)ᵀ L̃_m(X)`. -/
noncomputable def wlsGramMatrix (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    Matrix (Fin m) (Fin m) ℝ :=
  (n : ℝ)⁻¹ • ((wlsDesignMatrix D ρ η m n X)ᵀ * wlsDesignMatrix D ρ η m n X)

theorem wlsGramMatrix_def (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    wlsGramMatrix D ρ η m n X =
      (n : ℝ)⁻¹ • ((wlsDesignMatrix D ρ η m n X)ᵀ * wlsDesignMatrix D ρ η m n X) := (rfl)

@[simp, grind =]
theorem wlsGramMatrix_apply (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) (j k : Fin m) :
    wlsGramMatrix D ρ η m n X j k =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        rescaledBasisFun D ρ η m j.1 (X i) * rescaledBasisFun D ρ η m k.1 (X i) := by
  simp [wlsGramMatrix_def, Matrix.mul_apply]

/-- The empirical Gram matrix `wlsGramMatrix` is symmetric. -/
theorem isSymm_wlsGramMatrix (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    (wlsGramMatrix D ρ η m n X).IsSymm := by
  rw [wlsGramMatrix_def]
  refine Matrix.IsSymm.smul ?_ _
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The design matrix map `X ↦ wlsDesignMatrix D ρ η m n X` is Borel measurable. -/
theorem measurable_wlsDesignMatrix (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) :
    Measurable (wlsDesignMatrix D ρ η m n) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_rescaledBasisFun D ρ η m j.1).comp (measurable_pi_apply i)

/-- The empirical Gram matrix map `X ↦ wlsGramMatrix D ρ η m n X` is Borel measurable. -/
theorem measurable_wlsGramMatrix (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) :
    Measurable (wlsGramMatrix D ρ η m n) := by
  refine Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦ ?_
  simp_rw [wlsGramMatrix_apply]
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_rescaledBasisFun D ρ η m j.1).comp (measurable_pi_apply i)).mul
      ((measurable_rescaledBasisFun D ρ η m k.1).comp (measurable_pi_apply i))

/-- The well-conditioned Gram event `{X | ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ 1 / 2}` is Borel
measurable. -/
theorem measurableSet_wlsGramMatrix_norm_sub_one_le (D : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : D → ℝ) (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) :
    MeasurableSet {X : Fin n → D | ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)} := by
  have hcont : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ ‖M - 1‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  exact (hcont.measurable.comp (measurable_wlsGramMatrix D ρ η m n)) measurableSet_Iic

private noncomputable def rankOneBasisMatrix (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) (x : D) : Matrix (Fin m) (Fin m) ℝ :=
  fun j k ↦ rescaledBasisFun D ρ η m j.1 x * rescaledBasisFun D ρ η m k.1 x

private lemma wlsGramMatrix_eq_avg_rankOne (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m n : ℕ) (X : Fin n → D) :
    wlsGramMatrix D ρ η m n X =
      (n : ℝ)⁻¹ • ∑ i : Fin n, rankOneBasisMatrix D ρ η m (X i) := by
  ext j k
  simp [wlsGramMatrix_apply, rankOneBasisMatrix, Matrix.sum_apply]

private lemma measurable_rankOneBasisMatrix (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) :
    Measurable (rankOneBasisMatrix D ρ η m) :=
  Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦
    (measurable_rescaledBasisFun D ρ η m j.1).mul (measurable_rescaledBasisFun D ρ η m k.1)

private lemma posSemidef_rankOneBasisMatrix (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) (x : D) :
    (rankOneBasisMatrix D ρ η m x).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext j k
    simp [rankOneBasisMatrix, mul_comm]
  · have hdot : star v ⬝ᵥ (rankOneBasisMatrix D ρ η m x) *ᵥ v =
        (∑ j : Fin m, v j * rescaledBasisFun D ρ η m j.1 x) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, rankOneBasisMatrix, Finset.mul_sum, sq]
      congr 1
      ext j
      simp only [Finset.sum_mul]
      congr 1
      ext k
      ring
    rw [hdot]
    exact sq_nonneg _

private lemma norm_rankOneBasisMatrix_le (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    (η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)) (m : ℕ) (x : D) :
    ‖rankOneBasisMatrix D ρ η m x‖ ≤ (m : ℝ) := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg m) fun w ↦ ?_
  set v : Fin m → ℝ := fun j ↦ rescaledBasisFun D ρ η m j.1 x
  have hv_sum : ∑ j : Fin m, (v j) ^ 2 ≤ (m : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (rescaledBasisFun D ρ η m j x) ^ 2) m]
    exact sum_rescaledBasisFun_sq_le D ρ η m x
  have hnorm_sq : ‖toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
      (rankOneBasisMatrix D ρ η m x) w‖ ^ 2 ≤ ((m : ℝ) * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hmul : ∀ j : Fin m,
        ‖(toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (rankOneBasisMatrix D ρ η m x) w).ofLp j‖ ^ 2 =
          (v j) ^ 2 * (∑ k : Fin m, v k * w.ofLp k) ^ 2 := fun j ↦ by
      rw [ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
      simp only [mulVec, dotProduct, rankOneBasisMatrix, v, mul_assoc, ← Finset.mul_sum, mul_pow]
    simp_rw [hmul, ← Finset.sum_mul]
    have hcs : (∑ k : Fin m, v k * w.ofLp k) ^ 2 ≤
        (∑ k : Fin m, (v k) ^ 2) * (∑ k : Fin m, (w.ofLp k) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w.ofLp
    have hw_sq : ∑ k : Fin m, (w.ofLp k) ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    calc (∑ j : Fin m, (v j) ^ 2) * (∑ k : Fin m, v k * w.ofLp k) ^ 2
        ≤ (∑ j : Fin m, (v j) ^ 2) * ((∑ k : Fin m, (v k) ^ 2) * ‖w‖ ^ 2) := by
          rw [← hw_sq]
          exact mul_le_mul_of_nonneg_left hcs (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ (m : ℝ) * ((m : ℝ) * ‖w‖ ^ 2) := by
          gcongr
      _ = ((m : ℝ) * ‖w‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg m) (norm_nonneg w))).1 hnorm_sq

private lemma integral_rankOneBasisMatrix_eq_one {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    [IsProbDensityOn D ρ] {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ x, rankOneBasisMatrix D ρ η m x ∂(christoffelMeasure D ρ η m) = 1 := by
  have : IsProbabilityMeasure (christoffelMeasure D ρ η m) :=
    isProbabilityMeasure_christoffelMeasure hη hm
  have hint : Integrable (rankOneBasisMatrix D ρ η m) (christoffelMeasure D ρ η m) :=
    Integrable.of_bound
      (measurable_rankOneBasisMatrix D ρ η m).stronglyMeasurable.aestronglyMeasurable
      (m : ℝ) (ae_of_all _ (norm_rankOneBasisMatrix_le D ρ η m))
  ext j k
  let evalCLM : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M j k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heval : (∫ x, rankOneBasisMatrix D ρ η m x ∂(christoffelMeasure D ρ η m)) j k =
      ∫ x, rankOneBasisMatrix D ρ η m x j k ∂(christoffelMeasure D ρ η m) :=
    (evalCLM.integral_comp_comm hint).symm
  rw [heval]
  dsimp only [rankOneBasisMatrix]
  rw [integral_rescaledBasisFun_mul_of_orthonormal hη j.2 k.2]
  simp [Matrix.one_apply, Fin.ext_iff]

private lemma one_div_48_le_chernoffUpperRate_half :
    (1 / 48 : ℝ) ≤ Matrix.chernoffUpperRate (1 / 2) := by
  rw [Matrix.chernoffUpperRate_eq_bennettRate]
  have h := ProbabilityTheory.bernstein_rate_le_bennettRate (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith [show (1 / 48 : ℝ) ≤ (1 / 2 : ℝ) ^ 2 / (2 * (1 + (1 / 2 : ℝ) / 3)) by norm_num]

private lemma integral_eval_pi {n : ℕ} {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → E} (hg : AEStronglyMeasurable g ν) (i : Fin n) :
    ∫ X : Fin n → α, g (X i) ∂(Measure.pi (fun _ : Fin n ↦ ν)) = ∫ x, g x ∂ν := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
  have hmap := integral_map (measurable_pi_apply i).aemeasurable (f := g)
    (μ := Measure.pi (fun _ : Fin n ↦ ν)) (hmp.map_eq.symm ▸ hg)
  rw [← hmap, hmp.map_eq]

/-- Spectral deviation probability bound for the empirical Gram matrix `wlsGramMatrix` under
independent Christoffel sampling: for `1 ≤ n` and `1 ≤ m`,
`ℙ(‖H̃_m(X) - I_m‖ > 1 / 2) ≤ (2 n)^{√2} exp(-n / (48 m))`. -/
theorem wlsGramMatrix_norm_sub_one_gt_prob_le {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    [IsProbDensityOn D ρ] {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η)
    {m n : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (Measure.pi (fun _ : Fin n ↦ christoffelMeasure D ρ η m)).real
        {X : Fin n → D | (1 / 2 : ℝ) < ‖wlsGramMatrix D ρ η m n X - 1‖} ≤
      (2 * (n : ℝ)) ^ √2 * Real.exp (-(n : ℝ) / (48 * (m : ℝ))) := by
  have : IsProbabilityMeasure (christoffelMeasure D ρ η m) :=
    isProbabilityMeasure_christoffelMeasure hη hm
  set P : Measure (Fin n → D) := Measure.pi (fun _ : Fin n ↦ christoffelMeasure D ρ η m)
  have h1_sqrt2 : (1 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2n_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrpow_ge : 2 * (n : ℝ) ≤ (2 * (n : ℝ)) ^ √2 := by
    calc 2 * (n : ℝ) = (2 * (n : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (2 * (n : ℝ)) ^ √2 :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) h1_sqrt2
  by_cases hmn : m ≤ n
  · set Z : Fin n → (Fin n → D) → Matrix (Fin m) (Fin m) ℝ :=
      fun i X ↦ rankOneBasisMatrix D ρ η m (X i)
    have hZ_ind : iIndepFun Z P :=
      iIndepFun_pi fun _ ↦ (measurable_rankOneBasisMatrix D ρ η m).aemeasurable
    have hZ_meas : ∀ i, AEMeasurable (Z i) P := fun i ↦
      ((measurable_rankOneBasisMatrix D ρ η m).comp (measurable_pi_apply i)).aemeasurable
    have hZ_psd : ∀ i, ∀ᵐ X ∂P, (Z i X).PosSemidef := fun i ↦
      ae_of_all _ fun X ↦ posSemidef_rankOneBasisMatrix D ρ η m (X i)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hZ_bdd : ∀ i, ∀ᵐ X ∂P, ‖Z i X‖ ≤ (m : ℝ) := fun i ↦
      ae_of_all _ fun X ↦ norm_rankOneBasisMatrix_le D ρ η m (X i)
    have hZ_mean : ∀ i, ∫ X, Z i X ∂P = 1 := fun i ↦ by
      rw [integral_eval_pi
        (measurable_rankOneBasisMatrix D ρ η m).stronglyMeasurable.aestronglyMeasurable i,
        integral_rankOneBasisMatrix_eq_one hη hm]
    have hmc := Matrix.matrix_chernoff_norm_avg_sub_one_gt (by omega : 0 < n)
      hZ_ind hZ_meas hZ_psd hm_pos hZ_bdd hZ_mean
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hset : {X : Fin n → D | (1 / 2 : ℝ) < ‖wlsGramMatrix D ρ η m n X - 1‖} =
        {X : Fin n → D | (1 / 2 : ℝ) < ‖((n : ℝ)⁻¹ • ∑ i : Fin n, Z i X) - 1‖} := by
      ext X
      simp [wlsGramMatrix_eq_avg_rankOne, Z]
    rw [hset]
    refine hmc.trans ?_
    rw [Fintype.card_fin]
    have h2m_le : 2 * (m : ℝ) ≤ (2 * (n : ℝ)) ^ √2 := by
      have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    have hexp_le : Real.exp (-(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (m : ℝ)) ≤
        Real.exp (-(n : ℝ) / (48 * (m : ℝ))) := by
      refine Real.exp_le_exp.2 ?_
      have hrate := one_div_48_le_chernoffUpperRate_half
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : (n : ℝ) / (48 * (m : ℝ)) ≤
          (n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (m : ℝ) := by
        rw [div_eq_mul_inv, mul_inv, ← mul_assoc, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hm_pos.le)
        nlinarith
      rw [neg_mul, neg_div, neg_div]
      linarith
    exact mul_le_mul h2m_le hexp_le (Real.exp_nonneg _) (by positivity)
  · push Not at hmn
    have hprob_le_one :
        P.real {X : Fin n → D | (1 / 2 : ℝ) < ‖wlsGramMatrix D ρ η m n X - 1‖} ≤ 1 := by
      calc P.real {X : Fin n → D | (1 / 2 : ℝ) < ‖wlsGramMatrix D ρ η m n X - 1‖}
          ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    refine hprob_le_one.trans ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmn.le
    have hquot : -(1 / 48 : ℝ) ≤ -(n : ℝ) / (48 * (m : ℝ)) := by
      have hle : (n : ℝ) / (48 * (m : ℝ)) ≤ 1 / 48 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [neg_div]
      linarith
    have hexp_ge : (47 / 48 : ℝ) ≤ Real.exp (-(n : ℝ) / (48 * (m : ℝ))) := by
      calc (47 / 48 : ℝ) = -(1 / 48 : ℝ) + 1 := by norm_num
        _ ≤ Real.exp (-(1 / 48 : ℝ)) := Real.add_one_le_exp _
        _ ≤ Real.exp (-(n : ℝ) / (48 * (m : ℝ))) := Real.exp_le_exp.2 hquot
    have hbase_ge : (2 : ℝ) ≤ (2 * (n : ℝ)) ^ √2 := h2n_ge2.trans hrpow_ge
    nlinarith

/-- When `1 ≤ n` and `‖wlsGramMatrix D ρ η m n X - 1‖ ≤ 1 / 2`, the unnormalized Gram matrix
`(wlsDesignMatrix D ρ η m n X)ᵀ * wlsDesignMatrix D ρ η m n X` is invertible (`IsUnit`) and its
spectral inverse norm satisfies `‖((L̃_m)ᵀ L̃_m)⁻¹‖ ≤ 2 / n`. -/
theorem norm_inv_transpose_mul_wlsDesignMatrix_le {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} {m n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → D} (hH : ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)) :
    IsUnit ((wlsDesignMatrix D ρ η m n X)ᵀ * wlsDesignMatrix D ρ η m n X) ∧
      ‖((wlsDesignMatrix D ρ η m n X)ᵀ * wlsDesignMatrix D ρ η m n X)⁻¹‖ ≤ 2 / (n : ℝ) := by
  set L : Matrix (Fin n) (Fin m) ℝ := wlsDesignMatrix D ρ η m n X
  set H : Matrix (Fin m) (Fin m) ℝ := wlsGramMatrix D ρ η m n X
  set B : Matrix (Fin m) (Fin m) ℝ := 1 - H
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hB_le : ‖B‖ ≤ (1 / 2 : ℝ) := by
    have hneg : B = -(H - 1) := (neg_sub H 1).symm
    rw [hneg, norm_neg]
    exact hH
  have hB_lt : ‖B‖ < 1 := hB_le.trans_lt (by norm_num)
  have h1B : 1 - B = H := sub_sub_self 1 H
  have hH_unit : IsUnit H := h1B ▸ isUnit_one_sub_of_norm_lt_one hB_lt
  have hA_eq : Lᵀ * L = (n : ℝ) • H := by
    rw [show H = (n : ℝ)⁻¹ • (Lᵀ * L) from rfl, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
  have hA_eq_mul : Lᵀ * L = algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) (n : ℝ) * H := by
    rw [hA_eq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hA_unit : IsUnit (Lᵀ * L) := by
    rw [hA_eq_mul]
    exact ((IsUnit.mk0 (n : ℝ) hn_pos.ne').map _).mul hH_unit
  refine ⟨hA_unit, ?_⟩
  have hH_inv_norm : ‖H⁻¹‖ ≤ 2 := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← h1B, ← geom_series_eq_inverse B hB_lt]
    have hpow_le : ∀ k : ℕ, ‖B ^ k‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
      rcases k with _ | k
      · simpa using Matrix.l2_opNorm_one_le (n := Fin m) (𝕜 := ℝ)
      · exact (norm_pow_le' B (Nat.succ_pos k)).trans
          (pow_le_pow_left₀ (norm_nonneg B) hB_le (k + 1))
    have hsum_half : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum_norm : Summable (fun k : ℕ ↦ ‖B ^ k‖) :=
      Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) hpow_le hsum_half
    calc ‖∑' k : ℕ, B ^ k‖
        ≤ ∑' k : ℕ, ‖B ^ k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
          Summable.tsum_le_tsum hpow_le hsum_norm hsum_half
      _ = (1 - (1 / 2 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have hA_inv_eq : (Lᵀ * L)⁻¹ = (n : ℝ)⁻¹ • H⁻¹ := by
    have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).1 hH_unit
    have hA_det : IsUnit (Lᵀ * L).det := (Matrix.isUnit_iff_isUnit_det (Lᵀ * L)).1 hA_unit
    have hmul : (Lᵀ * L) * ((n : ℝ)⁻¹ • H⁻¹) = 1 := by
      rw [hA_eq, smul_mul_smul_comm, mul_inv_cancel₀ hn_pos.ne', one_smul,
        Matrix.mul_nonsing_inv H hH_det]
    calc (Lᵀ * L)⁻¹ = (Lᵀ * L)⁻¹ * ((Lᵀ * L) * ((n : ℝ)⁻¹ • H⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = ((Lᵀ * L)⁻¹ * (Lᵀ * L)) * ((n : ℝ)⁻¹ • H⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = (n : ℝ)⁻¹ • H⁻¹ := by rw [Matrix.nonsing_inv_mul _ hA_det, Matrix.one_mul]
  rw [hA_inv_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hH_inv_norm (inv_nonneg.2 hn_pos.le)

/-- Invertibility projection of `norm_inv_transpose_mul_wlsDesignMatrix_le`. -/
theorem isUnit_transpose_mul_wlsDesignMatrix {D : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : D → ℝ} {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} {m n : ℕ} (hn : 1 ≤ n)
    {X : Fin n → D} (hH : ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)) :
    IsUnit ((wlsDesignMatrix D ρ η m n X)ᵀ * wlsDesignMatrix D ρ η m n X) :=
  (norm_inv_transpose_mul_wlsDesignMatrix_le hn hH).1

/-- High-probability conditioning guarantee for logarithmic oversampling: for `δ ∈ (0, 1)`,
`1 ≤ n`, and `m = ⌊n / (48 (√2 ln(2 n) - ln δ))⌋₊ ≥ 1`, the event `‖H̃_m(X) - I_m‖ ≤ 1 / 2` holds
with probability at least `1 - δ` under independent Christoffel sampling. -/
theorem wlsGramMatrix_norm_sub_one_le_prob_ge {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}
    [IsProbDensityOn D ρ] {η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ)} (hη : Orthonormal ℝ η)
    {m n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hm_eq : m = ⌊(n : ℝ) / (48 * (√2 * Real.log (2 * (n : ℝ)) - Real.log δ))⌋₊)
    (hm : 1 ≤ m) :
    1 - δ ≤ (Measure.pi (fun _ : Fin n ↦ christoffelMeasure D ρ η m)).real
      {X : Fin n → D | ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)} := by
  have : IsProbabilityMeasure (christoffelMeasure D ρ η m) :=
    isProbabilityMeasure_christoffelMeasure hη hm
  set P : Measure (Fin n → D) := Measure.pi (fun _ : Fin n ↦ christoffelMeasure D ρ η m)
  set B : ℝ := √2 * Real.log (2 * (n : ℝ)) - Real.log δ
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hlog2n_nonneg : 0 ≤ Real.log (2 * (n : ℝ)) := by
    refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlogδ_neg : Real.log δ < 0 := Real.log_neg hδ.1 hδ.2
  have hB_pos : 0 < B := by
    have hmul : 0 ≤ √2 * Real.log (2 * (n : ℝ)) := mul_nonneg (Real.sqrt_nonneg 2) hlog2n_nonneg
    dsimp only [B]
    linarith
  have h48B_pos : 0 < 48 * B := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hm_le : (m : ℝ) ≤ (n : ℝ) / (48 * B) := by
    rw [hm_eq]
    exact Nat.floor_le (div_nonneg (Nat.cast_nonneg n) h48B_pos.le)
  have hB_le_quot : B ≤ (n : ℝ) / (48 * (m : ℝ)) := by
    have hmul := (le_div_iff₀ h48B_pos).1 hm_le
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 48 * (m : ℝ))]
    linarith
  have htail_le_δ : (2 * (n : ℝ)) ^ √2 * Real.exp (-(n : ℝ) / (48 * (m : ℝ))) ≤ δ := by
    have hexp_le : Real.exp (-(n : ℝ) / (48 * (m : ℝ))) ≤
        Real.exp (Real.log δ - √2 * Real.log (2 * (n : ℝ))) := by
      refine Real.exp_le_exp.2 ?_
      dsimp only [B] at hB_le_quot
      rw [neg_div]
      linarith
    have hexp_eq :
        (2 * (n : ℝ)) ^ √2 * Real.exp (Real.log δ - √2 * Real.log (2 * (n : ℝ))) = δ := by
      rw [Real.rpow_def_of_pos h2n_pos √2, mul_comm (Real.log (2 * (n : ℝ))) √2,
        Real.exp_sub, Real.exp_log hδ.1, mul_div_cancel₀ _ (Real.exp_pos _).ne']
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq hexp_eq
  have htail := (wlsGramMatrix_norm_sub_one_gt_prob_le hη hn hm).trans htail_le_δ
  set G : Set (Fin n → D) := {X : Fin n → D | ‖wlsGramMatrix D ρ η m n X - 1‖ ≤ (1 / 2 : ℝ)}
  set E_bad : Set (Fin n → D) := {X : Fin n → D | (1 / 2 : ℝ) < ‖wlsGramMatrix D ρ η m n X - 1‖}
  have huniv : (Set.univ : Set (Fin n → D)) ⊆ G ∪ E_bad := fun X _ ↦ by
    rcases le_or_gt ‖wlsGramMatrix D ρ η m n X - 1‖ (1 / 2 : ℝ) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hsum : (1 : ℝ) ≤ P.real G + P.real E_bad := by
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ ≤ P.real (G ∪ E_bad) := measureReal_mono huniv
      _ ≤ P.real G + P.real E_bad := measureReal_union_le G E_bad
  linarith

end DesignAndGramMatrices

end Papers.arxiv_2101_05200
