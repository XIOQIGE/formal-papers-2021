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

public import PaperLib.Analysis.Fourier.SpectralBarron.CosineBasis
public import Papers.arxiv_2101_05200.Defs

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Infinite-Dimensional Unit-Cube Gaussian Cosine Process Witnesses

This module constructs concrete, nondegenerate infinite-dimensional intended-domain witnesses for
multivariate average-case `L_2`-approximation on the unit cube `D_d = [0, 1]^d` with uniform
density `ρ_d = 1`, continuous-function Banach space `F_d = C([0, 1]^d, ℝ)`, target Hilbert space
`G_d = L_2([0, 1]^d, dx)`, and `APP_d : C([0, 1]^d, ℝ) →L[ℝ] L_2([0, 1]^d, dx)`:

1. **Unit-cube continuous-function carrier and cosine Hilbert basis**: `unitCubeDomain`,
   `unitCubeDensity`, `UnitCubeContinuousSpace`, `not_finiteDimensional_unitCubeContinuousSpace`,
   `unitCubeAPP`, `normCosineModeContinuous`, and `unitCubeCosineHilbertBasis`.
2. **Nondegenerate exponentially-decaying Gaussian cosine process (`expCosineGaussianMeasure`)**:
   zero-mean Gaussian Borel measure on `C([0, 1]^d, ℝ)` with trivial covariance kernel
   (`ker covOp = ⊥`) and exact eigenvalues `λ_{k+1, d} = 16^{-(k+1)}`, establishing both the
   uniform exponential eigenvalue decay condition and its sharpness lower bound simultaneously with
   `A = B = √15` and `q = q_0 = 1/4`.
3. **Nondegenerate flat-block Gaussian cosine process (`flatBlockGaussianMeasure`)**:
   zero-mean Gaussian Borel measure on `C([0, 1]^d, ℝ)` with trivial covariance kernel
   (`ker covOp = ⊥`), unit eigenvalues `λ_{k+1, d} = 1` on the first `2^d` modes, and initial
   squared error `Γ_d ∈ [2^d, 2^d + 1]`, serving as an intractable intended-domain benchmark.

## Main declarations

- **Unit-cube carrier and cosine basis**:
  `Papers.«arxiv-2101.05200».unitCubeDomain`, `Papers.«arxiv-2101.05200».unitCubeDensity`,
  `Papers.«arxiv-2101.05200».instIsProbDensityOnUnitCube`,
  `Papers.«arxiv-2101.05200».UnitCubeContinuousSpace`,
  `Papers.«arxiv-2101.05200».not_finiteDimensional_unitCubeContinuousSpace`,
  `Papers.«arxiv-2101.05200».unitCubeAPP`,
  `Papers.«arxiv-2101.05200».normCosineModeContinuous`,
  `Papers.«arxiv-2101.05200».unitCubeCosineHilbertBasis`,
  `Papers.«arxiv-2101.05200».unitCubeAPP_normCosineModeContinuous`,
  `Papers.«arxiv-2101.05200».enumMode`.
- **Exponentially-decaying Gaussian cosine witness**:
  `Papers.«arxiv-2101.05200».expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».instIsAvgCaseL2SettingExpCosine`,
  `Papers.«arxiv-2101.05200».ker_covOp_expCosineGaussianMeasure_eq_bot`,
  `Papers.«arxiv-2101.05200».covEigenvalue_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».initialErrorSq_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».initialError_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».sqrt_covEigenvalue_expCosineGaussianMeasure`.
- **Flat-block intractable Gaussian cosine witness**:
  `Papers.«arxiv-2101.05200».flatBlockGaussianMeasure`,
  `Papers.«arxiv-2101.05200».instIsAvgCaseL2SettingFlatBlock`,
  `Papers.«arxiv-2101.05200».ker_covOp_flatBlockGaussianMeasure_eq_bot`,
  `Papers.«arxiv-2101.05200».covEigenvalue_flatBlockGaussianMeasure`,
  `Papers.«arxiv-2101.05200».covEigenvalue_flatBlockGaussianMeasure_of_lt`,
  `Papers.«arxiv-2101.05200».initialErrorSq_flatBlockGaussianMeasure_bounds`.

## Source correspondence

`main.tex`:

- Subsection 2.1, `\label{2.1}`, `\label{2.2-0}` (lines 352–416):
  `Papers.«arxiv-2101.05200».unitCubeDomain`, `Papers.«arxiv-2101.05200».unitCubeDensity`,
  `Papers.«arxiv-2101.05200».instIsProbDensityOnUnitCube`,
  `Papers.«arxiv-2101.05200».UnitCubeContinuousSpace`,
  `Papers.«arxiv-2101.05200».not_finiteDimensional_unitCubeContinuousSpace`,
  `Papers.«arxiv-2101.05200».unitCubeAPP`,
  `Papers.«arxiv-2101.05200».unitCubeCosineHilbertBasis`,
  `Papers.«arxiv-2101.05200».instIsAvgCaseL2SettingExpCosine`,
  `Papers.«arxiv-2101.05200».ker_covOp_expCosineGaussianMeasure_eq_bot`,
  `Papers.«arxiv-2101.05200».instIsAvgCaseL2SettingFlatBlock`,
  `Papers.«arxiv-2101.05200».ker_covOp_flatBlockGaussianMeasure_eq_bot`.
- Subsection 2.2, `\label{2.7}`, `\label{2.9}` (lines 454–570) and Section 5, `\label{5.01}`
  (lines 1425–1575):
  `Papers.«arxiv-2101.05200».expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».covEigenvalue_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».initialErrorSq_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».initialError_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».sqrt_covEigenvalue_expCosineGaussianMeasure`,
  `Papers.«arxiv-2101.05200».flatBlockGaussianMeasure`,
  `Papers.«arxiv-2101.05200».covEigenvalue_flatBlockGaussianMeasure_of_lt`,
  `Papers.«arxiv-2101.05200».initialErrorSq_flatBlockGaussianMeasure_bounds`.
-/

public section

namespace Papers.arxiv_2101_05200

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace lp ProbabilityTheory Real

/-! ### 1. Unit-Cube Continuous-Function Carrier and Cosine Hilbert Basis -/

section UnitCubeCarrier

/-- Closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCubeDomain (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  SpectralBarron.unitClosedCube d

theorem unitCubeDomain_def (d : ℕ) :
    unitCubeDomain d = SpectralBarron.unitClosedCube d := (rfl)

@[simp, grind =]
theorem mem_unitCubeDomain_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeDomain d ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Compactness of the subtype `unitCubeDomain d = [0, 1]^d`. -/
instance instCompactSpaceUnitCubeDomain (d : ℕ) : CompactSpace (unitCubeDomain d) :=
  SpectralBarron.instCompactSpaceUnitClosedCube d

/-- Nonemptiness of the subtype `unitCubeDomain d = [0, 1]^d`. -/
instance instNonemptyUnitCubeDomain (d : ℕ) : Nonempty (unitCubeDomain d) :=
  ⟨⟨0, SpectralBarron.zero_mem_unitClosedCube d⟩⟩

/-- Uniform probability density `ρ_d = 1` on `unitCubeDomain d`. -/
def unitCubeDensity (d : ℕ) : unitCubeDomain d → ℝ :=
  fun _ ↦ 1

theorem unitCubeDensity_def (d : ℕ) :
    unitCubeDensity d = fun _ ↦ 1 := (rfl)

@[simp, grind =]
theorem unitCubeDensity_apply (d : ℕ) (x : unitCubeDomain d) :
    unitCubeDensity d x = 1 := (rfl)

/-- Measurability of `unitCubeDomain d` as a closed subset of `ℝ^d`. -/
theorem measurableSet_unitCubeDomain (d : ℕ) : MeasurableSet (unitCubeDomain d) :=
  (SpectralBarron.isClosed_unitClosedCube d).measurableSet

/-- The `d`-dimensional Lebesgue measure of `unitCubeDomain d = [0, 1]^d` is `1`. -/
@[simp]
theorem volume_unitCubeDomain (d : ℕ) : volume (unitCubeDomain d) = 1 := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : e ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = unitCubeDomain d := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, mem_unitCubeDomain_iff]
    exact Iff.rfl
  rw [← hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

private theorem restrict_unitCubeDomain_eq_unitOpenCube (d : ℕ) :
    volume.restrict (unitCubeDomain d) = volume.restrict (SpectralBarron.unitOpenCube d) := by
  have hsub : SpectralBarron.unitOpenCube d ⊆ unitCubeDomain d :=
    SpectralBarron.unitOpenCube_subset_unitClosedCube d
  have hopen_meas : MeasurableSet (SpectralBarron.unitOpenCube d) :=
    (SpectralBarron.isOpen_unitOpenCube d).measurableSet
  have hdiff : volume (unitCubeDomain d \ SpectralBarron.unitOpenCube d) = 0 := by
    rw [measure_sdiff hsub hopen_meas.nullMeasurableSet
        (by simp [SpectralBarron.volume_unitOpenCube]),
      volume_unitCubeDomain, SpectralBarron.volume_unitOpenCube, tsub_self]
  refine Measure.restrict_congr_set ?_
  refine eventually_iff_exists_mem.2 ⟨(unitCubeDomain d \ SpectralBarron.unitOpenCube d)ᶜ,
    mem_ae_iff.2 (by rwa [compl_compl]), fun x hx ↦ ?_⟩
  have hx_imp := @hsub x
  simp only [Set.mem_compl_iff, Set.mem_sdiff] at hx ⊢
  tauto

/-- The uniform density `unitCubeDensity d = 1` is a valid probability density on `[0, 1]^d`. -/
instance instIsProbDensityOnUnitCube (d : ℕ) :
    IsProbDensityOn (unitCubeDomain d) (unitCubeDensity d) where
  measurableSet_domain := measurableSet_unitCubeDomain d
  measurable_density := measurable_const
  density_nonneg _ := zero_le_one
  integral_density_eq_one := by
    have huniv : lebesgueSubtypeMeasure (unitCubeDomain d) Set.univ = 1 := by
      rw [lebesgueSubtypeMeasure_apply_of_measurableSet (measurableSet_unitCubeDomain d)
        MeasurableSet.univ, Subtype.coe_image_univ, volume_unitCubeDomain]
    rw [unitCubeDensity_def, integral_const, Measure.real, huniv, ENNReal.toReal_one, one_smul]

/-- For uniform density `ρ_d = 1`, `weightedL2Measure` coincides with `lebesgueSubtypeMeasure`. -/
theorem weightedL2Measure_unitCube_eq (d : ℕ) :
    weightedL2Measure (unitCubeDomain d) (unitCubeDensity d) =
      lebesgueSubtypeMeasure (unitCubeDomain d) := by
  rw [weightedL2Measure_def, unitCubeDensity_def]
  simp

/-- Banach space `C([0, 1]^d, ℝ)` of continuous real-valued functions on `unitCubeDomain d`,
equipped with the supremum norm and its Borel σ-algebra. -/
@[expose] def UnitCubeContinuousSpace (d : ℕ) : Type :=
  C(unitCubeDomain d, ℝ)

/-- Supremum-norm `NormedAddCommGroup` structure on `UnitCubeContinuousSpace d`. -/
noncomputable instance instNormedAddCommGroupUnitCubeContinuousSpace (d : ℕ) :
    NormedAddCommGroup (UnitCubeContinuousSpace d) :=
  inferInstanceAs (NormedAddCommGroup C(unitCubeDomain d, ℝ))

/-- Real `NormedSpace` structure on `UnitCubeContinuousSpace d`. -/
noncomputable instance instNormedSpaceUnitCubeContinuousSpace (d : ℕ) :
    NormedSpace ℝ (UnitCubeContinuousSpace d) :=
  inferInstanceAs (NormedSpace ℝ C(unitCubeDomain d, ℝ))

/-- Completeness of `UnitCubeContinuousSpace d` under the supremum norm. -/
instance instCompleteSpaceUnitCubeContinuousSpace (d : ℕ) :
    CompleteSpace (UnitCubeContinuousSpace d) :=
  inferInstanceAs (CompleteSpace C(unitCubeDomain d, ℝ))

/-- Second-countable topology on `UnitCubeContinuousSpace d`. -/
instance instSecondCountableTopologyUnitCubeContinuousSpace (d : ℕ) :
    SecondCountableTopology (UnitCubeContinuousSpace d) :=
  inferInstanceAs (SecondCountableTopology C(unitCubeDomain d, ℝ))

/-- Separability of `UnitCubeContinuousSpace d` under the supremum norm. -/
instance instSeparableSpaceUnitCubeContinuousSpace (d : ℕ) :
    TopologicalSpace.SeparableSpace (UnitCubeContinuousSpace d) :=
  inferInstanceAs (TopologicalSpace.SeparableSpace C(unitCubeDomain d, ℝ))

/-- Function coercion `FunLike` instance on `UnitCubeContinuousSpace d`. -/
instance instFunLikeUnitCubeContinuousSpace (d : ℕ) :
    FunLike (UnitCubeContinuousSpace d) (unitCubeDomain d) ℝ :=
  inferInstanceAs (FunLike C(unitCubeDomain d, ℝ) (unitCubeDomain d) ℝ)

/-- Continuity of point evaluations on `UnitCubeContinuousSpace d`. -/
instance instContinuousEvalConstUnitCubeContinuousSpace (d : ℕ) :
    ContinuousEvalConst (UnitCubeContinuousSpace d) (unitCubeDomain d) ℝ :=
  inferInstanceAs (ContinuousEvalConst C(unitCubeDomain d, ℝ) (unitCubeDomain d) ℝ)

/-- Pointwise linear function-space structure on `UnitCubeContinuousSpace d`. -/
noncomputable instance instIsLinearFunctionSpaceUnitCubeContinuousSpace (d : ℕ) :
    IsLinearFunctionSpace (UnitCubeContinuousSpace d) (unitCubeDomain d) :=
  inferInstanceAs (IsLinearFunctionSpace C(unitCubeDomain d, ℝ) (unitCubeDomain d))

/-- Borel measurable space on `UnitCubeContinuousSpace d`. -/
noncomputable instance instMeasurableSpaceUnitCubeContinuousSpace (d : ℕ) :
    MeasurableSpace (UnitCubeContinuousSpace d) :=
  borel (UnitCubeContinuousSpace d)

/-- `BorelSpace` witness on `UnitCubeContinuousSpace d`. -/
instance instBorelSpaceUnitCubeContinuousSpace (d : ℕ) :
    BorelSpace (UnitCubeContinuousSpace d) :=
  ⟨rfl⟩

/-- Canonical linear isometric equivalence between `UnitCubeContinuousSpace d` and
`C(unitCubeDomain d, ℝ)`. -/
noncomputable def UnitCubeContinuousSpace.equivContinuousMap (d : ℕ) :
    UnitCubeContinuousSpace d ≃ₗᵢ[ℝ] C(unitCubeDomain d, ℝ) :=
  LinearIsometryEquiv.refl ℝ C(unitCubeDomain d, ℝ)

@[simp, grind =]
theorem UnitCubeContinuousSpace.coe_equivContinuousMap {d : ℕ}
    (f : UnitCubeContinuousSpace d) (x : unitCubeDomain d) :
    UnitCubeContinuousSpace.equivContinuousMap d f x = f x := (rfl)

@[simp, grind =]
theorem UnitCubeContinuousSpace.coe_equivContinuousMap_symm {d : ℕ}
    (f : C(unitCubeDomain d, ℝ)) (x : unitCubeDomain d) :
    (UnitCubeContinuousSpace.equivContinuousMap d).symm f x = f x := (rfl)

/-- Continuous linear embedding `APP_d : C([0, 1]^d, ℝ) →L[ℝ] L_2([0, 1]^d, dx)` sending each
continuous function on `[0, 1]^d` to its `L_2` equivalence class. -/
noncomputable def unitCubeAPP (d : ℕ) :
    UnitCubeContinuousSpace d →L[ℝ]
      Lp ℝ 2 (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d)) :=
  (ContinuousMap.toLp 2 (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d)) ℝ).comp
    (UnitCubeContinuousSpace.equivContinuousMap d).toLinearIsometry.toContinuousLinearMap

theorem unitCubeAPP_def (d : ℕ) :
    unitCubeAPP d =
      (ContinuousMap.toLp 2 (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d)) ℝ).comp
        (UnitCubeContinuousSpace.equivContinuousMap d).toLinearIsometry.toContinuousLinearMap :=
  (rfl)

/-- Every `f : UnitCubeContinuousSpace d` agrees almost everywhere with `unitCubeAPP d f`. -/
theorem coeFn_unitCubeAPP {d : ℕ} (f : UnitCubeContinuousSpace d) :
    (unitCubeAPP d f : unitCubeDomain d → ℝ) =ᵐ[
      weightedL2Measure (unitCubeDomain d) (unitCubeDensity d)] (f : unitCubeDomain d → ℝ) :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d))
    (UnitCubeContinuousSpace.equivContinuousMap d f)

/-- Restriction of the `L_2`-normalized cosine mode `SpectralBarron.normCosineMode α` to a
continuous function on `unitCubeDomain d = [0, 1]^d`. -/
noncomputable def normCosineModeContinuous {d : ℕ} (α : Fin d → ℕ) :
    UnitCubeContinuousSpace d :=
  (UnitCubeContinuousSpace.equivContinuousMap d).symm
    ⟨fun x : unitCubeDomain d ↦ SpectralBarron.normCosineMode α x.1, by
      have hcont : Continuous (SpectralBarron.normCosineMode α) := by
        rw [SpectralBarron.normCosineMode_def]
        exact continuous_const.mul (SpectralBarron.continuous_cosineMode α)
      exact hcont.comp continuous_subtype_val⟩

@[simp, grind =]
theorem normCosineModeContinuous_apply {d : ℕ} (α : Fin d → ℕ) (x : unitCubeDomain d) :
    normCosineModeContinuous α x = SpectralBarron.normCosineMode α x.1 := (rfl)

/-- Supremum-norm bound `‖normCosineModeContinuous α‖ ≤ (√2)^d` on `C([0, 1]^d, ℝ)`. -/
theorem norm_normCosineModeContinuous_le {d : ℕ} (α : Fin d → ℕ) :
    ‖normCosineModeContinuous α‖ ≤ (√2) ^ d := by
  rw [normCosineModeContinuous, LinearIsometryEquiv.norm_map]
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  dsimp only [ContinuousMap.coe_mk]
  rw [SpectralBarron.normCosineMode_apply, norm_mul,
    Real.norm_of_nonneg (SpectralBarron.cosineModeNormFactor_pos α).le]
  have hfac : SpectralBarron.cosineModeNormFactor α ≤ (√2) ^ d := by
    rw [SpectralBarron.cosineModeNormFactor_def]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
    exact pow_le_pow_right₀ one_le_two ((Finset.card_filter_le _ _).trans_eq (by simp))
  exact (mul_le_of_le_one_right (SpectralBarron.cosineModeNormFactor_pos α).le
    (SpectralBarron.norm_cosineMode_le_one α x.1)).trans hfac

private theorem orthonormal_unitCubeAPP_normCosineModeContinuous (d : ℕ) :
    Orthonormal ℝ (fun α : Fin d → ℕ ↦ unitCubeAPP d (normCosineModeContinuous α)) := by
  rw [orthonormal_iff_ite]
  intro α β
  rw [L2.inner_def]
  have hcongr :
      (∫ x, ⟪unitCubeAPP d (normCosineModeContinuous α) x,
          unitCubeAPP d (normCosineModeContinuous β) x⟫_ℝ
        ∂weightedL2Measure (unitCubeDomain d) (unitCubeDensity d)) =
      ∫ x, SpectralBarron.normCosineMode α x.1 * SpectralBarron.normCosineMode β x.1
        ∂weightedL2Measure (unitCubeDomain d) (unitCubeDensity d) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitCubeAPP (normCosineModeContinuous α),
      coeFn_unitCubeAPP (normCosineModeContinuous β)] with x hxα hxβ
    rw [RCLike.inner_apply, conj_trivial, hxα, hxβ,
      normCosineModeContinuous_apply, normCosineModeContinuous_apply, mul_comm]
  rw [hcongr, weightedL2Measure_unitCube_eq, lebesgueSubtypeMeasure_def,
    integral_subtype_comap (measurableSet_unitCubeDomain d)
      (fun y ↦ SpectralBarron.normCosineMode α y * SpectralBarron.normCosineMode β y),
    restrict_unitCubeDomain_eq_unitOpenCube,
    SpectralBarron.setIntegral_unitOpenCube_normCosineMode_mul]

private theorem orthogonal_span_unitCubeAPP_normCosineModeContinuous_eq_bot (d : ℕ) :
    (Submodule.span ℝ
      (Set.range fun α : Fin d → ℕ ↦ unitCubeAPP d (normCosineModeContinuous α)))ᗮ = ⊥ := by
  let μ := weightedL2Measure (unitCubeDomain d) (unitCubeDensity d)
  let φ : (Fin d → ℕ) → C(unitCubeDomain d, ℝ) := fun α ↦
    ⟨fun x : unitCubeDomain d ↦ SpectralBarron.cosineMode α x.1,
      (SpectralBarron.continuous_cosineMode α).comp continuous_subtype_val⟩
  let ψ : (Fin d → ℕ) → C(unitCubeDomain d, ℝ) := fun α ↦
    UnitCubeContinuousSpace.equivContinuousMap d (normCosineModeContinuous α)
  have hspan_eq : Submodule.span ℝ (Set.range φ) = Submodule.span ℝ (Set.range ψ) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨α, rfl⟩
      have hrel : φ α = (SpectralBarron.cosineModeNormFactor α)⁻¹ • ψ α := by
        ext x
        simp [φ, ψ, SpectralBarron.normCosineMode_apply,
          (SpectralBarron.cosineModeNormFactor_pos α).ne']
      rw [hrel]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
    · rintro _ ⟨α, rfl⟩
      have hrel : ψ α = SpectralBarron.cosineModeNormFactor α • φ α := by
        ext x; simp [φ, ψ, SpectralBarron.normCosineMode_apply]
      rw [hrel]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  have hdense_C : Dense (Submodule.span ℝ (Set.range ψ) : Set C(unitCubeDomain d, ℝ)) := by
    rw [← hspan_eq]
    exact SpectralBarron.dense_span_cosineMode_continuousMap d
  have hdense_Lp :
      Dense ((ContinuousMap.toLp 2 μ ℝ) ''
        (Submodule.span ℝ (Set.range ψ) : Set C(unitCubeDomain d, ℝ))) :=
    (ContinuousMap.toLp_denseRange (p := 2) ℝ μ ℝ (by norm_num)).dense_image
      (ContinuousMap.toLp 2 μ ℝ).continuous hdense_C
  have himg_sub :
      (ContinuousMap.toLp 2 μ ℝ) ''
          (Submodule.span ℝ (Set.range ψ) : Set C(unitCubeDomain d, ℝ)) ⊆
        (Submodule.span ℝ
          (Set.range fun α : Fin d → ℕ ↦ unitCubeAPP d (normCosineModeContinuous α)) :
            Set (Lp ℝ 2 μ)) := by
    rintro _ ⟨g, hg, rfl⟩
    induction hg using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨α, rfl⟩ := hu
      exact Submodule.subset_span ⟨α, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add _ _ _ _ ih1 ih2 =>
      rw [map_add]
      exact Submodule.add_mem _ ih1 ih2
    | smul c _ _ ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ih
  have hdense_V :
      Dense (Submodule.span ℝ
        (Set.range fun α : Fin d → ℕ ↦ unitCubeAPP d (normCosineModeContinuous α)) :
          Set (Lp ℝ 2 μ)) :=
    hdense_Lp.mono himg_sub
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hzero_on : ∀ h ∈ (Submodule.span ℝ
      (Set.range fun α : Fin d → ℕ ↦ unitCubeAPP d (normCosineModeContinuous α)) :
        Set (Lp ℝ 2 μ)), innerSL ℝ g h = 0 := fun h hh ↦ by
    rw [innerSL_apply_apply, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hg h hh
  have hfun_eq : (innerSL ℝ g : Lp ℝ 2 μ → ℝ) = 0 :=
    Continuous.ext_on hdense_V (innerSL ℝ g).continuous continuous_const hzero_on
  exact inner_self_eq_zero.1 (congrFun hfun_eq g)

/-- Complete orthonormal cosine Hilbert basis of
`L_2(unitCubeDomain d, unitCubeDensity d)` indexed by `Fin d → ℕ`. -/
noncomputable def unitCubeCosineHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℕ) ℝ
      (Lp ℝ 2 (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d))) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_unitCubeAPP_normCosineModeContinuous d)
    (orthogonal_span_unitCubeAPP_normCosineModeContinuous_eq_bot d)

/-- `unitCubeAPP d` maps each continuous normalized cosine mode `normCosineModeContinuous α`
to the corresponding basis vector `unitCubeCosineHilbertBasis d α`. -/
@[simp, grind =]
theorem unitCubeAPP_normCosineModeContinuous {d : ℕ} (α : Fin d → ℕ) :
    unitCubeAPP d (normCosineModeContinuous α) = unitCubeCosineHilbertBasis d α := by
  rw [unitCubeCosineHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- For every `d ≥ 1`, the continuous-function space `UnitCubeContinuousSpace d = C([0, 1]^d, ℝ)`
is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_unitCubeContinuousSpace {d : ℕ} (hd : 1 ≤ d) :
    ¬ FiniteDimensional ℝ (UnitCubeContinuousSpace d) := by
  have hinf : Infinite (Fin d → ℕ) :=
    Infinite.of_injective (fun (n : ℕ) (_ : Fin d) ↦ n) fun m n h ↦ congrFun h ⟨0, by omega⟩
  have hli_img : LinearIndependent ℝ
      ((unitCubeAPP d).toLinearMap ∘ normCosineModeContinuous (d := d)) := by
    have heq : (unitCubeAPP d).toLinearMap ∘ normCosineModeContinuous (d := d) =
        ⇑(unitCubeCosineHilbertBasis d) :=
      funext fun α ↦ unitCubeAPP_normCosineModeContinuous α
    rw [heq]
    exact (unitCubeCosineHilbertBasis d).orthonormal.linearIndependent
  have hli : LinearIndependent ℝ (normCosineModeContinuous (d := d)) :=
    LinearIndependent.of_comp (unitCubeAPP d).toLinearMap hli_img
  intro hfd
  have : Finite (Fin d → ℕ) := hli.finite
  exact not_finite (Fin d → ℕ)

/-- Constructive bijection between `ℕ` and frequency multi-indices `Fin d → ℕ` for `d ≥ 1`. -/
def enumMode : ∀ (d : ℕ), 1 ≤ d → (ℕ ≃ (Fin d → ℕ))
  | 0, hd => absurd hd (by omega)
  | 1, _ => (Equiv.funUnique (Fin 1) ℕ).symm
  | m + 2, _ =>
    Nat.pairEquiv.symm.trans
      (((Equiv.refl ℕ).prodCongr (enumMode (m + 1) (by omega))).trans
        (Fin.consEquiv (fun _ : Fin (m + 2) ↦ ℕ)))

end UnitCubeCarrier

/-! ### 2. General Weighted Gaussian Cosine Process Infrastructure -/

section WeightedCosineGaussianAux

private noncomputable def l2NatHilbertBasis : HilbertBasis ℕ ℝ ℓ^2(ℕ, ℝ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ℓ^2(ℕ, ℝ))

private theorem inner_l2NatHilbertBasis_eq (k : ℕ) (c : ℓ^2(ℕ, ℝ)) :
    ⟪l2NatHilbertBasis k, c⟫_ℝ = c k := by
  rw [← l2NatHilbertBasis.repr_apply_apply]; rfl

private noncomputable def unitCubeCosineHilbertBasisNat {d : ℕ} (hd : 1 ≤ d) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d))) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun k : ℕ ↦ unitCubeCosineHilbertBasis d (enumMode d hd k))
    ((unitCubeCosineHilbertBasis d).orthonormal.comp _ (enumMode d hd).injective)
    (by
      have hrange : (Set.range fun k : ℕ ↦ unitCubeCosineHilbertBasis d (enumMode d hd k)) =
          Set.range fun α : Fin d → ℕ ↦ unitCubeAPP d (normCosineModeContinuous α) := by
        ext g
        simp only [Set.mem_range, unitCubeAPP_normCosineModeContinuous]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨enumMode d hd k, hk⟩,
          fun ⟨α, hα⟩ ↦ ⟨(enumMode d hd).symm α, by simpa using hα⟩⟩
      rw [hrange]
      exact orthogonal_span_unitCubeAPP_normCosineModeContinuous_eq_bot d)

private theorem unitCubeCosineHilbertBasisNat_apply {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    unitCubeCosineHilbertBasisNat hd k = unitCubeCosineHilbertBasis d (enumMode d hd k) := by
  rw [unitCubeCosineHilbertBasisNat, HilbertBasis.coe_mkOfOrthogonalEqBot]

private theorem memℓp_infty_of_summable_nonneg {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsum : Summable w) : Memℓp w ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨∑' k, w k, ?_⟩
  rintro _ ⟨k, rfl⟩
  simpa only [Real.norm_of_nonneg (hw k)] using hsum.le_tsum k fun j _ ↦ hw j

private theorem summable_sq_mul {γ β : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ)
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable β) :
    Summable (fun k ↦ β k ^ 2 * γ k) := by
  obtain ⟨M, hM⟩ := memℓp_infty_iff.1 (memℓp_infty_of_summable_nonneg hβ_nn hβ_sum)
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (hγ_nn k)) (fun k ↦ ?_)
    (hγ_sum.mul_left (M ^ 2))
  have hk : ‖β k‖ ≤ M := hM ⟨k, rfl⟩
  rw [Real.norm_of_nonneg (hβ_nn k)] at hk
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hβ_nn k) hk 2) (hγ_nn k)

private noncomputable def weightedCosineTermCLM {d : ℕ} (hd : 1 ≤ d) (β : ℕ → ℝ) (k : ℕ) :
    ℓ^2(ℕ, ℝ) →L[ℝ] UnitCubeContinuousSpace d :=
  (β k • innerSL ℝ (l2NatHilbertBasis k)).smulRight
    (normCosineModeContinuous (enumMode d hd k))

private theorem weightedCosineTermCLM_apply {d : ℕ} (hd : 1 ≤ d) (β : ℕ → ℝ) (k : ℕ)
    (c : ℓ^2(ℕ, ℝ)) :
    weightedCosineTermCLM hd β k c =
      (β k * c k) • normCosineModeContinuous (enumMode d hd k) := by
  simp [weightedCosineTermCLM, inner_l2NatHilbertBasis_eq]

private theorem summable_weightedCosineTermCLM {d : ℕ} (hd : 1 ≤ d) {β : ℕ → ℝ}
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable β) :
    Summable (weightedCosineTermCLM hd β) := by
  refine Summable.of_norm_bounded (g := fun k ↦ β k * (√2) ^ d) (hβ_sum.mul_right _) fun k ↦ ?_
  rw [weightedCosineTermCLM, ContinuousLinearMap.norm_smulRight_apply, norm_smul,
    Real.norm_of_nonneg (hβ_nn k)]
  have hnorm_inner : ‖innerSL ℝ (l2NatHilbertBasis k)‖ ≤ 1 := by
    rw [innerSL_apply_norm, l2NatHilbertBasis.orthonormal.1 k]
  calc β k * ‖innerSL ℝ (l2NatHilbertBasis k)‖ *
          ‖normCosineModeContinuous (enumMode d hd k)‖
      ≤ (β k * 1) * (√2) ^ d :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnorm_inner (hβ_nn k))
          (norm_normCosineModeContinuous_le _) (norm_nonneg _) (mul_nonneg (hβ_nn k) zero_le_one)
    _ = β k * (√2) ^ d := by ring

private noncomputable def weightedCosineSynthesisCLM {d : ℕ} (hd : 1 ≤ d) (β : ℕ → ℝ) :
    ℓ^2(ℕ, ℝ) →L[ℝ] UnitCubeContinuousSpace d :=
  ∑' k : ℕ, weightedCosineTermCLM hd β k

private theorem weightedCosineSynthesisCLM_apply {d : ℕ} (hd : 1 ≤ d) {β : ℕ → ℝ}
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable β) (c : ℓ^2(ℕ, ℝ)) :
    weightedCosineSynthesisCLM hd β c =
      ∑' k : ℕ, (β k * c k) • normCosineModeContinuous (enumMode d hd k) := by
  rw [weightedCosineSynthesisCLM, tsum_apply (summable_weightedCosineTermCLM hd hβ_nn hβ_sum)]
  exact tsum_congr fun k ↦ weightedCosineTermCLM_apply hd β k c

private theorem inner_unitCubeAPP_weightedCosineSynthesisCLM {d : ℕ} (hd : 1 ≤ d) {β : ℕ → ℝ}
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable β) (c : ℓ^2(ℕ, ℝ)) (m : ℕ) :
    ⟪unitCubeAPP d (weightedCosineSynthesisCLM hd β c),
      unitCubeCosineHilbertBasis d (enumMode d hd m)⟫_ℝ = β m * c m := by
  have hhas_c : HasSum (fun k : ℕ ↦ (β k * c k) • normCosineModeContinuous (enumMode d hd k))
      (weightedCosineSynthesisCLM hd β c) := by
    have h1 := hasSum_apply (summable_weightedCosineTermCLM hd hβ_nn hβ_sum).hasSum c
    exact h1.congr_fun fun k ↦ (weightedCosineTermCLM_apply hd β k c).symm
  let L : UnitCubeContinuousSpace d →L[ℝ] ℝ :=
    (innerSL ℝ (unitCubeCosineHilbertBasis d (enumMode d hd m))).comp (unitCubeAPP d)
  have hhas_real : HasSum (fun k : ℕ ↦ if k = m then β m * c m else 0)
      (L (weightedCosineSynthesisCLM hd β c)) := by
    refine (L.hasSum hhas_c).congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply, L]
    rw [ContinuousLinearMap.comp_apply, map_smul, unitCubeAPP_normCosineModeContinuous,
      innerSL_apply_apply, inner_smul_right]
    by_cases hkm : k = m
    · subst hkm
      simp [(unitCubeCosineHilbertBasis d).orthonormal.1]
    · have hne : enumMode d hd m ≠ enumMode d hd k :=
        (enumMode d hd).injective.ne (Ne.symm hkm)
      simp [hkm, (unitCubeCosineHilbertBasis d).orthonormal.2 hne]
  have heq := hhas_real.unique (hasSum_ite_eq m (β m * c m))
  dsimp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at heq
  rw [real_inner_comm]
  exact heq

private noncomputable def weightedCosineGaussianMeasureAux {d : ℕ} (hd : 1 ≤ d)
    (γ β : ℕ → ℝ) : Measure (UnitCubeContinuousSpace d) :=
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  (hilbertGaussian 0 (hilbertBasisDiagCLM l2NatHilbertBasis γ)).map
    (weightedCosineSynthesisCLM hd β)

private theorem isAvgCaseL2Setting_weightedCosineGaussianMeasureAux {d : ℕ} (hd : 1 ≤ d)
    (γ β : ℕ → ℝ) :
    IsAvgCaseL2Setting (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (weightedCosineGaussianMeasureAux hd γ β) := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  let ν₀ := hilbertGaussian 0 (hilbertBasisDiagCLM l2NatHilbertBasis γ)
  let T := weightedCosineSynthesisCLM hd β
  have hgauss : IsGaussian (ν₀.map T) := isGaussian_map_of_measurable T.continuous.measurable
  refine
    { toIsProbDensityOn := inferInstance
      toIsLinearFunctionSpace := inferInstance
      toIsGaussian := hgauss
      mean_zero := ?_
      app_coe_ae := coeFn_unitCubeAPP }
  change ∫ f, f ∂(ν₀.map T) = 0
  rw [integral_map (f := fun x ↦ x) T.continuous.measurable.aemeasurable
      measurable_id.stronglyMeasurable.aestronglyMeasurable,
    T.integral_comp_id_comm (IsGaussian.integrable_id (μ := ν₀)),
    integral_hilbertGaussian, map_zero]

private theorem covOp_weightedCosineGaussianMeasureAux_eq {d : ℕ} (hd : 1 ≤ d)
    {γ β : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ)
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable β) :
    covOp (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (weightedCosineGaussianMeasureAux hd γ β) =
      hilbertBasisDiagCLM (unitCubeCosineHilbertBasisNat hd)
        (fun k ↦ β k ^ 2 * γ k) := by
  let _ : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
  have : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
  have hsetting := isAvgCaseL2Setting_weightedCosineGaussianMeasureAux hd γ β
  let e := unitCubeCosineHilbertBasisNat hd
  let C₀ := hilbertBasisDiagCLM l2NatHilbertBasis γ
  let ν₀ := hilbertGaussian 0 C₀
  let T := weightedCosineSynthesisCLM hd β
  have hγ_abs : Summable fun k ↦ |γ k| :=
    hγ_sum.congr fun k ↦ (abs_of_nonneg (hγ_nn k)).symm
  have hγ_bdd : Memℓp γ ∞ := memℓp_infty_of_summable_nonneg hγ_nn hγ_sum
  have hC₀_pos : C₀.IsPositive := isPositive_hilbertBasisDiagCLM l2NatHilbertBasis hγ_nn
  have hC₀_tc := hilbertBasisDiagCLM_mem_traceClass l2NatHilbertBasis hγ_abs
  have hcov₀ : centeredCovarianceOperator ν₀ = C₀ :=
    centeredCovarianceOperator_hilbertGaussian 0 hC₀_pos hC₀_tc
  let w : ℕ → ℝ := fun k ↦ β k ^ 2 * γ k
  have hw_nn (k : ℕ) : 0 ≤ w k := mul_nonneg (sq_nonneg _) (hγ_nn k)
  have hw_bdd : Memℓp w ∞ :=
    memℓp_infty_of_summable_nonneg hw_nn (summable_sq_mul hγ_nn hγ_sum hβ_nn hβ_sum)
  let L₁ := covOp (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
    (weightedCosineGaussianMeasureAux hd γ β)
  let L₂ := hilbertBasisDiagCLM e w
  suffices hbasis : ∀ m n : ℕ, ⟪L₁ (e m), e n⟫_ℝ = ⟪L₂ (e m), e n⟫_ℝ by
    have hLm (m : ℕ) : L₁ (e m) = L₂ (e m) := by
      apply e.repr.injective
      ext n
      rw [e.repr_apply_apply, e.repr_apply_apply]
      exact (real_inner_comm (L₁ (e m)) (e n)).trans
        ((hbasis m n).trans (real_inner_comm (e n) (L₂ (e m))))
    refine ContinuousLinearMap.ext fun g ↦ ?_
    have hg : HasSum (fun m : ℕ ↦ ⟪e m, g⟫_ℝ • e m) g :=
      (e.hasSum_repr g).congr_fun fun m ↦ by rw [e.repr_apply_apply]
    have hterm (m : ℕ) :
        (L₁ ∘ fun i : ℕ ↦ ⟪e i, g⟫_ℝ • e i) m = (L₂ ∘ fun i : ℕ ↦ ⟪e i, g⟫_ℝ • e i) m := by
      change L₁ (⟪e m, g⟫_ℝ • e m) = L₂ (⟪e m, g⟫_ℝ • e m)
      rw [map_smul, map_smul, hLm m]
    exact (L₁.hasSum hg).unique ((L₂.hasSum hg).congr_fun hterm)
  intro m n
  dsimp only [L₁, L₂]
  rw [inner_covOp (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
    (weightedCosineGaussianMeasureAux hd γ β)]
  change (∫ f, ⟪unitCubeAPP d f, e m⟫_ℝ * ⟪unitCubeAPP d f, e n⟫_ℝ ∂(ν₀.map T)) = _
  have hcont : Continuous fun f : UnitCubeContinuousSpace d ↦
      ⟪unitCubeAPP d f, e m⟫_ℝ * ⟪unitCubeAPP d f, e n⟫_ℝ :=
    ((continuous_const.inner (unitCubeAPP d).continuous).congr fun f ↦
      real_inner_comm _ _).mul
      ((continuous_const.inner (unitCubeAPP d).continuous).congr fun f ↦
        real_inner_comm _ _)
  rw [integral_map T.continuous.measurable.aemeasurable
    hcont.stronglyMeasurable.aestronglyMeasurable]
  have hintegrand (c : ℓ^2(ℕ, ℝ)) :
      ⟪unitCubeAPP d (T c), e m⟫_ℝ * ⟪unitCubeAPP d (T c), e n⟫_ℝ =
        (β m * β n) *
          (⟪c - ν₀[id], l2NatHilbertBasis m⟫_ℝ * ⟪c - ν₀[id], l2NatHilbertBasis n⟫_ℝ) := by
    have hc (k : ℕ) : ⟪c - ν₀[id], l2NatHilbertBasis k⟫_ℝ = c k := by
      rw [integral_id_hilbertGaussian, sub_zero, real_inner_comm, inner_l2NatHilbertBasis_eq]
    rw [unitCubeCosineHilbertBasisNat_apply hd m, unitCubeCosineHilbertBasisNat_apply hd n,
      inner_unitCubeAPP_weightedCosineSynthesisCLM hd hβ_nn hβ_sum c m,
      inner_unitCubeAPP_weightedCosineSynthesisCLM hd hβ_nn hβ_sum c n,
      hc m, hc n]
    ring
  simp_rw [hintegrand]
  rw [integral_const_mul, ← inner_centeredCovarianceOperator_eq_integral
      (IsGaussian.memLp_two_id (μ := ν₀)),
    hcov₀, hilbertBasisDiagCLM_apply_basis l2NatHilbertBasis hγ_bdd m,
    hilbertBasisDiagCLM_apply_basis e hw_bdd m,
    inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  by_cases hmn : m = n
  · subst hmn
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      l2NatHilbertBasis.orthonormal.1, e.orthonormal.1]
    dsimp only [w]
    ring
  · simp [l2NatHilbertBasis.orthonormal.2 hmn, e.orthonormal.2 hmn]

private theorem ker_covOp_weightedCosineGaussianMeasureAux_eq_bot {d : ℕ} (hd : 1 ≤ d)
    {γ β : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_sum : Summable γ)
    (hβ_pos : ∀ k, 0 < β k) (hβ_sum : Summable β) :
    LinearMap.ker (covOp (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (weightedCosineGaussianMeasureAux hd γ β) :
        Lp ℝ 2 (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d)) →ₗ[ℝ]
          Lp ℝ 2 (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d))) = ⊥ := by
  have hγ_nn : ∀ k, 0 ≤ γ k := fun k ↦ (hγ_pos k).le
  have hβ_nn : ∀ k, 0 ≤ β k := fun k ↦ (hβ_pos k).le
  rw [covOp_weightedCosineGaussianMeasureAux_eq hd hγ_nn hγ_sum hβ_nn hβ_sum]
  have hw_bdd : Memℓp (fun k ↦ β k ^ 2 * γ k) ∞ :=
    memℓp_infty_of_summable_nonneg (fun k ↦ mul_nonneg (sq_nonneg _) (hγ_nn k))
      (summable_sq_mul hγ_nn hγ_sum hβ_nn hβ_sum)
  exact (ker_hilbertBasisDiagCLM_eq_bot_iff _ hw_bdd).2 fun k ↦
    (mul_pos (sq_pos_of_pos (hβ_pos k)) (hγ_pos k)).ne'

private theorem covEigenvalue_weightedCosineGaussianMeasureAux_of_antitone {d : ℕ} (hd : 1 ≤ d)
    {γ β : ℕ → ℝ} (hγ_nn : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ)
    (hβ_nn : ∀ k, 0 ≤ β k) (hβ_sum : Summable β)
    (hant : Antitone (fun k ↦ β k ^ 2 * γ k)) (k : ℕ) :
    covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (weightedCosineGaussianMeasureAux hd γ β) k = β k ^ 2 * γ k := by
  let e := unitCubeCosineHilbertBasisNat hd
  let w : ℕ → ℝ := fun j ↦ β j ^ 2 * γ j
  have hw_nn (j : ℕ) : 0 ≤ w j := mul_nonneg (sq_nonneg _) (hγ_nn j)
  have hw_bdd : Memℓp w ∞ :=
    memℓp_infty_of_summable_nonneg hw_nn (summable_sq_mul hγ_nn hγ_sum hβ_nn hβ_sum)
  rw [covEigenvalue_def,
    covOp_weightedCosineGaussianMeasureAux_eq hd hγ_nn hγ_sum hβ_nn hβ_sum]
  set C := hilbertBasisDiagCLM e w
  have horth : Pairwise fun i j ↦ ⟪C (e i), C (e j)⟫_ℝ = 0 := fun i j hij ↦ by
    simp [C, hilbertBasisDiagCLM_apply_basis e hw_bdd, inner_smul_left, inner_smul_right,
      e.orthonormal.2 hij]
  have hnorm (j : ℕ) : ‖C (e j)‖ = w j := by
    rw [hilbertBasisDiagCLM_apply_basis e hw_bdd j, norm_smul, e.orthonormal.1 j, mul_one,
      Real.norm_of_nonneg (hw_nn j)]
  refine le_antisymm ?_ ?_
  · have hle := e.singularValue_le_of_pairwise_inner_eq_zero horth
      (n := k) (s := Finset.range k) (by simp) (c := (w k).toNNReal) fun j hj ↦ by
        rw [hnorm j, Real.coe_toNNReal _ (hw_nn k)]
        exact hant (not_lt.1 (by simpa [Finset.mem_range] using hj))
    exact (NNReal.coe_le_coe.2 hle).trans_eq (Real.coe_toNNReal _ (hw_nn k))
  · exact e.le_singularValue_of_pairwise_inner_eq_zero horth
      (n := k) (s := Finset.range (k + 1)) (by simp) (c := w k) fun j hj ↦ by
        rw [hnorm j]
        exact hant (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

end WeightedCosineGaussianAux

/-! ### 3. Witness 1: Nondegenerate Exponentially-Decaying Gaussian Cosine Process -/

section ExpCosineWitness

private theorem summable_inv_pow_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ r ^ (k + 1)) :=
  ((summable_geometric_of_lt_one hr0 hr1).mul_left r).congr fun k ↦ by ring

private theorem half_sq_mul_quarter_pow_eq (j : ℕ) :
    ((2⁻¹ : ℝ) ^ (j + 1)) ^ 2 * (4⁻¹ : ℝ) ^ (j + 1) = (16⁻¹ : ℝ) ^ (j + 1) := by
  calc ((2⁻¹ : ℝ) ^ (j + 1)) ^ 2 * (4⁻¹ : ℝ) ^ (j + 1)
      = ((2⁻¹ : ℝ) ^ 2 * 4⁻¹) ^ (j + 1) := by rw [← pow_mul, mul_comm _ 2, pow_mul, ← mul_pow]
    _ = (16⁻¹ : ℝ) ^ (j + 1) := by norm_num

private theorem tsum_sixteenth_pow_succ :
    (∑' k : ℕ, (16⁻¹ : ℝ) ^ (k + 1)) = 1 / 15 := by
  have hcongr : (fun k : ℕ ↦ (16⁻¹ : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (16⁻¹ : ℝ) * (16⁻¹ : ℝ) ^ k := by
    ext k; ring
  rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Nondegenerate zero-mean Gaussian cosine process measure on `UnitCubeContinuousSpace d`:
for `d ≥ 1`, the pushforward of `hilbertGaussian 0 C₀` on `ℓ²(ℕ)` with diagonal weights
`4^{-(k+1)}` along the synthesis map `c ↦ ∑' k, 2^{-(k+1)} c_k normCosineModeContinuous (α_k)`
(and `Measure.dirac 0` for `d = 0`). -/
noncomputable def expCosineGaussianMeasure (d : ℕ) : Measure (UnitCubeContinuousSpace d) :=
  if hd : 1 ≤ d then
    weightedCosineGaussianMeasureAux hd (fun k ↦ (4⁻¹ : ℝ) ^ (k + 1))
      (fun k ↦ (2⁻¹ : ℝ) ^ (k + 1))
  else
    Measure.dirac 0

theorem expCosineGaussianMeasure_of_zero :
    expCosineGaussianMeasure 0 = Measure.dirac 0 :=
  dite_eq_right (by omega)

/-- `expCosineGaussianMeasure d` satisfies `IsAvgCaseL2Setting` on `[0, 1]^d` for every `d : ℕ`. -/
instance instIsAvgCaseL2SettingExpCosine (d : ℕ) :
    IsAvgCaseL2Setting (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (expCosineGaussianMeasure d) := by
  by_cases hd : 1 ≤ d
  · rw [expCosineGaussianMeasure, dite_eq_left hd]
    exact isAvgCaseL2Setting_weightedCosineGaussianMeasureAux hd _ _
  · rw [expCosineGaussianMeasure, dite_eq_right hd]
    exact
      { toIsProbDensityOn := inferInstance
        toIsLinearFunctionSpace := inferInstance
        toIsGaussian := inferInstance
        mean_zero := integral_dirac id 0
        app_coe_ae := coeFn_unitCubeAPP }

/-- For every `d ≥ 1`, the induced covariance operator `covOp` of `expCosineGaussianMeasure d`
has trivial kernel (`ker covOp = ⊥`). -/
theorem ker_covOp_expCosineGaussianMeasure_eq_bot {d : ℕ} (hd : 1 ≤ d) :
    LinearMap.ker (covOp (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (expCosineGaussianMeasure d) :
        Lp ℝ 2 (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d)) →ₗ[ℝ]
          Lp ℝ 2 (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d))) = ⊥ := by
  rw [expCosineGaussianMeasure, dite_eq_left hd]
  exact ker_covOp_weightedCosineGaussianMeasureAux_eq_bot hd
    (fun _ ↦ by positivity) (summable_inv_pow_succ (by norm_num) (by norm_num))
    (fun _ ↦ by positivity) (summable_inv_pow_succ (by norm_num) (by norm_num))

/-- Exact ordered covariance eigenvalues `λ_{k+1, d} = 16^{-(k+1)}` of
`expCosineGaussianMeasure d` for `d ≥ 1`. -/
theorem covEigenvalue_expCosineGaussianMeasure {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (expCosineGaussianMeasure d) k = (16⁻¹ : ℝ) ^ (k + 1) := by
  rw [expCosineGaussianMeasure, dite_eq_left hd]
  have hant : Antitone (fun j : ℕ ↦ ((2⁻¹ : ℝ) ^ (j + 1)) ^ 2 * (4⁻¹ : ℝ) ^ (j + 1)) := by
    intro m n hmn
    dsimp only
    rw [half_sq_mul_quarter_pow_eq m, half_sq_mul_quarter_pow_eq n]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [covEigenvalue_weightedCosineGaussianMeasureAux_of_antitone hd
    (fun _ ↦ by positivity) (summable_inv_pow_succ (by norm_num) (by norm_num))
    (fun _ ↦ by positivity) (summable_inv_pow_succ (by norm_num) (by norm_num)) hant k,
    half_sq_mul_quarter_pow_eq k]

/-- Squared initial average-case error `Γ_d = 1 / 15` of `expCosineGaussianMeasure d` for `d ≥ 1`.
-/
theorem initialErrorSq_expCosineGaussianMeasure {d : ℕ} (hd : 1 ≤ d) :
    initialErrorSq (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (expCosineGaussianMeasure d) = 1 / 15 := by
  rw [← tsum_covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
    (expCosineGaussianMeasure d)]
  simp_rw [covEigenvalue_expCosineGaussianMeasure hd]
  exact tsum_sixteenth_pow_succ

/-- Initial average-case error `e^avg(0, d) = √(1 / 15)` of `expCosineGaussianMeasure d` for
`d ≥ 1`. -/
theorem initialError_expCosineGaussianMeasure {d : ℕ} (hd : 1 ≤ d) :
    initialError (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (expCosineGaussianMeasure d) = √(1 / 15) := by
  rw [initialError_eq_sqrt_initialErrorSq, initialErrorSq_expCosineGaussianMeasure hd]

/-- Exact square-root eigenvalue identity
`√λ_{k+1, d} = √15 * 4^{-(k+1)} * e^avg(0, d)` for `expCosineGaussianMeasure d` (`d ≥ 1`),
witnessing both the exponential-decay upper bound and its sharpness lower bound with
`A = B = √15` and `q = q_0 = 1 / 4`. -/
theorem sqrt_covEigenvalue_expCosineGaussianMeasure {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    √(covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (expCosineGaussianMeasure d) k) =
      √15 * (4⁻¹ : ℝ) ^ (k + 1) *
        initialError (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (expCosineGaussianMeasure d) := by
  rw [covEigenvalue_expCosineGaussianMeasure hd, initialError_expCosineGaussianMeasure hd]
  have hsq : (16⁻¹ : ℝ) ^ (k + 1) = ((4⁻¹ : ℝ) ^ (k + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
  have h15 : √15 * √(1 / 15 : ℝ) = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 15)]
    norm_num
  rw [hsq, Real.sqrt_sq (by positivity), mul_right_comm, h15, one_mul]

end ExpCosineWitness

/-! ### 4. Witness 2: Nondegenerate Flat-Block Intractable Gaussian Cosine Process -/

section FlatBlockWitness

private noncomputable def flatBlockCovWeight (d k : ℕ) : ℝ :=
  if k < 2 ^ d then 1 else (4⁻¹ : ℝ) ^ (k + 1)

private noncomputable def flatBlockSynthWeight (d k : ℕ) : ℝ :=
  if k < 2 ^ d then 1 else (2⁻¹ : ℝ) ^ (k + 1)

private theorem summable_flatBlockCovWeight (d : ℕ) : Summable (flatBlockCovWeight d) := by
  refine (summable_inv_pow_succ (r := 4⁻¹) (by norm_num) (by norm_num)).of_norm_bounded_eventually
    ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (2 ^ d)] with k hk
  simp [flatBlockCovWeight, not_lt.2 hk]

private theorem summable_flatBlockSynthWeight (d : ℕ) : Summable (flatBlockSynthWeight d) := by
  refine (summable_inv_pow_succ (r := 2⁻¹) (by norm_num) (by norm_num)).of_norm_bounded_eventually
    ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (2 ^ d)] with k hk
  simp [flatBlockSynthWeight, not_lt.2 hk]

private theorem flatBlockEigenWeight_eq (d k : ℕ) :
    flatBlockSynthWeight d k ^ 2 * flatBlockCovWeight d k =
      if k < 2 ^ d then 1 else (16⁻¹ : ℝ) ^ (k + 1) := by
  dsimp only [flatBlockSynthWeight, flatBlockCovWeight]
  split_ifs
  · norm_num
  · exact half_sq_mul_quarter_pow_eq k

private theorem antitone_flatBlockEigenWeight (d : ℕ) :
    Antitone (fun k ↦ flatBlockSynthWeight d k ^ 2 * flatBlockCovWeight d k) := by
  intro m n hmn
  dsimp only
  rw [flatBlockEigenWeight_eq, flatBlockEigenWeight_eq]
  split_ifs with hn hm hm
  · exact le_rfl
  · omega
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- Nondegenerate zero-mean Gaussian cosine process measure on `UnitCubeContinuousSpace d` with a
flat unit-eigenvalue block of size `2^d` and positive geometric tail `16^{-(k+1)}` for `k ≥ 2^d`
(and `Measure.dirac 0` for `d = 0`). -/
noncomputable def flatBlockGaussianMeasure (d : ℕ) : Measure (UnitCubeContinuousSpace d) :=
  if hd : 1 ≤ d then
    weightedCosineGaussianMeasureAux hd (flatBlockCovWeight d) (flatBlockSynthWeight d)
  else
    Measure.dirac 0

theorem flatBlockGaussianMeasure_of_zero :
    flatBlockGaussianMeasure 0 = Measure.dirac 0 :=
  dite_eq_right (by omega)

/-- `flatBlockGaussianMeasure d` satisfies `IsAvgCaseL2Setting` on `[0, 1]^d` for every `d : ℕ`. -/
instance instIsAvgCaseL2SettingFlatBlock (d : ℕ) :
    IsAvgCaseL2Setting (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (flatBlockGaussianMeasure d) := by
  by_cases hd : 1 ≤ d
  · rw [flatBlockGaussianMeasure, dite_eq_left hd]
    exact isAvgCaseL2Setting_weightedCosineGaussianMeasureAux hd _ _
  · rw [flatBlockGaussianMeasure, dite_eq_right hd]
    exact
      { toIsProbDensityOn := inferInstance
        toIsLinearFunctionSpace := inferInstance
        toIsGaussian := inferInstance
        mean_zero := integral_dirac id 0
        app_coe_ae := coeFn_unitCubeAPP }

/-- For every `d ≥ 1`, the induced covariance operator `covOp` of `flatBlockGaussianMeasure d`
has trivial kernel (`ker covOp = ⊥`). -/
theorem ker_covOp_flatBlockGaussianMeasure_eq_bot {d : ℕ} (hd : 1 ≤ d) :
    LinearMap.ker (covOp (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (flatBlockGaussianMeasure d) :
        Lp ℝ 2 (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d)) →ₗ[ℝ]
          Lp ℝ 2 (weightedL2Measure (unitCubeDomain d) (unitCubeDensity d))) = ⊥ := by
  rw [flatBlockGaussianMeasure, dite_eq_left hd]
  exact ker_covOp_weightedCosineGaussianMeasureAux_eq_bot hd
    (fun k ↦ by dsimp only [flatBlockCovWeight]; split_ifs <;> positivity)
    (summable_flatBlockCovWeight d)
    (fun k ↦ by dsimp only [flatBlockSynthWeight]; split_ifs <;> positivity)
    (summable_flatBlockSynthWeight d)

/-- Exact ordered covariance eigenvalues of `flatBlockGaussianMeasure d` for `d ≥ 1`:
`1` for `k < 2^d` and `16^{-(k+1)}` for `k ≥ 2^d`. -/
theorem covEigenvalue_flatBlockGaussianMeasure {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (flatBlockGaussianMeasure d) k =
      if k < 2 ^ d then 1 else (16⁻¹ : ℝ) ^ (k + 1) := by
  rw [flatBlockGaussianMeasure, dite_eq_left hd,
    covEigenvalue_weightedCosineGaussianMeasureAux_of_antitone hd
      (fun j ↦ by dsimp only [flatBlockCovWeight]; split_ifs <;> positivity)
      (summable_flatBlockCovWeight d)
      (fun j ↦ by dsimp only [flatBlockSynthWeight]; split_ifs <;> positivity)
      (summable_flatBlockSynthWeight d)
      (antitone_flatBlockEigenWeight d) k,
    flatBlockEigenWeight_eq]

/-- On the leading `2^d` modes (`k < 2^d`), every covariance eigenvalue of
`flatBlockGaussianMeasure d` (`d ≥ 1`) equals `1`. -/
theorem covEigenvalue_flatBlockGaussianMeasure_of_lt {d : ℕ} (hd : 1 ≤ d) {k : ℕ}
    (hk : k < 2 ^ d) :
    covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
      (flatBlockGaussianMeasure d) k = 1 := by
  rw [covEigenvalue_flatBlockGaussianMeasure hd, ite_eq_left hk]

/-- Two-sided bounds `2^d ≤ Γ_d ≤ 2^d + 1` on the squared initial average-case error of
`flatBlockGaussianMeasure d` for `d ≥ 1`. -/
theorem initialErrorSq_flatBlockGaussianMeasure_bounds {d : ℕ} (hd : 1 ≤ d) :
    (2 : ℝ) ^ d ≤
        initialErrorSq (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) ∧
      initialErrorSq (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) ≤
        (2 : ℝ) ^ d + 1 := by
  have hsum := summable_covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
    (flatBlockGaussianMeasure d)
  rw [← tsum_covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
    (flatBlockGaussianMeasure d)]
  constructor
  · have hle := hsum.sum_le_tsum (Finset.range (2 ^ d)) fun k _ ↦
      covEigenvalue_nonneg (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
        (flatBlockGaussianMeasure d) k
    have hfin : (∑ k ∈ Finset.range (2 ^ d),
        covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) k) = (2 : ℝ) ^ d := by
      have hcongr : ∀ k ∈ Finset.range (2 ^ d),
          covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
            (flatBlockGaussianMeasure d) k = 1 :=
        fun k hk ↦ covEigenvalue_flatBlockGaussianMeasure_of_lt hd (Finset.mem_range.1 hk)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      norm_cast
    linarith
  · let ind : ℕ → ℝ := fun k ↦ if k < 2 ^ d then 1 else 0
    have hind_sum : Summable ind :=
      summable_of_ne_finset_zero (s := Finset.range (2 ^ d)) fun k hk ↦
        ite_eq_right (by simpa [Finset.mem_range] using hk)
    have hind_tsum : (∑' k : ℕ, ind k) = (2 : ℝ) ^ d := by
      rw [tsum_eq_sum (s := Finset.range (2 ^ d)) fun k hk ↦
        ite_eq_right (by simpa [Finset.mem_range] using hk)]
      have hcongr : ∀ k ∈ Finset.range (2 ^ d), ind k = 1 :=
        fun k hk ↦ ite_eq_left (Finset.mem_range.1 hk)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      norm_cast
    have htail_sum : Summable (fun k : ℕ ↦ (16⁻¹ : ℝ) ^ (k + 1)) :=
      summable_inv_pow_succ (by norm_num) (by norm_num)
    have hpt (k : ℕ) :
        covEigenvalue (unitCubeDomain d) (unitCubeDensity d) (unitCubeAPP d)
          (flatBlockGaussianMeasure d) k ≤ ind k + (16⁻¹ : ℝ) ^ (k + 1) := by
      rw [covEigenvalue_flatBlockGaussianMeasure hd]
      dsimp only [ind]
      split_ifs
      · exact le_add_of_nonneg_right (by positivity)
      · simp
    have hle := hsum.tsum_le_tsum hpt (hind_sum.add htail_sum)
    rw [hind_sum.tsum_add htail_sum, hind_tsum, tsum_sixteenth_pow_succ] at hle
    linarith

end FlatBlockWitness

end Papers.arxiv_2101_05200
