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

public import PaperLib.Probability.Distributions.HilbertGaussian

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Average-Case Multivariate `L_2`-Approximation Setting and Information Complexity

This module formalizes the single-dimension mathematical setting, nonadaptive algorithms, minimal
average-case errors, covariance operator spectrum, and information complexity of Subsection 2.1 of
Lu and Wang, *On the power of standard information for tractability for `L_2`-approximation in the
average case setting* (`arXiv:2101.05200`).

## Main declarations

- **Single-dimension carriers and setting mixins**:
  `Papers.«arxiv-2101.05200».lebesgueSubtypeMeasure`,
  `Papers.«arxiv-2101.05200».weightedL2Measure`,
  `Papers.«arxiv-2101.05200».IsProbDensityOn`,
  `Papers.«arxiv-2101.05200».instIsProbabilityMeasureWeightedL2Measure`,
  `Papers.«arxiv-2101.05200».volume_domain_pos`,
  `Papers.«arxiv-2101.05200».domain_nonempty`,
  `Papers.«arxiv-2101.05200».instSecondCountableTopologyWeightedLp`,
  `Papers.«arxiv-2101.05200».secondCountableTopology_weightedLp`,
  `Papers.«arxiv-2101.05200».separableSpace_weightedLp`,
  `Papers.«arxiv-2101.05200».IsLinearFunctionSpace`,
  `Papers.«arxiv-2101.05200».pointEvalCLM`,
  `Papers.«arxiv-2101.05200».instIsLinearFunctionSpaceContinuousMap`,
  `Papers.«arxiv-2101.05200».instIsLinearFunctionSpaceBoundedContinuousFunction`,
  `Papers.«arxiv-2101.05200».IsAvgCaseL2Setting`.
- **Information classes, algorithms, minimal errors, covariance spectrum, and complexity**:
  `Papers.«arxiv-2101.05200».InfoClass`, `Papers.«arxiv-2101.05200».infoSubspace`,
  `Papers.«arxiv-2101.05200».stronglyMeasurable_iff_measurable_borel`,
  `Papers.«arxiv-2101.05200».avgAlgoENorm`, `Papers.«arxiv-2101.05200».avgAlgoError`,
  `Papers.«arxiv-2101.05200».avgMinENorm`, `Papers.«arxiv-2101.05200».avgMinError`,
  `Papers.«arxiv-2101.05200».initialError`, `Papers.«arxiv-2101.05200».initialErrorSq`,
  `Papers.«arxiv-2101.05200».avgMinError_zero`, `Papers.«arxiv-2101.05200».antitone_avgMinError`,
  `Papers.«arxiv-2101.05200».avgMinError_all_le_std`, `Papers.«arxiv-2101.05200».covOp`,
  `Papers.«arxiv-2101.05200».covEigenvalue`, `Papers.«arxiv-2101.05200».ErrorCriterion`,
  `Papers.«arxiv-2101.05200».criValue`, `Papers.«arxiv-2101.05200».infoComplexity`,
  `Papers.«arxiv-2101.05200».infoComplexity_all_le_std_of_exists`.

## Source correspondence

`main.tex` (Section 2, Subsection 2.1, lines 348–450):

- Subsection 2.1, `\label{2.1}` (lines 352–365):
  `Papers.«arxiv-2101.05200».lebesgueSubtypeMeasure`,
  `Papers.«arxiv-2101.05200».weightedL2Measure`, `Papers.«arxiv-2101.05200».IsProbDensityOn`,
  `Papers.«arxiv-2101.05200».IsLinearFunctionSpace`, `Papers.«arxiv-2101.05200».pointEvalCLM`,
  `Papers.«arxiv-2101.05200».IsAvgCaseL2Setting`, `Papers.«arxiv-2101.05200».InfoClass`,
  `Papers.«arxiv-2101.05200».infoSubspace`.
- Subsection 2.1, `\label{2.2}` (lines 370–390):
  `Papers.«arxiv-2101.05200».avgAlgoENorm`, `Papers.«arxiv-2101.05200».avgAlgoError`,
  `Papers.«arxiv-2101.05200».avgMinENorm`, `Papers.«arxiv-2101.05200».avgMinError`,
  `Papers.«arxiv-2101.05200».initialError`, `Papers.«arxiv-2101.05200».initialErrorSq`,
  `Papers.«arxiv-2101.05200».avgMinError_all_zero`,
  `Papers.«arxiv-2101.05200».avgMinError_std_zero`.
- Subsection 2.1 (lines 395–415):
  `Papers.«arxiv-2101.05200».covOp`, `Papers.«arxiv-2101.05200».isPositive_covOp`,
  `Papers.«arxiv-2101.05200».isSelfAdjoint_covOp`, `Papers.«arxiv-2101.05200».covOp_mem_traceClass`,
  `Papers.«arxiv-2101.05200».inner_covOp`, `Papers.«arxiv-2101.05200».operatorTrace_covOp`,
  `Papers.«arxiv-2101.05200».covEigenvalue`, `Papers.«arxiv-2101.05200».tsum_covEigenvalue`.
- Subsection 2.1, `\label{2.4-1}` (lines 428–450):
  `Papers.«arxiv-2101.05200».ErrorCriterion`, `Papers.«arxiv-2101.05200».criValue`,
  `Papers.«arxiv-2101.05200».infoComplexity`, `Papers.«arxiv-2101.05200».avgMinError_all_le_std`,
  `Papers.«arxiv-2101.05200».infoComplexity_all_le_std_of_exists`.
-/

public section

namespace Papers.arxiv_2101_05200

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

/-! ### 1. Single-Dimension Genuine Carriers & Setting Mixins -/

section DomainAndDensity

/-- Restriction of `d`-dimensional Lebesgue measure `volume` to the subtype `D` via
`Measure.comap`. -/
noncomputable def lebesgueSubtypeMeasure {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    Measure D :=
  Measure.comap Subtype.val volume

theorem lebesgueSubtypeMeasure_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    lebesgueSubtypeMeasure D = Measure.comap Subtype.val volume := (rfl)

/-- Weighted measure `ρ(x) dx` on the subtype `D` with respect to `lebesgueSubtypeMeasure D`. -/
noncomputable def weightedL2Measure {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : D → ℝ) : Measure D :=
  (lebesgueSubtypeMeasure D).withDensity (fun x ↦ ENNReal.ofReal (ρ x))

theorem weightedL2Measure_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ) :
    weightedL2Measure D ρ =
      (lebesgueSubtypeMeasure D).withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := (rfl)

/-- Mixin asserting that `D ⊆ ℝ^d` is Borel measurable and `ρ : D → ℝ` is a probability density
function on `D` with respect to Lebesgue measure. -/
class IsProbDensityOn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ) : Prop where
  /-- The domain `D` is a Borel measurable subset of `ℝ^d`. -/
  measurableSet_domain : MeasurableSet D
  /-- The density `ρ` is Borel measurable on `D`. -/
  measurable_density : Measurable ρ
  /-- The density `ρ` is pointwise nonnegative on `D`. -/
  density_nonneg : ∀ x : D, 0 ≤ ρ x
  /-- The density `ρ` integrates to `1` over `D` with respect to Lebesgue measure. -/
  integral_density_eq_one : ∫ x, ρ x ∂(lebesgueSubtypeMeasure D) = 1

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}

/-- Every probability density `ρ` satisfying `IsProbDensityOn D ρ` is Bochner integrable with
respect to `lebesgueSubtypeMeasure D`. -/
theorem IsProbDensityOn.integrable_density [IsProbDensityOn D ρ] :
    Integrable ρ (lebesgueSubtypeMeasure D) := by
  by_contra h
  have h0 : ∫ x, ρ x ∂(lebesgueSubtypeMeasure D) = 0 := integral_undef h
  linarith [IsProbDensityOn.integral_density_eq_one (D := D) (ρ := ρ)]

/-- The lower Lebesgue integral of `ENNReal.ofReal ∘ ρ` on `D` equals `1`. -/
theorem IsProbDensityOn.lintegral_ofReal_density_eq_one [IsProbDensityOn D ρ] :
    ∫⁻ x, ENNReal.ofReal (ρ x) ∂(lebesgueSubtypeMeasure D) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal IsProbDensityOn.integrable_density
    (ae_of_all _ (IsProbDensityOn.density_nonneg (D := D))),
    IsProbDensityOn.integral_density_eq_one, ENNReal.ofReal_one]

/-- When `ρ` is a probability density on `D`, `weightedL2Measure D ρ` is a probability measure. -/
instance instIsProbabilityMeasureWeightedL2Measure [IsProbDensityOn D ρ] :
    IsProbabilityMeasure (weightedL2Measure D ρ) where
  measure_univ := by
    rw [weightedL2Measure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      IsProbDensityOn.lintegral_ofReal_density_eq_one]

/-- Evaluation of `lebesgueSubtypeMeasure D` on a measurable subset `s ⊆ D` when `D` is Borel
measurable. -/
theorem lebesgueSubtypeMeasure_apply_of_measurableSet (hD : MeasurableSet D) {s : Set D}
    (hs : MeasurableSet s) :
    lebesgueSubtypeMeasure D s = volume (Subtype.val '' s) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ MeasurableSet.subtype_image hD ht) volume hs

/-- Under `IsProbDensityOn D ρ`, `D` has strictly positive `d`-dimensional Lebesgue measure. -/
theorem volume_domain_pos [IsProbDensityOn D ρ] : 0 < volume D := by
  rw [pos_iff_ne_zero]
  intro hzero
  have huniv : lebesgueSubtypeMeasure D Set.univ = 0 := by
    rw [lebesgueSubtypeMeasure_apply_of_measurableSet
      (IsProbDensityOn.measurableSet_domain (D := D) (ρ := ρ)) MeasurableSet.univ,
      Subtype.coe_image_univ, hzero]
  have hmeas : lebesgueSubtypeMeasure D = 0 := Measure.measure_univ_eq_zero.1 huniv
  have hint : ∫ x, ρ x ∂(lebesgueSubtypeMeasure D) = 0 := by simp [hmeas]
  linarith [IsProbDensityOn.integral_density_eq_one (D := D) (ρ := ρ)]

/-- Under `IsProbDensityOn D ρ`, the domain `D` is nonempty. -/
theorem domain_nonempty [IsProbDensityOn D ρ] : D.Nonempty :=
  Set.nonempty_iff_ne_empty.2 fun h ↦ by
    have hpos := volume_domain_pos (D := D) (ρ := ρ)
    simp [h] at hpos

/-- Under `IsProbDensityOn D ρ`, the weighted Hilbert space `L_2(D, ρ(x) dx)` has second-countable
topology. -/
instance instSecondCountableTopologyWeightedLp [IsProbDensityOn D ρ] :
    SecondCountableTopology (Lp ℝ 2 (weightedL2Measure D ρ)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact inferInstance

/-- Theorem witness for `SecondCountableTopology` on `L_2(D, ρ(x) dx)`. -/
theorem secondCountableTopology_weightedLp [IsProbDensityOn D ρ] :
    SecondCountableTopology (Lp ℝ 2 (weightedL2Measure D ρ)) :=
  inferInstance

/-- Under `IsProbDensityOn D ρ`, the weighted Hilbert space `L_2(D, ρ(x) dx)` is separable. -/
theorem separableSpace_weightedLp [IsProbDensityOn D ρ] :
    TopologicalSpace.SeparableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) :=
  inferInstance

end DomainAndDensity

section LinearFunctionSpace

/-- Mixin asserting that `F` is a normed space of real-valued functions on `D` whose addition and
scalar multiplication act pointwise and whose point evaluations are continuous. -/
class IsLinearFunctionSpace (F : Type*) {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FunLike F D ℝ] : Prop extends
    ContinuousEvalConst F D ℝ where
  /-- Addition in `F` agrees pointwise with function addition on `D`. -/
  coe_add : ∀ f g : F, ⇑(f + g) = ⇑f + ⇑g
  /-- Scalar multiplication in `F` agrees pointwise with scalar multiplication on `D`. -/
  coe_smul : ∀ (c : ℝ) (f : F), ⇑(c • f) = c • ⇑f

section PointEvalAPI

variable {F : Type*} {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FunLike F D ℝ] [IsLinearFunctionSpace F D]

@[scoped simp] theorem coe_add_apply (f g : F) (x : D) : (f + g) x = f x + g x :=
  congr_fun (IsLinearFunctionSpace.coe_add f g) x

@[scoped simp] theorem coe_smul_apply (c : ℝ) (f : F) (x : D) : (c • f) x = c * f x :=
  congr_fun (IsLinearFunctionSpace.coe_smul c f) x

@[scoped simp] theorem coe_zero_apply (x : D) : (0 : F) x = 0 := by
  simpa using coe_smul_apply 0 (0 : F) x

@[scoped simp] theorem coe_neg_apply (f : F) (x : D) : (-f) x = -f x := by
  simpa [neg_one_smul] using coe_smul_apply (-1) f x

@[scoped simp] theorem coe_sub_apply (f g : F) (x : D) : (f - g) x = f x - g x := by
  rw [sub_eq_add_neg, coe_add_apply, coe_neg_apply, ← sub_eq_add_neg]

@[scoped simp] theorem coe_sum_apply {ι : Type*} (s : Finset ι) (f : ι → F) (x : D) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Continuous linear point-evaluation functional `f ↦ f x` on `F` at `x ∈ D`. -/
def pointEvalCLM (x : D) : StrongDual ℝ F where
  toFun f := f x
  map_add' f g := coe_add_apply f g x
  map_smul' c f := by simp [coe_smul_apply]
  cont := continuous_eval_const x

@[simp, grind =] theorem pointEvalCLM_apply (x : D) (f : F) : pointEvalCLM x f = f x := (rfl)

end PointEvalAPI

/-- Continuous real-valued functions `C(D, ℝ)` on a compact domain `D ⊆ ℝ^d` form a linear
function space with continuous point evaluations. -/
instance instIsLinearFunctionSpaceContinuousMap {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] :
    IsLinearFunctionSpace C(D, ℝ) D where
  coe_add _ _ := rfl
  coe_smul _ _ := rfl

/-- Bounded continuous real-valued functions on any domain `D ⊆ ℝ^d` form a linear function space
with continuous point evaluations. -/
instance instIsLinearFunctionSpaceBoundedContinuousFunction {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} :
    IsLinearFunctionSpace (BoundedContinuousFunction D ℝ) D where
  coe_add _ _ := rfl
  coe_smul _ _ := rfl

end LinearFunctionSpace

section AvgCaseSetting

/-- Average-case `L_2`-approximation setting: `F` is a separable Banach space of real-valued
functions on `D` with continuous point evaluations, `μ` is a zero-mean Gaussian Borel measure on
`F`, `ρ` is a probability density on `D`, and `APP : F →L[ℝ] L_2(D, ρ(x) dx)` embeds `F` via
`APP f = f` almost everywhere. -/
class IsAvgCaseL2Setting {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
    (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F) : Prop extends
    IsProbDensityOn D ρ, IsLinearFunctionSpace F D, IsGaussian μ where
  /-- The Gaussian measure `μ` on `F` has zero Bochner mean. -/
  mean_zero : ∫ f, f ∂μ = 0
  /-- `APP f` agrees with `f` almost everywhere with respect to `weightedL2Measure D ρ`. -/
  app_coe_ae : ∀ f : F, (APP f : D → ℝ) =ᵐ[weightedL2Measure D ρ] (f : D → ℝ)

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- By Fernique's theorem, the identity on `F` is square-integrable under `μ`. -/
theorem IsAvgCaseL2Setting.memLp_id_two [h : IsAvgCaseL2Setting D ρ APP μ] :
    MemLp (id : F → F) 2 μ := by have := h.toIsGaussian; exact IsGaussian.memLp_two_id

/-- By Fernique's theorem, the identity on `F` is Bochner integrable under `μ`. -/
theorem IsAvgCaseL2Setting.integrable_id [h : IsAvgCaseL2Setting D ρ APP μ] :
    Integrable (id : F → F) μ := by have := h.toIsGaussian; exact IsGaussian.integrable_id

/-- The approximation operator `APP` is square-integrable with respect to `μ`. -/
theorem IsAvgCaseL2Setting.memLp_app_two [IsAvgCaseL2Setting D ρ APP μ] : MemLp APP 2 μ :=
  APP.comp_memLp' (IsAvgCaseL2Setting.memLp_id_two D ρ APP μ)

/-- The approximation operator `APP` is Bochner integrable with respect to `μ`. -/
theorem IsAvgCaseL2Setting.integrable_app [IsAvgCaseL2Setting D ρ APP μ] : Integrable APP μ :=
  APP.integrable_comp (IsAvgCaseL2Setting.integrable_id D ρ APP μ)

/-- Since `μ` has mean zero and `APP` is continuous linear, `APP` has Bochner mean zero under `μ`.
-/
theorem IsAvgCaseL2Setting.integral_app_eq_zero [h : IsAvgCaseL2Setting D ρ APP μ] :
    ∫ f, APP f ∂μ = 0 := by
  have := h.toIsGaussian
  rw [APP.integral_comp_comm (φ := fun f ↦ f) (IsAvgCaseL2Setting.integrable_id D ρ APP μ),
    IsAvgCaseL2Setting.mean_zero (D := D) (ρ := ρ) (APP := APP), map_zero]

end AvgCaseSetting

/-! ### 2. Information Classes, Nonadaptive Algorithms, Errors & Covariance Spectrum -/

/-- Class of permissible linear information functionals (`Λ^all` vs standard point evaluations
`Λ^std`). -/
inductive InfoClass : Type
  /-- Arbitrary continuous linear functionals `L ∈ F*`. -/
  | all
  /-- Standard information consisting of function evaluations `f ↦ f(x)` for `x ∈ D`. -/
  | std
  deriving DecidableEq

section InfoSubspace

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (F : Type*)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FunLike F D ℝ] [IsLinearFunctionSpace F D]

/-- Subset of `StrongDual ℝ F` corresponding to an `InfoClass`: all of `StrongDual ℝ F` for `.all`
and the range of `pointEvalCLM` on `D` for `.std`. -/
def infoSubspace : InfoClass → Set (StrongDual ℝ F)
  | .all => Set.univ
  | .std => Set.range (pointEvalCLM (F := F) (D := D))

theorem infoSubspace_def (Λ : InfoClass) :
    infoSubspace D F Λ =
      match Λ with | .all => Set.univ | .std => Set.range (pointEvalCLM (F := F) (D := D)) := (rfl)

theorem infoSubspace_all : infoSubspace D F .all = Set.univ := (rfl)

theorem infoSubspace_std :
    infoSubspace D F .std = Set.range (pointEvalCLM (F := F) (D := D)) := (rfl)

@[simp] theorem mem_infoSubspace_all (L : StrongDual ℝ F) : L ∈ infoSubspace D F .all := trivial

@[simp, grind =] theorem mem_infoSubspace_std (L : StrongDual ℝ F) :
    L ∈ infoSubspace D F .std ↔ ∃ x : D, pointEvalCLM x = L := Iff.rfl

/-- Standard information is contained in general linear information (`Λ^std ⊆ Λ^all`). -/
theorem infoSubspace_std_subset_all : infoSubspace D F .std ⊆ infoSubspace D F .all :=
  Set.subset_univ _

/-- Under `IsProbDensityOn D ρ`, `infoSubspace D F Λ` is nonempty for both `.all` and `.std`. -/
theorem infoSubspace_nonempty {ρ : D → ℝ} [IsProbDensityOn D ρ] (Λ : InfoClass) :
    (infoSubspace D F Λ).Nonempty := by
  cases Λ with
  | all => exact ⟨0, trivial⟩
  | std =>
    obtain ⟨x, hx⟩ := domain_nonempty (D := D) (ρ := ρ)
    exact ⟨pointEvalCLM ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩

end InfoSubspace

section AlgorithmAndMinimalError

/-- On second-countable `L_2(D, ρ(x) dx)`, strong measurability of a reconstruction map
`φ : (Fin n → ℝ) → L_2(D, ρ(x) dx)` is equivalent to Borel measurability. -/
theorem stronglyMeasurable_iff_measurable_borel {d n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ} [IsProbDensityOn D ρ]
    (φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)) :
    StronglyMeasurable φ ↔
      @Measurable (Fin n → ℝ) (Lp ℝ 2 (weightedL2Measure D ρ)) inferInstance (borel _) φ := by
  let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
  have : BorelSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := ⟨rfl⟩
  exact ⟨StronglyMeasurable.measurable, Measurable.stronglyMeasurable⟩

section ErrorDefs

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- Extended `L_2(μ)` average-case error in `ℝ≥0∞` of `A(f) = φ(L_1(f), ..., L_n(f))`, avoiding
Bochner-integral totalization to `0` when `φ ∘ L` fails to be square-integrable. -/
noncomputable def avgAlgoENorm {n : ℕ} (L : Fin n → StrongDual ℝ F)
    (φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)) : ℝ≥0∞ :=
  eLpNorm (fun f ↦ APP f - φ (fun i ↦ L i f)) 2 μ

theorem avgAlgoENorm_def {n : ℕ} (L : Fin n → StrongDual ℝ F)
    (φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)) :
    avgAlgoENorm D ρ APP μ L φ = eLpNorm (fun f ↦ APP f - φ (fun i ↦ L i f)) 2 μ := (rfl)

/-- Real-valued average-case error of `A(f) = φ(L_1(f), ..., L_n(f))` when finite. -/
noncomputable def avgAlgoError {n : ℕ} (L : Fin n → StrongDual ℝ F)
    (φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)) : ℝ :=
  (avgAlgoENorm D ρ APP μ L φ).toReal

theorem avgAlgoError_def {n : ℕ} (L : Fin n → StrongDual ℝ F)
    (φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)) :
    avgAlgoError D ρ APP μ L φ = (avgAlgoENorm D ρ APP μ L φ).toReal := (rfl)

/-- Initial average-case error `e^avg(0, d) = (∫_F ‖APP f‖^2 dμ)^{1/2}`. -/
noncomputable def initialError : ℝ := √(∫ f, ‖APP f‖ ^ 2 ∂μ)

theorem initialError_def : initialError D ρ APP μ = √(∫ f, ‖APP f‖ ^ 2 ∂μ) := (rfl)

/-- Squared initial average-case error `Γ_d = ∫_F ‖APP f‖^2 dμ`. -/
noncomputable def initialErrorSq : ℝ := ∫ f, ‖APP f‖ ^ 2 ∂μ

theorem initialErrorSq_def : initialErrorSq D ρ APP μ = ∫ f, ‖APP f‖ ^ 2 ∂μ := (rfl)

theorem avgAlgoError_nonneg {n : ℕ} (L : Fin n → StrongDual ℝ F)
    (φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)) :
    0 ≤ avgAlgoError D ρ APP μ L φ := ENNReal.toReal_nonneg

theorem initialError_nonneg : 0 ≤ initialError D ρ APP μ := Real.sqrt_nonneg _

theorem initialErrorSq_nonneg : 0 ≤ initialErrorSq D ρ APP μ := integral_nonneg fun _ ↦ sq_nonneg _

theorem initialError_eq_sqrt_initialErrorSq :
    initialError D ρ APP μ = √(initialErrorSq D ρ APP μ) := (rfl)

theorem initialError_sq : (initialError D ρ APP μ) ^ 2 = initialErrorSq D ρ APP μ :=
  Real.sq_sqrt (initialErrorSq_nonneg D ρ APP μ)

/-- Whenever `APP - φ ∘ L` lies in `L_2(μ)`, `avgAlgoError` equals the root-mean-square error. -/
theorem avgAlgoError_eq_sqrt_integral_of_memLp_sub {n : ℕ} {L : Fin n → StrongDual ℝ F}
    {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)}
    (hm : MemLp (fun f ↦ APP f - φ (fun i ↦ L i f)) 2 μ) :
    avgAlgoError D ρ APP μ L φ = √(∫ f, ‖APP f - φ (fun i ↦ L i f)‖ ^ 2 ∂μ) := by
  rw [avgAlgoError_def, avgAlgoENorm_def, ← Lp.norm_toLp (hf := hm), ← hm.norm_toLp_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- Whenever `APP - φ ∘ L` lies in `L_2(μ)`, `avgAlgoENorm` equals `ENNReal.ofReal` of the
root-mean-square Bochner integral. -/
theorem avgAlgoENorm_eq_ofReal_sqrt_integral_of_memLp_sub {n : ℕ} {L : Fin n → StrongDual ℝ F}
    {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)}
    (hm : MemLp (fun f ↦ APP f - φ (fun i ↦ L i f)) 2 μ) :
    avgAlgoENorm D ρ APP μ L φ =
      ENNReal.ofReal (√(∫ f, ‖APP f - φ (fun i ↦ L i f)‖ ^ 2 ∂μ)) := by
  rw [← avgAlgoError_eq_sqrt_integral_of_memLp_sub D ρ APP μ hm, avgAlgoError_def,
    avgAlgoENorm_def, ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne]

/-- Whenever `APP - φ ∘ L` is not square-integrable, `avgAlgoENorm` evaluates to `⊤`. -/
theorem avgAlgoENorm_eq_top_of_not_memLp_sub {n : ℕ}
    {L : Fin n → StrongDual ℝ F} {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)}
    (hnot : ¬ MemLp (fun f ↦ APP f - φ (fun i ↦ L i f)) 2 μ) :
    avgAlgoENorm D ρ APP μ L φ = ⊤ := by
  rw [avgAlgoENorm_def]
  exact eq_top_iff.2 (le_of_not_gt fun hlt ↦ hnot (memLp_iff.2 hlt))

end ErrorDefs

section MinErrorDefs

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [FunLike F D ℝ] [IsLinearFunctionSpace F D]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- Extended `n`-th minimal average-case error in `ℝ≥0∞` over nonadaptive algorithms using `n`
evaluations in `infoSubspace D F Λ` and measurable maps `φ : (Fin n → ℝ) → L_2(D, ρ(x) dx)`. -/
noncomputable def avgMinENorm (Λ : InfoClass) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (L : {L : Fin n → StrongDual ℝ F // ∀ i, L i ∈ infoSubspace D F Λ})
    (φ : {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ) // StronglyMeasurable φ}),
      avgAlgoENorm D ρ APP μ L.1 φ.1

theorem avgMinENorm_def (Λ : InfoClass) (n : ℕ) :
    avgMinENorm D ρ APP μ Λ n =
      ⨅ (L : {L : Fin n → StrongDual ℝ F // ∀ i, L i ∈ infoSubspace D F Λ})
        (φ : {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ) // StronglyMeasurable φ}),
          avgAlgoENorm D ρ APP μ L.1 φ.1 := (rfl)

/-- The `n`-th minimal average-case error `e^avg(n, d; Λ)` for information class `Λ`. -/
noncomputable def avgMinError (Λ : InfoClass) (n : ℕ) : ℝ :=
  (avgMinENorm D ρ APP μ Λ n).toReal

theorem avgMinError_def (Λ : InfoClass) (n : ℕ) :
    avgMinError D ρ APP μ Λ n = (avgMinENorm D ρ APP μ Λ n).toReal := (rfl)

theorem avgMinError_nonneg (Λ : InfoClass) (n : ℕ) : 0 ≤ avgMinError D ρ APP μ Λ n :=
  ENNReal.toReal_nonneg

end MinErrorDefs

section AvgCaseMinimalErrorAPI

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- Under `IsAvgCaseL2Setting`, square-integrability of `APP - φ ∘ L` is equivalent to that of
`φ ∘ L`. -/
theorem memLp_app_sub_iff [IsAvgCaseL2Setting D ρ APP μ] {n : ℕ}
    {L : Fin n → StrongDual ℝ F} {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)} :
    MemLp (fun f ↦ APP f - φ (fun i ↦ L i f)) 2 μ ↔
      MemLp (fun f ↦ φ (fun i ↦ L i f)) 2 μ := by
  have happ := IsAvgCaseL2Setting.memLp_app_two D ρ APP μ
  refine ⟨fun h ↦ ?_, fun h ↦ happ.sub h⟩
  simpa only [Pi.sub_def, sub_sub_cancel] using happ.sub h

/-- Whenever `φ ∘ L` lies in `L_2(μ)`, `avgAlgoENorm` equals `ENNReal.ofReal` of the
root-mean-square error integral. -/
theorem avgAlgoENorm_eq_ofReal_sqrt_integral [IsAvgCaseL2Setting D ρ APP μ] {n : ℕ}
    {L : Fin n → StrongDual ℝ F} {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)}
    (hm : MemLp (fun f ↦ φ (fun i ↦ L i f)) 2 μ) :
    avgAlgoENorm D ρ APP μ L φ =
      ENNReal.ofReal (√(∫ f, ‖APP f - φ (fun i ↦ L i f)‖ ^ 2 ∂μ)) :=
  avgAlgoENorm_eq_ofReal_sqrt_integral_of_memLp_sub D ρ APP μ
    ((memLp_app_sub_iff D ρ APP μ).2 hm)

/-- Whenever `φ ∘ L` lies in `L_2(μ)`, `avgAlgoError` equals the root-mean-square error
integral. -/
theorem avgAlgoError_eq_sqrt_integral [IsAvgCaseL2Setting D ρ APP μ] {n : ℕ}
    {L : Fin n → StrongDual ℝ F} {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)}
    (hm : MemLp (fun f ↦ φ (fun i ↦ L i f)) 2 μ) :
    avgAlgoError D ρ APP μ L φ = √(∫ f, ‖APP f - φ (fun i ↦ L i f)‖ ^ 2 ∂μ) :=
  avgAlgoError_eq_sqrt_integral_of_memLp_sub D ρ APP μ ((memLp_app_sub_iff D ρ APP μ).2 hm)

/-- Whenever `φ ∘ L` is not in `L_2(μ)`, `avgAlgoENorm` evaluates to `⊤`. -/
theorem avgAlgoENorm_eq_top_of_not_memLp [IsAvgCaseL2Setting D ρ APP μ] {n : ℕ}
    {L : Fin n → StrongDual ℝ F} {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)}
    (hnot : ¬ MemLp (fun f ↦ φ (fun i ↦ L i f)) 2 μ) :
    avgAlgoENorm D ρ APP μ L φ = ⊤ :=
  avgAlgoENorm_eq_top_of_not_memLp_sub D ρ APP μ (mt (memLp_app_sub_iff D ρ APP μ).1 hnot)

/-- Under `IsAvgCaseL2Setting`, the extended `n`-th minimal error is strictly finite (`< ⊤`). -/
theorem avgMinENorm_lt_top [h : IsAvgCaseL2Setting D ρ APP μ] (Λ : InfoClass) (n : ℕ) :
    avgMinENorm D ρ APP μ Λ n < ⊤ := by
  have := h.toIsProbDensityOn
  have := h.toIsLinearFunctionSpace
  obtain ⟨L₀, hL₀⟩ := infoSubspace_nonempty (ρ := ρ) D F Λ
  let L : {L : Fin n → StrongDual ℝ F // ∀ i, L i ∈ infoSubspace D F Λ} :=
    ⟨fun _ ↦ L₀, fun _ ↦ hL₀⟩
  let φ : {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ) // StronglyMeasurable φ} :=
    ⟨0, stronglyMeasurable_const⟩
  have hle : avgMinENorm D ρ APP μ Λ n ≤ avgAlgoENorm D ρ APP μ L.1 φ.1 := by
    rw [avgMinENorm_def]; exact (iInf_le _ L).trans (iInf_le _ φ)
  have hzero : avgAlgoENorm D ρ APP μ L.1 φ.1 = eLpNorm APP 2 μ := by
    simp only [avgAlgoENorm_def, φ, Pi.zero_apply, sub_zero]
  exact (hle.trans_eq hzero).trans_lt (IsAvgCaseL2Setting.memLp_app_two D ρ APP μ).eLpNorm_lt_top

/-- Under `IsAvgCaseL2Setting`, `ENNReal.ofReal (avgMinError ...)` recovers `avgMinENorm`. -/
theorem ofReal_avgMinError [IsAvgCaseL2Setting D ρ APP μ] (Λ : InfoClass) (n : ℕ) :
    ENNReal.ofReal (avgMinError D ρ APP μ Λ n) = avgMinENorm D ρ APP μ Λ n :=
  ENNReal.ofReal_toReal (avgMinENorm_lt_top D ρ APP μ Λ n).ne

/-- Upper bound on `avgMinError` from any square-integrable nonadaptive algorithm using `Λ`. -/
theorem avgMinError_le_of_memLp [h : IsAvgCaseL2Setting D ρ APP μ] {Λ : InfoClass} {n : ℕ}
    {L : Fin n → StrongDual ℝ F} (hL : ∀ i, L i ∈ infoSubspace D F Λ)
    {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)} (hφ : StronglyMeasurable φ)
    (hm : MemLp (fun f ↦ φ (fun i ↦ L i f)) 2 μ) :
    avgMinError D ρ APP μ Λ n ≤ √(∫ f, ‖APP f - φ (fun i ↦ L i f)‖ ^ 2 ∂μ) := by
  have := h.toIsLinearFunctionSpace
  let Lsub : {L : Fin n → StrongDual ℝ F // ∀ i, L i ∈ infoSubspace D F Λ} := ⟨L, hL⟩
  let φsub : {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ) // StronglyMeasurable φ} := ⟨φ, hφ⟩
  have hle : avgMinENorm D ρ APP μ Λ n ≤ avgAlgoENorm D ρ APP μ L φ := by
    rw [avgMinENorm_def]; exact (iInf_le _ Lsub).trans (iInf_le _ φsub)
  rw [avgAlgoENorm_eq_ofReal_sqrt_integral D ρ APP μ hm] at hle
  rw [avgMinError_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))

/-- Squared upper bound on `avgMinError` from any square-integrable nonadaptive algorithm using
`Λ`. -/
theorem avgMinError_sq_le_of_memLp [h : IsAvgCaseL2Setting D ρ APP μ] {Λ : InfoClass} {n : ℕ}
    {L : Fin n → StrongDual ℝ F} (hL : ∀ i, L i ∈ infoSubspace D F Λ)
    {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)} (hφ : StronglyMeasurable φ)
    (hm : MemLp (fun f ↦ φ (fun i ↦ L i f)) 2 μ) :
    (avgMinError D ρ APP μ Λ n) ^ 2 ≤ ∫ f, ‖APP f - φ (fun i ↦ L i f)‖ ^ 2 ∂μ := by
  have := h.toIsLinearFunctionSpace
  have hle := avgMinError_le_of_memLp D ρ APP μ hL hφ hm
  have h0 : 0 ≤ ∫ f, ‖APP f - φ (fun i ↦ L i f)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq := pow_le_pow_left₀ (avgMinError_nonneg D ρ APP μ Λ n) hle 2
  rwa [Real.sq_sqrt h0] at hsq

/-- Exact lower-bound characterization of `avgMinError`: for `0 ≤ B`, `B ≤ avgMinError` iff `B^2`
bounds the mean-square residual of every square-integrable nonadaptive algorithm using `Λ`. -/
theorem le_avgMinError_iff [h : IsAvgCaseL2Setting D ρ APP μ] {Λ : InfoClass} {n : ℕ}
    {B : ℝ} (hB : 0 ≤ B) :
    B ≤ avgMinError D ρ APP μ Λ n ↔
      ∀ (L : Fin n → StrongDual ℝ F), (∀ i, L i ∈ infoSubspace D F Λ) →
        ∀ (φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)), StronglyMeasurable φ →
          MemLp (fun f ↦ φ (fun i ↦ L i f)) 2 μ →
            B ^ 2 ≤ ∫ f, ‖APP f - φ (fun i ↦ L i f)‖ ^ 2 ∂μ := by
  have := h.toIsLinearFunctionSpace
  refine ⟨fun hle L hL φ hφ hm ↦
    (pow_le_pow_left₀ hB hle 2).trans (avgMinError_sq_le_of_memLp D ρ APP μ hL hφ hm),
    fun hall ↦ ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (avgMinError_nonneg D ρ APP μ Λ n), ofReal_avgMinError,
    avgMinENorm_def]
  refine le_iInf₂ fun ⟨L, hL⟩ ⟨φ, hφ⟩ ↦ ?_
  by_cases hm : MemLp (fun f ↦ φ (fun i ↦ L i f)) 2 μ
  · rw [avgAlgoENorm_eq_ofReal_sqrt_integral D ρ APP μ hm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_sq hB]
    exact Real.sqrt_le_sqrt (hall L hL φ hφ hm)
  · rw [avgAlgoENorm_eq_top_of_not_memLp D ρ APP μ hm]
    exact le_top

/-- For `n = 0` information evaluations, the `0`-th minimal average-case error equals the initial
error `(∫ ‖APP f‖^2 dμ)^{1/2}` for every information class `Λ`. -/
theorem avgMinError_zero [h : IsAvgCaseL2Setting D ρ APP μ] (Λ : InfoClass) :
    avgMinError D ρ APP μ Λ 0 = initialError D ρ APP μ := by
  have := h.toIsLinearFunctionSpace
  have := h.toIsGaussian
  refine le_antisymm ?_ ?_
  · have hle := avgMinError_le_of_memLp D ρ APP μ (Λ := Λ) (n := 0)
      (L := Fin.elim0) (fun i ↦ Fin.elim0 i)
      (φ := 0) stronglyMeasurable_const (memLp_const 0)
    simpa [initialError_def] using hle
  · refine (le_avgMinError_iff D ρ APP μ (initialError_nonneg D ρ APP μ)).2
      fun L _ φ _ _ ↦ ?_
    rw [initialError_sq]
    let c : Lp ℝ 2 (weightedL2Measure D ρ) := φ Fin.elim0
    have hconst (f : F) : φ (fun i ↦ L i f) = c := congrArg φ (Subsingleton.elim _ _)
    simp_rw [hconst]
    have happ_lp := IsAvgCaseL2Setting.memLp_app_two D ρ APP μ
    have hint_sq : Integrable (fun f ↦ ‖APP f‖ ^ 2) μ := happ_lp.integrable_norm_pow (by norm_num)
    have hint_inner : Integrable (fun f ↦ 2 * ⟪APP f, c⟫_ℝ) μ := by
      have h1 : Integrable (fun f ↦ (innerSL ℝ c) (APP f)) μ :=
        (innerSL ℝ c).integrable_comp (IsAvgCaseL2Setting.integrable_app D ρ APP μ)
      exact (h1.congr (ae_of_all _ fun f ↦ real_inner_comm (APP f) c)).const_mul 2
    have hdiff : Integrable (fun f ↦ ‖APP f‖ ^ 2 - 2 * ⟪APP f, c⟫_ℝ) μ := hint_sq.sub hint_inner
    have hint_c : Integrable (fun _ : F ↦ ‖c‖ ^ 2) μ := integrable_const _
    have hexp (f : F) : ‖APP f - c‖ ^ 2 = (‖APP f‖ ^ 2 - 2 * ⟪APP f, c⟫_ℝ) + ‖c‖ ^ 2 :=
      norm_sub_sq_real (APP f) c
    simp_rw [hexp]
    rw [integral_add hdiff hint_c, integral_sub hint_sq hint_inner,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hinner_zero : ∫ f, ⟪APP f, c⟫_ℝ ∂μ = 0 := by
      have heq : (fun f ↦ ⟪APP f, c⟫_ℝ) = fun f ↦ (innerSL ℝ c) (APP f) := by
        ext f; exact real_inner_comm c (APP f)
      rw [heq, (innerSL ℝ c).integral_comp_comm (IsAvgCaseL2Setting.integrable_app D ρ APP μ),
        IsAvgCaseL2Setting.integral_app_eq_zero D ρ APP μ, map_zero]
    rw [hinner_zero, mul_zero, sub_zero, initialErrorSq_def]
    linarith [sq_nonneg ‖c‖]

@[simp]
theorem avgMinError_all_zero [IsAvgCaseL2Setting D ρ APP μ] :
    avgMinError D ρ APP μ .all 0 = initialError D ρ APP μ :=
  avgMinError_zero D ρ APP μ .all

@[simp]
theorem avgMinError_std_zero [IsAvgCaseL2Setting D ρ APP μ] :
    avgMinError D ρ APP μ .std 0 = initialError D ρ APP μ :=
  avgMinError_zero D ρ APP μ .std

/-- The minimal average-case error `n ↦ avgMinError D ρ APP μ Λ n` is nonincreasing (`Antitone`). -/
theorem antitone_avgMinError [h : IsAvgCaseL2Setting D ρ APP μ] (Λ : InfoClass) :
    Antitone (avgMinError D ρ APP μ Λ) := by
  have := h.toIsProbDensityOn
  have := h.toIsLinearFunctionSpace
  intro m n hmn
  rw [avgMinError_def, avgMinError_def]
  refine ENNReal.toReal_mono (avgMinENorm_lt_top D ρ APP μ Λ m).ne ?_
  rw [avgMinENorm_def, avgMinENorm_def]
  obtain ⟨L₀, hL₀⟩ := infoSubspace_nonempty (ρ := ρ) D F Λ
  refine le_iInf₂ fun ⟨L, hL⟩ ⟨φ, hφ⟩ ↦ ?_
  let L' : Fin n → StrongDual ℝ F := fun j ↦ if hj : j.1 < m then L ⟨j.1, hj⟩ else L₀
  have hL' (j : Fin n) : L' j ∈ infoSubspace D F Λ := by
    dsimp only [L']; split_ifs with hj
    · exact hL ⟨j.1, hj⟩
    · exact hL₀
  let res : (Fin n → ℝ) → (Fin m → ℝ) := fun y i ↦ y ⟨i.1, i.2.trans_le hmn⟩
  have hres : Measurable res := (continuous_pi fun i ↦ continuous_apply _).measurable
  let φ' : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ) := φ ∘ res
  have hφ' : StronglyMeasurable φ' := hφ.comp_measurable hres
  let Lsub : {L : Fin n → StrongDual ℝ F // ∀ i, L i ∈ infoSubspace D F Λ} := ⟨L', hL'⟩
  let φsub : {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ) // StronglyMeasurable φ} :=
    ⟨φ', hφ'⟩
  refine ((iInf_le _ Lsub).trans (iInf_le _ φsub)).trans_eq ?_
  dsimp only [Lsub, φsub]
  rw [avgAlgoENorm_def, avgAlgoENorm_def]
  have hfun : (fun f ↦ APP f - φ' (fun i ↦ L' i f)) = fun f ↦ APP f - φ (fun i ↦ L i f) :=
    funext fun f ↦ congrArg (APP f - ·) (congrArg φ (funext fun i ↦ by simp [res, L', i.2]))
  rw [hfun]

/-- Every `n`-th minimal average-case error is at most the initial error. -/
theorem avgMinError_le_initialError [IsAvgCaseL2Setting D ρ APP μ] (Λ : InfoClass) (n : ℕ) :
    avgMinError D ρ APP μ Λ n ≤ initialError D ρ APP μ :=
  (antitone_avgMinError D ρ APP μ Λ (Nat.zero_le n)).trans_eq (avgMinError_zero D ρ APP μ Λ)

/-- Since `Λ^std ⊆ Λ^all`, the minimal average-case error for `.all` is at most that for `.std`. -/
theorem avgMinError_all_le_std [h : IsAvgCaseL2Setting D ρ APP μ] (n : ℕ) :
    avgMinError D ρ APP μ .all n ≤ avgMinError D ρ APP μ .std n := by
  have := h.toIsLinearFunctionSpace
  rw [avgMinError_def, avgMinError_def]
  refine ENNReal.toReal_mono (avgMinENorm_lt_top D ρ APP μ .std n).ne ?_
  rw [avgMinENorm_def, avgMinENorm_def]
  refine le_iInf₂ fun ⟨L, hL⟩ φsub ↦ ?_
  let Lsub : {L : Fin n → StrongDual ℝ F // ∀ i, L i ∈ infoSubspace D F .all} :=
    ⟨L, fun i ↦ infoSubspace_std_subset_all D F (hL i)⟩
  exact (iInf_le _ Lsub).trans (iInf_le _ φsub)

end AvgCaseMinimalErrorAPI

end AlgorithmAndMinimalError

section CovarianceAndComplexity

/-- Error criterion `⋆ ∈ {ABS, NOR}` for multivariate information complexity. -/
inductive ErrorCriterion : Type
  /-- Absolute error criterion (`CRI_d = 1`). -/
  | abs
  /-- Normalized error criterion (`CRI_d = e^avg(0, d)`). -/
  | nor
  deriving DecidableEq

section CovAndComplexityDefs

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- Covariance operator `C_{ν_d} : G_d →L[ℝ] G_d` of the induced Borel measure `ν_d = μ_d ∘ APP_d⁻¹`
on the weighted Hilbert space `G_d = L_2(D, ρ(x) dx)`. -/
noncomputable def covOp : Lp ℝ 2 (weightedL2Measure D ρ) →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ) :=
  let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
  have : BorelSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := ⟨rfl⟩
  centeredCovarianceOperator (μ.map APP)

theorem covOp_def :
    covOp D ρ APP μ =
      (let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
       have : BorelSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := ⟨rfl⟩
       centeredCovarianceOperator (μ.map APP)) := (rfl)

/-- Zero-indexed ordered eigenvalues `λ_{k+1, d}` of the positive trace-class covariance operator
`covOp D ρ APP μ`, defined via its approximation/singular numbers. -/
noncomputable def covEigenvalue (k : ℕ) : ℝ := ((covOp D ρ APP μ).singularValue k : ℝ)

theorem covEigenvalue_def (k : ℕ) :
    covEigenvalue D ρ APP μ k = ((covOp D ρ APP μ).singularValue k : ℝ) := (rfl)

/-- The covariance operator `covOp` is positive (`ContinuousLinearMap.IsPositive`). -/
theorem isPositive_covOp : (covOp D ρ APP μ).IsPositive := by
  let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
  have : BorelSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := ⟨rfl⟩
  exact isPositive_centeredCovarianceOperator (μ.map APP)

/-- The covariance operator `covOp` is self-adjoint (`IsSelfAdjoint`). -/
theorem isSelfAdjoint_covOp : IsSelfAdjoint (covOp D ρ APP μ) := by
  let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
  have : BorelSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := ⟨rfl⟩
  exact isSelfAdjoint_centeredCovarianceOperator (μ.map APP)

theorem covEigenvalue_nonneg (k : ℕ) : 0 ≤ covEigenvalue D ρ APP μ k := NNReal.coe_nonneg _

theorem antitone_covEigenvalue : Antitone (covEigenvalue D ρ APP μ) :=
  fun _ _ hmn ↦ NNReal.coe_le_coe.2 ((covOp D ρ APP μ).antitone_singularValue hmn)

/-- Scaling threshold `CRI_d` associated with `crit : ErrorCriterion` (`1` for `.abs`,
`initialError` for `.nor`). -/
noncomputable def criValue : ErrorCriterion → ℝ
  | .abs => 1
  | .nor => initialError D ρ APP μ

theorem criValue_def (crit : ErrorCriterion) :
    criValue D ρ APP μ crit =
      match crit with
      | .abs => 1
      | .nor => initialError D ρ APP μ := (rfl)

@[simp, grind =] theorem criValue_abs : criValue D ρ APP μ .abs = 1 := (rfl)

@[simp, grind =] theorem criValue_nor : criValue D ρ APP μ .nor = initialError D ρ APP μ := (rfl)

theorem criValue_nonneg (crit : ErrorCriterion) : 0 ≤ criValue D ρ APP μ crit := by
  cases crit with
  | abs => norm_num
  | nor => exact initialError_nonneg D ρ APP μ

end CovAndComplexityDefs

section InfoComplexityDefs

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [FunLike F D ℝ] [IsLinearFunctionSpace F D]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- Average-case information complexity `n^⋆(ε, d; Λ) = inf {n : ℕ | e^avg(n, d; Λ) ≤ ε CRI_d}`. -/
noncomputable def infoComplexity (crit : ErrorCriterion) (Λ : InfoClass) (ε : ℝ) : ℕ :=
  sInf {n : ℕ | avgMinError D ρ APP μ Λ n ≤ ε * criValue D ρ APP μ crit}

theorem infoComplexity_def (crit : ErrorCriterion) (Λ : InfoClass) (ε : ℝ) :
    infoComplexity D ρ APP μ crit Λ ε =
      sInf {n : ℕ | avgMinError D ρ APP μ Λ n ≤ ε * criValue D ρ APP μ crit} := (rfl)

/-- Any `n` achieving `avgMinError ≤ ε * criValue` upper-bounds `infoComplexity`. -/
theorem infoComplexity_le {crit : ErrorCriterion} {Λ : InfoClass} {ε : ℝ} {n : ℕ}
    (hn : avgMinError D ρ APP μ Λ n ≤ ε * criValue D ρ APP μ crit) :
    infoComplexity D ρ APP μ crit Λ ε ≤ n :=
  Nat.sInf_le hn

/-- Whenever the admissible set is nonempty, `infoComplexity` attains `avgMinError ≤ ε * criValue`.
-/
theorem avgMinError_infoComplexity_le {crit : ErrorCriterion} {Λ : InfoClass} {ε : ℝ}
    (hne : {n : ℕ | avgMinError D ρ APP μ Λ n ≤ ε * criValue D ρ APP μ crit}.Nonempty) :
    avgMinError D ρ APP μ Λ (infoComplexity D ρ APP μ crit Λ ε) ≤
      ε * criValue D ρ APP μ crit :=
  Nat.sInf_mem hne

/-- Lower-bound characterization `n ≤ infoComplexity` when the admissible set is nonempty. -/
theorem le_infoComplexity_iff {crit : ErrorCriterion} {Λ : InfoClass} {ε : ℝ}
    (hne : {m : ℕ | avgMinError D ρ APP μ Λ m ≤ ε * criValue D ρ APP μ crit}.Nonempty) (n : ℕ) :
    n ≤ infoComplexity D ρ APP μ crit Λ ε ↔
      ∀ m < n, ε * criValue D ρ APP μ crit < avgMinError D ρ APP μ Λ m := by
  rw [infoComplexity_def]
  refine ⟨fun hle m hm ↦ not_le.1 fun hmem ↦ hm.not_ge (hle.trans (Nat.sInf_le hmem)),
    fun hall ↦ ?_⟩
  by_contra hlt
  exact (hall _ (not_le.1 hlt)).not_ge (Nat.sInf_mem hne)

end InfoComplexityDefs

section CovAndComplexityAvgCase

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- Under `IsAvgCaseL2Setting`, `covOp` belongs to the trace-class operator ideal. -/
theorem covOp_mem_traceClass [h : IsAvgCaseL2Setting D ρ APP μ] :
    covOp D ρ APP μ ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 (weightedL2Measure D ρ)) (Lp ℝ 2 (weightedL2Measure D ρ))).finiteSubmodule := by
  have := h.toIsProbDensityOn
  have := h.toIsGaussian
  let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
  have : BorelSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := ⟨rfl⟩
  exact centeredCovarianceOperator_mem_traceClass IsGaussian.memLp_two_id

private theorem map_app_integral_eq_zero [h : IsAvgCaseL2Setting D ρ APP μ] :
    (let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
     (μ.map APP)[id]) = 0 := by
  have := h.toIsProbDensityOn
  let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
  have : BorelSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := ⟨rfl⟩
  rw [integral_map APP.continuous.measurable.aemeasurable
    measurable_id.stronglyMeasurable.aestronglyMeasurable]
  exact IsAvgCaseL2Setting.integral_app_eq_zero D ρ APP μ

/-- Bilinear integral formula `⟪covOp g₁, g₂⟫ = ∫_F ⟪APP f, g₁⟫ ⟪APP f, g₂⟫ dμ`. -/
theorem inner_covOp [h : IsAvgCaseL2Setting D ρ APP μ]
    (g₁ g₂ : Lp ℝ 2 (weightedL2Measure D ρ)) :
    ⟪covOp D ρ APP μ g₁, g₂⟫_ℝ = ∫ f, ⟪APP f, g₁⟫_ℝ * ⟪APP f, g₂⟫_ℝ ∂μ := by
  have := h.toIsProbDensityOn; have := h.toIsGaussian
  have hmean := map_app_integral_eq_zero D ρ APP μ
  let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
  have : BorelSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := ⟨rfl⟩
  rw [covOp_def, inner_centeredCovarianceOperator_eq_integral IsGaussian.memLp_two_id g₁ g₂, hmean]
  simp only [sub_zero]
  have hcont : Continuous (fun z : Lp ℝ 2 (weightedL2Measure D ρ) ↦ ⟪z, g₁⟫_ℝ * ⟪z, g₂⟫_ℝ) :=
    (continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)
  exact integral_map APP.continuous.measurable.aemeasurable
    hcont.stronglyMeasurable.aestronglyMeasurable

/-- Exact nuclear gauge `(covOp).nuclearENorm = ENNReal.ofReal (initialErrorSq ...)`. -/
theorem nuclearENorm_covOp [h : IsAvgCaseL2Setting D ρ APP μ] :
    (covOp D ρ APP μ).nuclearENorm = ENNReal.ofReal (initialErrorSq D ρ APP μ) := by
  have := h.toIsProbDensityOn; have := h.toIsGaussian
  have hmean := map_app_integral_eq_zero D ρ APP μ
  let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
  have : BorelSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := ⟨rfl⟩
  rw [covOp_def, nuclearENorm_centeredCovarianceOperator IsGaussian.memLp_two_id, hmean]
  simp only [sub_zero]; congr 1
  exact integral_map APP.continuous.measurable.aemeasurable
    (continuous_norm.pow 2).stronglyMeasurable.aestronglyMeasurable

/-- The canonical operator trace of `covOp` equals the squared initial error `Γ_d`. -/
theorem operatorTrace_covOp [h : IsAvgCaseL2Setting D ρ APP μ] :
    (covOp D ρ APP μ).operatorTrace = initialErrorSq D ρ APP μ := by
  have := h.toIsProbDensityOn; have := h.toIsGaussian
  have hmean := map_app_integral_eq_zero D ρ APP μ
  let _ : MeasurableSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := borel _
  have : BorelSpace (Lp ℝ 2 (weightedL2Measure D ρ)) := ⟨rfl⟩
  rw [covOp_def, operatorTrace_centeredCovarianceOperator IsGaussian.memLp_two_id, hmean]
  simp only [sub_zero]
  exact integral_map APP.continuous.measurable.aemeasurable
    (continuous_norm.pow 2).stronglyMeasurable.aestronglyMeasurable

/-- Under `IsAvgCaseL2Setting`, the eigenvalue sequence `covEigenvalue` is summable. -/
theorem summable_covEigenvalue [IsAvgCaseL2Setting D ρ APP μ] :
    Summable (covEigenvalue D ρ APP μ) := by
  have hmem := covOp_mem_traceClass D ρ APP μ
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff] at hmem
  exact NNReal.summable_coe.2 hmem

/-- The sum of all eigenvalues `∑' k, covEigenvalue ... k` equals `Γ_d`. -/
theorem tsum_covEigenvalue [IsAvgCaseL2Setting D ρ APP μ] :
    (∑' k, covEigenvalue D ρ APP μ k) = initialErrorSq D ρ APP μ := by
  have h1 : (∑' k, covEigenvalue D ρ APP μ k) = (covOp D ρ APP μ).nuclearENorm.toReal := by
    rw [ContinuousLinearMap.nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
    rfl
  rw [h1, nuclearENorm_covOp, ENNReal.toReal_ofReal (initialErrorSq_nonneg D ρ APP μ)]

/-- Characterization `infoComplexity ≤ n ↔ avgMinError n ≤ ε * criValue` whenever the admissible
set is nonempty under `IsAvgCaseL2Setting`. -/
theorem infoComplexity_le_iff [h : IsAvgCaseL2Setting D ρ APP μ] {crit : ErrorCriterion}
    {Λ : InfoClass} {ε : ℝ}
    (hne : {m : ℕ | avgMinError D ρ APP μ Λ m ≤ ε * criValue D ρ APP μ crit}.Nonempty) (n : ℕ) :
    infoComplexity D ρ APP μ crit Λ ε ≤ n ↔
      avgMinError D ρ APP μ Λ n ≤ ε * criValue D ρ APP μ crit := by
  have := h.toIsLinearFunctionSpace
  refine ⟨fun hle ↦ (antitone_avgMinError D ρ APP μ Λ hle).trans
    (avgMinError_infoComplexity_le D ρ APP μ hne), infoComplexity_le D ρ APP μ⟩

/-- When the initial error vanishes and `0 ≤ ε`, `infoComplexity` is `0`. -/
theorem infoComplexity_eq_zero_of_initialError_eq_zero [h : IsAvgCaseL2Setting D ρ APP μ]
    {crit : ErrorCriterion} {Λ : InfoClass} {ε : ℝ} (hε : 0 ≤ ε)
    (h0 : initialError D ρ APP μ = 0) :
    infoComplexity D ρ APP μ crit Λ ε = 0 := by
  have := h.toIsLinearFunctionSpace
  refine Nat.eq_zero_of_le_zero (infoComplexity_le D ρ APP μ ?_)
  rw [avgMinError_zero, h0]
  exact mul_nonneg hε (criValue_nonneg D ρ APP μ crit)

/-- Comparison `n^⋆(ε, d; Λ^all) ≤ n^⋆(ε, d; Λ^std)` whenever `.std` achieves accuracy
`ε * CRI_d` at some finite `n`. -/
theorem infoComplexity_all_le_std_of_exists [h : IsAvgCaseL2Setting D ρ APP μ]
    {crit : ErrorCriterion} {ε : ℝ}
    (hne : {n : ℕ | avgMinError D ρ APP μ .std n ≤ ε * criValue D ρ APP μ crit}.Nonempty) :
    infoComplexity D ρ APP μ crit .all ε ≤ infoComplexity D ρ APP μ crit .std ε := by
  have := h.toIsLinearFunctionSpace
  refine infoComplexity_le D ρ APP μ ((avgMinError_all_le_std D ρ APP μ _).trans
    (avgMinError_infoComplexity_le D ρ APP μ hne))

end CovAndComplexityAvgCase

end CovarianceAndComplexity

end Papers.arxiv_2101_05200
