module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Nicolas Courty, François
   Septier, Lucas Drumetz, "Subspace Detours Meet Gromov-Wasserstein", arXiv:2110.10932 (v1),
   https://arxiv.org/abs/2110.10932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Basic
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import PaperLib.Probability.Moments.SecondMomentMatrix

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Moments.Covariance

/-!
# Closed-Form Gromov–Wasserstein Solutions Between Gaussians

This module formalizes the Gaussian-restricted quadratic distance Gromov–Wasserstein problem and
Salmona–Delon–Desolneux Theorem 4.1 (`neurips_2021.tex:312-325`, `appendix.tex:91-113`), together
with the corresponding centered Gaussian inner-product Gromov–Wasserstein optimality theorem.

## Main declarations

* `Papers.arxiv_2110_10932.distSqKernel`, `innerKernel`, `IsGaussianCoupling`,
  `gaussianRestrictedGWSq`: kernels, Gaussian couplings, and `GGW₂²(μ, ν)`.
* `Papers.arxiv_2110_10932.gaussian_gw_distortion_eq_of_isGaussian`,
  `gaussian_gw_distortion_eq_covariance_formula`: exact fourth-moment covariance formula for the
  distance-GW distortion of any Gaussian coupling.
* `Papers.arxiv_2110_10932.innerGW_distortion_eq_of_isCoupling`,
  `centered_innerGW_distortion_eq_of_isCoupling`: exact second-moment covariance formula for the
  inner-product GW distortion of finite-second-moment couplings.
* `Papers.arxiv_2110_10932.frobenius_norm_sq_crossCov_le`: Frobenius contraction upper bound
  `‖C‖_F² ≤ ∑ j, α_j β_j` for antitone spectra via Schur-complement contraction factorization and
  2D Abel summation.
* `Papers.arxiv_2110_10932.salmonaMongeMatrix`, `salmonaMongeMap`,
  `gaussianRestrictedGW_optimal_mongeMap`, `gaussianInnerGW_optimal_mongeMap`,
  `exists_salmonaMongeMap`: optimality of the affine Monge map.

## Source correspondence

* `neurips_2021.tex:321-325` and `appendix.tex:103-112`:
  all declarations in this module.

## Formalization Notes

None.
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open Filter MeasureTheory Matrix ProbabilityTheory TauCeti
open scoped ENNReal InnerProductSpace MatrixOrder

/-! ### 1. Kernels, Gaussian Couplings, and Restricted GW Problem -/

section Definitions

/-- Squared Euclidean distance kernel `(x, x') ↦ ‖x - x'‖ ^ 2` on `EuclideanSpace ℝ (Fin p)`. -/
def distSqKernel (p : ℕ) : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → ℝ :=
  fun z ↦ ‖z.1 - z.2‖ ^ 2

lemma distSqKernel_def (p : ℕ) :
    distSqKernel p = fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      ‖z.1 - z.2‖ ^ 2 := by rfl

@[simp]
lemma distSqKernel_apply (p : ℕ) (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) :
    distSqKernel p z = ‖z.1 - z.2‖ ^ 2 := by rfl

/-- Euclidean inner-product kernel `(x, x') ↦ ⟪x, x'⟫_ℝ` on `EuclideanSpace ℝ (Fin p)`. -/
def innerKernel (p : ℕ) : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → ℝ :=
  fun z ↦ ⟪z.1, z.2⟫_ℝ

lemma innerKernel_def (p : ℕ) :
    innerKernel p = fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      ⟪z.1, z.2⟫_ℝ := by rfl

@[simp]
lemma innerKernel_apply (p : ℕ) (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) :
    innerKernel p z = ⟪z.1, z.2⟫_ℝ := by rfl

/-- Predicate stating that `γ` is a Gaussian coupling of `μ` and `ν`. -/
def IsGaussianCoupling {p q : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    (μ : Measure (EuclideanSpace ℝ (Fin p)))
    (ν : Measure (EuclideanSpace ℝ (Fin q))) : Prop :=
  IsCoupling γ μ ν ∧ IsGaussian γ

lemma isGaussianCoupling_def {p q : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    (μ : Measure (EuclideanSpace ℝ (Fin p)))
    (ν : Measure (EuclideanSpace ℝ (Fin q))) :
    IsGaussianCoupling γ μ ν = (IsCoupling γ μ ν ∧ IsGaussian γ) := by rfl

@[simp]
lemma isGaussianCoupling_iff {p q : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    (μ : Measure (EuclideanSpace ℝ (Fin p)))
    (ν : Measure (EuclideanSpace ℝ (Fin q))) :
    IsGaussianCoupling γ μ ν ↔ IsCoupling γ μ ν ∧ IsGaussian γ := by rfl

/-- Squared Gaussian-restricted quadratic distance Gromov–Wasserstein discrepancy
`GGW₂²(μ, ν)` (`\label{ggw}`, `appendix.tex:104-106`), taking the infimum of squared distortion
over all Gaussian couplings `γ ∈ Π(μ, ν) ∩ N_{p+q}`. -/
def gaussianRestrictedGWSq {p q : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin p)))
    (ν : Measure (EuclideanSpace ℝ (Fin q))) : ℝ≥0∞ :=
  ⨅ (γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    (_ : IsCoupling γ μ ν ∧ IsGaussian γ),
    gromovWassersteinDistortion 2 (distSqKernel p) (distSqKernel q) γ ^ (2 : ℝ)

lemma gaussianRestrictedGWSq_def {p q : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin p)))
    (ν : Measure (EuclideanSpace ℝ (Fin q))) :
    gaussianRestrictedGWSq μ ν =
      ⨅ (γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
        (_ : IsCoupling γ μ ν ∧ IsGaussian γ),
        gromovWassersteinDistortion 2 (distSqKernel p) (distSqKernel q) γ ^ (2 : ℝ) := by rfl

lemma gaussianRestrictedGWSq_le {p q : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} {ν : Measure (EuclideanSpace ℝ (Fin q))}
    {γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    (hγ : IsCoupling γ μ ν) (hG : IsGaussian γ) :
    gaussianRestrictedGWSq μ ν ≤
      gromovWassersteinDistortion 2 (distSqKernel p) (distSqKernel q) γ ^ (2 : ℝ) :=
  iInf₂_le γ ⟨hγ, hG⟩

lemma le_gaussianRestrictedGWSq {p q : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} {ν : Measure (EuclideanSpace ℝ (Fin q))}
    {a : ℝ≥0∞}
    (h : ∀ γ, IsCoupling γ μ ν → IsGaussian γ →
      a ≤ gromovWassersteinDistortion 2 (distSqKernel p) (distSqKernel q) γ ^ (2 : ℝ)) :
    a ≤ gaussianRestrictedGWSq μ ν :=
  le_iInf₂ fun γ hγ ↦ h γ hγ.1 hγ.2

end Definitions

/-! ### 2. Covariance Formulas for Distance-GW and Inner-GW Distortions -/

section CovarianceFormulas

private lemma isProb_of_isCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {γ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    (hγ : IsCoupling γ μ ν) : IsProbabilityMeasure γ := ⟨by
  calc γ Set.univ = γ.fst Set.univ := (Measure.map_apply measurable_fst MeasurableSet.univ).symm
    _ = 1 := by rw [hγ.fst_eq, measure_univ]⟩

private lemma integral_coord_eq {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) (k : ι) : (∫ x, x ∂μ) k = ∫ x, x k ∂μ := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    ((EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (hμ.integrable one_le_two)).symm

private lemma secondMoment_centered_fst {ι κ : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ κ)} [IsFiniteMeasure μ]
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hγ : IsCoupling γ μ ν) (hμ : MemLp id 2 μ) :
    secondMomentMatrix γ (fun z ↦ z.1 - ∫ x, x ∂μ) = covMatrix μ := by
  ext i j; rw [secondMomentMatrix_apply, covMatrix_apply, covariance]
  simpa only [PiLp.sub_apply, integral_coord_eq hμ] using hγ.integral_comp_fst
    (f := fun x : EuclideanSpace ℝ ι ↦ (x i - (∫ y, y ∂μ) i) * (x j - (∫ y, y ∂μ) j))
    (by fun_prop)

private lemma secondMoment_centered_snd {ι κ : Type*} [Fintype κ]
    {μ : Measure (EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ κ)} [IsFiniteMeasure ν]
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hγ : IsCoupling γ μ ν) (hν : MemLp id 2 ν) :
    secondMomentMatrix γ (fun z ↦ z.2 - ∫ y, y ∂ν) = covMatrix ν := by
  ext i j; rw [secondMomentMatrix_apply, covMatrix_apply, covariance]
  simpa only [PiLp.sub_apply, integral_coord_eq hν] using hγ.integral_comp_snd
    (f := fun y : EuclideanSpace ℝ κ ↦ (y i - (∫ w, w ∂ν) i) * (y j - (∫ w, w ∂ν) j))
    (by fun_prop)

private lemma crossSecondMoment_centered_eq_crossCov {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ κ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hγ : IsCoupling γ μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    crossSecondMomentMatrix γ (fun z ↦ z.1 - ∫ x, x ∂μ) (fun z ↦ z.2 - ∫ y, y ∂ν) =
      crossCovMatrix γ Prod.fst Prod.snd := by
  ext i j
  have hm₁ : (∫ x, x ∂μ) i = ∫ z, z.1 i ∂γ := by
    rw [integral_coord_eq hμ, hγ.integral_comp_fst
      (f := fun x : EuclideanSpace ℝ ι ↦ x i) (by fun_prop)]
  have hm₂ : (∫ y, y ∂ν) j = ∫ z, z.2 j ∂γ := by
    rw [integral_coord_eq hν, hγ.integral_comp_snd
      (f := fun y : EuclideanSpace ℝ κ ↦ y j) (by fun_prop)]
  simp only [crossSecondMomentMatrix_apply, crossCovMatrix_apply, covariance, PiLp.sub_apply,
    hm₁, hm₂]

/-- For any coupling `γ` of finite-second-moment probability measures `μ, ν` on possibly distinct
dimensions, the joint block covariance matrix `fromBlocks (covMatrix μ) C Cᵀ (covMatrix ν)` is
positive semidefinite. -/
theorem posSemidef_fromBlocks_covMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : Measure (EuclideanSpace ℝ ι)} {ν : Measure (EuclideanSpace ℝ κ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hγ : IsCoupling γ μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (Matrix.fromBlocks (covMatrix μ) (crossCovMatrix γ Prod.fst Prod.snd)
      (crossCovMatrix γ Prod.fst Prod.snd)ᵀ (covMatrix ν)).PosSemidef := by
  have _ := isProb_of_isCoupling hγ
  have hX₀ : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ z.1 - ∫ x, x ∂μ) 2 γ :=
    (hμ.comp_measurePreserving hγ.measurePreserving_fst).sub (memLp_const _)
  have hY₀ : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ z.2 - ∫ y, y ∂ν) 2 γ :=
    (hν.comp_measurePreserving hγ.measurePreserving_snd).sub (memLp_const _)
  have hblk := posSemidef_fromBlocks_secondMoment hX₀ hY₀
  have h12 := crossSecondMoment_centered_eq_crossCov hγ hμ hν
  have h21 : crossSecondMomentMatrix γ
      (fun z ↦ z.2 - ∫ y, y ∂ν) (fun z ↦ z.1 - ∫ x, x ∂μ) =
      (crossCovMatrix γ Prod.fst Prod.snd)ᵀ := by
    rw [← crossSecondMomentMatrix_transpose, h12]
  rwa [secondMoment_centered_fst hγ hμ, secondMoment_centered_snd hγ hν, h12, h21] at hblk

private lemma integral_prod_fst_eq {E F : Type*}
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : Measure E} [IsProbabilityMeasure γ] {g : E → F} (hg : Integrable g γ) :
    ∫ r : E × E, g r.1 ∂(γ.prod γ) = ∫ x, g x ∂γ := by
  have h : AEStronglyMeasurable g ((γ.prod γ).map Prod.fst) := by
    rw [← Measure.fst, Measure.fst_prod]; exact hg.aestronglyMeasurable
  rw [← integral_map measurable_fst.aemeasurable h, ← Measure.fst, Measure.fst_prod]

private lemma integral_prod_snd_eq {E F : Type*}
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : Measure E} [IsProbabilityMeasure γ] {g : E → F} (hg : Integrable g γ) :
    ∫ r : E × E, g r.2 ∂(γ.prod γ) = ∫ x, g x ∂γ := by
  have h : AEStronglyMeasurable g ((γ.prod γ).map Prod.snd) := by
    rw [← Measure.snd, Measure.snd_prod]; exact hg.aestronglyMeasurable
  rw [← integral_map measurable_snd.aemeasurable h, ← Measure.snd, Measure.snd_prod]

private lemma diff_pushforward_mean_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    (γ : Measure E) [IsGaussian γ] :
    ((γ.prod γ).map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E))[id] = 0 := by
  set D : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  have hi := IsGaussian.integrable_id (μ := γ)
  have h1 : Integrable (fun r : E × E ↦ id r.1) (γ.prod γ) :=
    (ContinuousLinearMap.fst ℝ E E).integrable_comp (IsGaussian.integrable_id (μ := γ.prod γ))
  have h2 : Integrable (fun r : E × E ↦ id r.2) (γ.prod γ) :=
    (ContinuousLinearMap.snd ℝ E E).integrable_comp (IsGaussian.integrable_id (μ := γ.prod γ))
  rw [integral_map D.continuous.aemeasurable (by fun_prop)]
  change ∫ r : E × E, (id r.1 - id r.2) ∂(γ.prod γ) = 0
  rw [integral_sub h1 h2, integral_prod_fst_eq hi, integral_prod_snd_eq hi, sub_self]

private lemma diff_pushforward_covarianceBilinDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ] (L₁ L₂ : StrongDual ℝ E) :
    covarianceBilinDual
        ((γ.prod γ).map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)) L₁ L₂ =
      2 * covarianceBilinDual γ L₁ L₂ := by
  set D : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  set δ := (γ.prod γ).map D
  have _ : IsGaussian δ := inferInstance
  have hmδ : δ[id] = 0 := diff_pushforward_mean_zero γ
  rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id, hmδ]
  simp only [sub_zero]
  rw [integral_map D.continuous.aemeasurable (by fun_prop)]
  set m := γ[id]
  let f₁ : E → ℝ := fun z ↦ L₁ z - L₁ m
  let f₂ : E → ℝ := fun z ↦ L₂ z - L₂ m
  have hmem (L : StrongDual ℝ E) : MemLp (fun z ↦ L z - L m) 2 γ :=
    (IsGaussian.memLp_dual γ L 2 (by simp)).sub (memLp_const (L m))
  have hf₁ := hmem L₁; have hf₂ := hmem L₂
  have hzero (L : StrongDual ℝ E) : ∫ z, L z - L m ∂γ = 0 := by
    have hL : ∫ z, L z ∂γ = L m := L.integral_comp_comm (IsGaussian.integrable_id (μ := γ))
    rw [integral_sub (IsGaussian.integrable_dual γ L) (integrable_const _), integral_const,
      probReal_univ, one_smul, hL, sub_self]
  have hI₁ : ∫ z, f₁ z ∂γ = 0 := hzero L₁; have hI₂ : ∫ z, f₂ z ∂γ = 0 := hzero L₂
  have h12 : Integrable (fun z ↦ f₁ z * f₂ z) γ := hf₁.integrable_mul hf₂
  have hf₁_i : Integrable f₁ γ := hf₁.integrable one_le_two
  have hf₂_i : Integrable f₂ γ := hf₂.integrable one_le_two
  have hpt (r : E × E) : L₁ (D r) * L₂ (D r) =
      (f₁ r.1 * f₂ r.1 + f₁ r.2 * f₂ r.2) - (f₁ r.1 * f₂ r.2 + f₁ r.2 * f₂ r.1) := by
    have hsub : D r = r.1 - r.2 := rfl
    rw [hsub, map_sub, map_sub]; dsimp [f₁, f₂]; ring
  simp_rw [hpt]
  have ha1 : Integrable (fun r : E × E ↦ f₁ r.1 * f₂ r.1) (γ.prod γ) :=
    (measurePreserving_fst (μ := γ) (ν := γ)).integrable_comp_of_integrable h12
  have ha2 : Integrable (fun r : E × E ↦ f₁ r.2 * f₂ r.2) (γ.prod γ) :=
    (measurePreserving_snd (μ := γ) (ν := γ)).integrable_comp_of_integrable h12
  have hb1 : Integrable (fun r : E × E ↦ f₁ r.1 * f₂ r.2) (γ.prod γ) := hf₁_i.mul_prod hf₂_i
  have hb2 : Integrable (fun r : E × E ↦ f₁ r.2 * f₂ r.1) (γ.prod γ) :=
    (hf₂_i.mul_prod hf₁_i).congr (Eventually.of_forall fun r ↦ mul_comm _ _)
  have ha_add : Integrable (fun r : E × E ↦ f₁ r.1 * f₂ r.1 + f₁ r.2 * f₂ r.2) (γ.prod γ) :=
    ha1.add ha2
  have hb_add : Integrable (fun r : E × E ↦ f₁ r.1 * f₂ r.2 + f₁ r.2 * f₂ r.1) (γ.prod γ) :=
    hb1.add hb2
  have hb2_int : ∫ r : E × E, f₁ r.2 * f₂ r.1 ∂(γ.prod γ) = (∫ y, f₂ y ∂γ) * ∫ x, f₁ x ∂γ := by
    simp_rw [mul_comm (f₁ _) (f₂ _)]; exact integral_prod_mul (f := f₂) (g := f₁)
  rw [integral_sub ha_add hb_add, integral_add ha1 ha2, integral_add hb1 hb2,
    integral_prod_fst_eq h12, integral_prod_snd_eq h12, integral_prod_mul, hb2_int, hI₁, hI₂]
  have hc : ∫ z, f₁ z * f₂ z ∂γ = covarianceBilinDual γ L₁ L₂ := by
    rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id]; simp only [f₁, f₂, map_sub]; rfl
  rw [hc]; ring

private lemma integrable_mul_mul_mul_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ]
    (L₁ L₂ L₃ L₄ : StrongDual ℝ E) :
    Integrable (fun z ↦ L₁ z * L₂ z * L₃ z * L₄ z) μ := by
  simpa [Fin.prod_univ_four, mul_assoc] using
    IsGaussian.integrable_prod_clm μ (Finset.univ : Finset (Fin 4)) ![L₁, L₂, L₃, L₄] 0

private lemma integral_mul_mul_mul_diff_gaussian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]
    (L₁ L₂ L₃ L₄ : StrongDual ℝ E) :
    ∫ z, L₁ z * L₂ z * L₃ z * L₄ z
        ∂((γ.prod γ).map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)) =
      4 * (covarianceBilinDual γ L₁ L₂ * covarianceBilinDual γ L₃ L₄ +
        covarianceBilinDual γ L₁ L₃ * covarianceBilinDual γ L₂ L₄ +
        covarianceBilinDual γ L₁ L₄ * covarianceBilinDual γ L₂ L₃) := by
  set δ := (γ.prod γ).map (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
  have _ : IsGaussian δ := inferInstance
  have hmδ : δ[id] = 0 := diff_pushforward_mean_zero γ
  have h4 := IsGaussian.integral_mul_mul_mul_sub_dual δ L₁ L₂ L₃ L₄
  simp only [hmδ, sub_zero] at h4
  rw [h4, diff_pushforward_covarianceBilinDual, diff_pushforward_covarianceBilinDual,
    diff_pushforward_covarianceBilinDual, diff_pushforward_covarianceBilinDual,
    diff_pushforward_covarianceBilinDual, diff_pushforward_covarianceBilinDual]
  ring

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

private lemma distSq_diff_sq_expand {p q : ℕ}
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    let π₁ : Fin p → StrongDual ℝ (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
      fun i ↦ (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    let π₂ : Fin q → StrongDual ℝ (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
      fun j ↦ (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
    (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) ^ 2 =
      (∑ a : Fin p × Fin p, π₁ a.1 z * π₁ a.1 z * π₁ a.2 z * π₁ a.2 z +
        ∑ b : Fin q × Fin q, π₂ b.1 z * π₂ b.1 z * π₂ b.2 z * π₂ b.2 z) -
      2 * ∑ c : Fin p × Fin q, π₁ c.1 z * π₁ c.1 z * π₂ c.2 z * π₂ c.2 z := by
  intro π₁ π₂
  have hn₁ : ‖z.1‖ ^ 2 = ∑ i : Fin p, π₁ i z ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [π₁, Real.norm_eq_abs, sq_abs]
  have hn₂ : ‖z.2‖ ^ 2 = ∑ j : Fin q, π₂ j z ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [π₂, Real.norm_eq_abs, sq_abs]
  rw [hn₁, hn₂, sub_sq]
  have hsq1 : (∑ i : Fin p, π₁ i z ^ 2) ^ 2 =
      ∑ a : Fin p × Fin p, π₁ a.1 z * π₁ a.1 z * π₁ a.2 z * π₁ a.2 z := by
    rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq2 : (∑ j : Fin q, π₂ j z ^ 2) ^ 2 =
      ∑ b : Fin q × Fin q, π₂ b.1 z * π₂ b.1 z * π₂ b.2 z * π₂ b.2 z := by
    rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcross : (∑ i : Fin p, π₁ i z ^ 2) * (∑ j : Fin q, π₂ j z ^ 2) =
      ∑ c : Fin p × Fin q, π₁ c.1 z * π₁ c.1 z * π₂ c.2 z * π₂ c.2 z := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq1, hsq2, mul_assoc (2 : ℝ), hcross]; ring

private lemma integrable_distSq_diff_sq_of_isGaussian {p q : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) [IsGaussian γ] :
    Integrable (fun r : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
      (‖r.1.1 - r.2.1‖ ^ 2 - ‖r.1.2 - r.2.2‖ ^ 2) ^ 2) (γ.prod γ) := by
  let D : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →L[ℝ]
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) :=
    ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _
  have _ : IsGaussian ((γ.prod γ).map D) := inferInstance
  have hδ : Integrable (fun z ↦ (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) ^ 2) ((γ.prod γ).map D) := by
    simp_rw [distSq_diff_sq_expand]
    exact ((integrable_finsetSum _ fun _ _ ↦ integrable_mul_mul_mul_dual _ _ _ _ _).add
      (integrable_finsetSum _ fun _ _ ↦ integrable_mul_mul_mul_dual _ _ _ _ _)).sub
      ((integrable_finsetSum _ fun _ _ ↦ integrable_mul_mul_mul_dual _ _ _ _ _).const_mul 2)
  exact ((integrable_map_measure hδ.aestronglyMeasurable D.continuous.aemeasurable).mp hδ).congr
    (Eventually.of_forall fun _ ↦ rfl)

open scoped Matrix.Norms.Frobenius in
private lemma sum_cov_quad_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (C : Matrix m n ℝ) :
    (∑ i : m, ∑ j : n, 4 * (A i i * B j j + C i j * C i j + C i j * C i j)) =
      4 * A.trace * B.trace + 8 * ‖C‖ ^ 2 := by
  have htr : A.trace * B.trace = ∑ i : m, ∑ j : n, A i i * B j j := by
    simp [Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum]
  have hf : ‖C‖ ^ 2 = ∑ i : m, ∑ j : n, C i j * C i j := by
    rw [frobenius_norm_sq_eq_sum_sq]; simp_rw [sq]
  calc (∑ i : m, ∑ j : n, 4 * (A i i * B j j + C i j * C i j + C i j * C i j))
      = ∑ i : m, ∑ j : n, (4 * (A i i * B j j) + 8 * (C i j * C i j)) := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 4 * (∑ i : m, ∑ j : n, A i i * B j j) + 8 * (∑ i : m, ∑ j : n, C i j * C i j) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 4 * A.trace * B.trace + 8 * ‖C‖ ^ 2 := by rw [← htr, ← hf]; ring

open scoped Matrix.Norms.Frobenius in
/-- Exact fourth-moment covariance formula for the distance-GW squared distortion of **any**
joint Gaussian measure `γ` on `EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)`. -/
theorem gaussian_gw_distortion_eq_of_isGaussian {p q : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) [IsGaussian γ] :
    ∫ r : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
      (‖r.1.1 - r.2.1‖ ^ 2 - ‖r.1.2 - r.2.2‖ ^ 2) ^ 2 ∂(γ.prod γ) =
      4 * ((covMatrix (γ.map Prod.fst)).trace - (covMatrix (γ.map Prod.snd)).trace) ^ 2 +
        8 * ‖covMatrix (γ.map Prod.fst)‖ ^ 2 +
        8 * ‖covMatrix (γ.map Prod.snd)‖ ^ 2 -
        16 * ‖crossCovMatrix γ Prod.fst Prod.snd‖ ^ 2 := by
  let D : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →L[ℝ]
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) :=
    ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _
  let δ := (γ.prod γ).map D
  have _ : IsGaussian δ := inferInstance
  let π₁ : Fin p → StrongDual ℝ (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
    fun i ↦ (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let π₂ : Fin q → StrongDual ℝ (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
    fun j ↦ (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
  set S := covMatrix (γ.map Prod.fst); set Λ := covMatrix (γ.map Prod.snd)
  set C := crossCovMatrix γ Prod.fst Prod.snd
  have hc₁ (i k : Fin p) : covarianceBilinDual γ (π₁ i) (π₁ k) = S i k := by
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    change cov[fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ z.1 i,
      fun z ↦ z.1 k; γ] = S i k
    rw [show S i k = cov[fun x : EuclideanSpace ℝ (Fin p) ↦ x i,
      fun x ↦ x k; γ.map Prod.fst] from covMatrix_apply _ i k]
    exact (covariance_map (X := fun x : EuclideanSpace ℝ (Fin p) ↦ x i)
      (Y := fun x : EuclideanSpace ℝ (Fin p) ↦ x k)
      (by fun_prop) (by fun_prop) measurable_fst.aemeasurable).symm
  have hc₂ (j l : Fin q) : covarianceBilinDual γ (π₂ j) (π₂ l) = Λ j l := by
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    change cov[fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ z.2 j,
      fun z ↦ z.2 l; γ] = Λ j l
    rw [show Λ j l = cov[fun y : EuclideanSpace ℝ (Fin q) ↦ y j,
      fun y ↦ y l; γ.map Prod.snd] from covMatrix_apply _ j l]
    exact (covariance_map (X := fun y : EuclideanSpace ℝ (Fin q) ↦ y j)
      (Y := fun y : EuclideanSpace ℝ (Fin q) ↦ y l)
      (by fun_prop) (by fun_prop) measurable_snd.aemeasurable).symm
  have hc₁₂ (i : Fin p) (j : Fin q) : covarianceBilinDual γ (π₁ i) (π₂ j) = C i j := by
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]; rfl
  have hmap : ∫ r : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) × _,
        (‖r.1.1 - r.2.1‖ ^ 2 - ‖r.1.2 - r.2.2‖ ^ 2) ^ 2 ∂(γ.prod γ) =
      ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
        (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) ^ 2 ∂δ := by
    rw [integral_map D.continuous.aemeasurable (by fun_prop)]; rfl
  have hI₁ : Integrable (fun z ↦ ∑ a : Fin p × Fin p, π₁ a.1 z * π₁ a.1 z * π₁ a.2 z * π₁ a.2 z)
      δ := integrable_finsetSum _ fun _ _ ↦ integrable_mul_mul_mul_dual δ _ _ _ _
  have hI₂ : Integrable (fun z ↦ ∑ b : Fin q × Fin q, π₂ b.1 z * π₂ b.1 z * π₂ b.2 z * π₂ b.2 z)
      δ := integrable_finsetSum _ fun _ _ ↦ integrable_mul_mul_mul_dual δ _ _ _ _
  have hI₁₂ : Integrable
      (fun z ↦ 2 * ∑ c : Fin p × Fin q, π₁ c.1 z * π₁ c.1 z * π₂ c.2 z * π₂ c.2 z) δ :=
    (integrable_finsetSum _ fun _ _ ↦ integrable_mul_mul_mul_dual δ _ _ _ _).const_mul 2
  have hI_add : Integrable (fun z ↦
      (∑ a : Fin p × Fin p, π₁ a.1 z * π₁ a.1 z * π₁ a.2 z * π₁ a.2 z) +
      (∑ b : Fin q × Fin q, π₂ b.1 z * π₂ b.1 z * π₂ b.2 z * π₂ b.2 z)) δ := hI₁.add hI₂
  dsimp only [π₁, π₂] at hI₁ hI₂ hI₁₂ hI_add
  rw [hmap]
  simp_rw [distSq_diff_sq_expand]
  rw [integral_sub hI_add hI₁₂, integral_add hI₁ hI₂, integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ integrable_mul_mul_mul_dual δ _ _ _ _,
    integral_finsetSum _ fun _ _ ↦ integrable_mul_mul_mul_dual δ _ _ _ _,
    integral_finsetSum _ fun _ _ ↦ integrable_mul_mul_mul_dual δ _ _ _ _]
  change (∑ a : Fin p × Fin p, ∫ z, π₁ a.1 z * π₁ a.1 z * π₁ a.2 z * π₁ a.2 z ∂δ) +
      (∑ b : Fin q × Fin q, ∫ z, π₂ b.1 z * π₂ b.1 z * π₂ b.2 z * π₂ b.2 z ∂δ) -
      2 * ∑ c : Fin p × Fin q, ∫ z, π₁ c.1 z * π₁ c.1 z * π₂ c.2 z * π₂ c.2 z ∂δ = _
  dsimp only [δ, D]
  simp_rw [integral_mul_mul_mul_diff_gaussian, hc₁, hc₂, hc₁₂, Fintype.sum_prod_type]
  rw [sum_cov_quad_eq S S S, sum_cov_quad_eq Λ Λ Λ, sum_cov_quad_eq S Λ C]
  ring

open scoped Matrix.Norms.Frobenius in
private lemma gromovWassersteinDistortion_distSq_sq_eq_of_isGaussian {p q : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) [IsGaussian γ] :
    gromovWassersteinDistortion 2 (distSqKernel p) (distSqKernel q) γ ^ (2 : ℝ) =
      ENNReal.ofReal
        (4 * ((covMatrix (γ.map Prod.fst)).trace - (covMatrix (γ.map Prod.snd)).trace) ^ 2 +
          8 * ‖covMatrix (γ.map Prod.fst)‖ ^ 2 +
          8 * ‖covMatrix (γ.map Prod.snd)‖ ^ 2 -
          16 * ‖crossCovMatrix γ Prod.fst Prod.snd‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)
  rw [← gaussian_gw_distortion_eq_of_isGaussian γ, gromovWassersteinDistortion_def,
    show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    eLpNorm_rpow_eq_lintegral (by norm_num) (by norm_num) (by unfold distSqKernel; fun_prop)]
  have hof : ∫⁻ r : E × E, edist (distSqKernel p (r.1.1, r.2.1))
      (distSqKernel q (r.1.2, r.2.2)) ^ (2 : ℝ≥0∞).toReal ∂(γ.prod γ) =
      ∫⁻ r : E × E, ENNReal.ofReal ((‖r.1.1 - r.2.1‖ ^ 2 - ‖r.1.2 - r.2.2‖ ^ 2) ^ 2)
        ∂(γ.prod γ) := by
    refine lintegral_congr fun r ↦ ?_
    simp only [ENNReal.toReal_ofNat, distSqKernel_apply, edist_dist, Real.dist_eq,
      ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hof, ← ofReal_integral_eq_lintegral_ofReal (integrable_distSq_diff_sq_of_isGaussian γ)
    (.of_forall fun _ ↦ sq_nonneg _)]

open scoped Matrix.Norms.Frobenius in
/-- Exact fourth-moment covariance formula for a joint multivariate Gaussian with block covariance
`Γ = Matrix.fromBlocks S C Cᵀ Λ` (`Γ.PosSemidef`). -/
theorem gaussian_gw_distortion_eq_covariance_formula {p q : ℕ}
    (m₁ : EuclideanSpace ℝ (Fin p)) (m₂ : EuclideanSpace ℝ (Fin q))
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {C : Matrix (Fin p) (Fin q) ℝ}
    (hΓ : (Matrix.fromBlocks S C Cᵀ Λ).PosSemidef) :
    let γ := (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m₁, m₂))
      (Matrix.fromBlocks S C Cᵀ Λ)).map EuclideanSpace.sumEquivProd
    IsCoupling γ (multivariateGaussian m₁ S) (multivariateGaussian m₂ Λ) ∧
      IsGaussian γ ∧
      ∫ r : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
          (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
        (‖r.1.1 - r.2.1‖ ^ 2 - ‖r.1.2 - r.2.2‖ ^ 2) ^ 2 ∂(γ.prod γ) =
        4 * (S.trace - Λ.trace) ^ 2 + 8 * ‖S‖ ^ 2 + 8 * ‖Λ‖ ^ 2 - 16 * ‖C‖ ^ 2 := by
  intro γ
  let m := EuclideanSpace.sumEquivProd.symm (m₁, m₂)
  let Γ := Matrix.fromBlocks S C Cᵀ Λ
  have hS : S.PosSemidef := by convert hΓ.submatrix Sum.inl using 1; ext i j; simp
  have hΛ : Λ.PosSemidef := by convert hΓ.submatrix Sum.inr using 1; ext i j; simp
  have hc : IsCoupling γ (multivariateGaussian m₁ S) (multivariateGaussian m₂ Λ) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, show γ = (multivariateGaussian m Γ).map EuclideanSpace.sumEquivProd from rfl,
        Measure.map_map (by fun_prop) (by fun_prop)]
      change (multivariateGaussian m Γ).map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inl i)) = _
      rw [TauCeti.Probability.map_comp_multivariateGaussian m hΓ Sum.inl]
      congr 1
    · rw [Measure.snd, show γ = (multivariateGaussian m Γ).map EuclideanSpace.sumEquivProd from rfl,
        Measure.map_map (by fun_prop) (by fun_prop)]
      change (multivariateGaussian m Γ).map (fun x ↦ WithLp.toLp 2 fun j ↦ x (Sum.inr j)) = _
      rw [TauCeti.Probability.map_comp_multivariateGaussian m hΓ Sum.inr]
      congr 1
  have hG : IsGaussian γ := by
    change IsGaussian ((multivariateGaussian m Γ).map
      (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (Fin p ⊕ Fin q) →
        EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    infer_instance
  have hcov₁ : covMatrix (γ.map Prod.fst) = S := by
    rw [← Measure.fst, hc.fst_eq, TauCeti.Probability.covMatrix_multivariateGaussian m₁ hS]
  have hcov₂ : covMatrix (γ.map Prod.snd) = Λ := by
    rw [← Measure.snd, hc.snd_eq, TauCeti.Probability.covMatrix_multivariateGaussian m₂ hΛ]
  have hcross : crossCovMatrix γ Prod.fst Prod.snd = C := by
    ext i j
    rw [crossCovMatrix_apply,
      show γ = (multivariateGaussian m Γ).map EuclideanSpace.sumEquivProd from rfl,
      covariance_map (by fun_prop) (by fun_prop)
        EuclideanSpace.sumEquivProd.continuous.aemeasurable]
    exact covariance_eval_multivariateGaussian (μ := m) hΓ (Sum.inl i) (Sum.inr j)
  refine ⟨hc, hG, ?_⟩
  simpa only [hcov₁, hcov₂, hcross] using gaussian_gw_distortion_eq_of_isGaussian γ

private lemma inner_diff_sq_expand {p q : ℕ}
    (r : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :
    (⟪r.1.1, r.2.1⟫_ℝ - ⟪r.1.2, r.2.2⟫_ℝ) ^ 2 =
      (∑ a : Fin p × Fin p, (r.1.1 a.1 * r.1.1 a.2) * (r.2.1 a.1 * r.2.1 a.2) +
        ∑ b : Fin q × Fin q, (r.1.2 b.1 * r.1.2 b.2) * (r.2.2 b.1 * r.2.2 b.2)) -
      2 * ∑ c : Fin p × Fin q, (r.1.1 c.1 * r.1.2 c.2) * (r.2.1 c.1 * r.2.2 c.2) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsub (x y : ℝ) : (x - y) ^ 2 = x * x + y * y - 2 * (x * y) := by ring
  rw [hsub, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · congr 1; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma memLp_fst_coord {p q : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} {ν : Measure (EuclideanSpace ℝ (Fin q))}
    {γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    (hγ : IsCoupling γ μ ν) (hμ : MemLp id 2 μ) (i : Fin p) :
    MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ z.1 i) 2 γ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
      (hμ.comp_measurePreserving hγ.measurePreserving_fst)

private lemma memLp_snd_coord {p q : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} {ν : Measure (EuclideanSpace ℝ (Fin q))}
    {γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    (hγ : IsCoupling γ μ ν) (hν : MemLp id 2 ν) (j : Fin q) :
    MemLp (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ z.2 j) 2 γ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp'
      (hν.comp_measurePreserving hγ.measurePreserving_snd)

private lemma integral_prod_mul_sq {E : Type*} [MeasurableSpace E] (γ : Measure E) [SFinite γ]
    (f : E → ℝ) : ∫ r : E × E, f r.1 * f r.2 ∂(γ.prod γ) = (∫ z, f z ∂γ) ^ 2 :=
  (integral_prod_mul f f).trans (sq _).symm

private lemma integrable_inner_diff_sq_of_isCoupling {p q : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} {ν : Measure (EuclideanSpace ℝ (Fin q))}
    [IsProbabilityMeasure μ]
    {γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    (hγ : IsCoupling γ μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    Integrable (fun r : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
      (⟪r.1.1, r.2.1⟫_ℝ - ⟪r.1.2, r.2.2⟫_ℝ) ^ 2) (γ.prod γ) := by
  have _ := isProb_of_isCoupling hγ
  have hfc := memLp_fst_coord hγ hμ
  have hsc := memLp_snd_coord hγ hν
  simp_rw [inner_diff_sq_expand]
  exact ((integrable_finsetSum _ fun a _ ↦
      ((hfc a.1).integrable_mul (hfc a.2)).mul_prod ((hfc a.1).integrable_mul (hfc a.2))).add
    (integrable_finsetSum _ fun b _ ↦
      ((hsc b.1).integrable_mul (hsc b.2)).mul_prod ((hsc b.1).integrable_mul (hsc b.2)))).sub
    ((integrable_finsetSum _ fun c _ ↦
      ((hfc c.1).integrable_mul (hsc c.2)).mul_prod
        ((hfc c.1).integrable_mul (hsc c.2))).const_mul 2)

open scoped Matrix.Norms.Frobenius in
/-- Exact second-moment identity for the inner-product GW distortion of an arbitrary coupling `γ`
of finite-second-moment probability measures. -/
theorem innerGW_distortion_eq_of_isCoupling {p q : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} {ν : Measure (EuclideanSpace ℝ (Fin q))}
    [IsProbabilityMeasure μ]
    {γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    (hγ : IsCoupling γ μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ∫ r : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
      (⟪r.1.1, r.2.1⟫_ℝ - ⟪r.1.2, r.2.2⟫_ℝ) ^ 2 ∂(γ.prod γ) =
      ‖secondMomentMatrix γ Prod.fst‖ ^ 2 + ‖secondMomentMatrix γ Prod.snd‖ ^ 2 -
        2 * ‖crossSecondMomentMatrix γ Prod.fst Prod.snd‖ ^ 2 := by
  have _ := isProb_of_isCoupling hγ
  let E := EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)
  have hfc := memLp_fst_coord hγ hμ
  have hsc := memLp_snd_coord hγ hν
  have hf (a : Fin p × Fin p) : Integrable (fun z : E ↦ z.1 a.1 * z.1 a.2) γ :=
    (hfc a.1).integrable_mul (hfc a.2)
  have hs (b : Fin q × Fin q) : Integrable (fun z : E ↦ z.2 b.1 * z.2 b.2) γ :=
    (hsc b.1).integrable_mul (hsc b.2)
  have hc (c : Fin p × Fin q) : Integrable (fun z : E ↦ z.1 c.1 * z.2 c.2) γ :=
    (hfc c.1).integrable_mul (hsc c.2)
  have hI₁ : Integrable (fun r : E × E ↦
      ∑ a : Fin p × Fin p, (r.1.1 a.1 * r.1.1 a.2) * (r.2.1 a.1 * r.2.1 a.2)) (γ.prod γ) :=
    integrable_finsetSum _ fun a _ ↦ (hf a).mul_prod (hf a)
  have hI₂ : Integrable (fun r : E × E ↦
      ∑ b : Fin q × Fin q, (r.1.2 b.1 * r.1.2 b.2) * (r.2.2 b.1 * r.2.2 b.2)) (γ.prod γ) :=
    integrable_finsetSum _ fun b _ ↦ (hs b).mul_prod (hs b)
  have hI₁₂ : Integrable (fun r : E × E ↦
      2 * ∑ c : Fin p × Fin q, (r.1.1 c.1 * r.1.2 c.2) * (r.2.1 c.1 * r.2.2 c.2)) (γ.prod γ) :=
    (integrable_finsetSum _ fun c _ ↦ (hc c).mul_prod (hc c)).const_mul 2
  have hI_add : Integrable (fun r : E × E ↦
      (∑ a : Fin p × Fin p, (r.1.1 a.1 * r.1.1 a.2) * (r.2.1 a.1 * r.2.1 a.2)) +
      (∑ b : Fin q × Fin q, (r.1.2 b.1 * r.1.2 b.2) * (r.2.2 b.1 * r.2.2 b.2))) (γ.prod γ) :=
    hI₁.add hI₂
  simp_rw [inner_diff_sq_expand]
  rw [integral_sub hI_add hI₁₂, integral_add hI₁ hI₂, integral_const_mul,
    integral_finsetSum _ fun a _ ↦ (hf a).mul_prod (hf a),
    integral_finsetSum _ fun b _ ↦ (hs b).mul_prod (hs b),
    integral_finsetSum _ fun c _ ↦ (hc c).mul_prod (hc c)]
  have hpm₁ (i k : Fin p) :
      ∫ r : E × E, r.1.1 i * r.1.1 k * (r.2.1 i * r.2.1 k) ∂(γ.prod γ) =
        (∫ z, z.1 i * z.1 k ∂γ) ^ 2 :=
    integral_prod_mul_sq γ fun z : E ↦ z.1 i * z.1 k
  have hpm₂ (j l : Fin q) :
      ∫ r : E × E, r.1.2 j * r.1.2 l * (r.2.2 j * r.2.2 l) ∂(γ.prod γ) =
        (∫ z, z.2 j * z.2 l ∂γ) ^ 2 :=
    integral_prod_mul_sq γ fun z : E ↦ z.2 j * z.2 l
  have hpm₁₂ (i : Fin p) (j : Fin q) :
      ∫ r : E × E, r.1.1 i * r.1.2 j * (r.2.1 i * r.2.2 j) ∂(γ.prod γ) =
        (∫ z, z.1 i * z.2 j ∂γ) ^ 2 :=
    integral_prod_mul_sq γ fun z : E ↦ z.1 i * z.2 j
  simp_rw [hpm₁, hpm₂, hpm₁₂, Fintype.sum_prod_type]
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp only [secondMomentMatrix_apply, crossSecondMomentMatrix_apply]

open scoped Matrix.Norms.Frobenius in
/-- Exact covariance formula for the inner-product GW distortion of any coupling `γ` of centered
finite-second-moment probability measures. -/
theorem centered_innerGW_distortion_eq_of_isCoupling {p q : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} {ν : Measure (EuclideanSpace ℝ (Fin q))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    (hγ : IsCoupling γ μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (hmμ : ∫ x, x ∂μ = 0) (hmν : ∫ y, y ∂ν = 0) :
    ∫ r : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
      (⟪r.1.1, r.2.1⟫_ℝ - ⟪r.1.2, r.2.2⟫_ℝ) ^ 2 ∂(γ.prod γ) =
      ‖covMatrix μ‖ ^ 2 + ‖covMatrix ν‖ ^ 2 - 2 * ‖crossCovMatrix γ Prod.fst Prod.snd‖ ^ 2 := by
  have h1 : secondMomentMatrix γ Prod.fst = covMatrix μ := by
    simpa only [hmμ, sub_zero] using secondMoment_centered_fst hγ hμ
  have h2 : secondMomentMatrix γ Prod.snd = covMatrix ν := by
    simpa only [hmν, sub_zero] using secondMoment_centered_snd hγ hν
  have h3 : crossSecondMomentMatrix γ Prod.fst Prod.snd = crossCovMatrix γ Prod.fst Prod.snd := by
    simpa only [hmμ, hmν, sub_zero] using crossSecondMoment_centered_eq_crossCov hγ hμ hν
  rw [innerGW_distortion_eq_of_isCoupling hγ hμ hν, h1, h2, h3]

open scoped Matrix.Norms.Frobenius in
private lemma gromovWassersteinDistortion_inner_sq_eq_of_isCoupling {p q : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} {ν : Measure (EuclideanSpace ℝ (Fin q))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {γ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}
    (hγ : IsCoupling γ μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (hmμ : ∫ x, x ∂μ = 0) (hmν : ∫ y, y ∂ν = 0) :
    gromovWassersteinDistortion 2 (innerKernel p) (innerKernel q) γ ^ (2 : ℝ) =
      ENNReal.ofReal
        (‖covMatrix μ‖ ^ 2 + ‖covMatrix ν‖ ^ 2 -
          2 * ‖crossCovMatrix γ Prod.fst Prod.snd‖ ^ 2) := by
  have _ := isProb_of_isCoupling hγ
  let E := EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)
  rw [← centered_innerGW_distortion_eq_of_isCoupling hγ hμ hν hmμ hmν,
    gromovWassersteinDistortion_def, show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    eLpNorm_rpow_eq_lintegral (by norm_num) (by norm_num) (by unfold innerKernel; fun_prop)]
  have hof : ∫⁻ r : E × E, edist (innerKernel p (r.1.1, r.2.1))
      (innerKernel q (r.1.2, r.2.2)) ^ (2 : ℝ≥0∞).toReal ∂(γ.prod γ) =
      ∫⁻ r : E × E, ENNReal.ofReal ((⟪r.1.1, r.2.1⟫_ℝ - ⟪r.1.2, r.2.2⟫_ℝ) ^ 2) ∂(γ.prod γ) := by
    refine lintegral_congr fun r ↦ ?_
    simp only [ENNReal.toReal_ofNat, innerKernel_apply, edist_dist, Real.dist_eq,
      ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hof, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_inner_diff_sq_of_isCoupling hγ hμ hν) (.of_forall fun _ ↦ sq_nonneg _)]

end CovarianceFormulas

/-! ### 3. Abel Summation Contraction Bound for Cross-Covariance Frobenius Norm -/

section FrobeniusContractionBound

private lemma l2_opNorm_col_sum_sq_le_one {p q : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ)
    (hQ : @Norm.norm (Matrix (Fin p) (Fin q) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm Q ≤ 1)
    (j : Fin q) : ∑ i : Fin p, Q i j ^ 2 ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  let ej : EuclideanSpace ℝ (Fin q) := EuclideanSpace.single j (1 : ℝ)
  have hej : ‖ej‖ = 1 := by simp [ej]
  have hv : ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (Q *ᵥ ej)‖ ^ 2 = ∑ i : Fin p, Q i j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ((EuclideanSpace.equiv (Fin p) ℝ).symm (Q *ᵥ ej)) i = Q i j := by
      simp [ej, Matrix.mulVec_single]
    rw [hi, Real.norm_eq_abs, sq_abs]
  have hle : ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (Q *ᵥ ej)‖ ≤ 1 := by
    calc _ ≤ ‖Q‖ * ‖ej‖ := Q.l2_opNorm_mulVec ej
      _ ≤ 1 * 1 := by rw [hej]; exact mul_le_mul_of_nonneg_right hQ zero_le_one
      _ = 1 := one_mul 1
  nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin p) ℝ).symm (Q *ᵥ ej))]

private lemma l2_opNorm_row_sum_sq_le_one {p q : ℕ} (Q : Matrix (Fin p) (Fin q) ℝ)
    (hQ : @Norm.norm (Matrix (Fin p) (Fin q) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm Q ≤ 1)
    (i : Fin p) : ∑ j : Fin q, Q i j ^ 2 ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  have hQt : ‖Qᵀ‖ ≤ 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose Q).le.trans hQ
  simpa only [Matrix.transpose_apply] using l2_opNorm_col_sum_sq_le_one Qᵀ hQt i

private lemma contraction_factors_of_posSemidef_diag {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {Ctilde : Matrix (Fin p) (Fin q) ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hPSD : (Matrix.fromBlocks (Matrix.diagonal α) Ctilde Ctildeᵀ (Matrix.diagonal β)).PosSemidef) :
    ∃ Q : Matrix (Fin p) (Fin q) ℝ,
      (∀ i, ∑ j : Fin q, Q i j ^ 2 ≤ 1) ∧
      (∀ j, ∑ i : Fin p, Q i j ^ 2 ≤ 1) ∧
      ∀ i j, Ctilde i j ^ 2 = α i * β j * Q i j ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun i ↦ √(α i)
  let M : Matrix (Fin q) (Fin q) ℝ := Matrix.diagonal fun j ↦ √(β j)
  have hLLt : L * Lᵀ = Matrix.diagonal α := by
    simp only [L, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i k; by_cases hik : i = k
    · subst hik; simp [Real.mul_self_sqrt (hα i)]
    · simp [hik]
  have hMMt : M * Mᵀ = Matrix.diagonal β := by
    simp only [M, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext j l; by_cases hjl : j = l
    · subst hjl; simp [Real.mul_self_sqrt (hβ j)]
    · simp [hjl]
  have hPSD' : (Matrix.fromBlocks (L * Lᵀ) Ctilde Ctildeᵀ (M * Mᵀ)).PosSemidef := by
    rwa [hLLt, hMMt]
  obtain ⟨Q, hQ, hC⟩ := exists_contraction_of_posSemidef_fromBlocks L M hPSD'
  refine ⟨Q, l2_opNorm_row_sum_sq_le_one Q hQ, l2_opNorm_col_sum_sq_le_one Q hQ, fun i j ↦ ?_⟩
  have hij : Ctilde i j = √(α i) * Q i j * √(β j) := by
    have h := congrFun (congrFun hC i) j
    simpa [L, M, Matrix.mul_apply, Matrix.diagonal_apply] using h
  rw [hij, mul_pow, mul_pow, Real.sq_sqrt (hα i), Real.sq_sqrt (hβ j)]; ring

private noncomputable def finDiff {n : ℕ} (α : Fin n → ℝ) (r : Fin n) : ℝ :=
  if h : r.1 + 1 < n then α r - α ⟨r.1 + 1, h⟩ else α r

private lemma finDiff_nonneg {n : ℕ} {α : Fin n → ℝ} (hanti : Antitone α)
    (hnn : ∀ i, 0 ≤ α i) (r : Fin n) : 0 ≤ finDiff α r := by
  dsimp only [finDiff]; split_ifs with h
  · exact sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ r.1)))
  · exact hnn r

private lemma sum_Ici_finDiff {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    ∑ r ∈ Finset.Ici i, finDiff α r = α i := by
  have aux : ∀ d (i : Fin n), n - 1 - i.1 = d → ∑ r ∈ Finset.Ici i, finDiff α r = α i := by
    intro d; induction d with
    | zero =>
      intro i hd
      have hlast : ¬(i.1 + 1 < n) := by omega
      have hIci : Finset.Ici i = {i} := by
        ext r; simp only [Finset.mem_Ici, Finset.mem_singleton]
        exact ⟨fun hir ↦ Fin.ext (by omega), fun hir ↦ hir ▸ le_rfl⟩
      rw [hIci, Finset.sum_singleton]; simp [finDiff, hlast]
    | succ d ih =>
      intro i hd
      have hlt : i.1 + 1 < n := by omega
      let i' : Fin n := ⟨i.1 + 1, hlt⟩
      have hsub : Finset.Ici i = insert i (Finset.Ici i') := by
        ext r; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, i']; omega
      have hnot : i ∉ Finset.Ici i' := by simp [Finset.mem_Ici, Fin.le_def, i']
      rw [hsub, Finset.sum_insert hnot, ih i' (by dsimp [i']; omega)]
      simp [finDiff, hlt, i']
  exact aux (n - 1 - i.1) i rfl

private lemma abel_sum_eq {p q : ℕ} (α : Fin p → ℝ) (β : Fin q → ℝ) (u : Fin p → Fin q → ℝ) :
    ∑ i : Fin p, ∑ j : Fin q, α i * β j * u i j =
      ∑ r : Fin p, ∑ s : Fin q, finDiff α r * finDiff β s *
        ∑ i ∈ Finset.Iic r, ∑ j ∈ Finset.Iic s, u i j := by
  have hα (i : Fin p) : α i = ∑ r : Fin p, if i ≤ r then finDiff α r else 0 := by
    rw [← sum_Ici_finDiff α i,
      show Finset.Ici i = Finset.univ.filter (fun r ↦ i ≤ r) by ext; simp, Finset.sum_filter]
  have hβ (j : Fin q) : β j = ∑ s : Fin q, if j ≤ s then finDiff β s else 0 := by
    rw [← sum_Ici_finDiff β j,
      show Finset.Ici j = Finset.univ.filter (fun s ↦ j ≤ s) by ext; simp, Finset.sum_filter]
  calc
    ∑ i : Fin p, ∑ j : Fin q, α i * β j * u i j
        = ∑ i : Fin p, ∑ j : Fin q, ∑ r : Fin p, ∑ s : Fin q,
            if i ≤ r ∧ j ≤ s then finDiff α r * finDiff β s * u i j else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs => rw [hα i, hβ j]
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hir : i ≤ r <;> by_cases hjs : j ≤ s <;> simp [hir, hjs]
    _ = ∑ r : Fin p, ∑ s : Fin q, ∑ i : Fin p, ∑ j : Fin q,
          if i ≤ r ∧ j ≤ s then finDiff α r * finDiff β s * u i j else 0 := by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    _ = ∑ r : Fin p, ∑ s : Fin q, finDiff α r * finDiff β s *
          ∑ i ∈ Finset.Iic r, ∑ j ∈ Finset.Iic s, u i j := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        have hIic_r : Finset.Iic r = Finset.univ.filter (fun i ↦ i ≤ r) := by ext; simp
        have hIic_s : Finset.Iic s = Finset.univ.filter (fun j ↦ j ≤ s) := by ext; simp
        rw [hIic_r, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hir : i ≤ r
        · simp only [hir, true_and, ↓reduceIte, hIic_s, Finset.sum_filter, mul_assoc]
        · simp only [hir, false_and, ↓reduceIte, Finset.sum_const_zero]

private lemma abel_sum_contraction_le {p q : ℕ} (hqp : q ≤ p)
    {α : Fin p → ℝ} {β : Fin q → ℝ} {w : Fin p → Fin q → ℝ}
    (hα_anti : Antitone α) (hβ_anti : Antitone β) (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ j, 0 ≤ β j)
    (hw_nn : ∀ i j, 0 ≤ w i j) (hw_row : ∀ i, ∑ j : Fin q, w i j ≤ 1)
    (hw_col : ∀ j, ∑ i : Fin p, w i j ≤ 1) :
    ∑ i : Fin p, ∑ j : Fin q, α i * β j * w i j ≤
      ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j := by
  let u₀ : Fin p → Fin q → ℝ := fun i j ↦ if i.1 = j.1 then 1 else 0
  have hu₀ : ∑ i : Fin p, ∑ j : Fin q, α i * β j * u₀ i j =
      ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let i₀ : Fin p := ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩
    rw [Finset.sum_eq_single i₀]
    · simp [u₀, i₀]
    · intro i _ hi; have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h); simp [u₀, hne]
    · intro h0; exact absurd (Finset.mem_univ i₀) h0
  have hRHS_eq (r : Fin p) (s : Fin q) :
      ∑ i ∈ Finset.Iic r, ∑ j ∈ Finset.Iic s, u₀ i j = ((min (r.1 + 1) (s.1 + 1) : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    let m : Fin q := ⟨min r.1 s.1, lt_of_le_of_lt (min_le_right _ _) s.2⟩
    have hsplit (j : Fin q) (hj : j ∈ Finset.Iic s) :
        ∑ i ∈ Finset.Iic r, u₀ i j = if j ≤ m then 1 else 0 := by
      have hj_le : j.1 ≤ s.1 := Fin.val_fin_le.mpr (Finset.mem_Iic.mp hj)
      by_cases hjm : j ≤ m
      · have hjr : j.1 ≤ r.1 := le_trans (Fin.val_fin_le.mpr hjm) (min_le_left _ _)
        let i₀ : Fin p := ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩
        simp only [hjm, ↓reduceIte]
        rw [Finset.sum_eq_single i₀]
        · simp [u₀, i₀]
        · intro i _ hi; simp [u₀, show i.1 ≠ j.1 from fun h ↦ hi (Fin.ext h)]
        · intro h0; exact absurd (Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr hjr)) h0
      · have hjr : ¬(j.1 ≤ r.1) := fun h ↦ hjm (Fin.mk_le_mk.mpr (le_min h hj_le))
        simp only [hjm, ↓reduceIte]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hir : i.1 ≤ r.1 := Fin.val_fin_le.mpr (Finset.mem_Iic.mp hi)
        have hne : i.1 ≠ j.1 := fun h ↦ hjr (h ▸ hir)
        simp [u₀, hne]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter]
    have hf : (Finset.Iic s).filter (· ≤ m) = Finset.Iic m := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨Fin.mk_le_mk.mpr ((Fin.val_fin_le.mpr h).trans (min_le_right _ _)), h⟩⟩
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_Iic]
    congr 1; dsimp [m]; omega
  rw [abel_sum_eq α β w, ← hu₀, abel_sum_eq α β u₀]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
  rw [hRHS_eq r s]
  have hS_row : ∑ i ∈ Finset.Iic r, ∑ j ∈ Finset.Iic s, w i j ≤ (r.1 + 1 : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hw_nn i j).trans
      (hw_row i)).trans (by simp [Fin.card_Iic])
  have hS_col : ∑ i ∈ Finset.Iic r, ∑ j ∈ Finset.Iic s, w i j ≤ (s.1 + 1 : ℝ) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun j _ ↦ (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hw_nn i j).trans
      (hw_col j)).trans (by simp [Fin.card_Iic])
  have hS_min : ∑ i ∈ Finset.Iic r, ∑ j ∈ Finset.Iic s, w i j ≤
      ((min (r.1 + 1) (s.1 + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_min, Nat.cast_add, Nat.cast_add, Nat.cast_one]; exact le_min hS_row hS_col
  exact mul_le_mul_of_nonneg_left hS_min
    (mul_nonneg (finDiff_nonneg hα_anti hα_nn r) (finDiff_nonneg hβ_anti hβ_nn s))

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius contraction upper bound**: if `fromBlocks S C Cᵀ Λ` is positive semidefinite
with orthogonal spectral decompositions `S = Pμ diag(α) Pμᵀ` and `Λ = Pν diag(β) Pνᵀ` where `α`
and `β` are nonnegative and antitone (`q ≤ p`), then `‖C‖_F² ≤ ∑ j, α_j β_j`. -/
theorem frobenius_norm_sq_crossCov_le {p q : ℕ} (hqp : q ≤ p)
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {C : Matrix (Fin p) (Fin q) ℝ}
    {Pμ : Matrix (Fin p) (Fin p) ℝ} {Pν : Matrix (Fin q) (Fin q) ℝ}
    {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hS : S = Pμ * Matrix.diagonal α * Pμᵀ) (hΛ : Λ = Pν * Matrix.diagonal β * Pνᵀ)
    (hPμ : Pμᵀ * Pμ = 1) (hPν : Pνᵀ * Pν = 1)
    (hα_anti : Antitone α) (hβ_anti : Antitone β)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ j, 0 ≤ β j)
    (hΓ : (Matrix.fromBlocks S C Cᵀ Λ).PosSemidef) :
    ‖C‖ ^ 2 ≤ ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j := by
  have hPμ' : Pμ * Pμᵀ = 1 := mul_eq_one_comm.mp hPμ
  have hPν' : Pν * Pνᵀ = 1 := mul_eq_one_comm.mp hPν
  let Ctilde : Matrix (Fin p) (Fin q) ℝ := Pμᵀ * C * Pν
  let U : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks Pμ 0 0 Pν
  have hU_mul : Uᵀ * Matrix.fromBlocks S C Cᵀ Λ * U =
      Matrix.fromBlocks (Matrix.diagonal α) Ctilde Ctildeᵀ (Matrix.diagonal β) := by
    have hUt : Uᵀ = Matrix.fromBlocks Pμᵀ 0 0 Pνᵀ := by simp [U, Matrix.fromBlocks_transpose]
    rw [hUt, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have h11 : Pμᵀ * S * Pμ = Matrix.diagonal α := by
      rw [hS]; calc Pμᵀ * (Pμ * Matrix.diagonal α * Pμᵀ) * Pμ
          = (Pμᵀ * Pμ) * Matrix.diagonal α * (Pμᵀ * Pμ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal α := by rw [hPμ, Matrix.one_mul, Matrix.mul_one]
    have h22 : Pνᵀ * Λ * Pν = Matrix.diagonal β := by
      rw [hΛ]; calc Pνᵀ * (Pν * Matrix.diagonal β * Pνᵀ) * Pν
          = (Pνᵀ * Pν) * Matrix.diagonal β * (Pνᵀ * Pν) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal β := by rw [hPν, Matrix.one_mul, Matrix.mul_one]
    have h21 : Pνᵀ * Cᵀ * Pμ = Ctildeᵀ := by simp [Ctilde, Matrix.transpose_mul, Matrix.mul_assoc]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]; rw [h11, h22, h21]
  have hPSD_tilde :
      (Matrix.fromBlocks (Matrix.diagonal α) Ctilde Ctildeᵀ (Matrix.diagonal β)).PosSemidef := by
    rw [← hU_mul]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hΓ.mul_mul_conjTranspose_same Uᵀ
  have hnorm_tilde : ‖Ctilde‖ ^ 2 = ‖C‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    calc (Ctildeᵀ * Ctilde).trace
        = (Pνᵀ * Cᵀ * (Pμ * Pμᵀ) * C * Pν).trace := by
          simp [Ctilde, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((Pνᵀ * (Cᵀ * C)) * Pν).trace := by
          rw [hPμ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Pν * (Pνᵀ * (Cᵀ * C))).trace := Matrix.trace_mul_comm (Pνᵀ * (Cᵀ * C)) Pν
      _ = (Cᵀ * C).trace := by simp only [← Matrix.mul_assoc, hPν', Matrix.one_mul]
  obtain ⟨Q, hQ_row, hQ_col, hQ_eq⟩ :=
    contraction_factors_of_posSemidef_diag hα_nn hβ_nn hPSD_tilde
  rw [← hnorm_tilde, frobenius_norm_sq_eq_sum_sq]
  simp_rw [hQ_eq]
  exact abel_sum_contraction_le hqp hα_anti hβ_anti hα_nn hβ_nn
    (fun i j ↦ sq_nonneg (Q i j)) hQ_row hQ_col

end FrobeniusContractionBound

/-! ### 4. Salmona–Delon–Desolneux Monge Map and Optimality Theorems -/

section SalmonaMongeMap

/-- Explicit block matrix `P_ν [Ĩ_q D_ν^{1/2} (D_μ^{(q)})^{-1/2} | 0_{q, p-q}] P_μᵀ`
defining the optimal Gaussian GW Monge map (`\label{monge_map_gw}`, `neurips_2021.tex:323-325`). -/
def salmonaMongeMatrix {p q : ℕ}
    (Pμ : Matrix (Fin p) (Fin p) ℝ) (Pν : Matrix (Fin q) (Fin q) ℝ)
    (α : Fin p → ℝ) (β : Fin q → ℝ) (sgn : Fin q → ℝ) : Matrix (Fin q) (Fin p) ℝ :=
  Pν * (Matrix.of fun (j : Fin q) (i : Fin p) ↦
    if (i : ℕ) = (j : ℕ) then sgn j * √(β j) / √(α i) else 0) * Pμᵀ

lemma salmonaMongeMatrix_def {p q : ℕ}
    (Pμ : Matrix (Fin p) (Fin p) ℝ) (Pν : Matrix (Fin q) (Fin q) ℝ)
    (α : Fin p → ℝ) (β : Fin q → ℝ) (sgn : Fin q → ℝ) :
    salmonaMongeMatrix Pμ Pν α β sgn =
      Pν * (Matrix.of fun (j : Fin q) (i : Fin p) ↦
        if (i : ℕ) = (j : ℕ) then sgn j * √(β j) / √(α i) else 0) * Pμᵀ := by rfl

/-- Optimal affine Monge map `T(x) = m_ν + P_ν A P_μᵀ (x - m_μ)` (`\label{monge_map_gw}`,
`neurips_2021.tex:323`). -/
def salmonaMongeMap {p q : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (Pμ : Matrix (Fin p) (Fin p) ℝ) (Pν : Matrix (Fin q) (Fin q) ℝ)
    (α : Fin p → ℝ) (β : Fin q → ℝ) (sgn : Fin q → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin q) :=
  mν + (salmonaMongeMatrix Pμ Pν α β sgn).toEuclideanLin (x - mμ)

lemma salmonaMongeMap_def {p q : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (Pμ : Matrix (Fin p) (Fin p) ℝ) (Pν : Matrix (Fin q) (Fin q) ℝ)
    (α : Fin p → ℝ) (β : Fin q → ℝ) (sgn : Fin q → ℝ) :
    salmonaMongeMap mμ mν Pμ Pν α β sgn = fun x ↦
      mν + (salmonaMongeMatrix Pμ Pν α β sgn).toEuclideanLin (x - mμ) := by rfl

@[simp]
lemma salmonaMongeMap_apply {p q : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (Pμ : Matrix (Fin p) (Fin p) ℝ) (Pν : Matrix (Fin q) (Fin q) ℝ)
    (α : Fin p → ℝ) (β : Fin q → ℝ) (sgn : Fin q → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    salmonaMongeMap mμ mν Pμ Pν α β sgn x =
      mν + (salmonaMongeMatrix Pμ Pν α β sgn).toEuclideanLin (x - mμ) := by rfl

lemma continuous_salmonaMongeMap {p q : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (Pμ : Matrix (Fin p) (Fin p) ℝ) (Pν : Matrix (Fin q) (Fin q) ℝ)
    (α : Fin p → ℝ) (β : Fin q → ℝ) (sgn : Fin q → ℝ) :
    Continuous (salmonaMongeMap mμ mν Pμ Pν α β sgn) := by
  rw [salmonaMongeMap_def]; fun_prop

lemma measurable_salmonaMongeMap {p q : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (Pμ : Matrix (Fin p) (Fin p) ℝ) (Pν : Matrix (Fin q) (Fin q) ℝ)
    (α : Fin p → ℝ) (β : Fin q → ℝ) (sgn : Fin q → ℝ) :
    Measurable (salmonaMongeMap mμ mν Pμ Pν α β sgn) :=
  (continuous_salmonaMongeMap mμ mν Pμ Pν α β sgn).measurable

private lemma posSemidef_orth_diagonal {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) :
    (P * Matrix.diagonal α * Pᵀ).PosSemidef := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ √(α i)
  have hDDt : D * Dᵀ = Matrix.diagonal α := by
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hα i)]
    · simp [hij]
  rw [← hDDt]
  have hL : P * (D * Dᵀ) * Pᵀ = (P * D) * (P * D)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hL]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (P * D)

/-- Covariance pushforward identity `M S Mᵀ = Λ` for `M = salmonaMongeMatrix`. -/
theorem salmonaMongeMatrix_mul_cov_mul_transpose {p q : ℕ} (hqp : q ≤ p)
    {Pμ : Matrix (Fin p) (Fin p) ℝ} {Pν : Matrix (Fin q) (Fin q) ℝ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {sgn : Fin q → ℝ}
    (hPμ : Pμᵀ * Pμ = 1)
    (hα_pos : ∀ i, 0 < α i) (hβ_nn : ∀ j, 0 ≤ β j) (hsgn : ∀ j, sgn j ^ 2 = 1) :
    salmonaMongeMatrix Pμ Pν α β sgn * (Pμ * Matrix.diagonal α * Pμᵀ) *
        (salmonaMongeMatrix Pμ Pν α β sgn)ᵀ =
      Pν * Matrix.diagonal β * Pνᵀ := by
  let A : Matrix (Fin q) (Fin p) ℝ :=
    Matrix.of fun (j : Fin q) (i : Fin p) ↦ if (i : ℕ) = (j : ℕ) then sgn j * √(β j) / √(α i) else 0
  have hADAt : A * Matrix.diagonal α * Aᵀ = Matrix.diagonal β := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h12 : j₁ = j₂
    · subst h12
      let i₀ : Fin p := ⟨j₁.1, Nat.lt_of_lt_of_le j₁.2 hqp⟩
      rw [Finset.sum_eq_single i₀]
      · simp only [A, Matrix.of_apply, ↓reduceIte, i₀]
        have hsqα : √(α i₀) ^ 2 = α i₀ := Real.sq_sqrt (hα_pos i₀).le
        have hsqβ : √(β j₁) ^ 2 = β j₁ := Real.sq_sqrt (hβ_nn j₁)
        calc (sgn j₁ * √(β j₁) / √(α i₀)) * α i₀ * (sgn j₁ * √(β j₁) / √(α i₀))
            = (sgn j₁ ^ 2 * √(β j₁) ^ 2 / √(α i₀) ^ 2) * α i₀ := by ring
          _ = (1 * β j₁ / α i₀) * α i₀ := by rw [hsgn j₁, hsqβ, hsqα]
          _ = β j₁ := by field_simp [(hα_pos i₀).ne']
      · intro i _ hi; simp [A, show (i : ℕ) ≠ (j₁ : ℕ) from fun heq ↦ hi (Fin.ext heq)]
      · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
    · simp only [h12, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : (i : ℕ) = (j₁ : ℕ)
      · simp [A, show (i : ℕ) ≠ (j₂ : ℕ) from fun heq ↦ h12 (Fin.ext (h1.symm.trans heq))]
      · simp [A, h1]
  rw [salmonaMongeMatrix_def]
  calc (Pν * A * Pμᵀ) * (Pμ * Matrix.diagonal α * Pμᵀ) * (Pν * A * Pμᵀ)ᵀ
      = Pν * A * (Pμᵀ * Pμ) * Matrix.diagonal α * (Pμᵀ * Pμ) * Aᵀ * Pνᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Pν * (A * Matrix.diagonal α * Aᵀ) * Pνᵀ := by
        rw [hPμ, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Pν * Matrix.diagonal β * Pνᵀ := by rw [hADAt]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_cov_mul_salmonaMongeMatrix_transpose {p q : ℕ} (hqp : q ≤ p)
    {Pμ : Matrix (Fin p) (Fin p) ℝ} {Pν : Matrix (Fin q) (Fin q) ℝ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {sgn : Fin q → ℝ}
    (hPμ : Pμᵀ * Pμ = 1) (hPν : Pνᵀ * Pν = 1)
    (hα_pos : ∀ i, 0 < α i) (hβ_nn : ∀ j, 0 ≤ β j) (hsgn : ∀ j, sgn j ^ 2 = 1) :
    ‖(Pμ * Matrix.diagonal α * Pμᵀ) * (salmonaMongeMatrix Pμ Pν α β sgn)ᵀ‖ ^ 2 =
      ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j := by
  let A : Matrix (Fin q) (Fin p) ℝ :=
    Matrix.of fun (j : Fin q) (i : Fin p) ↦ if (i : ℕ) = (j : ℕ) then sgn j * √(β j) / √(α i) else 0
  let D : Matrix (Fin p) (Fin q) ℝ := Matrix.diagonal α * Aᵀ
  have hprod : (Pμ * Matrix.diagonal α * Pμᵀ) * (salmonaMongeMatrix Pμ Pν α β sgn)ᵀ =
      Pμ * D * Pνᵀ := by
    rw [salmonaMongeMatrix_def]
    calc (Pμ * Matrix.diagonal α * Pμᵀ) * (Pν * A * Pμᵀ)ᵀ
        = Pμ * Matrix.diagonal α * (Pμᵀ * Pμ) * Aᵀ * Pνᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Pμ * D * Pνᵀ := by rw [hPμ, Matrix.mul_one]; simp only [D, Matrix.mul_assoc]
  have hnorm : ‖Pμ * D * Pνᵀ‖ ^ 2 = ‖D‖ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
      Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    calc ((Pμ * D * Pνᵀ)ᵀ * (Pμ * D * Pνᵀ)).trace
        = (Pν * Dᵀ * (Pμᵀ * Pμ) * D * Pνᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = ((Pν * (Dᵀ * D)) * Pνᵀ).trace := by rw [hPμ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Pνᵀ * (Pν * (Dᵀ * D))).trace := Matrix.trace_mul_comm (Pν * (Dᵀ * D)) Pνᵀ
      _ = (Dᵀ * D).trace := by simp only [← Matrix.mul_assoc, hPν, Matrix.one_mul]
  rw [hprod, hnorm, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let i₀ : Fin p := ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩
  rw [Finset.sum_eq_single i₀]
  · simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, A, Matrix.of_apply, i₀]
    have hsqα : √(α i₀) ^ 2 = α i₀ := Real.sq_sqrt (hα_pos i₀).le
    have hsqβ : √(β j) ^ 2 = β j := Real.sq_sqrt (hβ_nn j)
    calc (α i₀ * (sgn j * √(β j) / √(α i₀))) ^ 2
        = α i₀ ^ 2 * sgn j ^ 2 * √(β j) ^ 2 / √(α i₀) ^ 2 := by ring
      _ = α i₀ ^ 2 * 1 * β j / α i₀ := by rw [hsgn j, hsqβ, hsqα]
      _ = α i₀ * β j := by field_simp [(hα_pos i₀).ne']
  · intro i _ hi; simp [D, A, show (i : ℕ) ≠ (j : ℕ) from fun heq ↦ hi (Fin.ext heq)]
  · intro hi0; exact absurd (Finset.mem_univ i₀) hi0

/-- Non-singularity of `salmonaMongeMatrix` in the equal-dimension positive-definite case
(`p = q`). -/
theorem det_salmonaMongeMatrix_ne_zero {q : ℕ}
    {Pμ Pν : Matrix (Fin q) (Fin q) ℝ} {α β sgn : Fin q → ℝ}
    (hPμ : Pμᵀ * Pμ = 1) (hPν : Pνᵀ * Pν = 1)
    (hα_pos : ∀ i, 0 < α i) (hβ_pos : ∀ j, 0 < β j) (hsgn : ∀ j, sgn j ^ 2 = 1) :
    (salmonaMongeMatrix Pμ Pν α β sgn).det ≠ 0 := by
  let A : Matrix (Fin q) (Fin q) ℝ :=
    Matrix.of fun (j : Fin q) (i : Fin q) ↦ if (i : ℕ) = (j : ℕ) then sgn j * √(β j) / √(α i) else 0
  have hA : A = Matrix.diagonal fun j ↦ sgn j * √(β j) / √(α j) := by
    ext j i; by_cases h : j = i
    · subst h; simp [A]
    · simp [A, h, show (i : ℕ) ≠ (j : ℕ) from fun heq ↦ h (Fin.ext heq.symm)]
  have hdet_orth {P : Matrix (Fin q) (Fin q) ℝ} (hP : Pᵀ * P = 1) : P.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hP
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [salmonaMongeMatrix_def]
  change (Pν * A * Pμᵀ).det ≠ 0
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hA, Matrix.det_diagonal]
  have hprod : (∏ j : Fin q, sgn j * √(β j) / √(α j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    have hs : sgn j ≠ 0 := fun h0 ↦ by have := hsgn j; rw [h0] at this; norm_num at this
    exact div_ne_zero (mul_ne_zero hs (Real.sqrt_pos.mpr (hβ_pos j)).ne')
      (Real.sqrt_pos.mpr (hα_pos j)).ne'
  exact mul_ne_zero (mul_ne_zero (hdet_orth hPν) hprod) (hdet_orth hPμ)

private lemma isCoupling_isGaussian_map_salmonaMongeMap {p q : ℕ} (hqp : q ≤ p)
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {Pμ : Matrix (Fin p) (Fin p) ℝ} {Pν : Matrix (Fin q) (Fin q) ℝ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {sgn : Fin q → ℝ}
    (hS : S = Pμ * Matrix.diagonal α * Pμᵀ) (hΛ : Λ = Pν * Matrix.diagonal β * Pνᵀ)
    (hPμ : Pμᵀ * Pμ = 1)
    (hα_pos : ∀ i, 0 < α i) (hβ_nn : ∀ j, 0 ≤ β j) (hsgn : ∀ j, sgn j ^ 2 = 1) :
    let T := salmonaMongeMap mμ mν Pμ Pν α β sgn
    let γ₀ := (multivariateGaussian mμ S).map (fun x ↦ (x, T x))
    IsCoupling γ₀ (multivariateGaussian mμ S) (multivariateGaussian mν Λ) ∧ IsGaussian γ₀ := by
  intro T γ₀
  let M := salmonaMongeMatrix Pμ Pν α β sgn
  have hS_psd : S.PosSemidef := by
    rw [hS]; exact posSemidef_orth_diagonal Pμ fun i ↦ (hα_pos i).le
  have hMSMt : M * S * Mᵀ = Λ := by
    rw [hS, hΛ]; exact salmonaMongeMatrix_mul_cov_mul_transpose hqp hPμ hα_pos hβ_nn hsgn
  have hT_aff : T = fun x ↦ M.toEuclideanLin x + (mν - M.toEuclideanLin mμ) := by
    ext x j; simp only [T, salmonaMongeMap_apply, map_sub, M]; abel_nf
  have hT_meas : Measurable T := measurable_salmonaMongeMap mμ mν Pμ Pν α β sgn
  have hpair_meas : Measurable (fun x ↦ (x, T x)) := by fun_prop
  have hcoupl : IsCoupling γ₀ (multivariateGaussian mμ S) (multivariateGaussian mν Λ) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, show γ₀ = (multivariateGaussian mμ S).map (fun x ↦ (x, T x)) from rfl,
        Measure.map_map measurable_fst hpair_meas]
      exact Measure.map_id
    · rw [Measure.snd, show γ₀ = (multivariateGaussian mμ S).map (fun x ↦ (x, T x)) from rfl,
        Measure.map_map measurable_snd hpair_meas]
      change (multivariateGaussian mμ S).map T = multivariateGaussian mν Λ
      rw [hT_aff, TauCeti.Probability.map_affine_multivariateGaussian mμ hS_psd M
        (mν - M.toEuclideanLin mμ), hMSMt]
      congr 1; abel
  have hgauss : IsGaussian γ₀ := by
    let Ep := EuclideanSpace ℝ (Fin p); let Eq := EuclideanSpace ℝ (Fin q)
    let L : Ep →L[ℝ] Ep × Eq :=
      (ContinuousLinearMap.id ℝ Ep).prod M.toEuclideanLin.toContinuousLinearMap
    let c : Ep × Eq := (0, mν - M.toEuclideanLin mμ)
    have hmap : γ₀ = ((multivariateGaussian mμ S).map L).map (fun z ↦ c + z) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      refine congrArg (fun f ↦ (multivariateGaussian mμ S).map f) ?_
      funext x; apply Prod.ext
      · simp [L, c]
      · simp only [Function.comp_apply, L, c, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', Prod.snd_add]
        rw [add_comm (mν - M.toEuclideanLin mμ), ← congrFun hT_aff x]
    rw [hmap]; infer_instance
  exact ⟨hcoupl, hgauss⟩

private lemma crossCovMatrix_map_salmonaMongeMap {p q : ℕ}
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosSemidef)
    (Pμ : Matrix (Fin p) (Fin p) ℝ) (Pν : Matrix (Fin q) (Fin q) ℝ)
    (α : Fin p → ℝ) (β : Fin q → ℝ) (sgn : Fin q → ℝ) :
    let T := salmonaMongeMap mμ mν Pμ Pν α β sgn
    let γ₀ := (multivariateGaussian mμ S).map (fun x ↦ (x, T x))
    crossCovMatrix γ₀ Prod.fst Prod.snd = S * (salmonaMongeMatrix Pμ Pν α β sgn)ᵀ := by
  intro T γ₀
  let M := salmonaMongeMatrix Pμ Pν α β sgn
  have hT_meas : Measurable T := measurable_salmonaMongeMap mμ mν Pμ Pν α β sgn
  have hpair_meas : Measurable (fun x ↦ (x, T x)) := by fun_prop
  ext i j
  rw [crossCovMatrix_apply,
    show γ₀ = (multivariateGaussian mμ S).map (fun x ↦ (x, T x)) from rfl,
    covariance_map (by fun_prop) (by fun_prop) hpair_meas.aemeasurable]
  have h1 : (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ z.1 i) ∘
      (fun x ↦ (x, T x)) = fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := by
    funext x; simp [PiLp.inner_apply, EuclideanSpace.single]
  have h2 : (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ z.2 j) ∘
      (fun x ↦ (x, T x)) =
      fun x ↦ ⟪EuclideanSpace.single j (1 : ℝ), M.toEuclideanLin x⟫_ℝ +
        (mν j - M.toEuclideanLin mμ j) := by
    funext x
    simp [T, salmonaMongeMap_apply, M, PiLp.inner_apply, EuclideanSpace.single]
    ring
  rw [h1, h2, covariance_add_const_right
    ((IsGaussian.integrable_dual (multivariateGaussian mμ S)
      ((EuclideanSpace.proj j).comp M.toEuclideanLin.toContinuousLinearMap)).congr
      (Eventually.of_forall fun x ↦ by
        simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]))]
  have hcov := TauCeti.Probability.covariance_inner_matrix_multivariateGaussian mμ hS
    (1 : Matrix (Fin p) (Fin p) ℝ) M
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have h1eq : (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ) =
      fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ),
        (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x⟫_ℝ := by
    funext x; simp
  rw [← h1eq] at hcov; rw [hcov, Matrix.one_mul]
  simp [M, Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]

open scoped Matrix.Norms.Frobenius in
/-- **Salmona–Delon–Desolneux Theorem 4.1** (`\label{monge_map_gw}`, `neurips_2021.tex:321-325`,
`appendix.tex:103-112`): when `q ≤ p` and `S = P_μ diag(α) P_μᵀ` (`α` positive antitone),
`Λ = P_ν diag(β) P_νᵀ` (`β` nonnegative antitone), the affine map
`T(x) = m_ν + P_ν [Ĩ_q D_ν^{1/2} (D_μ^{(q)})^{-1/2} | 0] P_μᵀ (x - m_μ)` induces a Gaussian
coupling minimizing the squared distance-GW distortion over all Gaussian couplings. -/
theorem gaussianRestrictedGW_optimal_mongeMap {p q : ℕ} (hqp : q ≤ p)
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {Pμ : Matrix (Fin p) (Fin p) ℝ} {Pν : Matrix (Fin q) (Fin q) ℝ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {sgn : Fin q → ℝ}
    (hS : S = Pμ * Matrix.diagonal α * Pμᵀ) (hΛ : Λ = Pν * Matrix.diagonal β * Pνᵀ)
    (hPμ : Pμᵀ * Pμ = 1) (hPν : Pνᵀ * Pν = 1)
    (hα_anti : Antitone α) (hβ_anti : Antitone β)
    (hα_pos : ∀ i, 0 < α i) (hβ_nn : ∀ j, 0 ≤ β j) (hsgn : ∀ j, sgn j ^ 2 = 1) :
    let T := salmonaMongeMap mμ mν Pμ Pν α β sgn
    let γ₀ := (multivariateGaussian mμ S).map (fun x ↦ (x, T x))
    IsCoupling γ₀ (multivariateGaussian mμ S) (multivariateGaussian mν Λ) ∧
      IsGaussian γ₀ ∧
      gromovWassersteinDistortion 2 (distSqKernel p) (distSqKernel q) γ₀ ^ (2 : ℝ) =
        gaussianRestrictedGWSq (multivariateGaussian mμ S) (multivariateGaussian mν Λ) ∧
      gaussianRestrictedGWSq (multivariateGaussian mμ S) (multivariateGaussian mν Λ) =
        ENNReal.ofReal
          (4 * (S.trace - Λ.trace) ^ 2 + 8 * ‖S‖ ^ 2 + 8 * ‖Λ‖ ^ 2 -
            16 * ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j) := by
  intro T γ₀
  have hS_psd : S.PosSemidef := by rw [hS]; exact posSemidef_orth_diagonal Pμ fun i ↦ (hα_pos i).le
  have hΛ_psd : Λ.PosSemidef := by rw [hΛ]; exact posSemidef_orth_diagonal Pν hβ_nn
  obtain ⟨hcoupl, hgauss⟩ :=
    isCoupling_isGaussian_map_salmonaMongeMap hqp mμ mν hS hΛ hPμ hα_pos hβ_nn hsgn
  have hcross : ‖crossCovMatrix γ₀ Prod.fst Prod.snd‖ ^ 2 =
      ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j := by
    rw [crossCovMatrix_map_salmonaMongeMap mμ mν S hS_psd Pμ Pν α β sgn, hS]
    exact frobenius_norm_sq_cov_mul_salmonaMongeMatrix_transpose hqp hPμ hPν hα_pos hβ_nn hsgn
  have hval : gromovWassersteinDistortion 2 (distSqKernel p) (distSqKernel q) γ₀ ^ (2 : ℝ) =
      ENNReal.ofReal
        (4 * (S.trace - Λ.trace) ^ 2 + 8 * ‖S‖ ^ 2 + 8 * ‖Λ‖ ^ 2 -
          16 * ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j) := by
    have _ := hgauss
    rw [gromovWassersteinDistortion_distSq_sq_eq_of_isGaussian γ₀, ← Measure.fst, hcoupl.fst_eq,
      ← Measure.snd, hcoupl.snd_eq, TauCeti.Probability.covMatrix_multivariateGaussian mμ hS_psd,
      TauCeti.Probability.covMatrix_multivariateGaussian mν hΛ_psd, hcross]
  have hlower :
      ENNReal.ofReal
          (4 * (S.trace - Λ.trace) ^ 2 + 8 * ‖S‖ ^ 2 + 8 * ‖Λ‖ ^ 2 -
            16 * ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j) ≤
        gaussianRestrictedGWSq (multivariateGaussian mμ S) (multivariateGaussian mν Λ) := by
    refine le_gaussianRestrictedGWSq fun γ hγ hG ↦ ?_; have _ := hG
    have hC := frobenius_norm_sq_crossCov_le hqp hS hΛ hPμ hPν hα_anti hβ_anti
      (fun i ↦ (hα_pos i).le) hβ_nn (by
        simpa only [TauCeti.Probability.covMatrix_multivariateGaussian mμ hS_psd,
          TauCeti.Probability.covMatrix_multivariateGaussian mν hΛ_psd] using
          posSemidef_fromBlocks_covMatrix hγ IsGaussian.memLp_two_id IsGaussian.memLp_two_id)
    rw [gromovWassersteinDistortion_distSq_sq_eq_of_isGaussian γ, ← Measure.fst, hγ.fst_eq,
      ← Measure.snd, hγ.snd_eq, TauCeti.Probability.covMatrix_multivariateGaussian mμ hS_psd,
      TauCeti.Probability.covMatrix_multivariateGaussian mν hΛ_psd]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have heq : gaussianRestrictedGWSq (multivariateGaussian mμ S) (multivariateGaussian mν Λ) =
      ENNReal.ofReal
        (4 * (S.trace - Λ.trace) ^ 2 + 8 * ‖S‖ ^ 2 + 8 * ‖Λ‖ ^ 2 -
          16 * ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j) :=
    le_antisymm ((gaussianRestrictedGWSq_le hcoupl hgauss).trans_eq hval) hlower
  exact ⟨hcoupl, hgauss, hval.trans heq.symm, heq⟩

open scoped Matrix.Norms.Frobenius in
/-- **Centered Gaussian Inner-Product GW Optimality** (used for Proposition 4,
`neurips_2021.tex:356-362`): between centered Gaussians `N(0, S)` and `N(0, Λ)` (`q ≤ p`),
`salmonaMongeMap 0 0 P_μ P_ν α β sgn` minimizes `gromovWassersteinDistortion 2 (innerKernel p)
(innerKernel q)` over **all** couplings `γ ∈ Π(N(0, S), N(0, Λ))` (not merely Gaussian ones). -/
theorem gaussianInnerGW_optimal_mongeMap {p q : ℕ} (hqp : q ≤ p)
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    {Pμ : Matrix (Fin p) (Fin p) ℝ} {Pν : Matrix (Fin q) (Fin q) ℝ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} {sgn : Fin q → ℝ}
    (hS : S = Pμ * Matrix.diagonal α * Pμᵀ) (hΛ : Λ = Pν * Matrix.diagonal β * Pνᵀ)
    (hPμ : Pμᵀ * Pμ = 1) (hPν : Pνᵀ * Pν = 1)
    (hα_anti : Antitone α) (hβ_anti : Antitone β)
    (hα_pos : ∀ i, 0 < α i) (hβ_nn : ∀ j, 0 ≤ β j) (hsgn : ∀ j, sgn j ^ 2 = 1) :
    let T := salmonaMongeMap 0 0 Pμ Pν α β sgn
    let γ₀ := (multivariateGaussian 0 S).map (fun x ↦ (x, T x))
    IsCoupling γ₀ (multivariateGaussian 0 S) (multivariateGaussian 0 Λ) ∧
      IsGaussian γ₀ ∧
      gromovWassersteinDistortion 2 (innerKernel p) (innerKernel q) γ₀ =
        gromovWassersteinEDist 2 (multivariateGaussian 0 S) (innerKernel p)
          (multivariateGaussian 0 Λ) (innerKernel q) ∧
      gromovWassersteinEDist 2 (multivariateGaussian 0 S) (innerKernel p)
          (multivariateGaussian 0 Λ) (innerKernel q) ^ (2 : ℝ) =
        ENNReal.ofReal
          (‖S‖ ^ 2 + ‖Λ‖ ^ 2 -
            2 * ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j) := by
  intro T γ₀
  have hS_psd : S.PosSemidef := by rw [hS]; exact posSemidef_orth_diagonal Pμ fun i ↦ (hα_pos i).le
  have hΛ_psd : Λ.PosSemidef := by rw [hΛ]; exact posSemidef_orth_diagonal Pν hβ_nn
  obtain ⟨hcoupl, hgauss⟩ :=
    isCoupling_isGaussian_map_salmonaMongeMap hqp 0 0 hS hΛ hPμ hα_pos hβ_nn hsgn
  have hcross : ‖crossCovMatrix γ₀ Prod.fst Prod.snd‖ ^ 2 =
      ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j := by
    rw [crossCovMatrix_map_salmonaMongeMap 0 0 S hS_psd Pμ Pν α β sgn, hS]
    exact frobenius_norm_sq_cov_mul_salmonaMongeMatrix_transpose hqp hPμ hPν hα_pos hβ_nn hsgn
  have hmμ : ∫ x, x ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S = 0 :=
    integral_id_multivariateGaussian
  have hmν : ∫ y, y ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) Λ = 0 :=
    integral_id_multivariateGaussian
  have hval : gromovWassersteinDistortion 2 (innerKernel p) (innerKernel q) γ₀ ^ (2 : ℝ) =
      ENNReal.ofReal
        (‖S‖ ^ 2 + ‖Λ‖ ^ 2 - 2 * ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j) := by
    rw [gromovWassersteinDistortion_inner_sq_eq_of_isCoupling hcoupl
        IsGaussian.memLp_two_id IsGaussian.memLp_two_id hmμ hmν,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_psd,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hΛ_psd, hcross]
  have hsq_eq : gromovWassersteinEDist 2 (multivariateGaussian 0 S) (innerKernel p)
      (multivariateGaussian 0 Λ) (innerKernel q) ^ (2 : ℝ) =
      ENNReal.ofReal
        (‖S‖ ^ 2 + ‖Λ‖ ^ 2 - 2 * ∑ j : Fin q, α ⟨j.1, Nat.lt_of_lt_of_le j.2 hqp⟩ * β j) := by
    refine le_antisymm
      ((ENNReal.rpow_le_rpow (gromovWassersteinEDist_le hcoupl 2 _ _) (by norm_num)).trans_eq hval)
      ?_
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
      gromovWassersteinEDist_rpow (by norm_num) (by norm_num)
        (by unfold innerKernel; fun_prop) (by unfold innerKernel; fun_prop)]
    refine le_iInf₂ fun γ hγ ↦ ?_
    have hdist : ∫⁻ r, edist (innerKernel p (r.1.1, r.2.1))
          (innerKernel q (r.1.2, r.2.2)) ^ (2 : ℝ≥0∞).toReal ∂(γ.prod γ) =
        gromovWassersteinDistortion 2 (innerKernel p) (innerKernel q) γ ^ (2 : ℝ) := by
      rw [gromovWassersteinDistortion_def, show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
        eLpNorm_rpow_eq_lintegral (by norm_num) (by norm_num) (by unfold innerKernel; fun_prop)]
    rw [hdist, gromovWassersteinDistortion_inner_sq_eq_of_isCoupling hγ
        IsGaussian.memLp_two_id IsGaussian.memLp_two_id hmμ hmν,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_psd,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hΛ_psd]
    have hC := frobenius_norm_sq_crossCov_le hqp hS hΛ hPμ hPν hα_anti hβ_anti
      (fun i ↦ (hα_pos i).le) hβ_nn (by
        simpa only [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_psd,
          TauCeti.Probability.covMatrix_multivariateGaussian 0 hΛ_psd] using
          posSemidef_fromBlocks_covMatrix hγ IsGaussian.memLp_two_id IsGaussian.memLp_two_id)
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hdist_eq : gromovWassersteinDistortion 2 (innerKernel p) (innerKernel q) γ₀ =
      gromovWassersteinEDist 2 (multivariateGaussian 0 S) (innerKernel p)
        (multivariateGaussian 0 Λ) (innerKernel q) := by
    have hrpow := hval.trans hsq_eq.symm
    have h1 := ENNReal.rpow_le_rpow hrpow.le (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num)
    have h2 := ENNReal.rpow_le_rpow hrpow.symm.le (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num),
      ENNReal.rpow_one, ENNReal.rpow_one] at h1 h2
    exact le_antisymm h1 h2
  exact ⟨hcoupl, hgauss, hdist_eq, hsq_eq⟩

private lemma rayleigh_orth_diagonal {n : ℕ}
    {S P : Matrix (Fin n) (Fin n) ℝ} {α : Fin n → ℝ}
    (hP : Pᵀ * P = 1) (hspec : S = P * Matrix.diagonal α * Pᵀ) (i : Fin n) :
    star (P *ᵥ Pi.single i 1) ⬝ᵥ S *ᵥ (P *ᵥ Pi.single i 1) = α i := by
  have hPtP : Pᵀ *ᵥ (P *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
  conv_lhs => rw [hspec]
  simp only [star_trivial, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPtP, Matrix.mulVec_single_one]
  simp [dotProduct_single]

/-- Ordered orthogonal spectral decomposition of any real positive semidefinite matrix on
`Fin n` with antitone nonnegative eigenvalues. -/
theorem exists_antitone_spectral_decomp_of_posSemidef {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ),
      Pᵀ * P = 1 ∧ Antitone α ∧ (∀ i, 0 ≤ α i) ∧ S = P * Matrix.diagonal α * Pᵀ := by
  let hH := hS.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (finCongr (Fintype.card_fin n)).symm
  let eqv : Fin n ≃ Fin n :=
    e.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  let P : Matrix (Fin n) (Fin n) ℝ := U.submatrix id eqv
  let α : Fin n → ℝ := fun k ↦ hH.eigenvalues₀ (e k)
  have hU_orth : Uᵀ * U = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hP_orth : Pᵀ * P = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    rw [show (∑ k : Fin n, U k (eqv i) * U k (eqv j)) = (Uᵀ * U) (eqv i) (eqv j) by
      simp [Matrix.mul_apply], hU_orth, Matrix.one_apply, Matrix.one_apply]
    simp [eqv.apply_eq_iff_eq]
  have hanti : Antitone α := fun i j hij ↦
    hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij))
  have hspec : S = P * Matrix.diagonal α * Pᵀ := by
    have hs := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs
    refine hs.trans (Eq.symm ?_)
    ext i j; rw [Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [P, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_apply, RCLike.ofReal_real_eq_id]
    change ∑ k : Fin n, U i (eqv k) * (α k * U j (eqv k)) =
      ∑ k : Fin n, U i k * (hH.eigenvalues k * U j k)
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      (eqv.sum_comp fun k ↦ U i k * (hH.eigenvalues k * U j k))
    rw [show α k = hH.eigenvalues (eqv k) by simp [α, Matrix.IsHermitian.eigenvalues, eqv, e]]
  have hnn : ∀ i, 0 ≤ α i := fun i ↦ by
    have hv := hS.dotProduct_mulVec_nonneg (P *ᵥ Pi.single i 1)
    rwa [rayleigh_orth_diagonal hP_orth hspec i] at hv
  exact ⟨P, α, hP_orth, hanti, hnn, hspec⟩

/-- Ordered orthogonal spectral decomposition of any real positive definite matrix on
`Fin n` with antitone strictly positive eigenvalues. -/
theorem exists_antitone_spectral_decomp_of_posDef {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ),
      Pᵀ * P = 1 ∧ Antitone α ∧ (∀ i, 0 < α i) ∧ S = P * Matrix.diagonal α * Pᵀ := by
  obtain ⟨P, α, hP, hanti, _, hspec⟩ :=
    exists_antitone_spectral_decomp_of_posSemidef hS.posSemidef
  refine ⟨P, α, hP, hanti, fun i ↦ ?_, hspec⟩
  have hne : P *ᵥ Pi.single i (1 : ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Pᵀ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    simpa using congrFun h1 i
  have hv := hS.dotProduct_mulVec_pos hne
  rwa [rayleigh_orth_diagonal hP hspec i] at hv

/-- **Spectral-decomposition existence wrapper for Theorem 4.1**:
given `q ≤ p`, `S.PosDef`, and `Λ.PosSemidef`, there exist sorted orthogonal eigendecompositions
`(P_μ, α)` and `(P_ν, β)` for which `salmonaMongeMap m_μ m_ν P_μ P_ν α β (fun _ ↦ 1)` attains
`gaussianRestrictedGWSq` (and, when centered, `gromovWassersteinEDist` for `innerKernel`). -/
theorem exists_salmonaMongeMap {p q : ℕ} (hqp : q ≤ p)
    (mμ : EuclideanSpace ℝ (Fin p)) (mν : EuclideanSpace ℝ (Fin q))
    {S : Matrix (Fin p) (Fin p) ℝ} {Λ : Matrix (Fin q) (Fin q) ℝ}
    (hS : S.PosDef) (hΛ : Λ.PosSemidef) :
    ∃ (Pμ : Matrix (Fin p) (Fin p) ℝ) (Pν : Matrix (Fin q) (Fin q) ℝ)
      (α : Fin p → ℝ) (β : Fin q → ℝ),
      Pμᵀ * Pμ = 1 ∧ Pνᵀ * Pν = 1 ∧ Antitone α ∧ Antitone β ∧
      (∀ i, 0 < α i) ∧ (∀ j, 0 ≤ β j) ∧
      S = Pμ * Matrix.diagonal α * Pμᵀ ∧ Λ = Pν * Matrix.diagonal β * Pνᵀ ∧
      (let T := salmonaMongeMap mμ mν Pμ Pν α β (fun _ ↦ 1)
       let γ₀ := (multivariateGaussian mμ S).map (fun x ↦ (x, T x))
       IsCoupling γ₀ (multivariateGaussian mμ S) (multivariateGaussian mν Λ) ∧
         IsGaussian γ₀ ∧
         gromovWassersteinDistortion 2 (distSqKernel p) (distSqKernel q) γ₀ ^ (2 : ℝ) =
           gaussianRestrictedGWSq (multivariateGaussian mμ S) (multivariateGaussian mν Λ)) := by
  obtain ⟨Pμ, α, hPμ, hα_anti, hα_pos, hS_eq⟩ := exists_antitone_spectral_decomp_of_posDef hS
  obtain ⟨Pν, β, hPν, hβ_anti, hβ_nn, hΛ_eq⟩ := exists_antitone_spectral_decomp_of_posSemidef hΛ
  obtain ⟨hc, hG, hopt, _⟩ := gaussianRestrictedGW_optimal_mongeMap hqp mμ mν hS_eq hΛ_eq
    hPμ hPν hα_anti hβ_anti hα_pos hβ_nn (fun _ ↦ one_pow 2)
  exact ⟨Pμ, Pν, α, β, hPμ, hPν, hα_anti, hβ_anti, hα_pos, hβ_nn, hS_eq, hΛ_eq, hc, hG, hopt⟩

end SalmonaMongeMap

end Papers.arxiv_2110_10932

end
