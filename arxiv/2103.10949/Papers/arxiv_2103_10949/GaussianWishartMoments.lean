module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ofir Lindenbaum and Stefan Steinerberger, "Refined Least Squares for Support Recovery",
arXiv:2103.10949 (v1), https://arxiv.org/abs/2103.10949. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2103_10949.LeastSquaresGeometry
public import TauCeti.Probability.Distributions.Wishart.Agreement

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Gaussian Random Matrices, Singular-Value Bridge, and Inverse-Wishart Moments

This module formalizes the probabilistic foundations and spectral/Wishart moment computations
from Section 4 of Ofir Lindenbaum and Stefan Steinerberger, *"Refined Least Squares for Support
Recovery"* (`arXiv:2103.10949v1`, lines 245–261) on canonical upstream probability laws
`ProbabilityTheory.iidStdGaussian` and `TauCeti.Probability.stdGaussianMatrix`:

1. **Wishart Gram law and almost-sure full row rank**: connecting
   `TauCeti.Probability.stdGaussianMatrix n d` to independent standard Gaussian columns via
   `TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix`, `measurePreserving_piCongrLeft`,
   and `TauCeti.measurePreserving_piCurry`, we show that for `n ≤ d`, the Gram matrix `X * Xᵀ` has
   law `TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) 1`
   (`hasLaw_wishartGram_stdGaussianMatrix`), is almost surely positive definite
   (`ae_posDef_mul_transpose_stdGaussianMatrix`), and yields exact interpolation
   `X *ᵥ minNormLeastSquares X y = y` for all `y` almost surely
   (`ae_mulVec_minNormLeastSquares_eq`).
2. **Fixed-`X` noise expectation and Jensen upper bound**: for fixed `X` with `(X * Xᵀ).PosDef`
   and `ω ~ ProbabilityTheory.iidStdGaussian n`, `𝔼_ω ‖X^\dagger ω‖₂² = tr((X Xᵀ)⁻¹)`
   (`integral_norm_sq_pinv_mulVec_iidStdGaussian`) and `𝔼_ω ‖X^\dagger ω‖₂ ≤ √tr((X Xᵀ)⁻¹)`
   (`integral_norm_pinv_mulVec_iidStdGaussian_le`).
3. **Singular-value decomposition bridge (`Arxiv.tex` lines 249–261)**: using
   `Matrix.canonicalFullSVD X`, we show that `(X * Xᵀ).PosDef` implies strict positivity of the
   leading `n` singular values `σᵢ > 0` (`singularValue_pos_of_posDef_mul_transpose`), express
   `tr((X Xᵀ)⁻¹) = ∑ i : Fin n, σᵢ⁻²` (`trace_inv_mul_transpose_eq_sum_inv_sq_singularValues`),
   and establish the exact fixed-`X` first-moment SVD identity
   `𝔼_ω ‖X^\dagger ω‖₂ = 𝔼_ω √(∑ i : Fin n, ωᵢ² / σᵢ²)`
   (`integral_norm_pinv_mulVec_eq_integral_sqrt_sum_div_sq_singularValues`), second moment
   (`integral_norm_sq_pinv_mulVec_eq_sum_inv_sq_singularValues`), and Jensen upper bound
   (`integral_norm_pinv_mulVec_le_singularValues`).
4. **Exact directional and trace inverse-Wishart moments**: using Householder reflections and
   orthogonal congruence invariance of `TauCeti.Probability.inverseWishartMeasure (d : ℝ) 1`, we
   establish integrability and exact finite-sample formulas for the second and fourth directional
   moments (`integrable_norm_sq_pinv_mulVec_stdGaussianMatrix`,
   `integral_norm_sq_pinv_mulVec_stdGaussianMatrix`,
   `integrable_norm_pow_four_pinv_mulVec_stdGaussianMatrix`,
   `integral_norm_pow_four_pinv_mulVec_stdGaussianMatrix`), the expected trace
   `𝔼_X tr((X Xᵀ)⁻¹) = n / (d - n - 1)` (`integral_trace_inv_mul_transpose_stdGaussianMatrix`),
   and the expected normalized inverse squared singular value
   `𝔼_X ((1 / n) ∑ i, σᵢ⁻²) = 1 / (d - n - 1)` (`integral_mean_inv_sq_singularValues`).

## Main declarations

- `hasLaw_wishartGram_stdGaussianMatrix`, `ae_posDef_mul_transpose_stdGaussianMatrix`,
  `ae_mulVec_minNormLeastSquares_eq`: Wishart Gram law, almost-sure positive definiteness of
  `X * Xᵀ`, and almost-sure exact least-squares interpolation `X *ᵥ minNormLeastSquares X y = y`
  for `n ≤ d`.
- `integral_norm_sq_mulVec_iidStdGaussian`, `integral_norm_sq_pinv_mulVec_iidStdGaussian`,
  `integral_norm_pinv_mulVec_iidStdGaussian_le`: fixed-`X` second moment and Jensen bound.
- `singularValue_pos_of_posDef_mul_transpose`,
  `trace_inv_mul_transpose_eq_sum_inv_sq_singularValues`,
  `integral_norm_pinv_mulVec_eq_integral_sqrt_sum_div_sq_singularValues`,
  `integral_norm_sq_pinv_mulVec_eq_sum_inv_sq_singularValues`,
  `integral_norm_pinv_mulVec_le_singularValues`: SVD characterization of `tr((X Xᵀ)⁻¹)` and the
  fixed-`X` noise error.
- `integrable_norm_sq_pinv_mulVec_stdGaussianMatrix`,
  `integral_norm_sq_pinv_mulVec_stdGaussianMatrix`,
  `integrable_norm_pow_four_pinv_mulVec_stdGaussianMatrix`,
  `integral_norm_pow_four_pinv_mulVec_stdGaussianMatrix`,
  `integral_trace_inv_mul_transpose_stdGaussianMatrix`,
  `integral_mean_inv_sq_singularValues`: integrability and exact finite-sample inverse-Wishart
  moments.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal

namespace ProbabilityTheory

/-- Standard `n`-dimensional i.i.d. Gaussian measure `N(0, I_n)` on `Fin n → ℝ`. -/
@[expose]
noncomputable def iidStdGaussian (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

end ProbabilityTheory

namespace Papers.arxiv_2103_10949

private instance instIsProbabilityMeasureIidStdGaussian (n : ℕ) :
    IsProbabilityMeasure (ProbabilityTheory.iidStdGaussian n) := by
  unfold ProbabilityTheory.iidStdGaussian
  infer_instance

/-! ### Wishart Gram law and almost-sure positive definiteness -/

section WishartGramLaw

private theorem measurable_toLp_fin (n : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
  fun_prop

private theorem measurable_col_mat (n d : ℕ) (r : Fin d) :
    Measurable (fun X : Matrix (Fin n) (Fin d) ℝ ↦ fun i : Fin n ↦ X i r) :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply r).comp (measurable_pi_apply i)

private theorem measurePreserving_cols_stdGaussianMatrix (n d : ℕ) :
    MeasurePreserving (fun X : Matrix (Fin n) (Fin d) ℝ ↦ fun r : Fin d ↦ fun i : Fin n ↦ X i r)
      (TauCeti.Probability.stdGaussianMatrix n d)
      (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.iidStdGaussian n) := by
  let eSwap : (Σ _ : Fin d, Fin n) ≃ Fin n × Fin d :=
    { toFun := fun p ↦ (p.2, p.1), invFun := fun p ↦ ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have h2 := (measurePreserving_piCongrLeft (fun _ : Fin n × Fin d ↦ gaussianReal 0 1) eSwap).symm
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eSwap)
  exact (TauCeti.measurePreserving_piCurry (fun (_ : Fin d) (_ : Fin n) ↦ gaussianReal 0 1)).comp
    (h2.comp (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n d))

private theorem hasLaw_col_stdGaussianMatrix (n d : ℕ) (r : Fin d) :
    HasLaw (fun X : Matrix (Fin n) (Fin d) ℝ ↦ fun i : Fin n ↦ X i r)
      (ProbabilityTheory.iidStdGaussian n) (TauCeti.Probability.stdGaussianMatrix n d) :=
  have mp := (measurePreserving_eval (fun _ : Fin d ↦ ProbabilityTheory.iidStdGaussian n) r).comp
    (measurePreserving_cols_stdGaussianMatrix n d)
  ⟨mp.measurable.aemeasurable, mp.map_eq⟩

private theorem iIndepFun_cols_stdGaussianMatrix (n d : ℕ) :
    iIndepFun (fun (r : Fin d) (X : Matrix (Fin n) (Fin d) ℝ) ↦
      WithLp.toLp 2 fun i : Fin n ↦ X i r) (TauCeti.Probability.stdGaussianMatrix n d) := by
  have hae : ∀ r : Fin d, AEMeasurable (fun X : Matrix (Fin n) (Fin d) ℝ ↦
      WithLp.toLp 2 fun i : Fin n ↦ X i r) (TauCeti.Probability.stdGaussianMatrix n d) := fun r ↦
    (measurable_toLp_fin n).comp_aemeasurable (measurable_col_mat n d r).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hae]
  have hcomp : (fun X : Matrix (Fin n) (Fin d) ℝ ↦ fun r : Fin d ↦
      WithLp.toLp 2 fun i : Fin n ↦ X i r) =
      (fun M : Fin d → Fin n → ℝ ↦ fun r : Fin d ↦ WithLp.toLp 2 (M r)) ∘
        (fun X : Matrix (Fin n) (Fin d) ℝ ↦ fun r : Fin d ↦ fun i : Fin n ↦ X i r) := rfl
  have hmeas1 : Measurable (fun M : Fin d → Fin n → ℝ ↦ fun r : Fin d ↦ WithLp.toLp 2 (M r)) :=
    Measurable.of_eval fun r ↦ (measurable_toLp_fin n).comp (measurable_pi_apply r)
  have mp := measurePreserving_cols_stdGaussianMatrix n d
  rw [hcomp, ← Measure.map_map hmeas1 mp.measurable, mp.map_eq,
    Measure.pi_map_pi fun _ ↦ (measurable_toLp_fin n).aemeasurable]
  congr 1
  funext r
  have hcol : (fun X : Matrix (Fin n) (Fin d) ℝ ↦ WithLp.toLp 2 fun i : Fin n ↦ X i r) =
      (WithLp.toLp 2) ∘ (fun X : Matrix (Fin n) (Fin d) ℝ ↦ fun i : Fin n ↦ X i r) := rfl
  rw [hcol, ← Measure.map_map (measurable_toLp_fin n) (measurable_col_mat n d r),
    (hasLaw_col_stdGaussianMatrix n d r).map_eq]

private theorem coe_wishartGram_cols {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    (TauCeti.Probability.wishartGram (fun r : Fin d ↦ WithLp.toLp 2 fun i : Fin n ↦ X i r) :
      Matrix (Fin n) (Fin n) ℝ) = X * Xᵀ := by
  ext i j
  rw [TauCeti.Probability.coe_wishartGram, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Matrix.vecMulVec_apply]

/-- **Wishart Gram law of a standard Gaussian matrix.** For `n ≤ d`, the Gram matrix `X * Xᵀ`
of `X ~ TauCeti.Probability.stdGaussianMatrix n d` has the nonsingular Wishart distribution with
`d` degrees of freedom and identity scale matrix `1`. -/
theorem hasLaw_wishartGram_stdGaussianMatrix {n d : ℕ} (hnd : n ≤ d) :
    HasLaw (fun X : Matrix (Fin n) (Fin d) ℝ ↦
        TauCeti.Probability.wishartGram fun r : Fin d ↦ WithLp.toLp 2 fun i : Fin n ↦ X i r)
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) 1)
      (TauCeti.Probability.stdGaussianMatrix n d) := by
  refine TauCeti.Probability.hasLaw_wishartGram_gaussian_nonsingularWishartMeasure
    Matrix.PosDef.one hnd (fun r ↦ ?_) (iIndepFun_cols_stdGaussianMatrix n d)
  have hcol : (fun X : Matrix (Fin n) (Fin d) ℝ ↦ WithLp.toLp 2 fun i : Fin n ↦ X i r) =
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘
        (fun X : Matrix (Fin n) (Fin d) ℝ ↦ fun i : Fin n ↦ X i r) := rfl
  refine ⟨(measurable_toLp_fin n).comp_aemeasurable (measurable_col_mat n d r).aemeasurable, ?_⟩
  rw [hcol, ← Measure.map_map (measurable_toLp_fin n) (measurable_col_mat n d r),
    (hasLaw_col_stdGaussianMatrix n d r).map_eq,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  rfl

/-- **Almost-sure positive definiteness of `X * Xᵀ` for `n ≤ d`.** A standard Gaussian matrix
`X : Matrix (Fin n) (Fin d) ℝ` with `n ≤ d` has full row rank almost surely, so `X * Xᵀ` is
positive definite for `(TauCeti.Probability.stdGaussianMatrix n d)`-almost every `X`. -/
theorem ae_posDef_mul_transpose_stdGaussianMatrix {n d : ℕ} (hnd : n ≤ d) :
    ∀ᵐ X ∂TauCeti.Probability.stdGaussianMatrix n d, (X * Xᵀ).PosDef := by
  have hlaw := hasLaw_wishartGram_stdGaussianMatrix hnd
  have hae : ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)
      ∂TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) 1,
      (A : Matrix (Fin n) (Fin n) ℝ).PosDef :=
    TauCeti.Probability.ae_posDef_nonsingularWishartMeasure (d : ℝ) 1
  have hmeas : Measurable (fun X : Matrix (Fin n) (Fin d) ℝ ↦
      TauCeti.Probability.wishartGram fun r : Fin d ↦ WithLp.toLp 2 fun i : Fin n ↦ X i r) :=
    TauCeti.Probability.measurable_wishartGram.comp
      (Measurable.of_eval fun r ↦ (measurable_toLp_fin n).comp (measurable_col_mat n d r))
  rw [← hlaw.map_eq,
    ae_map_iff (p := fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      (A : Matrix (Fin n) (Fin n) ℝ).PosDef) hmeas.aemeasurable
      (TauCeti.measurableSet_posDefMatrix n)] at hae
  filter_upwards [hae] with X hX
  simpa only [coe_wishartGram_cols] using hX

/-- **Almost-sure exact interpolation of minimum-norm least squares for `n ≤ d`.** For a
standard Gaussian matrix `X : Matrix (Fin n) (Fin d) ℝ` with `n ≤ d`, `X *ᵥ X^\dagger y = y`
for all `y : Fin n → ℝ` almost surely. -/
theorem ae_mulVec_minNormLeastSquares_eq {n d : ℕ} (hnd : n ≤ d) :
    ∀ᵐ X ∂TauCeti.Probability.stdGaussianMatrix n d,
      ∀ y : Fin n → ℝ, X *ᵥ minNormLeastSquares X y = y := by
  filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix hnd] with X hX y
  exact (minNormLeastSquares_of_posDef_mul_transpose hX y).2

end WishartGramLaw

/-! ### Fixed-`X` noise expectation and Jensen bound -/

section FixedMatrixExpectation

private theorem hasLaw_eval_iidStdGaussian (m : ℕ) (j : Fin m) :
    HasLaw (fun ω : Fin m → ℝ ↦ ω j) (gaussianReal 0 1)
      (ProbabilityTheory.iidStdGaussian m) := by
  have mp := measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) j
  exact ⟨mp.measurable.aemeasurable, mp.map_eq⟩

private theorem iIndepFun_eval_iidStdGaussian (m : ℕ) :
    iIndepFun (fun (j : Fin m) (ω : Fin m → ℝ) ↦ ω j)
      (ProbabilityTheory.iidStdGaussian m) :=
  iIndepFun_pi fun _ ↦ aemeasurable_id

private theorem integrable_coord_sq_iidStdGaussian (m : ℕ) (j : Fin m) :
    Integrable (fun ω : Fin m → ℝ ↦ ω j ^ 2) (ProbabilityTheory.iidStdGaussian m) := by
  have hchi : Integrable id (TauCeti.Probability.chiSquaredMeasure 1) := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure zero_lt_one]
    have h1 : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ))
        (gammaMeasure (1 / 2) (1 / 2)) :=
      (TauCeti.Probability.integrable_rpow_gammaMeasure_iff
        (a := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num) 1).2 (by norm_num)
    exact h1.congr (.of_forall fun x ↦ by simp)
  rw [← TauCeti.Probability.gaussianReal_map_sq] at hchi
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).1 hchi
  rw [← (hasLaw_eval_iidStdGaussian m j).map_eq] at hsq
  exact (integrable_map_measure ((continuous_pow 2).measurable.aestronglyMeasurable)
    (hasLaw_eval_iidStdGaussian m j).aemeasurable).1 hsq

private theorem integrable_coord_iidStdGaussian (m : ℕ) (j : Fin m) :
    Integrable (fun ω : Fin m → ℝ ↦ ω j) (ProbabilityTheory.iidStdGaussian m) := by
  have hmeas : AEStronglyMeasurable (fun ω : Fin m → ℝ ↦ ω j)
      (ProbabilityTheory.iidStdGaussian m) :=
    (hasLaw_eval_iidStdGaussian m j).aemeasurable.aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq hmeas).mpr
    (integrable_coord_sq_iidStdGaussian m j)).integrable one_le_two

private theorem integral_coord_iidStdGaussian (m : ℕ) (j : Fin m) :
    ∫ ω : Fin m → ℝ, ω j ∂ProbabilityTheory.iidStdGaussian m = 0 := by
  have h := integral_map (hasLaw_eval_iidStdGaussian m j).aemeasurable
    (aestronglyMeasurable_id (α := ℝ))
  simp only [id_eq] at h
  rw [← h, (hasLaw_eval_iidStdGaussian m j).map_eq]
  exact ProbabilityTheory.integral_id_gaussianReal

private theorem integral_coord_sq_iidStdGaussian (m : ℕ) (j : Fin m) :
    ∫ ω : Fin m → ℝ, ω j ^ 2 ∂ProbabilityTheory.iidStdGaussian m = 1 := by
  have h := integral_map (hasLaw_eval_iidStdGaussian m j).aemeasurable
    ((continuous_pow 2).measurable.aestronglyMeasurable)
  have h2 := integral_map (μ := gaussianReal 0 1) (f := id)
    (φ := fun x : ℝ ↦ x ^ 2) (by fun_prop) aestronglyMeasurable_id
  simp only [id_eq] at h2
  rw [← h, (hasLaw_eval_iidStdGaussian m j).map_eq,
    ← h2, TauCeti.Probability.gaussianReal_map_sq,
    TauCeti.Probability.integral_id_chiSquaredMeasure zero_le_one]

private theorem integrable_coord_mul_iidStdGaussian (m : ℕ) (j k : Fin m) :
    Integrable (fun ω : Fin m → ℝ ↦ ω j * ω k) (ProbabilityTheory.iidStdGaussian m) := by
  rcases eq_or_ne j k with rfl | hjk
  · simpa only [sq] using integrable_coord_sq_iidStdGaussian m j
  · have hind : IndepFun (fun ω : Fin m → ℝ ↦ ω j) (fun ω : Fin m → ℝ ↦ ω k)
        (ProbabilityTheory.iidStdGaussian m) :=
      (iIndepFun_eval_iidStdGaussian m).indepFun hjk
    exact ProbabilityTheory.IndepFun.integrable_mul hind
      (integrable_coord_iidStdGaussian m j) (integrable_coord_iidStdGaussian m k)

private theorem integral_coord_mul_iidStdGaussian (m : ℕ) (j k : Fin m) :
    ∫ ω : Fin m → ℝ, ω j * ω k ∂ProbabilityTheory.iidStdGaussian m = if j = k then 1 else 0 := by
  rcases eq_or_ne j k with rfl | hjk
  · simp only [↓reduceIte, ← sq]
    exact integral_coord_sq_iidStdGaussian m j
  · simp only [hjk, ↓reduceIte]
    have hind : IndepFun (fun ω : Fin m → ℝ ↦ ω j) (fun ω : Fin m → ℝ ↦ ω k)
        (ProbabilityTheory.iidStdGaussian m) :=
      (iIndepFun_eval_iidStdGaussian m).indepFun hjk
    have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind
      (integrable_coord_iidStdGaussian m j).aestronglyMeasurable
      (integrable_coord_iidStdGaussian m k).aestronglyMeasurable
    simpa only [Pi.mul_apply, integral_coord_iidStdGaussian, zero_mul] using hmul

private theorem norm_sq_mulVec_eq_sum {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (ω : Fin m → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ ω)‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin m, (M i j * M i k) * (ω j * ω k) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem integrable_norm_sq_mulVec_iidStdGaussian {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    Integrable (fun ω : Fin m → ℝ ↦ ‖WithLp.toLp 2 (M *ᵥ ω)‖ ^ 2)
      (ProbabilityTheory.iidStdGaussian m) := by
  simp_rw [norm_sq_mulVec_eq_sum]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ ?_
  exact (integrable_coord_mul_iidStdGaussian m j k).const_mul (M i j * M i k)

/-- **Second moment of a linear image of a standard Gaussian vector.** For any real matrix
`M : Matrix (Fin n) (Fin m) ℝ` and `ω ~ ProbabilityTheory.iidStdGaussian m`,
`𝔼_ω ‖M ω‖₂² = tr(Mᵀ M)`. -/
theorem integral_norm_sq_mulVec_iidStdGaussian {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    ∫ ω, ‖WithLp.toLp 2 (M *ᵥ ω)‖ ^ 2 ∂ProbabilityTheory.iidStdGaussian m = (Mᵀ * M).trace := by
  simp_rw [norm_sq_mulVec_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦
      (integrable_coord_mul_iidStdGaussian m j k).const_mul (M i j * M i k)]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (integrable_coord_mul_iidStdGaussian m j k).const_mul (M _ j * M _ k),
    integral_finsetSum _ fun k _ ↦
      (integrable_coord_mul_iidStdGaussian m _ k).const_mul (M _ _ * M _ k),
    integral_const_mul, integral_coord_mul_iidStdGaussian]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- **Fixed-`X` expected squared noise amplification.** Whenever `X * Xᵀ` is positive definite
and `ω ~ ProbabilityTheory.iidStdGaussian n`, `𝔼_ω ‖X^\dagger ω‖₂² = tr((X Xᵀ)⁻¹)`. -/
theorem integral_norm_sq_pinv_mulVec_iidStdGaussian {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (X * Xᵀ).PosDef) :
    ∫ ω, ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 2 ∂ProbabilityTheory.iidStdGaussian n =
      (X * Xᵀ)⁻¹.trace := by
  rw [integral_norm_sq_mulVec_iidStdGaussian]
  have hpinv : X.pinv = Xᵀ * (X * Xᵀ)⁻¹ :=
    (minNormLeastSquares_of_posDef_mul_transpose hX 0).1
  have hsymm : ((X * Xᵀ)⁻¹)ᵀ = (X * Xᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hunit : IsUnit (X * Xᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  have hgram : X.pinvᵀ * X.pinv = (X * Xᵀ)⁻¹ := by
    rw [hpinv, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm, ← Matrix.mul_assoc,
      Matrix.mul_assoc ((X * Xᵀ)⁻¹) X Xᵀ, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  rw [hgram]

private theorem norm_sq_pinv_mulVec_eq_dotProduct_inv {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (X * Xᵀ).PosDef) (ω : Fin n → ℝ) :
    ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 2 = dotProduct ω ((X * Xᵀ)⁻¹ *ᵥ ω) := by
  have hpinv : X.pinv = Xᵀ * (X * Xᵀ)⁻¹ :=
    (minNormLeastSquares_of_posDef_mul_transpose hX 0).1
  have hsymm : ((X * Xᵀ)⁻¹)ᵀ = (X * Xᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hunit : IsUnit (X * Xᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  rw [EuclideanSpace.real_norm_sq_eq]
  have hdot : ∑ i : Fin d, ((WithLp.toLp 2 (X.pinv *ᵥ ω)) i) ^ 2 =
      dotProduct (X.pinv *ᵥ ω) (X.pinv *ᵥ ω) := by
    simp [dotProduct, sq]
  have hleft : X *ᵥ (Xᵀ *ᵥ ((X * Xᵀ)⁻¹ *ᵥ ω)) = ω := by
    rw [Matrix.mulVec_mulVec ((X * Xᵀ)⁻¹ *ᵥ ω) X Xᵀ,
      Matrix.mulVec_mulVec ω (X * Xᵀ) (X * Xᵀ)⁻¹,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [hdot, hpinv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    hleft, dotProduct_comm]

private theorem integrable_norm_mulVec_iidStdGaussian {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    Integrable (fun ω : Fin m → ℝ ↦ ‖WithLp.toLp 2 (M *ᵥ ω)‖)
      (ProbabilityTheory.iidStdGaussian m) := by
  have hmeas : AEStronglyMeasurable (fun ω : Fin m → ℝ ↦ ‖WithLp.toLp 2 (M *ᵥ ω)‖)
      (ProbabilityTheory.iidStdGaussian m) := by
    fun_prop
  exact ((memLp_two_iff_integrable_sq hmeas).mpr
    (integrable_norm_sq_mulVec_iidStdGaussian M)).integrable one_le_two

private theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Integrable Y μ)
    (hY2 : Integrable (fun x ↦ Y x ^ 2) μ) :
    (∫ x, Y x ∂μ) ^ 2 ≤ ∫ x, Y x ^ 2 ∂μ := by
  have hLp : MemLp Y 2 μ :=
    (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 (by simpa using hY2)
  have hvar := variance_eq_sub hLp
  simp only [Pi.pow_apply] at hvar
  linarith [variance_nonneg Y μ]

/-- **Fixed-`X` Jensen upper bound on expected noise norm.** Whenever `X * Xᵀ` is positive
definite and `ω ~ ProbabilityTheory.iidStdGaussian n`,
`𝔼_ω ‖X^\dagger ω‖₂ ≤ √tr((X Xᵀ)⁻¹)`. -/
theorem integral_norm_pinv_mulVec_iidStdGaussian_le {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (X * Xᵀ).PosDef) :
    ∫ ω, ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ∂ProbabilityTheory.iidStdGaussian n ≤
      Real.sqrt (X * Xᵀ)⁻¹.trace := by
  rw [← integral_norm_sq_pinv_mulVec_iidStdGaussian hX]
  exact Real.le_sqrt_of_sq_le
    (sq_integral_le_integral_sq (integrable_norm_mulVec_iidStdGaussian X.pinv)
      (integrable_norm_sq_mulVec_iidStdGaussian X.pinv))

end FixedMatrixExpectation

/-! ### Singular-value decomposition bridge -/

section SingularValueBridge

private theorem canonicalFullSVD_mul_transpose_eq {n d : ℕ} (hnd : n ≤ d)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    X * Xᵀ =
      (Matrix.canonicalFullSVD X).U *
        Matrix.diagonal (fun i : Fin n ↦
          (Matrix.toEuclideanLin X).singularValues i ^ 2) *
        (Matrix.canonicalFullSVD X).Uᵀ := by
  let D := Matrix.canonicalFullSVD X
  have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.2.1
  have hsigma :
      D.sigmaMatrix * D.sigmaMatrixᵀ =
        Matrix.diagonal (fun i : Fin n ↦
          (Matrix.toEuclideanLin X).singularValues i ^ 2) := by
    ext a b
    rw [Matrix.mul_apply]
    let jb : Fin d := ⟨a.1, Nat.lt_of_lt_of_le a.2 hnd⟩
    rw [Finset.sum_eq_single jb]
    · simp only [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
      have ha : a.1 = jb.1 := rfl
      rw [dite_eq_left ha]
      have hs : D.s ⟨a.1, Nat.lt_min.2 ⟨a.2, ha ▸ jb.2⟩⟩ =
          (Matrix.toEuclideanLin X).singularValues a :=
        hD.singularValues_eq ⟨a.1, Nat.lt_min.2 ⟨a.2, ha ▸ jb.2⟩⟩
      by_cases hab : a = b
      · subst hab
        rw [dite_eq_left ha, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hs, sq]
      · have hne : b.1 ≠ jb.1 := fun h ↦ hab (Fin.ext h.symm)
        rw [dite_eq_right hne, ite_eq_right_iff.mpr (fun h ↦ absurd h hab), mul_zero]
    · intro j _ hj
      have hne : a.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc X * Xᵀ
      = (D.U * D.sigmaMatrix * D.Vᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ)ᵀ := by
          rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
    _ = D.U * (D.sigmaMatrix * (D.Vᵀ * D.V) * D.sigmaMatrixᵀ) * D.Uᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal (fun i : Fin n ↦
          (Matrix.toEuclideanLin X).singularValues i ^ 2) * D.Uᵀ := by
          rw [hV, Matrix.mul_one, hsigma]

/-- **Strict positivity of singular values when `X * Xᵀ` is positive definite.** For `n ≤ d`,
every leading singular value `σᵢ` (`i : Fin n`) of `X` is strictly positive whenever
`(X * Xᵀ).PosDef`. -/
theorem singularValue_pos_of_posDef_mul_transpose {n d : ℕ} (hnd : n ≤ d)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (X * Xᵀ).PosDef) (i : Fin n) :
    0 < (Matrix.toEuclideanLin X).singularValues i := by
  let D := Matrix.canonicalFullSVD X
  have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  let u : Fin n → ℝ := fun a ↦ D.U a i
  have hu_dot : dotProduct u u = 1 := by
    have hentry := congrFun (congrFun hU i) i
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte, dotProduct,
      u] using hentry
  have hu_ne : u ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_dotProduct] at hu_dot)
  have hpos : 0 < dotProduct u ((X * Xᵀ) *ᵥ u) := by
    simpa only [star_trivial] using hX.dotProduct_mulVec_pos hu_ne
  have hUt_u : D.Uᵀ *ᵥ u = Pi.single i 1 := by
    ext a
    have hentry := congrFun (congrFun hU a) i
    simpa only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      dotProduct, Pi.single_apply, u] using hentry
  have hdiag :
      Matrix.diagonal (fun a : Fin n ↦ (Matrix.toEuclideanLin X).singularValues a ^ 2) *ᵥ
        Pi.single i (1 : ℝ) = ((Matrix.toEuclideanLin X).singularValues i ^ 2) • Pi.single i 1 := by
    ext a
    rw [Matrix.mulVec_diagonal]
    by_cases hai : a = i
    · subst hai; simp
    · simp [Pi.single_eq_of_ne hai]
  have hmul : (X * Xᵀ) *ᵥ u = ((Matrix.toEuclideanLin X).singularValues i ^ 2) • u := by
    rw [canonicalFullSVD_mul_transpose_eq hnd X, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hUt_u, hdiag, Matrix.mulVec_smul, Matrix.mulVec_single]
    simp [u]; rfl
  rw [hmul, dotProduct_smul, hu_dot, smul_eq_mul, mul_one] at hpos
  nlinarith [(Matrix.toEuclideanLin X).singularValues_nonneg i]

private theorem inv_mul_transpose_eq_canonicalFullSVD {n d : ℕ} (hnd : n ≤ d)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (X * Xᵀ).PosDef) :
    (X * Xᵀ)⁻¹ =
      (Matrix.canonicalFullSVD X).U *
        Matrix.diagonal (fun i : Fin n ↦
          ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2) *
        (Matrix.canonicalFullSVD X).Uᵀ := by
  let D := Matrix.canonicalFullSVD X
  have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  have hU1 : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hD.1
  have hU2 : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  let sSq : Fin n → ℝ := fun i ↦ (Matrix.toEuclideanLin X).singularValues i ^ 2
  let invSSq : Fin n → ℝ := fun i ↦ ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2
  refine Matrix.inv_eq_right_inv ?_
  rw [canonicalFullSVD_mul_transpose_eq hnd X]
  have hdiag_mul : Matrix.diagonal sSq * Matrix.diagonal invSSq = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hab
    · subst hab
      have hpos := singularValue_pos_of_posDef_mul_transpose hnd hX a
      have hne : (Matrix.toEuclideanLin X).singularValues a ≠ 0 := hpos.ne'
      dsimp only [sSq, invSSq]
      field_simp
    · rfl
  calc (D.U * Matrix.diagonal sSq * D.Uᵀ) * (D.U * Matrix.diagonal invSSq * D.Uᵀ)
      = D.U * Matrix.diagonal sSq * (D.Uᵀ * D.U) * Matrix.diagonal invSSq * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal sSq * Matrix.diagonal invSSq) * D.Uᵀ := by
          rw [hU2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [hdiag_mul, Matrix.mul_one, hU1]

/-- **Singular-value formula for `tr((X * Xᵀ)⁻¹)`.** Whenever `n ≤ d` and `(X * Xᵀ).PosDef`,
`tr((X Xᵀ)⁻¹) = ∑ i : Fin n, σᵢ⁻²`. -/
theorem trace_inv_mul_transpose_eq_sum_inv_sq_singularValues {n d : ℕ} (hnd : n ≤ d)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (X * Xᵀ).PosDef) :
    (X * Xᵀ)⁻¹.trace =
      ∑ i : Fin n, ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2 := by
  have hU2 : (Matrix.canonicalFullSVD X).Uᵀ * (Matrix.canonicalFullSVD X).U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (Matrix.isFullSVD_canonicalFullSVD X).1
  rw [inv_mul_transpose_eq_canonicalFullSVD hnd hX, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hU2, Matrix.one_mul, Matrix.trace_diagonal]

/-- **Exact SVD first-moment identity for fixed-`X` noise norm (`Arxiv.tex` line 253).**
Whenever `n ≤ d` and `(X * Xᵀ).PosDef`,
`𝔼_ω ‖X^\dagger ω‖₂ = 𝔼_ω √(∑ i : Fin n, ωᵢ² / σᵢ²)`. -/
theorem integral_norm_pinv_mulVec_eq_integral_sqrt_sum_div_sq_singularValues
    {n d : ℕ} (hnd : n ≤ d) {X : Matrix (Fin n) (Fin d) ℝ} (hX : (X * Xᵀ).PosDef) :
    ∫ ω, ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ∂ProbabilityTheory.iidStdGaussian n =
      ∫ ω, Real.sqrt (∑ i : Fin n, ω i ^ 2 / (Matrix.toEuclideanLin X).singularValues i ^ 2)
        ∂ProbabilityTheory.iidStdGaussian n := by
  let D := Matrix.canonicalFullSVD X
  have hU1 : D.U * D.Uᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (Matrix.isFullSVD_canonicalFullSVD X).1
  let g : (Fin n → ℝ) → ℝ := fun z ↦
    Real.sqrt (∑ i : Fin n, z i ^ 2 / (Matrix.toEuclideanLin X).singularValues i ^ 2)
  have hpoint : ∀ ω : Fin n → ℝ, ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ = g (D.Uᵀ *ᵥ ω) := by
    intro ω
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_pinv_mulVec_eq_dotProduct_inv hX,
      inv_mul_transpose_eq_canonicalFullSVD hnd hX]
    change Real.sqrt (dotProduct ω ((D.U * Matrix.diagonal (fun i : Fin n ↦
      ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2) * D.Uᵀ) *ᵥ ω)) = g (D.Uᵀ *ᵥ ω)
    have hvec : ω ᵥ* D.U = D.Uᵀ *ᵥ ω := by
      ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
    simp only [g, dotProduct, Matrix.mulVec_diagonal]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring
  simp_rw [hpoint]
  let col0 : Matrix (Fin n) (Fin 1) ℝ → (Fin n → ℝ) := fun G i ↦ G i 0
  have mp_col : MeasurePreserving col0
      (TauCeti.Probability.stdGaussianMatrix n 1) (ProbabilityTheory.iidStdGaussian n) :=
    (measurePreserving_eval (fun _ : Fin 1 ↦ ProbabilityTheory.iidStdGaussian n) 0).comp
      (measurePreserving_cols_stdGaussianMatrix n 1)
  have mp_mul : MeasurePreserving (fun G : Matrix (Fin n) (Fin 1) ℝ ↦ D.Uᵀ * G)
      (TauCeti.Probability.stdGaussianMatrix n 1) (TauCeti.Probability.stdGaussianMatrix n 1) :=
    TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (by simpa using hU1)
  have hg : AEStronglyMeasurable g (ProbabilityTheory.iidStdGaussian n) := by fun_prop
  have hg_mul : AEStronglyMeasurable (fun ω : Fin n → ℝ ↦ g (D.Uᵀ *ᵥ ω))
      (ProbabilityTheory.iidStdGaussian n) := by fun_prop
  have hg_col : AEStronglyMeasurable (fun G : Matrix (Fin n) (Fin 1) ℝ ↦ g (col0 G))
      (TauCeti.Probability.stdGaussianMatrix n 1) := by fun_prop
  have hcol_mul : ∀ G : Matrix (Fin n) (Fin 1) ℝ, D.Uᵀ *ᵥ col0 G = col0 (D.Uᵀ * G) := by
    intro G; ext i; simp [col0, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  have h1 := integral_map mp_col.aemeasurable (by simpa only [mp_col.map_eq] using hg_mul)
  rw [mp_col.map_eq] at h1
  have h2 := integral_map mp_mul.aemeasurable (by simpa only [mp_mul.map_eq] using hg_col)
  rw [mp_mul.map_eq] at h2
  have h3 := integral_map mp_col.aemeasurable (by simpa only [mp_col.map_eq] using hg)
  rw [mp_col.map_eq] at h3
  rw [h1]
  simp_rw [hcol_mul]
  rw [← h2, ← h3]

/-- **Singular-value identity for fixed-`X` expected squared noise error (`Arxiv.tex` line 253).**
Whenever `n ≤ d` and `(X * Xᵀ).PosDef`,
`𝔼_ω ‖X^\dagger ω‖₂² = ∑ i : Fin n, σᵢ⁻²`. -/
theorem integral_norm_sq_pinv_mulVec_eq_sum_inv_sq_singularValues {n d : ℕ} (hnd : n ≤ d)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (X * Xᵀ).PosDef) :
    ∫ ω, ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 2 ∂ProbabilityTheory.iidStdGaussian n =
      ∑ i : Fin n, ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2 := by
  rw [integral_norm_sq_pinv_mulVec_iidStdGaussian hX,
    trace_inv_mul_transpose_eq_sum_inv_sq_singularValues hnd hX]

/-- **Singular-value Jensen upper bound (`Arxiv.tex` lines 256–257).** For `1 ≤ n`, `n ≤ d`, and
`(X * Xᵀ).PosDef`,
`𝔼_ω ‖X^\dagger ω‖₂ ≤ √((1 / n) ∑ i : Fin n, σᵢ⁻²) * √n`. -/
theorem integral_norm_pinv_mulVec_le_singularValues {n d : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (X * Xᵀ).PosDef) :
    ∫ ω, ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ∂ProbabilityTheory.iidStdGaussian n ≤
      Real.sqrt ((n : ℝ)⁻¹ *
        ∑ i : Fin n, ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2) *
        Real.sqrt n := by
  refine (integral_norm_pinv_mulVec_iidStdGaussian_le hX).trans_eq ?_
  rw [trace_inv_mul_transpose_eq_sum_inv_sq_singularValues hnd hX]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsum_nonneg :
      0 ≤ ∑ i : Fin n, ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hfactor :
      ∑ i : Fin n, ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2 =
        ((n : ℝ)⁻¹ *
          ∑ i : Fin n, ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2) *
          (n : ℝ) := by
    field_simp
  conv_lhs => rw [hfactor]
  rw [Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum_nonneg)]

end SingularValueBridge

/-! ### Exact directional and trace inverse-Wishart moments -/

section InverseWishartMoments

private theorem vecMulVec_mulVec_self {p : ℕ} (v w : Fin p → ℝ) :
    Matrix.vecMulVec v v *ᵥ w = dotProduct v w • v := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem vecMulVec_mul_self {p : ℕ} (v : Fin p → ℝ) :
    Matrix.vecMulVec v v * Matrix.vecMulVec v v = dotProduct v v • Matrix.vecMulVec v v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem exists_orthogonal_householder {m : ℕ} (u : Fin (m + 1) → ℝ)
    (hu : dotProduct u u = 1) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin (m + 1)) ℝ,
      (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
          (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ = 1 ∧
        (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ Pi.single 0 1 = u := by
  let e₀ : Fin (m + 1) → ℝ := Pi.single 0 1
  by_cases hue : u = e₀
  · rw [hue]
    exact ⟨1, by simp, by rw [Units.val_one, Matrix.one_mulVec]⟩
  · let v : Fin (m + 1) → ℝ := u - e₀
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hue
    have hvv_pos : 0 < dotProduct v v := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.mp hv_ne
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have he₀e₀ : dotProduct e₀ e₀ = 1 := by simp [e₀, dotProduct, Pi.single_apply]
    have hue₀ : dotProduct u e₀ = u 0 := by simp [e₀, dotProduct, Pi.single_apply]
    have he₀u : dotProduct e₀ u = u 0 := by rw [dotProduct_comm, hue₀]
    have hve₀ : dotProduct v e₀ = u 0 - 1 := by simp [v, sub_dotProduct, hue₀, he₀e₀]
    have hvv_eq : dotProduct v v = -2 * dotProduct v e₀ := by
      have h1 : dotProduct v v = dotProduct u u - dotProduct u e₀ - dotProduct e₀ u +
          dotProduct e₀ e₀ := by
        simp [v, sub_dotProduct, dotProduct_sub]; ring
      rw [h1, hu, hue₀, he₀u, he₀e₀, hve₀]; ring
    let c : ℝ := 2 / dotProduct v v
    let H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := 1 - c • Matrix.vecMulVec v v
    have hHT : Hᵀ = H := by
      simp [H, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
    have hHH : H * H = 1 := by
      ext i j
      have hvv_ne : dotProduct v v ≠ 0 := hvv_pos.ne'
      simp only [H, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_self, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      dsimp only [c]; field_simp; ring
    refine ⟨⟨H, H, hHH, hHH⟩, ?_, ?_⟩
    · change H * Hᵀ = 1; rw [hHT, hHH]
    · change H *ᵥ e₀ = u
      have hve : c * dotProduct v e₀ = -1 := by
        have hve₀_ne : dotProduct v e₀ ≠ 0 := fun h0 ↦
          hvv_pos.ne' (by rw [hvv_eq, h0, mul_zero])
        dsimp only [c]; rw [hvv_eq]; field_simp
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_self,
        smul_smul, hve, neg_one_smul, sub_neg_eq_add]
      ext i; simp [v, e₀]

private theorem measurable_matrix_inv (n : ℕ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) := by
  have hfun : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) = fun M ↦ M.det⁻¹ • M.adjugate := by
    funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfun]
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul
    continuous_id.matrix_adjugate.measurable

private theorem measurable_dotProduct_inv (m d : ℕ) (u : Fin (m + 1) → ℝ) :
    Measurable (fun X : Matrix (Fin (m + 1)) (Fin d) ℝ ↦ dotProduct u ((X * Xᵀ)⁻¹ *ᵥ u)) := by
  have hinv : Measurable (fun X : Matrix (Fin (m + 1)) (Fin d) ℝ ↦ (X * Xᵀ)⁻¹) :=
    (measurable_matrix_inv (m + 1)).comp (by fun_prop)
  refine Finset.measurable_sum Finset.univ fun (i : Fin (m + 1)) _ ↦
    Measurable.mul measurable_const ?_
  refine Finset.measurable_sum Finset.univ fun (j : Fin (m + 1)) _ ↦
    Measurable.mul ?_ measurable_const
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hinv)

private theorem map_dotProduct_inv_mul_transpose_stdGaussianMatrix {m d : ℕ} (hmd : m + 1 ≤ d)
    {u : Fin (m + 1) → ℝ} (hu : dotProduct u u = 1) :
    (TauCeti.Probability.stdGaussianMatrix (m + 1) d).map (fun X : Matrix (Fin (m + 1)) (Fin d) ℝ ↦
        dotProduct u ((X * Xᵀ)⁻¹ *ᵥ u)) =
      TauCeti.Probability.inverseGammaMeasure
        (((d : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / 2) (1 / 2) := by
  obtain ⟨Q, hQorth, hQe₀⟩ := exists_orthogonal_householder u hu
  have hQinv : (Q⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ :=
    Matrix.inv_eq_right_inv hQorth
  have hQinv_orth : ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) ℝ) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
      ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin (m + 1)) ℝ) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)ᵀ = 1 := by
    rw [Matrix.coe_units_inv, hQinv, Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hQorth
  have hpoint : (fun X : Matrix (Fin (m + 1)) (Fin d) ℝ ↦
      dotProduct u ((X * Xᵀ)⁻¹ *ᵥ u)) =
      (fun B : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
          (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) 0 0) ∘
        ((Matrix.GeneralLinearGroup.symmetricCongruence Q⁻¹) ∘
          (TauCeti.symmetricInv ∘
            fun X : Matrix (Fin (m + 1)) (Fin d) ℝ ↦
              TauCeti.Probability.wishartGram
                fun r : Fin d ↦ WithLp.toLp 2 fun i : Fin (m + 1) ↦ X i r)) := by
    funext X
    simp only [Function.comp_apply, Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
      TauCeti.coe_symmetricInv, coe_wishartGram_cols]
    rw [Matrix.coe_units_inv, hQinv, Matrix.transpose_transpose, ← hQe₀]
    have hcol : (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ Pi.single 0 1 =
        fun i ↦ (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i 0 := by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hmeas1 : Measurable (fun X : Matrix (Fin (m + 1)) (Fin d) ℝ ↦
      TauCeti.Probability.wishartGram
        fun r : Fin d ↦ WithLp.toLp 2 fun i : Fin (m + 1) ↦ X i r) :=
    TauCeti.Probability.measurable_wishartGram.comp
      (Measurable.of_eval fun r ↦ (measurable_toLp_fin (m + 1)).comp
        (Measurable.of_eval fun i ↦ (measurable_pi_apply r).comp (measurable_pi_apply i)))
  have hmeas2 : Measurable (TauCeti.symmetricInv (p := m + 1)) :=
    TauCeti.measurable_symmetricInv
  have hmeas3 : Measurable (Matrix.GeneralLinearGroup.symmetricCongruence Q⁻¹) :=
    (Matrix.GeneralLinearGroup.symmetricCongruence Q⁻¹).continuous.measurable
  have hmeas4 : Measurable (fun B : selfAdjoint.submodule ℝ
      (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ↦
        (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) 0 0) :=
    selfAdjoint.measurable_coe_apply 0 0
  rw [hpoint, ← Measure.map_map hmeas4 (hmeas3.comp (hmeas2.comp hmeas1)),
    ← Measure.map_map hmeas3 (hmeas2.comp hmeas1),
    ← Measure.map_map hmeas2 hmeas1,
    (hasLaw_wishartGram_stdGaussianMatrix hmd).map_eq]
  have hIW : (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).map TauCeti.symmetricInv =
      TauCeti.Probability.inverseWishartMeasure (d : ℝ) 1 := by
    rw [TauCeti.Probability.inverseWishartMeasure_def, inv_one]
  rw [hIW, TauCeti.Probability.map_symmetricCongruence_inverseWishartMeasure, Matrix.mul_one,
    hQinv_orth, TauCeti.Probability.map_coe_apply_inverseWishartMeasure_one]
  have hle : ((m + 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hmd
  linarith

private theorem integrable_dotProduct_inv_pow_stdGaussianMatrix {m d k : ℕ} (hmd : m + 1 ≤ d)
    {u : Fin (m + 1) → ℝ} (hu : dotProduct u u = 1)
    (hk : (k : ℝ) < (((d : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / 2)) :
    Integrable (fun X : Matrix (Fin (m + 1)) (Fin d) ℝ ↦
        (dotProduct u ((X * Xᵀ)⁻¹ *ᵥ u)) ^ k)
      (TauCeti.Probability.stdGaussianMatrix (m + 1) d) := by
  have hint : Integrable (fun t : ℝ ↦ t ^ k)
      (TauCeti.Probability.inverseGammaMeasure
        (((d : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / 2) (1 / 2)) := by
    refine (TauCeti.Probability.integrable_pow_inverseGammaMeasure_iff ?_ (by norm_num) k).2 hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← map_dotProduct_inv_mul_transpose_stdGaussianMatrix hmd hu] at hint
  exact (integrable_map_measure ((continuous_pow k).measurable.aestronglyMeasurable)
    (measurable_dotProduct_inv m d u).aemeasurable).1 hint

private theorem integral_dotProduct_inv_stdGaussianMatrix {m d : ℕ} (hmd : (m + 1) + 2 ≤ d)
    {u : Fin (m + 1) → ℝ} (hu : dotProduct u u = 1) :
    ∫ X : Matrix (Fin (m + 1)) (Fin d) ℝ, dotProduct u ((X * Xᵀ)⁻¹ *ᵥ u)
        ∂TauCeti.Probability.stdGaussianMatrix (m + 1) d =
      1 / ((d : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) := by
  have hcast : ((m + 1 : ℕ) : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hmd
  have hshape : 1 < (((d : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / 2) := by linarith
  have h := integral_map (μ := TauCeti.Probability.stdGaussianMatrix (m + 1) d)
    (measurable_dotProduct_inv m d u).aemeasurable (aestronglyMeasurable_id (α := ℝ))
  simp only [id_eq] at h
  rw [← h, map_dotProduct_inv_mul_transpose_stdGaussianMatrix (by omega) hu,
    TauCeti.Probability.integral_id_inverseGammaMeasure (by norm_num) hshape]
  have hne : (d : ℝ) - ((m + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hsub : (((d : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / 2 - 1) =
      ((d : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) / 2 := by ring
  rw [hsub]; field_simp

private theorem integral_dotProduct_inv_sq_stdGaussianMatrix {m d : ℕ} (hmd : (m + 1) + 4 ≤ d)
    {u : Fin (m + 1) → ℝ} (hu : dotProduct u u = 1) :
    ∫ X : Matrix (Fin (m + 1)) (Fin d) ℝ, (dotProduct u ((X * Xᵀ)⁻¹ *ᵥ u)) ^ 2
        ∂TauCeti.Probability.stdGaussianMatrix (m + 1) d =
      1 / (((d : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) * ((d : ℝ) - ((m + 1 : ℕ) : ℝ) - 3)) := by
  have hcast : ((m + 1 : ℕ) : ℝ) + 4 ≤ (d : ℝ) := by exact_mod_cast hmd
  have hshape : 2 < (((d : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / 2) := by linarith
  have h := integral_map (μ := TauCeti.Probability.stdGaussianMatrix (m + 1) d)
    (measurable_dotProduct_inv m d u).aemeasurable
    ((continuous_pow 2).measurable.aestronglyMeasurable)
  rw [← h, map_dotProduct_inv_mul_transpose_stdGaussianMatrix (by omega) hu,
    TauCeti.Probability.integral_sq_inverseGammaMeasure (by norm_num) hshape]
  have hne1 : (d : ℝ) - ((m + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hne3 : (d : ℝ) - ((m + 1 : ℕ) : ℝ) - 3 ≠ 0 := by linarith
  have hsub1 : (((d : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / 2 - 1) =
      ((d : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) / 2 := by ring
  have hsub2 : (((d : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / 2 - 2) =
      ((d : ℝ) - ((m + 1 : ℕ) : ℝ) - 3) / 2 := by ring
  rw [hsub1, hsub2]; field_simp

private theorem exists_unit_dir {m : ℕ} {ω : Fin (m + 1) → ℝ} (hω : ω ≠ 0) :
    ∃ (r : ℝ) (u : Fin (m + 1) → ℝ), 0 < r ∧ dotProduct u u = 1 ∧ ω = r • u := by
  have hr_pos : 0 < ‖WithLp.toLp 2 ω‖ := norm_pos_iff.mpr fun h ↦ hω (congrArg WithLp.ofLp h)
  refine ⟨‖WithLp.toLp 2 ω‖, ‖WithLp.toLp 2 ω‖⁻¹ • ω, hr_pos, ?_, ?_⟩
  · have hnorm_sq : ‖WithLp.toLp 2 ω‖ ^ 2 = dotProduct ω ω := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hnorm_sq]
    have hr_ne : ‖WithLp.toLp 2 ω‖ ≠ 0 := hr_pos.ne'
    calc ‖WithLp.toLp 2 ω‖⁻¹ * (‖WithLp.toLp 2 ω‖⁻¹ * ‖WithLp.toLp 2 ω‖ ^ 2)
        = (‖WithLp.toLp 2 ω‖⁻¹ * ‖WithLp.toLp 2 ω‖) *
            (‖WithLp.toLp 2 ω‖⁻¹ * ‖WithLp.toLp 2 ω‖) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hr_ne, one_mul]
  · rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]

private theorem norm_sq_smul_unit {m : ℕ} (r : ℝ) {u : Fin (m + 1) → ℝ} (hu : dotProduct u u = 1) :
    ‖WithLp.toLp 2 (r • u)‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin (m + 1), (r * u i) ^ 2 = r ^ 2 * dotProduct u u := by
    simp [dotProduct, sq, Finset.mul_sum, mul_assoc, mul_left_comm]
  rw [hsum, hu, mul_one]

private theorem ae_norm_sq_pinv_mulVec_eq {m d : ℕ} (hmd : m + 1 ≤ d)
    {ω u : Fin (m + 1) → ℝ} {r : ℝ} (hω_eq : ω = r • u) :
    (fun X : Matrix (Fin (m + 1)) (Fin d) ℝ ↦ ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 2) =ᵐ[
        TauCeti.Probability.stdGaussianMatrix (m + 1) d]
      fun X ↦ r ^ 2 * dotProduct u ((X * Xᵀ)⁻¹ *ᵥ u) := by
  filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix hmd] with X hX
  rw [norm_sq_pinv_mulVec_eq_dotProduct_inv hX, hω_eq]
  simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sq, mul_assoc]

private theorem ae_norm_pow_four_pinv_mulVec_eq {m d : ℕ} (hmd : m + 1 ≤ d)
    {ω u : Fin (m + 1) → ℝ} {r : ℝ} (hω_eq : ω = r • u) :
    (fun X : Matrix (Fin (m + 1)) (Fin d) ℝ ↦ ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 4) =ᵐ[
        TauCeti.Probability.stdGaussianMatrix (m + 1) d]
      fun X ↦ r ^ 4 * (dotProduct u ((X * Xᵀ)⁻¹ *ᵥ u)) ^ 2 := by
  filter_upwards [ae_norm_sq_pinv_mulVec_eq hmd hω_eq] with X hsq
  calc ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 4
      = (‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 2) ^ 2 := by ring
    _ = (r ^ 2 * dotProduct u ((X * Xᵀ)⁻¹ *ᵥ u)) ^ 2 := by rw [hsq]
    _ = r ^ 4 * (dotProduct u ((X * Xᵀ)⁻¹ *ᵥ u)) ^ 2 := by ring

/-- **Integrability of squared pseudoinverse norm under `stdGaussianMatrix`.** For `1 ≤ n`,
`n + 2 ≤ d`, and any vector `ω : Fin n → ℝ`, `X ↦ ‖X^\dagger ω‖₂²` is integrable under
`TauCeti.Probability.stdGaussianMatrix n d`. -/
theorem integrable_norm_sq_pinv_mulVec_stdGaussianMatrix {n d : ℕ} (hn : 1 ≤ n)
    (hnd : n + 2 ≤ d) (ω : Fin n → ℝ) :
    Integrable (fun X : Matrix (Fin n) (Fin d) ℝ ↦ ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 2)
      (TauCeti.Probability.stdGaussianMatrix n d) := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r, u, _, hu, hω_eq⟩ := exists_unit_dir hω
    have hcast : ((m + 1 : ℕ) : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hnd
    have hk : ((1 : ℕ) : ℝ) < (((d : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / 2) := by
      rw [Nat.cast_one]
      linarith
    have hint := integrable_dotProduct_inv_pow_stdGaussianMatrix
      (m := m) (d := d) (k := 1) (by omega) hu hk
    simp only [pow_one] at hint
    exact (integrable_congr (ae_norm_sq_pinv_mulVec_eq (by omega) hω_eq)).mpr
      (hint.const_mul (r ^ 2))

/-- **Exact directional second moment of `X^\dagger ω`.** For `1 ≤ n`, `n + 2 ≤ d`, and any
vector `ω : Fin n → ℝ`,
`𝔼_X ‖X^\dagger ω‖₂² = ‖ω‖₂² / (d - n - 1)`. -/
theorem integral_norm_sq_pinv_mulVec_stdGaussianMatrix {n d : ℕ} (hn : 1 ≤ n) (hnd : n + 2 ≤ d)
    (ω : Fin n → ℝ) :
    ∫ X, ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 2 ∂TauCeti.Probability.stdGaussianMatrix n d =
      ‖WithLp.toLp 2 ω‖ ^ 2 / ((d : ℝ) - (n : ℝ) - 1) := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r, u, _, hu, hω_eq⟩ := exists_unit_dir hω
    rw [integral_congr_ae (ae_norm_sq_pinv_mulVec_eq (by omega) hω_eq), integral_const_mul,
      integral_dotProduct_inv_stdGaussianMatrix hnd hu, hω_eq, norm_sq_smul_unit r hu]
    ring

/-- **Integrability of fourth-power pseudoinverse norm under `stdGaussianMatrix`.** For `1 ≤ n`,
`n + 4 ≤ d`, and any vector `ω : Fin n → ℝ`, `X ↦ ‖X^\dagger ω‖₂⁴` is integrable under
`TauCeti.Probability.stdGaussianMatrix n d`. -/
theorem integrable_norm_pow_four_pinv_mulVec_stdGaussianMatrix {n d : ℕ} (hn : 1 ≤ n)
    (hnd : n + 4 ≤ d) (ω : Fin n → ℝ) :
    Integrable (fun X : Matrix (Fin n) (Fin d) ℝ ↦ ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 4)
      (TauCeti.Probability.stdGaussianMatrix n d) := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r, u, _, hu, hω_eq⟩ := exists_unit_dir hω
    have hcast : ((m + 1 : ℕ) : ℝ) + 4 ≤ (d : ℝ) := by exact_mod_cast hnd
    have hk : ((2 : ℕ) : ℝ) < (((d : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / 2) := by
      rw [Nat.cast_ofNat]
      linarith
    have hint := integrable_dotProduct_inv_pow_stdGaussianMatrix
      (m := m) (d := d) (k := 2) (by omega) hu hk
    exact (integrable_congr (ae_norm_pow_four_pinv_mulVec_eq (by omega) hω_eq)).mpr
      (hint.const_mul (r ^ 4))

/-- **Exact directional fourth moment of `X^\dagger ω`.** For `1 ≤ n`, `n + 4 ≤ d`, and any
vector `ω : Fin n → ℝ`,
`𝔼_X ‖X^\dagger ω‖₂⁴ = ‖ω‖₂⁴ / ((d - n - 1)(d - n - 3))`. -/
theorem integral_norm_pow_four_pinv_mulVec_stdGaussianMatrix {n d : ℕ} (hn : 1 ≤ n)
    (hnd : n + 4 ≤ d) (ω : Fin n → ℝ) :
    ∫ X, ‖WithLp.toLp 2 (X.pinv *ᵥ ω)‖ ^ 4 ∂TauCeti.Probability.stdGaussianMatrix n d =
      ‖WithLp.toLp 2 ω‖ ^ 4 / (((d : ℝ) - (n : ℝ) - 1) * ((d : ℝ) - (n : ℝ) - 3)) := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r, u, _, hu, hω_eq⟩ := exists_unit_dir hω
    rw [integral_congr_ae (ae_norm_pow_four_pinv_mulVec_eq (by omega) hω_eq), integral_const_mul,
      integral_dotProduct_inv_sq_stdGaussianMatrix hnd hu, hω_eq]
    have hu4 : ‖WithLp.toLp 2 (r • u)‖ ^ 4 = r ^ 4 := by
      calc ‖WithLp.toLp 2 (r • u)‖ ^ 4
          = (‖WithLp.toLp 2 (r • u)‖ ^ 2) ^ 2 := by ring
        _ = (r ^ 2) ^ 2 := by rw [norm_sq_smul_unit r hu]
        _ = r ^ 4 := by ring
    rw [hu4]
    ring

/-- **Expected trace of `(X * Xᵀ)⁻¹` under `TauCeti.Probability.stdGaussianMatrix n d`.** For
`n + 2 ≤ d`, `𝔼_X tr((X Xᵀ)⁻¹) = n / (d - n - 1)`. -/
theorem integral_trace_inv_mul_transpose_stdGaussianMatrix {n d : ℕ} (hnd : n + 2 ≤ d) :
    ∫ X, (X * Xᵀ)⁻¹.trace ∂TauCeti.Probability.stdGaussianMatrix n d =
      (n : ℝ) / ((d : ℝ) - (n : ℝ) - 1) := by
  rcases n with _ | m
  · simp
  · have hdiag : ∀ i : Fin (m + 1),
        Integrable (fun X : Matrix (Fin (m + 1)) (Fin d) ℝ ↦ (X * Xᵀ)⁻¹ i i)
          (TauCeti.Probability.stdGaussianMatrix (m + 1) d) ∧
        ∫ X : Matrix (Fin (m + 1)) (Fin d) ℝ, (X * Xᵀ)⁻¹ i i
            ∂TauCeti.Probability.stdGaussianMatrix (m + 1) d =
          1 / ((d : ℝ) - ((m + 1 : ℕ) : ℝ) - 1) := by
      intro i
      have hi : dotProduct (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := by
        simp [dotProduct, Pi.single_apply]
      have hdot_eq : (fun X : Matrix (Fin (m + 1)) (Fin d) ℝ ↦ (X * Xᵀ)⁻¹ i i) =
          fun X ↦ dotProduct (Pi.single i (1 : ℝ)) ((X * Xᵀ)⁻¹ *ᵥ Pi.single i (1 : ℝ)) := by
        funext X; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hdot_eq]
      refine ⟨?_, integral_dotProduct_inv_stdGaussianMatrix hnd hi⟩
      have hcast : ((m + 1 : ℕ) : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hnd
      simpa only [pow_one] using
        integrable_dotProduct_inv_pow_stdGaussianMatrix (m := m) (d := d) (k := 1)
          (by omega) hi (by linarith)
    simp only [Matrix.trace, Matrix.diag]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hdiag i).1]
    simp_rw [(hdiag _).2]
    simp [div_eq_mul_inv]

/-- **Expected normalized inverse squared singular value (`Arxiv.tex` line 261).** For `1 ≤ n`
and `n + 2 ≤ d`,
`𝔼_X ((1 / n) ∑ i : Fin n, σᵢ⁻²) = 1 / (d - n - 1)`. -/
theorem integral_mean_inv_sq_singularValues {n d : ℕ} (hn : 1 ≤ n) (hnd : n + 2 ≤ d) :
    ∫ X, (n : ℝ)⁻¹ *
        ∑ i : Fin n, ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2
      ∂TauCeti.Probability.stdGaussianMatrix n d =
      1 / ((d : ℝ) - (n : ℝ) - 1) := by
  have hae :
      (fun X : Matrix (Fin n) (Fin d) ℝ ↦
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((Matrix.toEuclideanLin X).singularValues i)⁻¹ ^ 2)
        =ᵐ[TauCeti.Probability.stdGaussianMatrix n d]
        fun X ↦ (n : ℝ)⁻¹ * (X * Xᵀ)⁻¹.trace := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix (by omega : n ≤ d)] with X hX
    rw [trace_inv_mul_transpose_eq_sum_inv_sq_singularValues (by omega) hX]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_trace_inv_mul_transpose_stdGaussianMatrix hnd]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hcast : (n : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hnd
  have hsub_ne : (d : ℝ) - (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

end InverseWishartMoments

end Papers.arxiv_2103_10949
