module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Julianne Chung, Matthias
   Chung, Lars Ruthotto, "slimTrain---A Stochastic Approximation Method for Training Separable
   Deep Neural Networks", arXiv:2109.14002, https://arxiv.org/abs/2109.14002, DOI:
   https://doi.org/10.1137/21m1452512. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14002.SeparableVarPro
public import Papers.arxiv_2109_14002.KroneckerLayer
public import Papers.arxiv_2109_14002.ResNet
public import Papers.arxiv_2109_14002.Autoencoder
public import PaperLib.NumericalAnalysis.LinearAlgebra.SampledTikhonov
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix

/-!
# Efficient Implementation Identities and Numerical Benchmark Regimes for `slimTrain`

Formalization of Section 3.3 and Sections 4.1–4.3
of Newman, Chung, Chung, and Ruthotto (`arXiv:2109.14002`):

1. **Section 3.3 implementation**: orthogonal and thin-SVD spectral factor reuse across `Λ`,
   unbiased Hutchinson trace estimation on Rademacher `±1` probes, and single-pass `p × p` Gram
   and cross-vector sufficiency for linear-operator layers.
2. **Sections 4.1 & 4.3 benchmarks, regimes, and asymptotics**: MATLAB's `peaksFn`, under- and
   overdetermined window regimes across `peaks`, `CDR`, and MNIST autoencoders, stagnation as
   `Λ → +∞`, and memoryless minimum-norm batch interpolation as `Λ → 0⁺`.
3. **Section 4.2 discrete CDR PDE surrogate**: non-symmetric stiffness matrix `cdrOperator`,
   coercivity and `IsUnit` well-posedness, unique state `cdrState`, observable map `cdrObservable`,
   ResNet `separableLSObj` specialization, and a `Fin 2` non-self-adjoint witness.

## Main declarations

- `Papers.arxiv_2109_14002.exists_orthogonal_spectral_factorization`,
  `Papers.arxiv_2109_14002.sampledTikNormal_eq_orthogonal_diagonal`,
  `Papers.arxiv_2109_14002.sampledTikInvCurvature_eq_orthogonal_diagonal`,
  `Papers.arxiv_2109_14002.trace_sampledTikInfluence_eq_sum_precomputed`,
  `Papers.arxiv_2109_14002.integral_dotProduct_mulVec_eq_trace_of_popGram_eq_one`,
  `Papers.arxiv_2109_14002.integral_rademacherFin2_eq_trace`,
  `Papers.arxiv_2109_14002.sampledTikStep_eq_of_gram_and_rhs_eq`.
- `Papers.arxiv_2109_14002.peaksFn`, `Papers.arxiv_2109_14002.contDiff_peaksFn`,
  `Papers.arxiv_2109_14002.peaksFn_nonconstant_on_box`,
  `Papers.arxiv_2109_14002.IsUnderdeterminedWindow`,
  `Papers.arxiv_2109_14002.IsOverdeterminedWindow`,
  `Papers.arxiv_2109_14002.peaks_window_regimes`, `Papers.arxiv_2109_14002.cdr_window_regimes`,
  `Papers.arxiv_2109_14002.tendsto_sampledTikStep_atTop_zero`,
  `Papers.arxiv_2109_14002.tendsto_sampledTikStep_nhdsWithin_zero_interp`,
  `Papers.arxiv_2109_14002.sampledTikStep_zero_mem_zero_lamPrev_eq_tikhonovMatrix`,
  `Papers.arxiv_2109_14002.tendsto_sampledTikStep_nhdsWithin_zero_eq_pinv`,
  `Papers.arxiv_2109_14002.minNorm_batch_interpolant_eq_pinv`.
- `Papers.arxiv_2109_14002.cdrOperator`, `Papers.arxiv_2109_14002.isUnit_cdrOperator`,
  `Papers.arxiv_2109_14002.cdrState`, `Papers.arxiv_2109_14002.cdrObservable`,
  `Papers.arxiv_2109_14002.cdrOperator_mulVec_sub_eq_zero_iff`,
  `Papers.arxiv_2109_14002.cdr_resnet_separableLSObj`,
  `Papers.arxiv_2109_14002.exists_nondegenerate_cdr_fin_two`.

## Source correspondence

Corresponds to `slimTrain_arXiv.tex`:
- Sec. 3.3 (`\label{sec:implementation}`, lines 405–410): `spectral_factor_of_thin_svd`,
  `exists_orthogonal_spectral_factorization`, `sampledTikNormal_eq_orthogonal_diagonal`,
  `sampledTikInvCurvature_eq_orthogonal_diagonal`, `trace_sampledTikInfluence_eq_sum_precomputed`,
  `integral_dotProduct_mulVec_eq_trace_of_popGram_eq_one`, `integral_rademacherFin2_eq_trace`,
  `integral_hutchinson_sampledTikInfluence`, `sampledTikStep_eq_of_gram_and_rhs_eq`,
  `trace_sampledTikInfluence_eq_of_gram_eq`, `sampledTikStep_linearOpDesignMatrix_eq_of_gram_eq`.
- Secs. 4.1 & 4.3 (`\label{sec:peaks}`, lines 424–465; `\label{sec:autoencoder}`, line 581):
  `peaksFn`, `contDiff_peaksFn`, `peaksFn_nonconstant_on_box`, `IsUnderdeterminedWindow`,
  `IsOverdeterminedWindow`, `peaks_window_regimes`, `cdr_window_regimes`,
  `mnist_autoencoder_window_regime`, `tendsto_sampledTikStep_atTop_zero`,
  `minNorm_batch_interpolant`, `tendsto_sampledTikStep_nhdsWithin_zero_interp`,
  `sampledTikStep_zero_mem_zero_lamPrev_eq_tikhonovMatrix`,
  `tendsto_sampledTikStep_nhdsWithin_zero_eq_pinv`, `minNorm_batch_interpolant_eq_pinv`.
- Sec. 4.2 (`\label{sec:surrogate}`, lines 467–542): `cdrOperator`, `isUnit_cdrOperator`,
  `dotProduct_cdrOperator_mulVec_pos`, `cdrState`, `cdrOperator_mulVec_sub_eq_zero_iff`,
  `cdrObservable`, `cdr_resnet_separableLSObj`, `exists_nondegenerate_cdr_fin_two`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2109_14002

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Section 3.3: Spectral Factor Reuse, Hutchinson Trace, and Gram Sufficiency -/

section SpectralFactorReuse
variable {p q r n : Type*} [Fintype p] [Fintype q] [Fintype r] [Fintype n] [DecidableEq n]

/-- Thin-SVD Gram reduction: if `Sᵀ * S = Mᵀ * M + Aᵀ * A` and `S = V * Matrix.diagonal σ * Uᵀ`
with `Vᵀ * V = 1`, then `Mᵀ * M + Aᵀ * A = U * Matrix.diagonal (fun i ↦ σ i ^ 2) * Uᵀ`. -/
theorem spectral_factor_of_thin_svd {M : Matrix p n ℝ} {A : Matrix q n ℝ} {S V : Matrix r n ℝ}
    {U : Matrix n n ℝ} {σ : n → ℝ} (hS : Sᵀ * S = Mᵀ * M + Aᵀ * A)
    (hsvd : S = V * Matrix.diagonal σ * Uᵀ) (hV : Vᵀ * V = 1) :
    Mᵀ * M + Aᵀ * A = U * Matrix.diagonal (fun i ↦ σ i ^ 2) * Uᵀ ∧ ∀ i, 0 ≤ σ i ^ 2 := by
  refine ⟨?_, fun i ↦ sq_nonneg (σ i)⟩
  have htr : (V * Matrix.diagonal σ * Uᵀ)ᵀ = U * Matrix.diagonal σ * Vᵀ := by
    simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [← hS, hsvd]
  calc (V * Matrix.diagonal σ * Uᵀ)ᵀ * (V * Matrix.diagonal σ * Uᵀ)
      = U * Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal σ * Uᵀ := by
        rw [htr]; simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal σ * Matrix.diagonal σ) * Uᵀ := by
        rw [hV, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by rw [diagonal_mul_diagonal]; simp_rw [sq]

/-- **Unconditional Orthogonal Spectral Factorization**: every `M : Matrix p n ℝ` and
`A : Matrix q n ℝ` admit orthogonal `U` and nonnegative `d` with
`Mᵀ * M + Aᵀ * A = U * Matrix.diagonal d * Uᵀ`. -/
theorem exists_orthogonal_spectral_factorization (M : Matrix p n ℝ) (A : Matrix q n ℝ) :
    ∃ (U : Matrix n n ℝ) (d : n → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 ≤ d i) ∧
      Mᵀ * M + Aᵀ * A = U * Matrix.diagonal d * Uᵀ := by
  have hM : (Mᵀ * M).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  have hA : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  have hpsd : (Mᵀ * M + Aᵀ * A).PosSemidef := hM.add hA
  let Uu := hpsd.isHermitian.eigenvectorUnitary
  refine ⟨(Uu : Matrix n n ℝ), hpsd.isHermitian.eigenvalues, ?_, ?_, hpsd.eigenvalues_nonneg, ?_⟩
  · simpa [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self Uu
  · simpa [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self Uu
  · simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hpsd.isHermitian.spectral_theorem

/-- **Shifted Normal Matrix Spectral Reuse**: given `U * Uᵀ = 1` and
`Mᵀ * M + Aᵀ * A = U * Matrix.diagonal d * Uᵀ`, `sampledTikNormal` shifts `d` by `Λ + Λ_prev`. -/
theorem sampledTikNormal_eq_orthogonal_diagonal {M : Matrix p n ℝ} {A : Matrix q n ℝ}
    {U : Matrix n n ℝ} {d : n → ℝ} (hU : U * Uᵀ = 1)
    (hfact : Mᵀ * M + Aᵀ * A = U * Matrix.diagonal d * Uᵀ) (Λ Λ_prev : ℝ) :
    Matrix.sampledTikNormal M A Λ Λ_prev =
      U * Matrix.diagonal (fun i ↦ (Λ + Λ_prev) + d i) * Uᵀ := by
  have hconst : Matrix.diagonal (fun _ : n ↦ Λ + Λ_prev) = (Λ + Λ_prev) • (1 : Matrix n n ℝ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hshift : (Λ + Λ_prev) • (1 : Matrix n n ℝ) =
      U * Matrix.diagonal (fun _ : n ↦ Λ + Λ_prev) * Uᵀ := by
    rw [hconst, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  have hdiag : Matrix.diagonal (fun _ : n ↦ Λ + Λ_prev) + Matrix.diagonal d =
      Matrix.diagonal (fun i ↦ (Λ + Λ_prev) + d i) := by
    ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
  rw [Matrix.sampledTikNormal_def, hshift, hfact, ← Matrix.add_mul, ← Matrix.mul_add, hdiag]

/-- **Inverse-Curvature Spectral Reuse**: whenever `0 < Λ + Λ_prev`, `sampledTikInvCurvature`
inverts only the shifted eigenvalues `((Λ + Λ_prev) + d i)⁻¹` while reusing `U`. -/
theorem sampledTikInvCurvature_eq_orthogonal_diagonal {M : Matrix p n ℝ} {A : Matrix q n ℝ}
    {U : Matrix n n ℝ} {d : n → ℝ} (hU : U * Uᵀ = 1) (hUt : Uᵀ * U = 1)
    (hd : ∀ i, 0 ≤ d i) (hfact : Mᵀ * M + Aᵀ * A = U * Matrix.diagonal d * Uᵀ)
    {Λ Λ_prev : ℝ} (hΛ : 0 < Λ + Λ_prev) :
    Matrix.sampledTikInvCurvature M A Λ Λ_prev =
      U * Matrix.diagonal (fun i ↦ ((Λ + Λ_prev) + d i)⁻¹) * Uᵀ := by
  rw [Matrix.sampledTikInvCurvature_def, sampledTikNormal_eq_orthogonal_diagonal hU hfact Λ Λ_prev]
  refine Matrix.inv_eq_right_inv ?_
  have hdiag : Matrix.diagonal (fun i : n ↦ (Λ + Λ_prev) + d i) *
      Matrix.diagonal (fun i : n ↦ ((Λ + Λ_prev) + d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : n ↦ ((Λ + Λ_prev) + d i) * ((Λ + Λ_prev) + d i)⁻¹) = fun _ ↦ 1 := by
      ext i; exact mul_inv_cancel₀ (by linarith [hd i])
    rw [h1, Matrix.diagonal_one]
  calc (U * Matrix.diagonal (fun i ↦ (Λ + Λ_prev) + d i) * Uᵀ) *
        (U * Matrix.diagonal (fun i ↦ ((Λ + Λ_prev) + d i)⁻¹) * Uᵀ)
      = U * Matrix.diagonal (fun i ↦ (Λ + Λ_prev) + d i) * (Uᵀ * U) *
          Matrix.diagonal (fun i ↦ ((Λ + Λ_prev) + d i)⁻¹) * Uᵀ := by simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i ↦ (Λ + Λ_prev) + d i) *
          Matrix.diagonal (fun i ↦ ((Λ + Λ_prev) + d i)⁻¹)) * Uᵀ := by
        rw [hUt, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [hdiag, Matrix.mul_one, hU]

/-- **`O(|n|)` Precomputed Influence-Trace Formula for `sGCV`**: once `A * U` is precomputed,
`(sampledTikInfluence M A Λ Λ_prev).trace` evaluates in `O(|n|)` scalar operations per `Λ`. -/
theorem trace_sampledTikInfluence_eq_sum_precomputed {M : Matrix p n ℝ} {A : Matrix q n ℝ}
    {U : Matrix n n ℝ} {d : n → ℝ} (hU : U * Uᵀ = 1) (hUt : Uᵀ * U = 1)
    (hd : ∀ i, 0 ≤ d i) (hfact : Mᵀ * M + Aᵀ * A = U * Matrix.diagonal d * Uᵀ)
    {Λ Λ_prev : ℝ} (hΛ : 0 < Λ + Λ_prev) :
    (Matrix.sampledTikInfluence M A Λ Λ_prev).trace =
      ∑ i : n, ((Λ + Λ_prev) + d i)⁻¹ * (∑ s : q, (A * U) s i ^ 2) := by
  rw [Matrix.sampledTikInfluence_def,
    sampledTikInvCurvature_eq_orthogonal_diagonal hU hUt hd hfact hΛ]
  have hprod : A * (U * Matrix.diagonal (fun i ↦ ((Λ + Λ_prev) + d i)⁻¹) * Uᵀ) * Aᵀ =
      (A * U) * Matrix.diagonal (fun i ↦ ((Λ + Λ_prev) + d i)⁻¹) * (A * U)ᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hprod, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
end SpectralFactorReuse

section HutchinsonEstimator
/-- **Unbiased Isotropic / Hutchinson Stochastic Trace Estimator**: for any `H : Matrix q q ℝ` and
probe `z : Ω → EuclideanSpace ℝ q` with integrable second moments satisfying `popGram μ z = 1`,
`E[zᵀ H z] = H.trace`. -/
theorem integral_dotProduct_mulVec_eq_trace_of_popGram_eq_one {Ω q : Type*} [MeasurableSpace Ω]
    [Fintype q] [DecidableEq q] {μ : Measure Ω} (H : Matrix q q ℝ)
    {z : Ω → EuclideanSpace ℝ q} (hz : ∀ i j, Integrable (fun ω ↦ z ω i * z ω j) μ)
    (hiso : popGram μ z = 1) : (∫ ω, (fun i ↦ z ω i) ⬝ᵥ (H *ᵥ fun i ↦ z ω i) ∂μ) = H.trace := by
  have hpt : ∀ ω, (fun i ↦ z ω i) ⬝ᵥ (H *ᵥ fun i ↦ z ω i) =
      ∑ i : q, ∑ j : q, H i j * (z ω i * z ω j) := fun ω ↦ by
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpt]; rw [integral_finsetSum univ fun i _ ↦
    integrable_finsetSum univ fun j _ ↦ (hz i j).const_mul (H i j)]
  have hrow : ∀ i : q, (∫ ω, ∑ j : q, H i j * (z ω i * z ω j) ∂μ) = H i i := fun i ↦ by
    rw [integral_finsetSum univ fun j _ ↦ (hz i j).const_mul (H i j)]
    have hsum : (∑ j : q, ∫ ω, H i j * (z ω i * z ω j) ∂μ) =
        ∑ j : q, H i j * (1 : Matrix q q ℝ) i j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, ← popGram_apply, hiso]
    rw [hsum]; simp [Matrix.one_apply]
  simp_rw [hrow, Matrix.trace, Matrix.diag_apply]

/-- **Matrix-Free Hutchinson Estimator for `sGCV`**: an isotropic probe `popGram μ z = 1` on a
probability space yields unbiased estimators of `(sampledTikInfluence).trace` and `sGcvDenom`. -/
theorem integral_hutchinson_sampledTikInfluence {Ω p q n : Type*} [MeasurableSpace Ω]
    [Fintype p] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    (Λ Λ_prev : ℝ) {z : Ω → EuclideanSpace ℝ q}
    (hz : ∀ i j, Integrable (fun ω ↦ z ω i * z ω j) μ) (hiso : popGram μ z = 1) :
    (∫ ω, (fun i ↦ z ω i) ⬝ᵥ (Matrix.sampledTikInfluence M A Λ Λ_prev *ᵥ fun i ↦ z ω i) ∂μ) =
      (Matrix.sampledTikInfluence M A Λ Λ_prev).trace ∧
    (∫ ω, ((Fintype.card q : ℝ) - (fun i ↦ z ω i) ⬝ᵥ
        (Matrix.sampledTikInfluence M A Λ Λ_prev *ᵥ fun i ↦ z ω i)) ∂μ) =
      Matrix.sGcvDenom M A Λ Λ_prev := by
  set H := Matrix.sampledTikInfluence M A Λ Λ_prev
  have htr := integral_dotProduct_mulVec_eq_trace_of_popGram_eq_one H hz hiso
  have hquad_int : Integrable (fun ω ↦ (fun i ↦ z ω i) ⬝ᵥ (H *ᵥ fun i ↦ z ω i)) μ := by
    have hpt : (fun ω ↦ (fun i ↦ z ω i) ⬝ᵥ (H *ᵥ fun i ↦ z ω i)) =
        fun ω ↦ ∑ i : q, ∑ j : q, H i j * (z ω i * z ω j) := by
      ext ω; simp only [dotProduct, Matrix.mulVec, mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpt]; exact integrable_finsetSum univ fun i _ ↦
      integrable_finsetSum univ fun j _ ↦ (hz i j).const_mul (H i j)
  exact ⟨htr, by rw [integral_sub (integrable_const _) hquad_int, integral_const, probReal_univ,
    one_smul, htr, Matrix.sGcvDenom_def]⟩

/-- Uniform probability measure `(4⁻¹ : ℝ≥0∞) • Measure.count` on `Fin 2 × Fin 2`. -/
def rademacherFin2Measure : Measure (Fin 2 × Fin 2) := ((4 : ℝ≥0∞)⁻¹) • Measure.count
theorem rademacherFin2Measure_def :
    rademacherFin2Measure = ((4 : ℝ≥0∞)⁻¹) • (Measure.count : Measure (Fin 2 × Fin 2)) := by rfl

/-- Independent Rademacher `±1` probe vector `(±1, ±1)` on `Fin 2 × Fin 2`. -/
def rademacherFin2 (ω : Fin 2 × Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(if ω.1 = 0 then (1 : ℝ) else -1), (if ω.2 = 0 then (1 : ℝ) else -1)]
theorem rademacherFin2_def (ω : Fin 2 × Fin 2) : rademacherFin2 ω =
    WithLp.toLp 2 ![(if ω.1 = 0 then (1 : ℝ) else -1), (if ω.2 = 0 then (1 : ℝ) else -1)] := by rfl

/-- Concrete instantiation of the Hutchinson estimator on Rademacher `±1` probes over `Fin 2`. -/
theorem integral_rademacherFin2_eq_trace (H : Matrix (Fin 2) (Fin 2) ℝ) :
    IsProbabilityMeasure rademacherFin2Measure ∧
      popGram rademacherFin2Measure rademacherFin2 = 1 ∧
      (∫ ω, (fun i ↦ rademacherFin2 ω i) ⬝ᵥ (H *ᵥ fun i ↦ rademacherFin2 ω i)
        ∂rademacherFin2Measure) = H.trace := by
  have hprob : IsProbabilityMeasure rademacherFin2Measure := ⟨by
    suffices (4 : ℝ≥0∞)⁻¹ * 4 = 1 by
      simpa [rademacherFin2Measure_def, smul_apply, Fintype.card_prod] using this
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  have hint : ∀ i j : Fin 2,
      Integrable (fun ω ↦ rademacherFin2 ω i * rademacherFin2 ω j) rademacherFin2Measure :=
    fun _ _ ↦ Integrable.of_finite
  have hiso : popGram rademacherFin2Measure rademacherFin2 = 1 := by
    ext i j
    rw [popGram_apply, rademacherFin2Measure_def, integral_smul_measure, integral_fintype]
    · fin_cases i <;> fin_cases j <;>
        simp [rademacherFin2, Fintype.sum_prod_type, Fin.sum_univ_two, ENNReal.toReal_inv] <;>
        norm_num
    · exact Integrable.of_finite
  exact ⟨hprob, hiso, integral_dotProduct_mulVec_eq_trace_of_popGram_eq_one H hint hiso⟩
end HutchinsonEstimator

section GramSufficiency
variable {p q₁ q₂ n : Type*} [Fintype p] [Fintype q₁] [Fintype q₂] [Fintype n] [DecidableEq n]

/-- **Single-Pass Gram Sufficiency for Curvature & `sGCV` Influence Trace**: `A₁ᵀ * A₁ = A₂ᵀ * A₂`
implies equality of `sampledTikNormal`, `sampledTikInvCurvature`, and `(sampledTikInfluence).trace`.
-/
theorem trace_sampledTikInfluence_eq_of_gram_eq (M : Matrix p n ℝ)
    {A₁ : Matrix q₁ n ℝ} {A₂ : Matrix q₂ n ℝ} (hG : A₁ᵀ * A₁ = A₂ᵀ * A₂) (Λ Λ_prev : ℝ) :
    Matrix.sampledTikNormal M A₁ Λ Λ_prev = Matrix.sampledTikNormal M A₂ Λ Λ_prev ∧
      Matrix.sampledTikInvCurvature M A₁ Λ Λ_prev = Matrix.sampledTikInvCurvature M A₂ Λ Λ_prev ∧
      (Matrix.sampledTikInfluence M A₁ Λ Λ_prev).trace =
        (Matrix.sampledTikInfluence M A₂ Λ Λ_prev).trace := by
  have hN : Matrix.sampledTikNormal M A₁ Λ Λ_prev = Matrix.sampledTikNormal M A₂ Λ Λ_prev := by
    rw [Matrix.sampledTikNormal_def, Matrix.sampledTikNormal_def, hG]
  have hI : Matrix.sampledTikInvCurvature M A₁ Λ Λ_prev =
      Matrix.sampledTikInvCurvature M A₂ Λ Λ_prev := by
    rw [Matrix.sampledTikInvCurvature_def, Matrix.sampledTikInvCurvature_def, hN]
  refine ⟨hN, hI, ?_⟩
  rw [Matrix.sampledTikInfluence_def, Matrix.sampledTikInfluence_def,
    Matrix.trace_mul_cycle A₁, Matrix.trace_mul_cycle A₂, hI, hG]

/-- **Single-Pass Gram & Cross-Vector Sufficiency (`\label{sec:implementation}`, line 409)**:
`Aᵀ * A` and `Aᵀ *ᵥ b` completely determine `sampledTikNormal`, `sampledTikInvCurvature`,
`sampledTikBatchGrad`, and `sampledTikStep`. -/
theorem sampledTikStep_eq_of_gram_and_rhs_eq (M : Matrix p n ℝ)
    {A₁ : Matrix q₁ n ℝ} {A₂ : Matrix q₂ n ℝ} {b₁ : q₁ → ℝ} {b₂ : q₂ → ℝ}
    (hG : A₁ᵀ * A₁ = A₂ᵀ * A₂) (hrhs : A₁ᵀ *ᵥ b₁ = A₂ᵀ *ᵥ b₂) (w_prev : n → ℝ) (Λ Λ_prev : ℝ) :
    Matrix.sampledTikNormal M A₁ Λ Λ_prev = Matrix.sampledTikNormal M A₂ Λ Λ_prev ∧
      Matrix.sampledTikInvCurvature M A₁ Λ Λ_prev = Matrix.sampledTikInvCurvature M A₂ Λ Λ_prev ∧
      Matrix.sampledTikBatchGrad A₁ b₁ w_prev Λ = Matrix.sampledTikBatchGrad A₂ b₂ w_prev Λ ∧
      Matrix.sampledTikStep M A₁ b₁ w_prev Λ Λ_prev =
        Matrix.sampledTikStep M A₂ b₂ w_prev Λ Λ_prev := by
  obtain ⟨hN, hI, _⟩ := trace_sampledTikInfluence_eq_of_gram_eq M hG Λ Λ_prev
  have hgrad : Matrix.sampledTikBatchGrad A₁ b₁ w_prev Λ =
      Matrix.sampledTikBatchGrad A₂ b₂ w_prev Λ := by
    rw [Matrix.sampledTikBatchGrad_def, Matrix.sampledTikBatchGrad_def,
      Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG, hrhs]
  exact ⟨hN, hI, hgrad, by rw [Matrix.sampledTikStep_def, Matrix.sampledTikStep_def, hI, hgrad]⟩

/-- Specialization of Gram sufficiency to `linearOpDesignMatrix K Z` (`\label{sec:implementation}`,
line 409). -/
theorem sampledTikStep_linearOpDesignMatrix_eq_of_gram_eq {m₁ m₂ n₁ n₂ b₁ b₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [Fintype b₁] [Fintype b₂]
    (M : Matrix p n ℝ) (K₁ : (n → ℝ) →ₗ[ℝ] Matrix m₁ n₁ ℝ) (Z₁ : Matrix n₁ b₁ ℝ)
    (C₁ : Matrix m₁ b₁ ℝ) (K₂ : (n → ℝ) →ₗ[ℝ] Matrix m₂ n₂ ℝ) (Z₂ : Matrix n₂ b₂ ℝ)
    (C₂ : Matrix m₂ b₂ ℝ)
    (hG : (linearOpDesignMatrix K₁ Z₁)ᵀ * linearOpDesignMatrix K₁ Z₁ =
      (linearOpDesignMatrix K₂ Z₂)ᵀ * linearOpDesignMatrix K₂ Z₂)
    (hrhs : (linearOpDesignMatrix K₁ Z₁)ᵀ *ᵥ C₁.vec = (linearOpDesignMatrix K₂ Z₂)ᵀ *ᵥ C₂.vec)
    (w_prev : n → ℝ) (Λ Λ_prev : ℝ) :
    Matrix.sampledTikStep M (linearOpDesignMatrix K₁ Z₁) C₁.vec w_prev Λ Λ_prev =
      Matrix.sampledTikStep M (linearOpDesignMatrix K₂ Z₂) C₂.vec w_prev Λ Λ_prev :=
  (sampledTikStep_eq_of_gram_and_rhs_eq M hG hrhs w_prev Λ Λ_prev).2.2.2
end GramSufficiency

/-! ### 2. Sections 4.1 & 4.3: `peaks` Benchmark, Window Regimes, and Regularization Asymptotics -/

section PeaksAndRegimes
/-- MATLAB's two-dimensional `peaks` benchmark target function (`\label{sec:peaks}`, line 427). -/
def peaksFn (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * (1 - y 0) ^ 2 * Real.exp (-(y 0) ^ 2 - (y 1 + 1) ^ 2) -
    10 * (y 0 / 5 - (y 0) ^ 3 - (y 1) ^ 5) * Real.exp (-(y 0) ^ 2 - (y 1) ^ 2) -
    (1 / 3 : ℝ) * Real.exp (-(y 0 + 1) ^ 2 - (y 1) ^ 2)
theorem peaksFn_def (y : EuclideanSpace ℝ (Fin 2)) : peaksFn y =
    3 * (1 - y 0) ^ 2 * Real.exp (-(y 0) ^ 2 - (y 1 + 1) ^ 2) -
      10 * (y 0 / 5 - (y 0) ^ 3 - (y 1) ^ 5) * Real.exp (-(y 0) ^ 2 - (y 1) ^ 2) -
      (1 / 3 : ℝ) * Real.exp (-(y 0 + 1) ^ 2 - (y 1) ^ 2) := by rfl

/-- `peaksFn` is real-analytic (`ContDiff ℝ ⊤`, hence `C^∞` smooth) on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem contDiff_peaksFn : ContDiff ℝ ⊤ peaksFn := by
  have hy0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := (⊤ : WithTop ℕ∞))
  have hy1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := (⊤ : WithTop ℕ∞))
  exact (((contDiff_const.mul ((contDiff_const.sub hy0).pow 2)).mul
      (Real.contDiff_exp.comp ((hy0.pow 2).neg.sub ((hy1.add contDiff_const).pow 2)))).sub
    ((contDiff_const.mul (((hy0.div_const 5).sub (hy0.pow 3)).sub (hy1.pow 5))).mul
      (Real.contDiff_exp.comp ((hy0.pow 2).neg.sub (hy1.pow 2))))).sub
    (contDiff_const.mul
      (Real.contDiff_exp.comp (((hy0.add contDiff_const).pow 2).neg.sub (hy1.pow 2))))

/-- `peaksFn` is strictly nonconstant on `[-3, 3] × [-3, 3]`, satisfying
`peaksFn 0 < peaksFn (WithLp.toLp 2 ![0, 1])` (so `peaksFn 0 ≠ peaksFn (WithLp.toLp 2 ![0, 1])`). -/
theorem peaksFn_nonconstant_on_box :
    let box : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | y 0 ∈ Set.Icc (-3 : ℝ) 3 ∧ y 1 ∈ Set.Icc (-3 : ℝ) 3}
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ box ∧ WithLp.toLp 2 ![0, 1] ∈ box ∧
      peaksFn 0 < peaksFn (WithLp.toLp 2 ![0, 1]) ∧
      peaksFn 0 ≠ peaksFn (WithLp.toLp 2 ![0, 1]) := by
  have hb0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Set.Icc (-3 : ℝ) 3 ∧ y 1 ∈ Set.Icc (-3 : ℝ) 3} := by
    simp
  have hb1 : WithLp.toLp 2 ![0, 1] ∈
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Set.Icc (-3 : ℝ) 3 ∧ y 1 ∈ Set.Icc (-3 : ℝ) 3} := by
    simp; norm_num
  have hlt : peaksFn 0 < peaksFn (WithLp.toLp 2 ![0, 1]) := by
    have h0 : peaksFn 0 = (8 / 3 : ℝ) * Real.exp (-1) := by rw [peaksFn_def]; simp; ring
    have h1 : peaksFn (WithLp.toLp 2 ![0, 1]) =
        3 * Real.exp (-4) + 10 * Real.exp (-1) - (1 / 3 : ℝ) * Real.exp (-2) := by
      rw [peaksFn_def]; simp; norm_num
    linarith [Real.exp_strictMono (show (-2 : ℝ) < -1 by norm_num),
      Real.exp_pos (-4), Real.exp_pos (-1)]
  exact ⟨hb0, hb1, hlt, hlt.ne⟩
/-- Underdetermined `slimTik` window regime `(r + 1) * batchSize < nCols`. -/
def IsUnderdeterminedWindow (r batchSize nCols : ℕ) : Prop := (r + 1) * batchSize < nCols
theorem isUnderdeterminedWindow_def (r batchSize nCols : ℕ) :
    IsUnderdeterminedWindow r batchSize nCols ↔ (r + 1) * batchSize < nCols := by rfl
@[simp, grind =] theorem isUnderdeterminedWindow_iff {r batchSize nCols : ℕ} :
    IsUnderdeterminedWindow r batchSize nCols ↔ (r + 1) * batchSize < nCols := by rfl
/-- Overdetermined `slimTik` window regime `nCols ≤ (r + 1) * batchSize`. -/
def IsOverdeterminedWindow (r batchSize nCols : ℕ) : Prop := nCols ≤ (r + 1) * batchSize
theorem isOverdeterminedWindow_def (r batchSize nCols : ℕ) :
    IsOverdeterminedWindow r batchSize nCols ↔ nCols ≤ (r + 1) * batchSize := by rfl
@[simp, grind =] theorem isOverdeterminedWindow_iff {r batchSize nCols : ℕ} :
    IsOverdeterminedWindow r batchSize nCols ↔ nCols ≤ (r + 1) * batchSize := by rfl
/-- Exact complementation between `IsUnderdeterminedWindow` and `IsOverdeterminedWindow`. -/
theorem isUnderdeterminedWindow_iff_not_isOverdeterminedWindow {r batchSize nCols : ℕ} :
    IsUnderdeterminedWindow r batchSize nCols ↔ ¬ IsOverdeterminedWindow r batchSize nCols := by
  simp
/-- Monotonicity of `IsOverdeterminedWindow` in memory depth `r` and `batchSize`. -/
theorem IsOverdeterminedWindow.mono {r₁ r₂ b₁ b₂ nCols : ℕ}
    (h : IsOverdeterminedWindow r₁ b₁ nCols) (hr : r₁ ≤ r₂) (hb : b₁ ≤ b₂) :
    IsOverdeterminedWindow r₂ b₂ nCols := h.trans (Nat.mul_le_mul (Nat.add_le_add_right hr 1) hb)
/-- **Section 4.1 `peaks` Window Regimes (`nCols = 9`, lines 438, 454)**. -/
theorem peaks_window_regimes :
    IsUnderdeterminedWindow 0 1 9 ∧ IsUnderdeterminedWindow 5 1 9 ∧
      IsOverdeterminedWindow 10 1 9 ∧ IsOverdeterminedWindow 100 1 9 ∧
      IsUnderdeterminedWindow 0 5 9 ∧ IsOverdeterminedWindow 5 5 9 ∧
      IsOverdeterminedWindow 10 5 9 ∧ IsOverdeterminedWindow 0 10 9 ∧
      IsOverdeterminedWindow 5 10 9 ∧ IsOverdeterminedWindow 10 10 9 := by simp
/-- **Section 4.2 CDR Surrogate Window Regimes (`nCols = 17`, line 538)**. -/
theorem cdr_window_regimes :
    IsUnderdeterminedWindow 0 5 17 ∧ IsOverdeterminedWindow 5 5 17 ∧
      IsOverdeterminedWindow 10 5 17 ∧ IsUnderdeterminedWindow 0 10 17 ∧
      IsOverdeterminedWindow 5 10 17 ∧ IsOverdeterminedWindow 10 10 17 := by simp
/-- **Section 4.3 MNIST Convolutional Autoencoder Window Regime (line 581)**. -/
theorem mnist_autoencoder_window_regime (r : ℕ) :
    IsOverdeterminedWindow r (32 * (28 * 28)) (convAutoencoderFinalWeights 16) := by
  have h0 : IsOverdeterminedWindow 0 (32 * (28 * 28)) (convAutoencoderFinalWeights 16) := by
    rw [isOverdeterminedWindow_iff, convAutoencoderFinalWeights_def]; decide
  exact h0.mono (Nat.zero_le r) le_rfl
end PeaksAndRegimes

section RegularizationAsymptotics
variable {p q n : Type*} [Fintype p] [Fintype q] [Fintype n]

private lemma dotProduct_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) : x ⬝ᵥ (Bᵀ *ᵥ y) = (B *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, mul_sum, sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_invCurvature_mulVec_le [DecidableEq n] (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    (v : n → ℝ) {Λ Λ_prev : ℝ} (hΛ : 0 < Λ + Λ_prev) :
    ‖WithLp.toLp 2 (Matrix.sampledTikInvCurvature M A Λ Λ_prev *ᵥ v)‖ ≤
      ‖WithLp.toLp 2 v‖ / (Λ + Λ_prev) := by
  set u := Matrix.sampledTikInvCurvature M A Λ Λ_prev *ᵥ v
  have hGu : Matrix.sampledTikNormal M A Λ Λ_prev *ᵥ u = v := by
    rw [Matrix.mulVec_mulVec, Matrix.sampledTikNormal_mul_sampledTikInvCurvature M A hΛ,
      Matrix.one_mulVec]
  have hquad_ge : (Λ + Λ_prev) * ‖WithLp.toLp 2 u‖ ^ 2 ≤
      u ⬝ᵥ (Matrix.sampledTikNormal M A Λ Λ_prev *ᵥ u) := by
    have hMnn : 0 ≤ (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hAnn : 0 ≤ (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hnorm : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [Matrix.sampledTikNormal_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dotProduct_transpose_mulVec M u (M *ᵥ u),
      dotProduct_transpose_mulVec A u (A *ᵥ u), hnorm]; linarith
  have hcs : u ⬝ᵥ v ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
    have hin : u ⬝ᵥ v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hin]; exact real_inner_le_norm _ _
  rw [hGu] at hquad_ge; rw [le_div_iff₀ hΛ, mul_comm]
  by_cases hu0 : ‖WithLp.toLp 2 u‖ = 0
  · simp [hu0]
  · nlinarith [hquad_ge.trans hcs, lt_of_le_of_ne (norm_nonneg (WithLp.toLp 2 u)) (Ne.symm hu0)]

/-- **Over-Regularization Stagnation (`Λ → +∞`, lines 452, 464)**: `sampledTikStep` converges to
`0` along `Filter.atTop`. -/
theorem tendsto_sampledTikStep_atTop_zero [DecidableEq n] (M : Matrix p n ℝ) (A : Matrix q n ℝ)
    (b : q → ℝ) (w_prev : n → ℝ) (Λ_prev : ℝ) :
    Filter.Tendsto (fun Λ : ℝ ↦ Matrix.sampledTikStep M A b w_prev Λ Λ_prev)
      Filter.atTop (nhds 0) := by
  set v : n → ℝ := (Λ_prev • 1 + Mᵀ * M) *ᵥ w_prev + Aᵀ *ᵥ b
  rw [tendsto_pi_nhds]; intro i
  have hbound : ∀ᶠ Λ : ℝ in Filter.atTop,
      ‖Matrix.sampledTikStep M A b w_prev Λ Λ_prev i‖ ≤ ‖WithLp.toLp 2 v‖ / (Λ + Λ_prev) := by
    filter_upwards [Filter.eventually_gt_atTop (-Λ_prev)] with Λ hΛ
    have hpos : 0 < Λ + Λ_prev := by linarith
    rw [Matrix.sampledTikStep_eq_invCurvature_mulVec M A b w_prev hpos]
    exact (PiLp.norm_apply_le (WithLp.toLp 2 (Matrix.sampledTikInvCurvature M A Λ Λ_prev *ᵥ v))
      i).trans (norm_invCurvature_mulVec_le M A v hpos)
  have hshift := Filter.tendsto_atTop_add_const_right Filter.atTop Λ_prev Filter.tendsto_id
  have hzero : Filter.Tendsto (fun Λ : ℝ ↦ ‖WithLp.toLp 2 v‖ / (Λ + Λ_prev))
      Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def, id_eq] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hshift)
  exact squeeze_zero_norm' hbound hzero

/-- **Minimum-Norm Batch Interpolant**: when `(A * Aᵀ).PosDef`, `w_min = (Aᵀ * (A * Aᵀ)⁻¹) *ᵥ b`
solves `A *ᵥ w_min = b` with minimal Euclidean `ℓ²` norm among all `w` solving `A *ᵥ w = b`. -/
theorem minNorm_batch_interpolant [DecidableEq q] {A : Matrix q n ℝ} (hAAt : (A * Aᵀ).PosDef)
    (b : q → ℝ) : let w_min : n → ℝ := (Aᵀ * (A * Aᵀ)⁻¹) *ᵥ b
    A *ᵥ w_min = b ∧ ∀ w : n → ℝ, A *ᵥ w = b → ‖WithLp.toLp 2 w_min‖ ≤ ‖WithLp.toLp 2 w‖ := by
  intro w_min; have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hAAt.isUnit
  have hinterp : A *ᵥ w_min = b := by
    change A *ᵥ ((Aᵀ * (A * Aᵀ)⁻¹) *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨hinterp, fun w hw ↦ ?_⟩
  have horth : ⟪WithLp.toLp 2 w_min, WithLp.toLp 2 (w - w_min)⟫_ℝ = 0 := by
    have hin : ⟪WithLp.toLp 2 w_min, WithLp.toLp 2 (w - w_min)⟫_ℝ =
        (w - w_min) ⬝ᵥ (Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ b)) := by
      simp [PiLp.inner_apply, dotProduct, w_min, Matrix.mulVec_mulVec]
    rw [hin, dotProduct_transpose_mulVec A (w - w_min), Matrix.mulVec_sub, hw, hinterp,
      sub_self, zero_dotProduct]
  have hpyth : ‖WithLp.toLp 2 w‖ ^ 2 =
      ‖WithLp.toLp 2 w_min‖ ^ 2 + ‖WithLp.toLp 2 (w - w_min)‖ ^ 2 := by
    have hsplit : WithLp.toLp 2 w = WithLp.toLp 2 w_min + WithLp.toLp 2 (w - w_min) := by
      ext i; simp
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [hpyth, sq_nonneg ‖WithLp.toLp 2 (w - w_min)‖])

/-- **Under-Regularization Batch Interpolation / Overfitting (`Λ → 0⁺`, lines 438, 452, 464)**: in
the memoryless first-step underdetermined full-row-rank regime (`M = 0`, `Λ_prev = 0`,
`(A * Aᵀ).PosDef`), `sampledTikStep 0 A b w_prev Λ 0` converges as `Λ → 0⁺` to the minimum-norm
interpolant `(Aᵀ * (A * Aᵀ)⁻¹) *ᵥ b` and its batch residual converges to `0`. -/
theorem tendsto_sampledTikStep_nhdsWithin_zero_interp [DecidableEq q] [DecidableEq n]
    {A : Matrix q n ℝ} (hAAt : (A * Aᵀ).PosDef) (b : q → ℝ) (w_prev : n → ℝ) :
    Filter.Tendsto (fun Λ : ℝ ↦ Matrix.sampledTikStep (0 : Matrix p n ℝ) A b w_prev Λ 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Aᵀ * (A * Aᵀ)⁻¹) *ᵥ b)) ∧
    Filter.Tendsto (fun Λ : ℝ ↦ A *ᵥ Matrix.sampledTikStep (0 : Matrix p n ℝ) A b w_prev Λ 0 - b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let Q : ℝ → Matrix q q ℝ := fun Λ ↦ Λ • (1 : Matrix q q ℝ) + A * Aᵀ
  have hQ0 : Q 0 = A * Aᵀ := by simp [Q]
  have hQcont : Continuous Q := (continuous_id.smul continuous_const).add continuous_const
  have hinv_det : ContinuousAt Ring.inverse (Q 0).det := by
    rw [Ring.inverse_eq_inv', hQ0]; exact continuousAt_inv₀ hAAt.det_pos.ne'
  have hQinv : ContinuousAt (fun Λ ↦ (Q Λ)⁻¹) 0 :=
    (continuousAt_matrix_inv (Q 0) hinv_det).comp hQcont.continuousAt
  have hdual_cont : ContinuousAt (fun Λ : ℝ ↦ (Aᵀ * (Q Λ)⁻¹) *ᵥ b) 0 :=
    ((continuous_const.matrix_mul continuous_id).matrix_mulVec
      continuous_const).continuousAt.comp hQinv
  have htend_dual : Filter.Tendsto (fun Λ : ℝ ↦ (Aᵀ * (Q Λ)⁻¹) *ᵥ b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Aᵀ * (A * Aᵀ)⁻¹) *ᵥ b)) := by
    simpa only [hQ0] using hdual_cont.continuousWithinAt.tendsto
  have heq_on : (fun Λ : ℝ ↦ (Aᵀ * (Q Λ)⁻¹) *ᵥ b) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun Λ : ℝ ↦ Matrix.sampledTikStep (0 : Matrix p n ℝ) A b w_prev Λ 0 := by
    filter_upwards [self_mem_nhdsWithin] with Λ (hΛ : 0 < Λ)
    rw [Matrix.sampledTikStep_zero_mem_eq_dual A b w_prev (show 0 < Λ + 0 by linarith)]
    simp [Q, Matrix.mulVec_mulVec]
  have hstep := htend_dual.congr' heq_on
  have hres_cont : Continuous fun w : n → ℝ ↦ A *ᵥ w - b :=
    (continuous_const.matrix_mulVec continuous_id).sub continuous_const
  refine ⟨hstep, ?_⟩
  simpa only [Function.comp_def, (minNorm_batch_interpolant hAAt b).1, sub_self] using
    hres_cont.continuousAt.tendsto.comp hstep

/-- **Tikhonov Regularized Operator Identification**: for memoryless first step (`M = 0`,
`Λ_prev = 0`) and `0 < Λ`, `Matrix.sampledTikStep 0 A b w_prev Λ 0` equals
`A.tikhonovMatrix Λ *ᵥ b`, independent of `w_prev`. -/
theorem sampledTikStep_zero_mem_zero_lamPrev_eq_tikhonovMatrix [DecidableEq n]
    (A : Matrix q n ℝ) (b : q → ℝ) (w_prev : n → ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    Matrix.sampledTikStep (0 : Matrix p n ℝ) A b w_prev Λ 0 = A.tikhonovMatrix Λ *ᵥ b := by
  rw [Matrix.sampledTikStep_eq_invCurvature_mulVec (0 : Matrix p n ℝ) A b w_prev
    (by simpa using hΛ), Matrix.sampledTikInvCurvature_def, Matrix.sampledTikNormal_zero_mem,
    Matrix.tikhonovMatrix_def]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial, add_comm, Matrix.mulVec_mulVec]

/-- **Unconditional Zero-Damping Moore–Penrose Convergence (`Λ → 0⁺`)**: for any matrix
`A : Matrix q n ℝ`, `Matrix.sampledTikStep (0 : Matrix p n ℝ) A b w_prev Λ 0` converges as
`Λ → 0⁺` to the unique minimum-norm least-squares solution `A.pinv *ᵥ b`
(`Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero`). -/
theorem tendsto_sampledTikStep_nhdsWithin_zero_eq_pinv [DecidableEq n]
    (A : Matrix q n ℝ) (b : q → ℝ) (w_prev : n → ℝ) :
    Filter.Tendsto (fun Λ : ℝ ↦ Matrix.sampledTikStep (0 : Matrix p n ℝ) A b w_prev Λ 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A.pinv *ᵥ b)) ∧
    A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 (A.pinv *ᵥ b)) ∧
    ∀ w : n → ℝ, A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 w) →
      ‖WithLp.toLp 2 (A.pinv *ᵥ b)‖ ≤ ‖WithLp.toLp 2 w‖ := by
  classical
  have heq : (fun Λ : ℝ ↦ A.tikhonovMatrix Λ *ᵥ b) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun Λ : ℝ ↦ Matrix.sampledTikStep (0 : Matrix p n ℝ) A b w_prev Λ 0 := by
    filter_upwards [self_mem_nhdsWithin] with Λ (hΛ : 0 < Λ)
    exact (sampledTikStep_zero_mem_zero_lamPrev_eq_tikhonovMatrix A b w_prev hΛ).symm
  have hcont : Continuous fun K : Matrix n q ℝ ↦ K *ᵥ b :=
    continuous_id.matrix_mulVec continuous_const
  have htend :=
    (hcont.continuousAt.tendsto.comp (Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero A)).congr' heq
  have hpinv := Matrix.isLeastSquaresSol_pinv A (WithLp.toLp 2 b)
  have hmin : ∀ w : n → ℝ, A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 w) →
      ‖WithLp.toLp 2 (A.pinv *ᵥ b)‖ ≤ ‖WithLp.toLp 2 w‖ := fun w hw ↦ by
    simpa [Matrix.toLpLin_apply] using Matrix.norm_pinv_toEuclideanLin_le hw
  exact ⟨htend, by simpa [Matrix.toLpLin_apply] using hpinv, hmin⟩

/-- Under full row rank `(A * Aᵀ).PosDef`, the dual batch interpolant `(Aᵀ * (A * Aᵀ)⁻¹) *ᵥ b`
coincides with the Moore–Penrose solution `A.pinv *ᵥ b`. -/
theorem minNorm_batch_interpolant_eq_pinv [DecidableEq q]
    {A : Matrix q n ℝ} (hAAt : (A * Aᵀ).PosDef) (b : q → ℝ) :
    (Aᵀ * (A * Aᵀ)⁻¹) *ᵥ b = A.pinv *ᵥ b := by
  classical
  exact tendsto_nhds_unique
    (tendsto_sampledTikStep_nhdsWithin_zero_interp (p := Empty) hAAt b 0).1
    (tendsto_sampledTikStep_nhdsWithin_zero_eq_pinv (p := Empty) A b 0).1
end RegularizationAsymptotics

/-! ### 3. Section 4.2: Parameterized PDE Operator-Observation Map and Discrete CDR Surrogate -/

section CDRSurrogate
/-- Discrete parameterized convection-diffusion-reaction (CDR) stiffness matrix
`A(y) = D_diff + C_conv + Matrix.diagonal (Φ_react *ᵥ y)` (`\label{sec:surrogate}`, line 476). -/
def cdrOperator {nGrid nParam : Type*} [DecidableEq nGrid] [Fintype nParam]
    (D_diff C_conv : Matrix nGrid nGrid ℝ) (Φ_react : Matrix nGrid nParam ℝ)
    (y : nParam → ℝ) : Matrix nGrid nGrid ℝ := D_diff + C_conv + Matrix.diagonal (Φ_react *ᵥ y)
theorem cdrOperator_def {nGrid nParam : Type*} [DecidableEq nGrid] [Fintype nParam]
    (D_diff C_conv : Matrix nGrid nGrid ℝ) (Φ_react : Matrix nGrid nParam ℝ) (y : nParam → ℝ) :
    cdrOperator D_diff C_conv Φ_react y = D_diff + C_conv + Matrix.diagonal (Φ_react *ᵥ y) := by rfl
@[simp, grind =] theorem cdrOperator_apply {nGrid nParam : Type*} [DecidableEq nGrid]
    [Fintype nParam] (D_diff C_conv : Matrix nGrid nGrid ℝ) (Φ_react : Matrix nGrid nParam ℝ)
    (y : nParam → ℝ) (i j : nGrid) : cdrOperator D_diff C_conv Φ_react y i j =
      D_diff i j + C_conv i j + if i = j then (Φ_react *ᵥ y) i else 0 := by
  simp [cdrOperator_def, Matrix.diagonal_apply]

private lemma dotProduct_skewSymm_mulVec_eq_zero {nGrid : Type*} [Fintype nGrid]
    {C_conv : Matrix nGrid nGrid ℝ} (hC : C_convᵀ = -C_conv) (x : nGrid → ℝ) :
    x ⬝ᵥ (C_conv *ᵥ x) = 0 := by
  have h1 : x ⬝ᵥ (C_conv *ᵥ x) = -(x ⬝ᵥ (C_conv *ᵥ x)) := by
    calc x ⬝ᵥ (C_conv *ᵥ x)
        = (C_convᵀ *ᵥ x) ⬝ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = -(x ⬝ᵥ (C_conv *ᵥ x)) := by rw [hC, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

section CDRStateAndObs
variable {nObs nGrid nParam : Type*} [Fintype nGrid] [DecidableEq nGrid] [Fintype nParam]

/-- **Strict Coercivity of `cdrOperator`**: SPD diffusion, skew-symmetric advection, and
nonnegative reaction imply `0 < x ⬝ᵥ (cdrOperator ... y *ᵥ x)` for all `x ≠ 0`. -/
theorem dotProduct_cdrOperator_mulVec_pos {D_diff C_conv : Matrix nGrid nGrid ℝ}
    {Φ_react : Matrix nGrid nParam ℝ} {y : nParam → ℝ} (hD : D_diff.PosDef) (hC : C_convᵀ = -C_conv)
    (hreact : ∀ i, 0 ≤ (Φ_react *ᵥ y) i) {x : nGrid → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (cdrOperator D_diff C_conv Φ_react y *ᵥ x) := by
  have hDx : 0 < x ⬝ᵥ (D_diff *ᵥ x) := by simpa [star_trivial] using hD.dotProduct_mulVec_pos hx
  have hCx := dotProduct_skewSymm_mulVec_eq_zero hC x
  have hRx : 0 ≤ x ⬝ᵥ (Matrix.diagonal (Φ_react *ᵥ y) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_nonneg fun i _ ↦ by nlinarith [hreact i, mul_self_nonneg (x i)]
  rw [cdrOperator_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  linarith

/-- **Well-Posedness (`IsUnit`) of `cdrOperator`** under SPD diffusion, skew-symmetric advection,
and nonnegative reaction. -/
theorem isUnit_cdrOperator {D_diff C_conv : Matrix nGrid nGrid ℝ}
    {Φ_react : Matrix nGrid nParam ℝ} {y : nParam → ℝ}
    (hD : D_diff.PosDef) (hC : C_convᵀ = -C_conv) (hreact : ∀ i, 0 ≤ (Φ_react *ᵥ y) i) :
    IsUnit (cdrOperator D_diff C_conv Φ_react y) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv; by_contra hne
  have hpos := dotProduct_cdrOperator_mulVec_pos hD hC hreact (sub_ne_zero.mpr hne)
  rw [Matrix.mulVec_sub, huv, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-- Discrete CDR state solution `u(y) = (cdrOperator D_diff C_conv Φ_react y)⁻¹ *ᵥ rhs`. -/
def cdrState (D_diff C_conv : Matrix nGrid nGrid ℝ) (Φ_react : Matrix nGrid nParam ℝ)
    (rhs : nGrid → ℝ) (y : nParam → ℝ) : nGrid → ℝ := (cdrOperator D_diff C_conv Φ_react y)⁻¹ *ᵥ rhs
theorem cdrState_def (D_diff C_conv : Matrix nGrid nGrid ℝ) (Φ_react : Matrix nGrid nParam ℝ)
    (rhs : nGrid → ℝ) (y : nParam → ℝ) :
    cdrState D_diff C_conv Φ_react rhs y = (cdrOperator D_diff C_conv Φ_react y)⁻¹ *ᵥ rhs := by rfl

/-- **Unique PDE State Characterization (`\mathcal{A}(u, y) = 0`, line 472)**: `cdrState` is the
unique vector `u` solving `cdrOperator D_diff C_conv Φ_react y *ᵥ u - rhs = 0`. -/
theorem cdrOperator_mulVec_sub_eq_zero_iff {D_diff C_conv : Matrix nGrid nGrid ℝ}
    {Φ_react : Matrix nGrid nParam ℝ} {y : nParam → ℝ} (rhs : nGrid → ℝ)
    (hD : D_diff.PosDef) (hC : C_convᵀ = -C_conv) (hreact : ∀ i, 0 ≤ (Φ_react *ᵥ y) i)
    {u : nGrid → ℝ} :
    cdrOperator D_diff C_conv Φ_react y *ᵥ u - rhs = 0 ↔
      u = cdrState D_diff C_conv Φ_react rhs y := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cdrOperator hD hC hreact)
  rw [sub_eq_zero, cdrState_def]
  exact ⟨fun heq ↦ by rw [← heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec],
   fun heq ↦ by rw [heq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩

/-- Parameter-to-observable PDE target map `c(y) = \mathcal{P} u(y)` (`\label{sec:surrogate}`,
line 472). -/
def cdrObservable (P : Matrix nObs nGrid ℝ) (D_diff C_conv : Matrix nGrid nGrid ℝ)
    (Φ_react : Matrix nGrid nParam ℝ) (rhs : nGrid → ℝ)
    (y : EuclideanSpace ℝ nParam) : EuclideanSpace ℝ nObs :=
  P.toEuclideanLin (WithLp.toLp 2 (cdrState D_diff C_conv Φ_react rhs y.ofLp))
theorem cdrObservable_def (P : Matrix nObs nGrid ℝ)
    (D_diff C_conv : Matrix nGrid nGrid ℝ) (Φ_react : Matrix nGrid nParam ℝ)
    (rhs : nGrid → ℝ) (y : EuclideanSpace ℝ nParam) : cdrObservable P D_diff C_conv Φ_react rhs y =
      P.toEuclideanLin (WithLp.toLp 2 (cdrState D_diff C_conv Φ_react rhs y.ofLp)) := by rfl
@[simp, grind =] theorem cdrObservable_apply (P : Matrix nObs nGrid ℝ)
    (D_diff C_conv : Matrix nGrid nGrid ℝ) (Φ_react : Matrix nGrid nParam ℝ)
    (rhs : nGrid → ℝ) (y : EuclideanSpace ℝ nParam) (i : nObs) :
    cdrObservable P D_diff C_conv Φ_react rhs y i =
      (P *ᵥ cdrState D_diff C_conv Φ_react rhs y.ofLp) i := by
  simp [cdrObservable_def, Matrix.toLpLin_apply]
end CDRStateAndObs

/-- Connection of the CDR ResNet surrogate training problem to `separableLSObj`
(`\label{sec:surrogate}`, line 476): integral expansion and nonnegativity for `resnetAugFeature`. -/
theorem cdr_resnet_separableLSObj {Ω nObs nGrid : Type*} {nParam w d : ℕ} [MeasurableSpace Ω]
    [Fintype nObs] [Fintype nGrid] [DecidableEq nGrid]
    (μ : Measure Ω) (y : Ω → EuclideanSpace ℝ (Fin nParam)) (P : Matrix nObs nGrid ℝ)
    (D_diff C_conv : Matrix nGrid nGrid ℝ) (Φ_react : Matrix nGrid (Fin nParam) ℝ)
    (rhs : nGrid → ℝ) (σ : ℝ → ℝ) (h : ℝ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (W : Matrix nObs (Fin (w + 1)) ℝ) (θ : EuclideanSpace ℝ (Fin (resnetWeightDim nParam w d))) :
    let c := fun ω ↦ cdrObservable P D_diff C_conv Φ_react rhs (y ω)
    let idCLM := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (resnetWeightDim nParam w d)))
    separableLSObj μ y c (resnetAugFeature σ h) idCLM α lam W θ =
      (∫ ω, (1 / 2 : ℝ) * ‖W.toEuclideanLin (resnetAugFeature σ h (y ω) θ) - c ω‖ ^ 2 ∂μ) +
        (α / 2) * ‖θ‖ ^ 2 + (lam / 2) * ‖W‖ ^ 2 ∧
      0 ≤ separableLSObj μ y c (resnetAugFeature σ h) idCLM α lam W θ :=
  ⟨by rw [separableLSObj_def]; simp, separableLSObj_nonneg _ _ _ _ _ hα hlam W θ⟩

/-- **Concrete Non-Degenerate `Fin 2` CDR Witness**: exhibits SPD diffusion `D_diff`, nonzero
skew-symmetric advection `C_conv ≠ 0` (`cdrOperator` genuinely non-symmetric), nonnegative
reaction, and nontrivial observable sensitivity `cdrObservable ... y₁ ≠ cdrObservable ... 0`. -/
theorem exists_nondegenerate_cdr_fin_two :
    ∃ (P D_diff C_conv Φ_react : Matrix (Fin 2) (Fin 2) ℝ) (rhs y₁ : Fin 2 → ℝ),
      D_diff.PosDef ∧ C_conv ≠ 0 ∧ C_convᵀ = -C_conv ∧ (∀ i, 0 ≤ (Φ_react *ᵥ y₁) i) ∧
      (cdrOperator D_diff C_conv Φ_react y₁)ᵀ ≠ cdrOperator D_diff C_conv Φ_react y₁ ∧
      IsUnit (cdrOperator D_diff C_conv Φ_react y₁) ∧
      cdrObservable P D_diff C_conv Φ_react rhs (WithLp.toLp 2 y₁) ≠
        cdrObservable P D_diff C_conv Φ_react rhs 0 := by
  let D_diff : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let C_conv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (1 : ℝ)], ![-1, 0]]
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let y₁ : Fin 2 → ℝ := ![1, 1]
  have hD : D_diff.PosDef := PosDef.one.smul two_pos
  have hC_ne : C_conv ≠ 0 := fun h ↦ by simpa [C_conv] using congrFun (congrFun h 0) 1
  have hC_skew : C_convᵀ = -C_conv := by ext i j; fin_cases i <;> fin_cases j <;> simp [C_conv]
  have hreact₁ : ∀ i : Fin 2, 0 ≤ (I₂ *ᵥ y₁) i := fun i ↦ by fin_cases i <;> simp [I₂, y₁]
  have hreact₀ : ∀ i : Fin 2, 0 ≤ (I₂ *ᵥ (0 : Fin 2 → ℝ)) i := fun _ ↦ by simp [I₂]
  refine ⟨I₂, D_diff, C_conv, I₂, ![1, 0], y₁, hD, hC_ne, hC_skew, hreact₁, ?_,
    isUnit_cdrOperator hD hC_skew hreact₁, ?_⟩
  · intro hsym; have h01 := congrFun (congrFun hsym 0) 1
    simp [cdrOperator_def, D_diff, C_conv, I₂] at h01; linarith
  · intro heq
    have hu₁ := (cdrOperator_mulVec_sub_eq_zero_iff ![1, 0] hD hC_skew hreact₁).mpr rfl
    have hu₀ := (cdrOperator_mulVec_sub_eq_zero_iff ![1, 0] hD hC_skew hreact₀).mpr rfl
    have hst : cdrState D_diff C_conv I₂ ![1, 0] y₁ = cdrState D_diff C_conv I₂ ![1, 0] 0 := by
      ext i
      simpa [cdrObservable_apply, I₂] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) heq
    rw [hst] at hu₁
    have h0a := congrFun (sub_eq_zero.mp hu₀) 0
    have h0b := congrFun (sub_eq_zero.mp hu₀) 1
    have h1a := congrFun (sub_eq_zero.mp hu₁) 0
    simp [D_diff, C_conv, I₂, y₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0a h0b h1a
    linarith
end CDRSurrogate

end Papers.arxiv_2109_14002
