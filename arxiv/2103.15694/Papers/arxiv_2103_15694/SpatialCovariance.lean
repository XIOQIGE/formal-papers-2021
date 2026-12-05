module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musa Furkan Keskin, Henk Wymeersch, Visa
   Koivunen, "MIMO-OFDM Joint Radar-Communications: Is ICI Friend or Foe?", arXiv:2103.15694
   (v1), https://arxiv.org/abs/2103.15694. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15694.SpatialCovarianceDecomp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Spatial Covariance Matrix Expectation and Lemma 1

Formalization of Section III-A (Eq. (15), Lemma 1) and Supplementary Material Section I
(Eqs. (68), (76)–(80)) of `arXiv:2103.15694v1`: stochastic SCM expectation, repair and
counterexample for the Eq. (76) erratum, cross-term bound, and canonical
`properComplexGaussianMeasure` witness.

## Main declarations

- `Papers.arxiv_2103_15694.integral_scmDirectTerm`, `integral_scmNoiseTerm`,
  `integral_scmNoiseCrossTerm`: expectations of direct, noise, and signal-noise cross terms.
- `Papers.arxiv_2103_15694.integral_scmCrossKernel`, `eq_76_erratum_counterexample`: repaired
  Eq. (76) expectation of `A_m(ν₁, ν₂)` and counterexample to `(σ_x² + ∑ d_n) I`.
- `Papers.arxiv_2103_15694.expectedScmCrossTerm`, `integral_scmCrossTerm`,
  `modelSignalCovMatrix`, `modelSpatialCovMatrix`, `integral_spatialCovMatrix_eq_exact`,
  `integral_spatialCovMatrix_eq_model_of_separated`, `norm_integral_spatialCovMatrix_sub_model_le`:
  repaired Eq. (79), Lemma 1 (`E[R] = R_model`), and approximate-orthogonality bound.
- `Papers.arxiv_2103_15694.ScmSampleSpace`, `scmJointMeasure`, `scmJointX`, `scmJointZbar`,
  `integral_spatialCovMatrix_scmJointMeasure_eq_model_of_separated`: canonical joint witness.

## Source correspondence & errata

- `arXiv:2103.15694v1`, Section III-A and Supplementary Section I (68),
  (76)–(80).
- Erratum in Eq. (76): the paper states
  `σ_x^2 I ⊙ ∑_{n=0}^{N-1} d_n f_n f_n^H = (σ_x^2 + ∑_{n=0}^{N-1} d_n) I`; since
  `[f_n f_n^H]_{r,r} = 1 / N`, the exact expectation is `((σ_x^2 / N) * ∑_{n=0}^{N-1} d_n) I`.
-/

public section

namespace Papers.arxiv_2103_15694

open Matrix Complex Real MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.Elementwise

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change (starRingEnd ℂ) z * z = _; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul_star_self_complex (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_complex]

/-! ### Stochastic Expectations, Eq. (76) Erratum Repair, and Lemma 1 -/

private local instance instContinuousENormMatrix {m n E : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] : ContinuousENorm (Matrix m n E) :=
  @ESeminormedAddMonoid.toContinuousENorm _
    Matrix.seminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid _
      Matrix.seminormedAddCommGroup.toSeminormedAddGroup)

private noncomputable def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) : Matrix m n ℂ →L[ℝ] ℂ :=
  ({ toFun := fun M : Matrix m n ℂ ↦ M i j, map_add' := fun _ _ ↦ rfl,
     map_smul' := fun _ _ ↦ rfl } : Matrix m n ℂ →ₗ[ℝ] ℂ).mkContinuous 1
    fun M ↦ by simp only [LinearMap.coe_mk, one_mul]; exact Matrix.norm_apply_le_norm M

private lemma integrable_matrix_iff {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [Fintype n] {A : Ω → Matrix m n ℂ} :
    Integrable A μ ↔ ∀ i j, Integrable (fun ω ↦ A ω i j) μ := by
  classical
  refine ⟨fun hA i j ↦ (matrixEntryCLM i j).integrable_comp hA, fun h ↦ ?_⟩
  have hsum : A = fun ω ↦ ∑ i : m, ∑ j : n, A ω i j • Matrix.single i j (1 : ℂ) := by
    ext ω r s; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single r (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun hr ↦ absurd (Finset.mem_univ r) hr),
      Finset.sum_eq_single s (fun j _ hj ↦ by simp [hj])
      (fun hs ↦ absurd (Finset.mem_univ s) hs)]
    simp
  rw [hsum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (h i j).smul_const _

private lemma integral_matrix_apply {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [Fintype n] {A : Ω → Matrix m n ℂ} (hA : Integrable A μ) (i : m) (j : n) :
    (∫ ω, A ω ∂μ) i j = ∫ ω, A ω i j ∂μ := ((matrixEntryCLM i j).integral_comp_comm hA).symm

private lemma integrable_matrix_add {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [Fintype n] {A B : Ω → Matrix m n ℂ}
    (hA : Integrable A μ) (hB : Integrable B μ) : Integrable (fun ω ↦ A ω + B ω) μ :=
  integrable_matrix_iff.mpr fun i j ↦
    ((integrable_matrix_iff.mp hA) i j).add ((integrable_matrix_iff.mp hB) i j)

private lemma integral_matrix_add {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [Fintype n] {A B : Ω → Matrix m n ℂ}
    (hA : Integrable A μ) (hB : Integrable B μ) :
    ∫ ω, A ω + B ω ∂μ = (∫ ω, A ω ∂μ) + ∫ ω, B ω ∂μ := by
  ext i j
  rw [Matrix.add_apply, integral_matrix_apply (integrable_matrix_add hA hB),
    integral_matrix_apply hA, integral_matrix_apply hB]
  exact integral_add ((integrable_matrix_iff.mp hA) i j) ((integrable_matrix_iff.mp hB) i j)

private lemma integral_star_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → ℂ) : (∫ ω, star (f ω) ∂μ) = star (∫ ω, f ω ∂μ) :=
  Complex.conjLIE.toLinearIsometry.integral_comp_comm f

private lemma memLp_star_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ star (f ω) * g ω) μ := by convert hf.star.integrable_mul hg

private lemma memLp_finset_sum_c {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_outerProd_vec {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [Fintype n] {A : Ω → Matrix m n ℂ} (hA : ∀ i j, MemLp (fun ω ↦ A ω i j) 2 μ) :
    Integrable (fun ω ↦ outerProd (Matrix.vec (A ω)) (Matrix.vec (A ω))) μ := by
  rw [integrable_matrix_iff]; rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  convert (hA i₁ j₁).integrable_mul (hA i₂ j₂).star using 1
  ext ω; simp [outerProd_apply, Matrix.vec_eq_uncurry]

private lemma integral_star_mul_of_cov {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Ω → Matrix m n ℂ} {v : ℝ} (hA : ∀ i j, MemLp (fun ω ↦ A ω i j) 2 μ)
    (hcov : ∫ ω, outerProd (Matrix.vec (A ω)) (Matrix.vec (A ω)) ∂μ = (v ^ 2 : ℂ) • 1)
    (i₁ i₂ : m) (j₁ j₂ : n) :
    ∫ ω, star (A ω i₁ j₁) * A ω i₂ j₂ ∂μ = if (j₁, i₁) = (j₂, i₂) then (v ^ 2 : ℂ) else 0 := by
  have h := congr_fun (congr_fun hcov (j₁, i₁)) (j₂, i₂)
  rw [integral_matrix_apply (integrable_outerProd_vec hA)] at h
  have h1 : ∫ ω, A ω i₁ j₁ * star (A ω i₂ j₂) ∂μ =
      if (j₁, i₁) = (j₂, i₂) then (v ^ 2 : ℂ) else 0 := by
    simpa [outerProd_apply, Matrix.vec_eq_uncurry, Matrix.one_apply] using h
  have hstar : ∫ ω, star (A ω i₁ j₁) * A ω i₂ j₂ ∂μ =
      star (∫ ω, A ω i₁ j₁ * star (A ω i₂ j₂) ∂μ) := by
    rw [← integral_star_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [mul_comm])
  rw [hstar, h1]; split_ifs <;> simp

private lemma frobNormSq_eq_sum_star_mul {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℂ) :
    (frobNormSq X : ℂ) = ∑ n : Fin N, ∑ m : Fin M, star (X n m) * X n m := by
  simp only [frobNormSq_def, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦
    (star_mul_self_complex (X n m)).symm

private lemma integrable_scmDirectTerm {N M N_T K : ℕ} (N_R : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin N) (Fin M) ℂ}
    (hX_mem : ∀ n m, MemLp (fun ω ↦ X ω n m) 2 μ)
    (wavelength spacing : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    Integrable (fun ω ↦ scmDirectTerm N_R wavelength spacing f_T (X ω) α θ) μ := by
  rw [integrable_matrix_iff]; intro i j
  simp only [scmDirectTerm_def, Matrix.smul_apply, smul_eq_mul]
  have hf : Integrable (fun ω ↦ (frobNormSq (X ω) : ℂ)) μ := by
    simp_rw [frobNormSq_eq_sum_star_mul]
    exact integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦
      memLp_star_mul_integrable (hX_mem n m) (hX_mem n m)
  exact hf.mul_const _

private lemma integrable_scmCrossKernel {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin N) (Fin M) ℂ}
    (hX_mem : ∀ n m, MemLp (fun ω ↦ X ω n m) 2 μ) (m : Fin M) (f_c T ν₁ ν₂ : ℝ) :
    Integrable (fun ω ↦ scmCrossKernel (fun n ↦ X ω n m) f_c T ν₁ ν₂) μ := by
  rw [integrable_matrix_iff]; intro r s
  simp_rw [scmCrossKernel_eq_hadamard, Matrix.hadamard_apply, outerProd_apply, Pi.star_apply,
    star_star]
  exact (memLp_star_mul_integrable (hX_mem r m) (hX_mem s m)).mul_const _

private lemma integrable_scmCrossTerm {N M N_T K : ℕ} (N_R : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin N) (Fin M) ℂ}
    (hX_mem : ∀ n m, MemLp (fun ω ↦ X ω n m) 2 μ)
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ) :
    Integrable
      (fun ω ↦ scmCrossTerm N_R wavelength spacing f_c Δf T T_sym f_T (X ω) α τ ν θ) μ := by
  rw [integrable_matrix_iff]; intro a b
  simp only [scmCrossTerm_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec]
  exact integrable_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦
    ((integrable_finsetSum _ fun r _ ↦ (integrable_finsetSum _ fun s _ ↦
      (integrable_finsetSum _ fun m _ ↦ ((matrixEntryCLM r s).integrable_comp
        (integrable_scmCrossKernel hX_mem m f_c T _ _)).const_mul _).mul_const _
      ).const_mul _).const_mul _).mul_const _

private lemma integrable_scmNoiseTerm {N M N_R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Zbar : Ω → Fin M → Matrix (Fin N) (Fin N_R) ℂ}
    (hZ_mem : ∀ m n i, MemLp (fun ω ↦ Zbar ω m n i) 2 μ) :
    Integrable (fun ω ↦ scmNoiseTerm (Zbar ω)) μ := by
  rw [integrable_matrix_iff]; intro i₁ i₂
  simp only [scmNoiseTerm_def, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
    memLp_star_mul_integrable (hZ_mem m n i₁) (hZ_mem m n i₂)

/-- Expected direct-target covariance term:
`E[R^{direct}] = N M σ_x² ∑_k β_k a_R^*(θ_k) a_R^T(θ_k)`. -/
theorem integral_scmDirectTerm {N M N_T N_R K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin N) (Fin M) ℂ} {σ_x : ℝ}
    (hX_mem : ∀ n m, MemLp (fun ω ↦ X ω n m) 2 μ)
    (hX_cov : ∫ ω, outerProd (Matrix.vec (X ω)) (Matrix.vec (X ω)) ∂μ = (σ_x ^ 2 : ℂ) • 1)
    (wavelength spacing : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    ∫ ω, scmDirectTerm N_R wavelength spacing f_T (X ω) α θ ∂μ =
      ((N : ℂ) * (M : ℂ) * (σ_x ^ 2 : ℂ)) •
        ∑ k : Fin K, (targetSpatialPower wavelength spacing f_T (α k) (θ k) : ℂ) •
          unconjOuterProd (star (ulaSteering N_R wavelength spacing (θ k)))
            (ulaSteering N_R wavelength spacing (θ k)) := by
  have hfrob : ∫ ω, (frobNormSq (X ω) : ℂ) ∂μ = (N : ℂ) * (M : ℂ) * (σ_x ^ 2 : ℂ) := by
    simp_rw [frobNormSq_eq_sum_star_mul]
    rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦
      memLp_star_mul_integrable (hX_mem n m) (hX_mem n m)]
    simp_rw [fun n ↦ integral_finsetSum (μ := μ) Finset.univ
      fun m _ ↦ memLp_star_mul_integrable (hX_mem n m) (hX_mem n m),
      fun n m ↦ integral_star_mul_of_cov hX_mem hX_cov n n m m]
    simp [mul_assoc]
  ext i j
  rw [integral_matrix_apply (integrable_scmDirectTerm N_R hX_mem wavelength spacing f_T α θ)]
  simp only [scmDirectTerm_def, Matrix.smul_apply, smul_eq_mul, integral_mul_const, hfrob]

/-- Eq. (68): expected noise covariance term `E[∑ m, Z̄_mᴴ Z̄_m] = N M σ² I`. -/
theorem integral_scmNoiseTerm {N M N_R : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Zbar : Ω → Fin M → Matrix (Fin N) (Fin N_R) ℂ} {σ : ℝ}
    (hZ_mem : ∀ m n i, MemLp (fun ω ↦ Zbar ω m n i) 2 μ)
    (hZ_cov : ∀ m, ∫ ω, outerProd (Matrix.vec (Zbar ω m)) (Matrix.vec (Zbar ω m)) ∂μ =
      (σ ^ 2 : ℂ) • 1) :
    ∫ ω, scmNoiseTerm (Zbar ω) ∂μ =
      ((N : ℂ) * (M : ℂ) * (σ ^ 2 : ℂ)) • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) := by
  ext i₁ i₂; rw [integral_matrix_apply (integrable_scmNoiseTerm hZ_mem)]
  simp only [scmNoiseTerm_def, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
    memLp_star_mul_integrable (hZ_mem m n i₁) (hZ_mem m n i₂)]
  simp_rw [fun m ↦ integral_finsetSum (μ := μ) Finset.univ
    fun n _ ↦ memLp_star_mul_integrable (hZ_mem m n i₁) (hZ_mem m n i₂),
    fun m n ↦ integral_star_mul_of_cov (hZ_mem m) (hZ_cov m) n n i₁ i₂]
  by_cases h : i₁ = i₂
  · subst h; simp; ring
  · simp [h]

private lemma integral_mul_eq_zero_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} (hind : IndepFun f g μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h0 : ∫ ω, g ω ∂μ = 0) : ∫ ω, f ω * g ω ∂μ = 0 := by
  rw [hind.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable,
    h0, mul_zero]

private lemma integrable_and_integral_scmNoiseCrossTerm {N M N_T N_R K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Matrix (Fin N) (Fin M) ℂ} {Zbar : Ω → Fin M → Matrix (Fin N) (Fin N_R) ℂ}
    (hX_mem : ∀ n m, MemLp (fun ω ↦ X ω n m) 2 μ)
    (hZ_mem : ∀ m n i, MemLp (fun ω ↦ Zbar ω m n i) 2 μ)
    (hZ_mean : ∀ m n i, ∫ ω, Zbar ω m n i ∂μ = 0) (hXZ : IndepFun X Zbar μ)
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ) :
    Integrable (fun ω ↦
        scmNoiseCrossTerm wavelength spacing f_c Δf T T_sym f_T (X ω) α τ ν θ (Zbar ω)) μ ∧
      ∫ ω, scmNoiseCrossTerm wavelength spacing f_c Δf T T_sym f_T (X ω) α τ ν θ
        (Zbar ω) ∂μ = 0 := by
  have hX_aem : AEMeasurable X μ := aemeasurable_pi_iff.mpr fun n ↦
    aemeasurable_pi_iff.mpr fun m ↦ (hX_mem n m).aestronglyMeasurable.aemeasurable
  have hZ_aem : AEMeasurable Zbar μ := aemeasurable_pi_iff.mpr fun m ↦ aemeasurable_pi_iff.mpr
    fun n ↦ aemeasurable_pi_iff.mpr fun i ↦ (hZ_mem m n i).aestronglyMeasurable.aemeasurable
  let S : Matrix (Fin N) (Fin M) ℂ → Fin M → Matrix (Fin N) (Fin N_R) ℂ :=
    fun X₀ m ↦ spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T X₀ α τ ν θ 0 m
  have hS_lin : ∀ m ℓ i, ∃ c : Fin N → ℂ, ∀ X₀, S X₀ m ℓ i = ∑ n : Fin N, c n * X₀ n m := by
    intro m ℓ i
    refine ⟨fun n ↦ ∑ k : Fin K, (α k * (ulaSteering N_T wavelength spacing (θ k) ⬝ᵥ f_T) *
        star (dopplerSteering M f_c T_sym (ν k) m)) *
        (iciMatrix N f_c T (ν k) * (Matrix.dftMatrix N)ᴴ) ℓ n *
        delaySteering N Δf (τ k) n * ulaSteering N_R wavelength spacing (θ k) i, fun X₀ ↦ ?_⟩
    simp only [S, spaceFastTimeSlice_def, Pi.zero_apply, add_zero, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, unconjOuterProd_apply]
    have hmv : ∀ k : Fin K, ((iciMatrix N f_c T (ν k) * (Matrix.dftMatrix N)ᴴ *
        Matrix.diagonal fun n ↦ X₀ n m).mulVec (delaySteering N Δf (τ k))) ℓ =
        ∑ n : Fin N, (iciMatrix N f_c T (ν k) * (Matrix.dftMatrix N)ᴴ) ℓ n *
          (X₀ n m * delaySteering N Δf (τ k) n) := fun k ↦ by
      have hd : (Matrix.diagonal fun n ↦ X₀ n m).mulVec (delaySteering N Δf (τ k)) =
          fun n ↦ X₀ n m * delaySteering N Δf (τ k) n :=
        funext fun n ↦ Matrix.mulVec_diagonal _ _ n
      rw [← Matrix.mulVec_mulVec, hd]; rfl
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hmv k]]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hS_mem : ∀ m ℓ i, MemLp (fun ω ↦ S (X ω) m ℓ i) 2 μ := fun m ℓ i ↦ by
    obtain ⟨c, hc⟩ := hS_lin m ℓ i; simp_rw [hc]
    exact memLp_finset_sum_c _ fun n _ ↦ (hX_mem n m).const_mul (c n)
  have hS_meas : ∀ m ℓ i, Measurable (fun X₀ : Matrix (Fin N) (Fin M) ℂ ↦ S X₀ m ℓ i) := by
    intro m ℓ i; obtain ⟨c, hc⟩ := hS_lin m ℓ i
    rw [show (fun X₀ : Matrix (Fin N) (Fin M) ℂ ↦ S X₀ m ℓ i) =
      fun X₀ ↦ ∑ n : Fin N, c n * X₀ n m from funext hc]
    exact Finset.measurable_sum _ fun n _ ↦
      measurable_const.mul ((measurable_pi_apply m).comp (measurable_pi_apply n))
  have hZ_meas : ∀ m ℓ i, Measurable (fun Z₀ : Fin M → Matrix (Fin N) (Fin N_R) ℂ ↦ Z₀ m ℓ i) :=
    fun m ℓ i ↦ (measurable_pi_apply i).comp ((measurable_pi_apply ℓ).comp (measurable_pi_apply m))
  have hsum_int : ∀ i₁ i₂ m, Integrable (fun ω ↦
      (∑ ℓ : Fin N, star (S (X ω) m ℓ i₁) * Zbar ω m ℓ i₂) +
      (∑ ℓ : Fin N, star (Zbar ω m ℓ i₁) * S (X ω) m ℓ i₂)) μ := fun i₁ i₂ m ↦
    (integrable_finsetSum _ fun ℓ _ ↦ memLp_star_mul_integrable (hS_mem m ℓ i₁) (hZ_mem m ℓ i₂)).add
      (integrable_finsetSum _ fun ℓ _ ↦ memLp_star_mul_integrable (hZ_mem m ℓ i₁) (hS_mem m ℓ i₂))
  have hint : Integrable (fun ω ↦
      scmNoiseCrossTerm wavelength spacing f_c Δf T T_sym f_T (X ω) α τ ν θ (Zbar ω)) μ := by
    rw [integrable_matrix_iff]; intro i₁ i₂
    simp only [scmNoiseCrossTerm_def, Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    exact integrable_finsetSum _ fun m _ ↦ hsum_int i₁ i₂ m
  refine ⟨hint, ?_⟩
  ext i₁ i₂
  rw [integral_matrix_apply hint, Matrix.zero_apply]
  simp only [scmNoiseCrossTerm_def, Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [integral_finsetSum _ fun m _ ↦ hsum_int i₁ i₂ m]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_add
    (integrable_finsetSum _ fun ℓ _ ↦ memLp_star_mul_integrable (hS_mem m ℓ i₁) (hZ_mem m ℓ i₂))
    (integrable_finsetSum _ fun ℓ _ ↦ memLp_star_mul_integrable (hZ_mem m ℓ i₁) (hS_mem m ℓ i₂)),
    integral_finsetSum _ fun ℓ _ ↦ memLp_star_mul_integrable (hS_mem m ℓ i₁) (hZ_mem m ℓ i₂),
    integral_finsetSum _ fun ℓ _ ↦ memLp_star_mul_integrable (hZ_mem m ℓ i₁) (hS_mem m ℓ i₂)]
  have h1 : ∀ ℓ, ∫ ω, star (S (X ω) m ℓ i₁) * Zbar ω m ℓ i₂ ∂μ = 0 := fun ℓ ↦
    integral_mul_eq_zero_of_indep
      (hXZ.comp₀ hX_aem hZ_aem (continuous_star.measurable.comp (hS_meas m ℓ i₁)).aemeasurable
        (hZ_meas m ℓ i₂).aemeasurable)
      (hS_mem m ℓ i₁).star (hZ_mem m ℓ i₂) (hZ_mean m ℓ i₂)
  have h2 : ∀ ℓ, ∫ ω, star (Zbar ω m ℓ i₁) * S (X ω) m ℓ i₂ ∂μ = 0 := fun ℓ ↦ by
    rw [show (fun ω ↦ star (Zbar ω m ℓ i₁) * S (X ω) m ℓ i₂) =
      fun ω ↦ S (X ω) m ℓ i₂ * star (Zbar ω m ℓ i₁) from funext fun _ ↦ mul_comm _ _]
    exact integral_mul_eq_zero_of_indep
      (hXZ.comp₀ hX_aem hZ_aem (hS_meas m ℓ i₂).aemeasurable
        (continuous_star.measurable.comp (hZ_meas m ℓ i₁)).aemeasurable)
      (hS_mem m ℓ i₂) (hZ_mem m ℓ i₁).star (by rw [integral_star_eq, hZ_mean m ℓ i₁, star_zero])
  rw [Finset.sum_eq_zero (fun ℓ _ ↦ h1 ℓ), Finset.sum_eq_zero (fun ℓ _ ↦ h2 ℓ), add_zero]

/-- Vanishing of the signal-noise cross expectation when `X` and zero-mean `Zbar` are
independent. -/
theorem integral_scmNoiseCrossTerm {N M N_T N_R K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    {X : Ω → Matrix (Fin N) (Fin M) ℂ} {Zbar : Ω → Fin M → Matrix (Fin N) (Fin N_R) ℂ}
    (hX_mem : ∀ n m, MemLp (fun ω ↦ X ω n m) 2 μ)
    (hZ_mem : ∀ m n i, MemLp (fun ω ↦ Zbar ω m n i) 2 μ)
    (hZ_mean : ∀ m n i, ∫ ω, Zbar ω m n i ∂μ = 0) (hXZ : IndepFun X Zbar μ)
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ) :
    ∫ ω, scmNoiseCrossTerm wavelength spacing f_c Δf T T_sym f_T (X ω) α τ ν θ (Zbar ω) ∂μ = 0 :=
  (integrable_and_integral_scmNoiseCrossTerm hX_mem hZ_mem hZ_mean hXZ
    wavelength spacing f_c Δf T T_sym f_T α τ ν θ).2

/-- Repaired Eq. (76): `E[A_m(ν₁, ν₂)] = ((σ_x² / N) ∑_n D(ν₂ - ν₁)_{n,n}) I_N`. -/
theorem integral_scmCrossKernel {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin N) (Fin M) ℂ} {σ_x : ℝ}
    (hX_mem : ∀ n m, MemLp (fun ω ↦ X ω n m) 2 μ)
    (hX_cov : ∫ ω, outerProd (Matrix.vec (X ω)) (Matrix.vec (X ω)) ∂μ = (σ_x ^ 2 : ℂ) • 1)
    (m : Fin M) (f_c T ν₁ ν₂ : ℝ) :
    ∫ ω, scmCrossKernel (fun n ↦ X ω n m) f_c T ν₁ ν₂ ∂μ =
      (((σ_x ^ 2 : ℂ) / (N : ℂ)) * ∑ n : Fin N, iciMatrix N f_c T (ν₂ - ν₁) n n) •
        (1 : Matrix (Fin N) (Fin N) ℂ) := by
  let Kmat : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.dftMatrix N * iciMatrix N f_c T (ν₂ - ν₁) * (Matrix.dftMatrix N)ᴴ
  have hdiag : ∀ r : Fin N,
      Kmat r r = (N : ℂ)⁻¹ * ∑ n : Fin N, iciMatrix N f_c T (ν₂ - ν₁) n n := by
    intro r
    have hK : Kmat r r =
        ∑ n : Fin N, Matrix.dftMatrix N r n * iciMatrix N f_c T (ν₂ - ν₁) n n *
          star (Matrix.dftMatrix N r n) := by
      simp [Kmat, Matrix.mul_apply, Matrix.conjTranspose_apply, iciMatrix_def,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq']
    rw [hK, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hdft : Matrix.dftMatrix N r n * star (Matrix.dftMatrix N r n) = (N : ℂ)⁻¹ := by
      rw [Matrix.dftMatrix_apply, star_mul]
      have hs : (Real.sqrt N : ℂ)⁻¹ * star ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
        change (Real.sqrt N : ℂ)⁻¹ * (starRingEnd ℂ) ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹
        rw [map_inv₀, Complex.conj_ofReal, ← mul_inv]
        congr 1; exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
      have hnorm : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (n : ℂ) / (N : ℂ))‖ =
          1 := by
        rw [show (-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (n : ℂ) / (N : ℂ) =
          ((-2 * Real.pi * (r : ℝ) * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      calc (_ * _) * (_ * _)
          = ((Real.sqrt N : ℂ)⁻¹ * star ((Real.sqrt N : ℂ)⁻¹)) *
              (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (n : ℂ) / (N : ℂ)) *
              star (Complex.exp
                (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (n : ℂ) / (N : ℂ)))) := by ring
        _ = (N : ℂ)⁻¹ := by
            rw [hs, mul_star_self_complex, hnorm, one_pow, Complex.ofReal_one, mul_one]
    rw [mul_right_comm, hdft]
  ext r s; rw [integral_matrix_apply (integrable_scmCrossKernel hX_mem m f_c T ν₁ ν₂)]
  simp_rw [scmCrossKernel_eq_hadamard, Matrix.hadamard_apply, outerProd_apply, Pi.star_apply,
    star_star]
  rw [integral_mul_const, integral_star_mul_of_cov hX_mem hX_cov r s m m]
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one]
    change (σ_x ^ 2 : ℂ) * Kmat r r = _; rw [hdiag r]; ring
  · simp [hrs]

/-- Concrete counterexample at `N = 2, f_c = 1, T = 1, ν₁ = 0, ν₂ = 2, σ_x = 1` disproving the
paper's Eq. (76) formula `(σ_x² + ∑_{n=0}^{N-1} d_n) I` (`(1 : ℂ) ≠ (3 : ℂ)`). -/
theorem eq_76_erratum_counterexample :
    let μ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin 1 × Fin 2 → ℂ) (((1 : ℝ) ^ 2 : ℂ) • 1)
    let X : (Fin 1 × Fin 2 → ℂ) → Matrix (Fin 2) (Fin 1) ℂ := fun z n m ↦ z (m, n)
    (∫ ω, scmCrossKernel (fun n ↦ X ω n 0) 1 1 0 2 ∂μ) =
      (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (((1 : ℝ) ^ 2 : ℂ) + ∑ n : Fin 2, iciMatrix 2 1 1 (2 - 0) n n) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (∫ ω, scmCrossKernel (fun n ↦ X ω n 0) 1 1 0 2 ∂μ) ≠
      (((1 : ℝ) ^ 2 : ℂ) + ∑ n : Fin 2, iciMatrix 2 1 1 (2 - 0) n n) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro μ X
  have hpsd : (((1 : ℝ) ^ 2 : ℂ) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have hX_mem : ∀ (n : Fin 2) (m : Fin 1), MemLp (fun z ↦ X z n m) 2 μ := fun n m ↦
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ (m, n) 2 (by simp)
  have hX_cov : ∫ z, outerProd (Matrix.vec (X z)) (Matrix.vec (X z)) ∂μ =
      ((1 : ℝ) ^ 2 : ℂ) • 1 := by
    ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩; rw [integral_matrix_apply (integrable_outerProd_vec hX_mem)]
    simpa [μ, X, outerProd_apply, Matrix.vec_eq_uncurry] using
      TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hpsd
        (m₁, n₁) (m₂, n₂)
  have hsum_d : ∑ n : Fin 2, iciMatrix 2 1 1 (2 - 0) n n = 2 := by
    rw [Fin.sum_univ_two, iciMatrix_apply_same, iciMatrix_apply_same]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero,
      zero_div, zero_mul, Complex.ofReal_zero, Complex.exp_zero]
    rw [show Complex.I * ((2 * Real.pi * 1 * (1 * 1 / 2) * (2 - 0) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]; norm_num
  have htrue : (∫ ω, scmCrossKernel (fun n ↦ X ω n 0) 1 1 0 2 ∂μ) =
      (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [integral_scmCrossKernel hX_mem hX_cov 0 1 1 0 2, hsum_d]; norm_num
  have hpaper : (((1 : ℝ) ^ 2 : ℂ) + ∑ n : Fin 2, iciMatrix 2 1 1 (2 - 0) n n) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hsum_d]; norm_num
  refine ⟨htrue, hpaper, fun heq ↦ ?_⟩
  rw [htrue, hpaper] at heq; have h00 := congr_fun (congr_fun heq 0) 0; simp at h00

/-- Repaired Eq. (79): exact expectation `E[R^{cross}]` with corrected scalar factor `γ`. -/
noncomputable def expectedScmCrossTerm {N_T K : ℕ} (N M N_R : ℕ)
    (wavelength spacing f_c Δf T T_sym σ_x : ℝ) (f_T : Fin N_T → ℂ)
    (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  ∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁,
    (((σ_x ^ 2 : ℂ) / (N : ℂ)) * ∑ n : Fin N, iciMatrix N f_c T (ν k₂ - ν k₁) n n *
      (star (α k₁) * α k₂ * star (ulaSteering N_T wavelength spacing (θ k₁) ⬝ᵥ f_T) *
        (ulaSteering N_T wavelength spacing (θ k₂) ⬝ᵥ f_T) *
        (star (delaySteering N Δf (τ k₁)) ⬝ᵥ delaySteering N Δf (τ k₂)) *
        (star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering M f_c T_sym (ν k₁)))) •
    unconjOuterProd (star (ulaSteering N_R wavelength spacing (θ k₁)))
      (ulaSteering N_R wavelength spacing (θ k₂))

lemma expectedScmCrossTerm_def {N_T K : ℕ} (N M N_R : ℕ)
    (wavelength spacing f_c Δf T T_sym σ_x : ℝ) (f_T : Fin N_T → ℂ)
    (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ) :
    expectedScmCrossTerm N M N_R wavelength spacing f_c Δf T T_sym σ_x f_T α τ ν θ =
      ∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁,
        (((σ_x ^ 2 : ℂ) / (N : ℂ)) * ∑ n : Fin N, iciMatrix N f_c T (ν k₂ - ν k₁) n n *
          (star (α k₁) * α k₂ * star (ulaSteering N_T wavelength spacing (θ k₁) ⬝ᵥ f_T) *
            (ulaSteering N_T wavelength spacing (θ k₂) ⬝ᵥ f_T) *
            (star (delaySteering N Δf (τ k₁)) ⬝ᵥ delaySteering N Δf (τ k₂)) *
            (star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ
              dopplerSteering M f_c T_sym (ν k₁)))) •
        unconjOuterProd (star (ulaSteering N_R wavelength spacing (θ k₁)))
          (ulaSteering N_R wavelength spacing (θ k₂)) := by rfl

/-- Exact expectation of `scmCrossTerm` (repaired Eq. (79)). -/
theorem integral_scmCrossTerm {N M N_T N_R K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → Matrix (Fin N) (Fin M) ℂ} {σ_x : ℝ}
    (hX_mem : ∀ n m, MemLp (fun ω ↦ X ω n m) 2 μ)
    (hX_cov : ∫ ω, outerProd (Matrix.vec (X ω)) (Matrix.vec (X ω)) ∂μ = (σ_x ^ 2 : ℂ) • 1)
    (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ) :
    ∫ ω, scmCrossTerm N_R wavelength spacing f_c Δf T T_sym f_T (X ω) α τ ν θ ∂μ =
      expectedScmCrossTerm N M N_R wavelength spacing f_c Δf T T_sym σ_x f_T α τ ν θ := by
  let quad (k₁ k₂ : Fin K) (ω : Ω) : ℂ := star (delaySteering N Δf (τ k₁)) ⬝ᵥ
    (∑ m : Fin M, (dopplerSteering M f_c T_sym (ν k₁) m *
        star (dopplerSteering M f_c T_sym (ν k₂) m)) •
      scmCrossKernel (fun n : Fin N ↦ X ω n m) f_c T (ν k₁) (ν k₂)).mulVec
      (delaySteering N Δf (τ k₂))
  have hint_quad : ∀ k₁ k₂, Integrable (quad k₁ k₂) μ := fun k₁ k₂ ↦ by
    simp only [quad, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    simp only [dotProduct, Matrix.mulVec]
    exact integrable_finsetSum _ fun m _ ↦ (integrable_finsetSum _ fun r _ ↦
      (integrable_finsetSum _ fun s _ ↦ ((matrixEntryCLM r s).integrable_comp
        (integrable_scmCrossKernel hX_mem m f_c T _ _)).mul_const _).const_mul _).const_mul _
  have hval_quad : ∀ k₁ k₂, ∫ ω, quad k₁ k₂ ω ∂μ =
      (((σ_x ^ 2 : ℂ) / (N : ℂ)) * ∑ n : Fin N, iciMatrix N f_c T (ν k₂ - ν k₁) n n) *
        (star (delaySteering N Δf (τ k₁)) ⬝ᵥ delaySteering N Δf (τ k₂)) *
        (star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering M f_c T_sym (ν k₁)) := by
    intro k₁ k₂
    let fX (ω : Ω) : Matrix (Fin N) (Fin N) ℂ := ∑ m : Fin M,
      (dopplerSteering M f_c T_sym (ν k₁) m * star (dopplerSteering M f_c T_sym (ν k₂) m)) •
      scmCrossKernel (fun n : Fin N ↦ X ω n m) f_c T (ν k₁) (ν k₂)
    have hsum_int : Integrable fX μ := integrable_finsetSum _ fun m _ ↦
      (integrable_scmCrossKernel hX_mem m f_c T (ν k₁) (ν k₂)).fun_smul _
    let matCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ := ∑ r : Fin N, ∑ s : Fin N,
      (star (delaySteering N Δf (τ k₁) r) * delaySteering N Δf (τ k₂) s) • matrixEntryCLM r s
    have hquad_clm : ∀ M0 : Matrix (Fin N) (Fin N) ℂ,
        star (delaySteering N Δf (τ k₁)) ⬝ᵥ M0.mulVec (delaySteering N Δf (τ k₂)) = matCLM M0 := by
      intro M0
      simp only [matCLM, sum_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_apply]; change _ = (_ * _) * M0 r s; ring
    have hcomm : ∫ ω, matCLM (fX ω) ∂μ = matCLM (∫ ω, fX ω ∂μ) :=
      matCLM.integral_comp_comm hsum_int
    have hsum_eq : ∫ ω, fX ω ∂μ = ∑ m : Fin M, (dopplerSteering M f_c T_sym (ν k₁) m *
        star (dopplerSteering M f_c T_sym (ν k₂) m)) • ((((σ_x ^ 2 : ℂ) / (N : ℂ)) *
          ∑ n : Fin N, iciMatrix N f_c T (ν k₂ - ν k₁) n n) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [integral_finsetSum _ fun m _ ↦
        (integrable_scmCrossKernel hX_mem m f_c T (ν k₁) (ν k₂)).fun_smul _]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [integral_smul, integral_scmCrossKernel hX_mem hX_cov m f_c T (ν k₁) (ν k₂)]
    rw [show (fun ω ↦ quad k₁ k₂ ω) = fun ω ↦ matCLM (fX ω) from funext fun ω ↦ hquad_clm _,
      hcomm, ← hquad_clm, hsum_eq]
    simp only [smul_smul, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul, ← Finset.sum_mul]
    rw [show ∑ m : Fin M, dopplerSteering M f_c T_sym (ν k₁) m *
        star (dopplerSteering M f_c T_sym (ν k₂) m) =
        star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering M f_c T_sym (ν k₁) from by
      simp only [dotProduct, Pi.star_apply]; exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _]
    ring
  ext r s
  rw [integral_matrix_apply (integrable_scmCrossTerm N_R hX_mem wavelength spacing f_c Δf T T_sym
    f_T α τ ν θ)]
  simp only [scmCrossTerm_def, expectedScmCrossTerm_def, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦
    ((hint_quad k₁ k₂).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [integral_finsetSum _ fun k₂ _ ↦ ((hint_quad k₁ k₂).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [integral_mul_const, integral_const_mul, hval_quad k₁ k₂, ← Finset.sum_mul]; ring

/-- Idealized signal covariance term `N M σ_x² ∑_k β_k a_R^*(θ_k) a_R^T(θ_k)`. -/
noncomputable def modelSignalCovMatrix {N_T K : ℕ} (N M N_R : ℕ) (wavelength spacing σ_x : ℝ)
    (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  ((N : ℂ) * (M : ℂ) * (σ_x ^ 2 : ℂ)) •
    ∑ k : Fin K, (targetSpatialPower wavelength spacing f_T (α k) (θ k) : ℂ) •
      unconjOuterProd (star (ulaSteering N_R wavelength spacing (θ k)))
        (ulaSteering N_R wavelength spacing (θ k))

lemma modelSignalCovMatrix_def {N_T K : ℕ} (N M N_R : ℕ) (wavelength spacing σ_x : ℝ)
    (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ =
      ((N : ℂ) * (M : ℂ) * (σ_x ^ 2 : ℂ)) •
        ∑ k : Fin K, (targetSpatialPower wavelength spacing f_T (α k) (θ k) : ℂ) •
          unconjOuterProd (star (ulaSteering N_R wavelength spacing (θ k)))
            (ulaSteering N_R wavelength spacing (θ k)) := by rfl

/-- Idealized Lemma 1 spatial covariance matrix `R_model = R_sig + N M σ² I`. -/
noncomputable def modelSpatialCovMatrix {N_T K : ℕ} (N M N_R : ℕ)
    (wavelength spacing σ_x σ : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    Matrix (Fin N_R) (Fin N_R) ℂ :=
  modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ +
    ((N : ℂ) * (M : ℂ) * (σ ^ 2 : ℂ)) • (1 : Matrix (Fin N_R) (Fin N_R) ℂ)

lemma modelSpatialCovMatrix_def {N_T K : ℕ} (N M N_R : ℕ)
    (wavelength spacing σ_x σ : ℝ) (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (θ : Fin K → ℝ) :
    modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ =
      modelSignalCovMatrix N M N_R wavelength spacing σ_x f_T α θ +
        ((N : ℂ) * (M : ℂ) * (σ ^ 2 : ℂ)) • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) := by rfl

/-- Exact expectation of the sample SCM: `E[R] = R_model + E[R^{cross}]`. -/
theorem integral_spatialCovMatrix_eq_exact {N M N_T N_R K : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Matrix (Fin N) (Fin M) ℂ} {Zbar : Ω → Fin M → Matrix (Fin N) (Fin N_R) ℂ}
    {σ_x σ : ℝ} (hX_mem : ∀ n m, MemLp (fun ω ↦ X ω n m) 2 μ)
    (hX_cov : ∫ ω, outerProd (Matrix.vec (X ω)) (Matrix.vec (X ω)) ∂μ = (σ_x ^ 2 : ℂ) • 1)
    (hZ_mem : ∀ m n i, MemLp (fun ω ↦ Zbar ω m n i) 2 μ)
    (hZ_mean : ∀ m n i, ∫ ω, Zbar ω m n i ∂μ = 0)
    (hZ_cov : ∀ m, ∫ ω, outerProd (Matrix.vec (Zbar ω m)) (Matrix.vec (Zbar ω m)) ∂μ =
      (σ ^ 2 : ℂ) • 1)
    (hXZ : IndepFun X Zbar μ) (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ) :
    ∫ ω, spatialCovMatrix
        (spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T (X ω) α τ ν θ (Zbar ω))
        ∂μ =
      modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ +
        expectedScmCrossTerm N M N_R wavelength spacing f_c Δf T T_sym σ_x f_T α τ ν θ := by
  have h1 := integrable_scmDirectTerm N_R hX_mem wavelength spacing f_T α θ
  have h2 := integrable_scmCrossTerm N_R hX_mem wavelength spacing f_c Δf T T_sym f_T α τ ν θ
  obtain ⟨h3, hv3⟩ := integrable_and_integral_scmNoiseCrossTerm
    hX_mem hZ_mem hZ_mean hXZ wavelength spacing f_c Δf T T_sym f_T α τ ν θ
  simp_rw [spatialCovMatrix_eq_scm_decomp]
  rw [integral_matrix_add (integrable_matrix_add (integrable_matrix_add h1 h2) h3)
      (integrable_scmNoiseTerm hZ_mem),
    integral_matrix_add (integrable_matrix_add h1 h2) h3, integral_matrix_add h1 h2,
    integral_scmDirectTerm hX_mem hX_cov, integral_scmCrossTerm hX_mem hX_cov, hv3,
    integral_scmNoiseTerm hZ_mem hZ_cov, add_zero, modelSpatialCovMatrix_def,
    modelSignalCovMatrix_def]
  abel

/-- Lemma 1 (Eq. (18), Supp. Eq. (80)): under exact delay or Doppler orthogonality between
distinct targets, `E[R] = R_model`. -/
theorem integral_spatialCovMatrix_eq_model_of_separated {N M N_T N_R K : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Matrix (Fin N) (Fin M) ℂ} {Zbar : Ω → Fin M → Matrix (Fin N) (Fin N_R) ℂ}
    {σ_x σ : ℝ} (hX_mem : ∀ n m, MemLp (fun ω ↦ X ω n m) 2 μ)
    (hX_cov : ∫ ω, outerProd (Matrix.vec (X ω)) (Matrix.vec (X ω)) ∂μ = (σ_x ^ 2 : ℂ) • 1)
    (hZ_mem : ∀ m n i, MemLp (fun ω ↦ Zbar ω m n i) 2 μ)
    (hZ_mean : ∀ m n i, ∫ ω, Zbar ω m n i ∂μ = 0)
    (hZ_cov : ∀ m, ∫ ω, outerProd (Matrix.vec (Zbar ω m)) (Matrix.vec (Zbar ω m)) ∂μ =
      (σ ^ 2 : ℂ) • 1)
    (hXZ : IndepFun X Zbar μ) (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (hsep : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ →
      star (delaySteering N Δf (τ k₁)) ⬝ᵥ delaySteering N Δf (τ k₂) = 0 ∨
      star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering M f_c T_sym (ν k₁) = 0) :
    ∫ ω, spatialCovMatrix (spaceFastTimeSlice wavelength spacing f_c Δf T T_sym
        f_T (X ω) α τ ν θ (Zbar ω)) ∂μ =
      modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ := by
  rw [integral_spatialCovMatrix_eq_exact hX_mem hX_cov hZ_mem hZ_mean hZ_cov hXZ]
  have hzero :
      expectedScmCrossTerm N M N_R wavelength spacing f_c Δf T T_sym σ_x f_T α τ ν θ = 0 := by
    rw [expectedScmCrossTerm_def]
    refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
    rcases hsep k₁ k₂ (Finset.mem_erase.mp hk₂).1.symm with h | h <;> simp [h]
  rw [hzero, add_zero]

/-- Quantitative cross-term bound on `‖E[R] - R_model‖` under approximate delay-Doppler
separation `ε_τ, ε_ν`. -/
theorem norm_integral_spatialCovMatrix_sub_model_le {N M N_T N_R K : ℕ} [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Matrix (Fin N) (Fin M) ℂ} {Zbar : Ω → Fin M → Matrix (Fin N) (Fin N_R) ℂ}
    {σ_x σ : ℝ} (hX_mem : ∀ n m, MemLp (fun ω ↦ X ω n m) 2 μ)
    (hX_cov : ∫ ω, outerProd (Matrix.vec (X ω)) (Matrix.vec (X ω)) ∂μ = (σ_x ^ 2 : ℂ) • 1)
    (hZ_mem : ∀ m n i, MemLp (fun ω ↦ Zbar ω m n i) 2 μ)
    (hZ_mean : ∀ m n i, ∫ ω, Zbar ω m n i ∂μ = 0)
    (hZ_cov : ∀ m, ∫ ω, outerProd (Matrix.vec (Zbar ω m)) (Matrix.vec (Zbar ω m)) ∂μ =
      (σ ^ 2 : ℂ) • 1)
    (hXZ : IndepFun X Zbar μ) (wavelength spacing f_c Δf T T_sym : ℝ) (f_T : Fin N_T → ℂ)
    (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ) {ε_τ ε_ν : ℝ} (hετ : 0 ≤ ε_τ) (hεν : 0 ≤ ε_ν)
    (hsep : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ →
      ‖star (delaySteering N Δf (τ k₁)) ⬝ᵥ delaySteering N Δf (τ k₂)‖ ≤ ε_τ ∨
      ‖star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering M f_c T_sym (ν k₁)‖ ≤ ε_ν) :
    ‖(∫ ω, spatialCovMatrix
        (spaceFastTimeSlice wavelength spacing f_c Δf T T_sym f_T (X ω) α τ ν θ (Zbar ω))
        ∂μ) -
      modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ‖ ≤
      σ_x ^ 2 * max ((M : ℝ) * ε_τ) ((N : ℝ) * ε_ν) *
        ∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁, ‖α k₁‖ * ‖α k₂‖ *
          ‖ulaSteering N_T wavelength spacing (θ k₁) ⬝ᵥ f_T‖ *
          ‖ulaSteering N_T wavelength spacing (θ k₂) ⬝ᵥ f_T‖ := by
  rw [integral_spatialCovMatrix_eq_exact hX_mem hX_cov hZ_mem hZ_mean hZ_cov hXZ,
    add_sub_cancel_left]
  have hnn : 0 ≤ σ_x ^ 2 * max ((M : ℝ) * ε_τ) ((N : ℝ) * ε_ν) *
      ∑ k₁ : Fin K, ∑ k₂ ∈ Finset.univ.erase k₁, ‖α k₁‖ * ‖α k₂‖ *
        ‖ulaSteering N_T wavelength spacing (θ k₁) ⬝ᵥ f_T‖ *
        ‖ulaSteering N_T wavelength spacing (θ k₂) ⬝ᵥ f_T‖ :=
    mul_nonneg (mul_nonneg (sq_nonneg σ_x)
        (le_max_of_le_right (mul_nonneg (Nat.cast_nonneg N) hεν)))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
  rw [Matrix.norm_le_iff hnn]; intro i j; rw [expectedScmCrossTerm_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, unconjOuterProd_apply, Pi.star_apply]
  refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k₁ _ ↦ (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k₂ hk₂ ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let γ : ℂ := ((σ_x ^ 2 : ℂ) / (N : ℂ)) * ∑ n : Fin N, iciMatrix N f_c T (ν k₂ - ν k₁) n n
  have hγ : ‖γ‖ ≤ σ_x ^ 2 := by
    have hs : ‖∑ n : Fin N, iciMatrix N f_c T (ν k₂ - ν k₁) n n‖ ≤ (N : ℝ) :=
      (norm_sum_le _ _).trans (by simp_rw [norm_iciMatrix_diag]; simp)
    have hnorm :
        ‖γ‖ = (σ_x ^ 2 / (N : ℝ)) * ‖∑ n : Fin N, iciMatrix N f_c T (ν k₂ - ν k₁) n n‖ := by
      simp only [γ, norm_mul, norm_div, Complex.norm_pow, Complex.norm_real,
        Complex.norm_natCast, Real.norm_eq_abs, sq_abs]
    exact hnorm ▸ ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
      (div_mul_cancel₀ _ hNpos.ne'))
  have hb : ‖star (delaySteering N Δf (τ k₁)) ⬝ᵥ delaySteering N Δf (τ k₂)‖ ≤ (N : ℝ) :=
    (norm_sum_le _ _).trans
      (by simp_rw [Pi.star_apply, norm_mul, norm_star, norm_delaySteering_apply]; simp)
  have hc : ‖star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering M f_c T_sym (ν k₁)‖ ≤
      (M : ℝ) := (norm_sum_le _ _).trans
    (by simp_rw [Pi.star_apply, norm_mul, norm_star, norm_dopplerSteering_apply]; simp)
  have hbc : ‖(star (delaySteering N Δf (τ k₁)) ⬝ᵥ delaySteering N Δf (τ k₂)) *
        (star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering M f_c T_sym (ν k₁))‖ ≤
      max ((M : ℝ) * ε_τ) ((N : ℝ) * ε_ν) := by
    rw [norm_mul]
    rcases hsep k₁ k₂ (Finset.mem_erase.mp hk₂).1.symm with hτ | hν
    · exact (mul_le_mul hτ hc (norm_nonneg _) hετ).trans (by rw [mul_comm]; exact le_max_left _ _)
    · exact (mul_le_mul hb hν (norm_nonneg _) (Nat.cast_nonneg N)).trans (le_max_right _ _)
  have ho : ‖star (ulaSteering N_R wavelength spacing (θ k₁) i) *
      ulaSteering N_R wavelength spacing (θ k₂) j‖ = 1 := by
    rw [norm_mul, norm_star, norm_ulaSteering_apply, norm_ulaSteering_apply, one_mul]
  let S_ab := ‖α k₁‖ * ‖α k₂‖ * ‖ulaSteering N_T wavelength spacing (θ k₁) ⬝ᵥ f_T‖ *
    ‖ulaSteering N_T wavelength spacing (θ k₂) ⬝ᵥ f_T‖
  let p := star (α k₁) * α k₂ * star (ulaSteering N_T wavelength spacing (θ k₁) ⬝ᵥ f_T) *
    (ulaSteering N_T wavelength spacing (θ k₂) ⬝ᵥ f_T) *
    (star (delaySteering N Δf (τ k₁)) ⬝ᵥ delaySteering N Δf (τ k₂)) *
    (star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering M f_c T_sym (ν k₁))
  let q := star (ulaSteering N_R wavelength spacing (θ k₁) i) *
    ulaSteering N_R wavelength spacing (θ k₂) j
  rw [show ((σ_x ^ 2 : ℂ) / (N : ℂ) * ∑ n : Fin N, iciMatrix N f_c T (ν k₂ - ν k₁) n n * p) * q =
      (γ * p) * q from by simp only [γ, ← Finset.sum_mul]; ring]
  calc ‖(γ * p) * q‖
      = ‖γ‖ * S_ab * ‖(star (delaySteering N Δf (τ k₁)) ⬝ᵥ delaySteering N Δf (τ k₂)) *
          (star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering M f_c T_sym (ν k₁))‖ := by
          simp only [p, q, norm_mul, norm_star, ho, mul_one, S_ab]; ring
    _ ≤ σ_x ^ 2 * S_ab * max ((M : ℝ) * ε_τ) ((N : ℝ) * ε_ν) := by gcongr
    _ = σ_x ^ 2 * max ((M : ℝ) * ε_τ) ((N : ℝ) * ε_ν) * S_ab := by ring

/-! ### Canonical Joint Proper Complex Gaussian Stochastic Witness -/

/-- Canonical joint probability space for independent complex Gaussian data `X` and noise `Z̄`. -/
abbrev ScmSampleSpace (N M N_R : ℕ) : Type :=
  (Fin M × Fin N → ℂ) × (Fin M × Fin N_R × Fin N → ℂ)

/-- Product proper complex Gaussian measure `CN(0, σ_x² I) ⊗ CN(0, σ² I)` on `ScmSampleSpace`. -/
noncomputable def scmJointMeasure (N M N_R : ℕ) (σ_x σ : ℝ) :
    Measure (ScmSampleSpace N M N_R) :=
  (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin M × Fin N → ℂ) ((σ_x ^ 2 : ℂ) • 1)).prod
    (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin M × Fin N_R × Fin N → ℂ) ((σ ^ 2 : ℂ) • 1))

lemma scmJointMeasure_def (N M N_R : ℕ) (σ_x σ : ℝ) :
    scmJointMeasure N M N_R σ_x σ =
      (TauCeti.Probability.properComplexGaussianMeasure
          (0 : Fin M × Fin N → ℂ) ((σ_x ^ 2 : ℂ) • 1)).prod
        (TauCeti.Probability.properComplexGaussianMeasure
          (0 : Fin M × Fin N_R × Fin N → ℂ) ((σ ^ 2 : ℂ) • 1)) := by rfl

instance isProbabilityMeasure_scmJointMeasure (N M N_R : ℕ) (σ_x σ : ℝ) :
    IsProbabilityMeasure (scmJointMeasure N M N_R σ_x σ) := by
  rw [scmJointMeasure_def]; infer_instance

/-- Transmit symbol matrix `X` realized on the first coordinate of `ScmSampleSpace`. -/
def scmJointX {N M N_R : ℕ} (ω : ScmSampleSpace N M N_R) : Matrix (Fin N) (Fin M) ℂ :=
  fun n m ↦ ω.1 (m, n)

lemma scmJointX_def {N M N_R : ℕ} (ω : ScmSampleSpace N M N_R) :
    scmJointX ω = fun n m ↦ ω.1 (m, n) := by rfl

@[simp]
lemma scmJointX_apply {N M N_R : ℕ} (ω : ScmSampleSpace N M N_R) (n : Fin N) (m : Fin M) :
    scmJointX ω n m = ω.1 (m, n) := by rfl

/-- Additive receiver noise tensor `Z̄` realized on the second coordinate of `ScmSampleSpace`. -/
def scmJointZbar {N M N_R : ℕ} (ω : ScmSampleSpace N M N_R) :
    Fin M → Matrix (Fin N) (Fin N_R) ℂ := fun m n i ↦ ω.2 (m, i, n)

lemma scmJointZbar_def {N M N_R : ℕ} (ω : ScmSampleSpace N M N_R) :
    scmJointZbar ω = fun m n i ↦ ω.2 (m, i, n) := by rfl

@[simp]
lemma scmJointZbar_apply {N M N_R : ℕ} (ω : ScmSampleSpace N M N_R)
    (m : Fin M) (n : Fin N) (i : Fin N_R) : scmJointZbar ω m n i = ω.2 (m, i, n) := by rfl

theorem scmJointX_memLp (N M N_R : ℕ) (σ_x σ : ℝ) (n : Fin N) (m : Fin M) :
    MemLp (fun ω : ScmSampleSpace N M N_R ↦ scmJointX ω n m) 2
      (scmJointMeasure N M N_R σ_x σ) :=
  (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ (m, n) 2 (by simp))
    |>.comp_measurePreserving
      (by rw [scmJointMeasure_def]; exact MeasureTheory.measurePreserving_fst)

theorem scmJointZbar_memLp (N M N_R : ℕ) (σ_x σ : ℝ) (m : Fin M) (n : Fin N) (i : Fin N_R) :
    MemLp (fun ω : ScmSampleSpace N M N_R ↦ scmJointZbar ω m n i) 2
      (scmJointMeasure N M N_R σ_x σ) :=
  (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ (m, i, n) 2 (by simp))
    |>.comp_measurePreserving
      (by rw [scmJointMeasure_def]; exact MeasureTheory.measurePreserving_snd)

theorem indepFun_scmJointX_scmJointZbar (N M N_R : ℕ) (σ_x σ : ℝ) :
    IndepFun (scmJointX (N := N) (M := M) (N_R := N_R)) scmJointZbar
      (scmJointMeasure N M N_R σ_x σ) := by
  have hind : IndepFun (Prod.fst : ScmSampleSpace N M N_R → Fin M × Fin N → ℂ)
      (Prod.snd : ScmSampleSpace N M N_R → Fin M × Fin N_R × Fin N → ℂ)
      (scmJointMeasure N M N_R σ_x σ) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _; rw [scmJointMeasure_def]
    rw [show ((Prod.fst : ScmSampleSpace N M N_R → _) ⁻¹' s) ∩
        ((Prod.snd : ScmSampleSpace N M N_R → _) ⁻¹' t) = s ×ˢ t by ext ⟨_, _⟩; simp,
      show (Prod.fst : ScmSampleSpace N M N_R → _) ⁻¹' s = s ×ˢ Set.univ by ext ⟨_, _⟩; simp,
      show (Prod.snd : ScmSampleSpace N M N_R → _) ⁻¹' t = Set.univ ×ˢ t by ext ⟨_, _⟩; simp,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, mul_one, one_mul]
  exact hind.comp (Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
      Measurable.of_eval fun _ ↦ measurable_pi_apply _)

theorem integral_scmJointZbar_eq_zero (N M N_R : ℕ) (σ_x σ : ℝ)
    (m : Fin M) (n : Fin N) (i : Fin N_R) :
    ∫ ω : ScmSampleSpace N M N_R, scmJointZbar ω m n i ∂scmJointMeasure N M N_R σ_x σ = 0 := by
  simp_rw [scmJointZbar_apply]
  rw [scmJointMeasure_def, MeasureTheory.integral_fun_snd
    (f := fun z : Fin M × Fin N_R × Fin N → ℂ ↦ z (m, i, n))]
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hint : Integrable (fun z : Fin M × Fin N_R × Fin N → ℂ ↦ z)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σ ^ 2 : ℂ) • 1)) :=
    integrable_pi_iff.mpr fun p ↦ (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
      0 _ p 2 (by simp)).integrable one_le_two
  have hev := congr_fun (TauCeti.Probability.integral_id_properComplexGaussianMeasure
    (0 : Fin M × Fin N_R × Fin N → ℂ) ((σ ^ 2 : ℂ) • 1)) (m, i, n)
  simpa [hev] using (ContinuousLinearMap.proj (R := ℝ) (m, i, n) :
    (Fin M × Fin N_R × Fin N → ℂ) →L[ℝ] ℂ).integral_comp_comm hint

private lemma posSemidef_sq_smul_one (ι : Type*) [DecidableEq ι] (v : ℝ) :
    ((v ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  simpa [Complex.ofReal_pow] using Matrix.PosSemidef.one.smul (zero_le_real.mpr (sq_nonneg v))

theorem integral_outerProd_vec_scmJointX (N M N_R : ℕ) (σ_x σ : ℝ) :
    ∫ ω : ScmSampleSpace N M N_R, outerProd (Matrix.vec (scmJointX ω))
        (Matrix.vec (scmJointX ω)) ∂scmJointMeasure N M N_R σ_x σ = (σ_x ^ 2 : ℂ) • 1 := by
  ext ⟨m₁, n₁⟩ ⟨m₂, n₂⟩
  rw [integral_matrix_apply (integrable_outerProd_vec (scmJointX_memLp N M N_R σ_x σ)),
    scmJointMeasure_def]
  simp only [outerProd_apply, Matrix.vec_eq_uncurry, Function.uncurry_apply_pair, scmJointX_apply]
  rw [MeasureTheory.integral_fun_fst
    (f := fun x : Fin M × Fin N → ℂ ↦ x (m₁, n₁) * star (x (m₂, n₂)))]
  simpa [Measure.real_def] using
    TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin M × Fin N → ℂ) (posSemidef_sq_smul_one _ σ_x) (m₁, n₁) (m₂, n₂)

theorem integral_outerProd_vec_scmJointZbar (N M N_R : ℕ) (σ_x σ : ℝ) (m : Fin M) :
    ∫ ω : ScmSampleSpace N M N_R, outerProd (Matrix.vec (scmJointZbar ω m))
        (Matrix.vec (scmJointZbar ω m)) ∂scmJointMeasure N M N_R σ_x σ = (σ ^ 2 : ℂ) • 1 := by
  ext ⟨i₁, n₁⟩ ⟨i₂, n₂⟩
  rw [integral_matrix_apply (integrable_outerProd_vec (scmJointZbar_memLp N M N_R σ_x σ m)),
    scmJointMeasure_def]
  simp only [outerProd_apply, Matrix.vec_eq_uncurry, Function.uncurry_apply_pair,
    scmJointZbar_apply]
  rw [MeasureTheory.integral_fun_snd
    (f := fun z : Fin M × Fin N_R × Fin N → ℂ ↦ z (m, i₁, n₁) * star (z (m, i₂, n₂)))]
  simpa [Measure.real_def, Matrix.one_apply] using
    TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin M × Fin N_R × Fin N → ℂ) (posSemidef_sq_smul_one _ σ) (m, i₁, n₁) (m, i₂, n₂)

/-- End-to-end instantiation of Lemma 1 on the canonical joint proper complex Gaussian space. -/
theorem integral_spatialCovMatrix_scmJointMeasure_eq_model_of_separated
    {N M N_T N_R K : ℕ} (wavelength spacing f_c Δf T T_sym σ_x σ : ℝ)
    (f_T : Fin N_T → ℂ) (α : Fin K → ℂ) (τ ν θ : Fin K → ℝ)
    (hsep : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ →
      star (delaySteering N Δf (τ k₁)) ⬝ᵥ delaySteering N Δf (τ k₂) = 0 ∨
      star (dopplerSteering M f_c T_sym (ν k₂)) ⬝ᵥ dopplerSteering M f_c T_sym (ν k₁) = 0) :
    ∫ ω : ScmSampleSpace N M N_R, spatialCovMatrix (spaceFastTimeSlice wavelength spacing f_c Δf
        T T_sym f_T (scmJointX ω) α τ ν θ (scmJointZbar ω)) ∂scmJointMeasure N M N_R σ_x σ =
      modelSpatialCovMatrix N M N_R wavelength spacing σ_x σ f_T α θ :=
  integral_spatialCovMatrix_eq_model_of_separated (scmJointX_memLp N M N_R σ_x σ)
    (integral_outerProd_vec_scmJointX N M N_R σ_x σ) (scmJointZbar_memLp N M N_R σ_x σ)
    (integral_scmJointZbar_eq_zero N M N_R σ_x σ)
    (integral_outerProd_vec_scmJointZbar N M N_R σ_x σ)
    (indepFun_scmJointX_scmJointZbar N M N_R σ_x σ)
    wavelength spacing f_c Δf T T_sym f_T α τ ν θ hsep

end Papers.arxiv_2103_15694

end
