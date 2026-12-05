module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Liu, Tianyao Huang, Yimin Liu,
   "Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit Covariance
   Constraint", arXiv:2109.00779 (v1), https://arxiv.org/abs/2109.00779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Joint MIMO Radar and Multiuser Communications Signal Model

This module formalizes Section II (Sections II-A–II-D) together with the rank-reduced spectral
factorization from Xiang Liu, Tianyao Huang, and Yimin Liu, *Transmit Design for Joint MIMO Radar
and Multiuser Communications with Transmit Covariance Constraint* (`arXiv:2109.00779v1`).

## Main declarations

* `Papers.arxiv_2109_00779.transmitSignal`, `Papers.arxiv_2109_00779.channelOutput`,
  `Papers.arxiv_2109_00779.channelOutput_transmitSignal`: joint linear-precoded transmit signal
  and Gaussian broadcast channel output.
* `Papers.arxiv_2109_00779.integral_vecMulVec_star_eq_zero_of_indepFun`,
  `Papers.arxiv_2109_00779.expected_sample_covariance_eq`,
  `Papers.arxiv_2109_00779.expected_sample_covariance_eq_of_indepFun`: vanishing
  cross-covariance under statistical independence and zero mean, and sample-averaged transmit
  covariance identity.
* `Papers.arxiv_2109_00779.covConstraint`, `Papers.arxiv_2109_00779.effectiveChannelCov`,
  `Papers.arxiv_2109_00779.receivedSignalPower_eq`,
  `Papers.arxiv_2109_00779.totalRxPlusNoiseStd`: transmit covariance constraint, effective
  channel covariance, per-user received signal power, and total received-plus-noise standard
  deviation.
* `Papers.arxiv_2109_00779.tbfSINR`, `Papers.arxiv_2109_00779.tbfSINROfF`,
  `Papers.arxiv_2109_00779.dpcSINR`, `Papers.arxiv_2109_00779.worstSINR`,
  `Papers.arxiv_2109_00779.sumRate`: transmit beamforming and dirty-paper-coding SINRs and
  utility functions.
* `Papers.arxiv_2109_00779.tbfFFConstraint`, `Papers.arxiv_2109_00779.schurBlock`,
  `Papers.arxiv_2109_00779.tbfFFConstraint_iff_posSemidef_schurBlock`,
  `Papers.arxiv_2109_00779.recoverWc`, `Papers.arxiv_2109_00779.recoverWr`,
  `Papers.arxiv_2109_00779.sSup_tbf_eq`, `Papers.arxiv_2109_00779.sSup_dpc_eq`: Schur
  complement equivalence, precoder recovery, and optimization reformulation equivalences.
* `Papers.arxiv_2109_00779.SpectralDecomposition`,
  `Papers.arxiv_2109_00779.exists_spectralDecomposition`,
  `Papers.arxiv_2109_00779.SpectralDecomposition.tbfFFConstraint_iff_exists_reduced`,
  `Papers.arxiv_2109_00779.zfDpc_cholesky_exists`,
  `Papers.arxiv_2109_00779.zfDpc_cholesky_properties`: rank-reduced spectral factorization and
  zero-forcing DPC Cholesky factorization.

## Source correspondence

* `arXiv:2109.00779v1`, Section II (Sections II-A–II-D): Eqs. (1)–(15) and the precoder recovery
  formula Eq. (12).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2109_00779

/-! ### Shared Signal and Channel Model -/

section SignalAndChannel

/-- Joint linear-precoded transmit signal `W_r *ᵥ s + W_c *ᵥ c`. -/
def transmitSignal {M K : ℕ} (W_r : Matrix (Fin M) (Fin M) ℂ) (W_c : Matrix (Fin M) (Fin K) ℂ)
    (s : Fin M → ℂ) (c : Fin K → ℂ) : Fin M → ℂ :=
  W_r *ᵥ s + W_c *ᵥ c

/-- Definitional expansion of `transmitSignal`. -/
theorem transmitSignal_def {M K : ℕ} (W_r : Matrix (Fin M) (Fin M) ℂ)
    (W_c : Matrix (Fin M) (Fin K) ℂ) (s : Fin M → ℂ) (c : Fin K → ℂ) :
    transmitSignal W_r W_c s c = W_r *ᵥ s + W_c *ᵥ c := by
  rw [transmitSignal]

@[simp, grind =]
theorem transmitSignal_apply {M K : ℕ} (W_r : Matrix (Fin M) (Fin M) ℂ)
    (W_c : Matrix (Fin M) (Fin K) ℂ) (s : Fin M → ℂ) (c : Fin K → ℂ) (m : Fin M) :
    transmitSignal W_r W_c s c m = (W_r *ᵥ s) m + (W_c *ᵥ c) m := by
  rw [transmitSignal, Pi.add_apply]

/-- Vector Gaussian broadcast channel output `H *ᵥ x + v`. -/
def channelOutput {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ) (x : Fin M → ℂ)
    (v : Fin K → ℂ) : Fin K → ℂ :=
  H *ᵥ x + v

/-- Definitional expansion of `channelOutput`. -/
theorem channelOutput_def {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ) (x : Fin M → ℂ)
    (v : Fin K → ℂ) :
    channelOutput H x v = H *ᵥ x + v := by
  rw [channelOutput]

@[simp, grind =]
theorem channelOutput_apply {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ) (x : Fin M → ℂ)
    (v : Fin K → ℂ) (k : Fin K) :
    channelOutput H x v k = (H *ᵥ x) k + v k := by
  rw [channelOutput, Pi.add_apply]

/-- Expanded channel output when transmitting `transmitSignal W_r W_c s c`. -/
theorem channelOutput_transmitSignal {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    (W_r : Matrix (Fin M) (Fin M) ℂ) (W_c : Matrix (Fin M) (Fin K) ℂ)
    (s : Fin M → ℂ) (c : Fin K → ℂ) (v : Fin K → ℂ) :
    channelOutput H (transmitSignal W_r W_c s c) v =
      (H * W_c) *ᵥ c + (H * W_r) *ᵥ s + v := by
  rw [channelOutput_def, transmitSignal_def, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_comm ((H * W_r) *ᵥ s)]

end SignalAndChannel

/-! ### Expected Sample Transmit Covariance -/

section Covariance

open scoped Matrix.Norms.L2Operator

private lemma vecMulVec_mulVec_star {p q r t : ℕ} (A : Matrix (Fin p) (Fin q) ℂ)
    (B : Matrix (Fin r) (Fin t) ℂ) (u : Fin q → ℂ) (v : Fin t → ℂ) :
    Matrix.vecMulVec (A *ᵥ u) (star (B *ᵥ v)) = A * Matrix.vecMulVec u (star v) * Bᴴ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.mulVec_apply,
    Matrix.row_apply, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma vecMulVec_star_conjTranspose {p q : ℕ} (u : Fin p → ℂ) (v : Fin q → ℂ) :
    Matrix.vecMulVec v (star u) = (Matrix.vecMulVec u (star v))ᴴ := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

private def matrixLeftMulCLM {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin q) (Fin r) ℂ →L[ℝ] Matrix (Fin p) (Fin r) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ A * X
      map_add' := fun X Y ↦ Matrix.mul_add A X Y
      map_smul' := fun c X ↦ Matrix.mul_smul A (c : ℂ) X }

private def matrixRightMulCLM {p q r : ℕ} (B : Matrix (Fin q) (Fin r) ℂ) :
    Matrix (Fin p) (Fin q) ℂ →L[ℝ] Matrix (Fin p) (Fin r) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X * B
      map_add' := fun X Y ↦ Matrix.add_mul X Y B
      map_smul' := fun c X ↦ Matrix.smul_mul (c : ℂ) X B }

private def matrixConjTransposeCLM {p q : ℕ} :
    Matrix (Fin p) (Fin q) ℂ →L[ℝ] Matrix (Fin q) (Fin p) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ Xᴴ
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun (c : ℝ) X ↦ by
        ext i j
        simp [Matrix.conjTranspose_apply] }

private def funToMatrixCLM {p q : ℕ} :
    (Fin p → Fin q → ℂ) →L[ℝ] Matrix (Fin p) (Fin q) ℂ :=
  { toFun := fun X ↦ Matrix.of X
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_id }

private def matrixEntryCLM {p q : ℕ} (i : Fin p) (j : Fin q) :
    Matrix (Fin p) (Fin q) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma integrable_mul_left_mul_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q r t : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin r) (Fin t) ℂ)
    {f : Ω → Matrix (Fin q) (Fin r) ℂ} (hf : Integrable f μ) :
    Integrable (fun ω ↦ A * f ω * B) μ :=
  ((matrixRightMulCLM B).comp (matrixLeftMulCLM A)).integrable_comp hf

private lemma integral_mul_left_mul_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q r t : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin r) (Fin t) ℂ)
    {f : Ω → Matrix (Fin q) (Fin r) ℂ} (hf : Integrable f μ) :
    ∫ ω, A * f ω * B ∂μ = A * (∫ ω, f ω ∂μ) * B :=
  ((matrixRightMulCLM B).comp (matrixLeftMulCLM A)).integral_comp_comm hf

private lemma integrable_vecMulVec_conjTranspose {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M K : ℕ} {s : Ω → Fin M → ℂ} {c : Ω → Fin K → ℂ}
    (hsc : Integrable (fun ω ↦ Matrix.vecMulVec (s ω) (star (c ω))) μ) :
    Integrable (fun ω ↦ Matrix.vecMulVec (c ω) (star (s ω))) μ := by
  have h : (fun ω ↦ Matrix.vecMulVec (c ω) (star (s ω))) =
      fun ω ↦ matrixConjTransposeCLM (Matrix.vecMulVec (s ω) (star (c ω))) := by
    ext ω i j
    exact congrFun (congrFun (vecMulVec_star_conjTranspose (s ω) (c ω)) i) j
  rw [h]
  exact matrixConjTransposeCLM.integrable_comp hsc

private lemma integral_vecMulVec_conjTranspose {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M K : ℕ} {s : Ω → Fin M → ℂ} {c : Ω → Fin K → ℂ}
    (hsc : Integrable (fun ω ↦ Matrix.vecMulVec (s ω) (star (c ω))) μ) :
    ∫ ω, Matrix.vecMulVec (c ω) (star (s ω)) ∂μ =
      (∫ ω, Matrix.vecMulVec (s ω) (star (c ω)) ∂μ)ᴴ := by
  have h : (fun ω ↦ Matrix.vecMulVec (c ω) (star (s ω))) =
      fun ω ↦ matrixConjTransposeCLM (Matrix.vecMulVec (s ω) (star (c ω))) := by
    ext ω i j
    exact congrFun (congrFun (vecMulVec_star_conjTranspose (s ω) (c ω)) i) j
  rw [h]
  exact matrixConjTransposeCLM.integral_comp_comm hsc

/-- Independent random vectors with integrable coordinates have integrable outer product
`vecMulVec (s ω) (star (c ω))`. -/
theorem integrable_vecMulVec_star_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M K : ℕ} {s : Ω → Fin M → ℂ} {c : Ω → Fin K → ℂ}
    (hindep : IndepFun s c μ) (hs : Integrable s μ) (hc : Integrable c μ) :
    Integrable (fun ω ↦ Matrix.vecMulVec (s ω) (star (c ω))) μ := by
  have hfun : Integrable (fun ω ↦ fun i j ↦ s ω i * star (c ω j)) μ := by
    rw [integrable_pi_iff]
    intro i
    rw [integrable_pi_iff]
    intro j
    have hsi : Integrable (fun ω ↦ s ω i) μ := (integrable_pi_iff.mp hs) i
    have hcj : Integrable (fun ω ↦ star (c ω j)) μ :=
      (@RCLike.conjLIE ℂ _).toContinuousLinearMap.integrable_comp ((integrable_pi_iff.mp hc) j)
    have hindep_ij : (fun ω ↦ s ω i) ⟂ᵢ[μ] (fun ω ↦ star (c ω j)) :=
      hindep.comp (continuous_apply i).measurable
        (continuous_star.comp (continuous_apply j)).measurable
    exact hindep_ij.integrable_mul hsi hcj
  exact funToMatrixCLM.integrable_comp hfun

/-- Independent random vectors where `c` has componentwise zero mean have vanishing
cross-covariance `∫ ω, vecMulVec (s ω) (star (c ω)) ∂μ = 0`. -/
theorem integral_vecMulVec_star_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {M K : ℕ} {s : Ω → Fin M → ℂ} {c : Ω → Fin K → ℂ}
    (hindep : IndepFun s c μ) (hs : Integrable s μ) (hc : Integrable c μ)
    (hc_mean : ∀ j, ∫ ω, c ω j ∂μ = 0) :
    ∫ ω, Matrix.vecMulVec (s ω) (star (c ω)) ∂μ = 0 := by
  have hint : Integrable (fun ω ↦ Matrix.vecMulVec (s ω) (star (c ω))) μ :=
    integrable_vecMulVec_star_of_indepFun hindep hs hc
  ext i j
  rw [show (∫ ω, Matrix.vecMulVec (s ω) (star (c ω)) ∂μ) i j =
      matrixEntryCLM i j (∫ ω, Matrix.vecMulVec (s ω) (star (c ω)) ∂μ) from rfl,
    ← (matrixEntryCLM i j).integral_comp_comm hint]
  have hsi : Integrable (fun ω ↦ s ω i) μ := (integrable_pi_iff.mp hs) i
  have hcj : Integrable (fun ω ↦ star (c ω j)) μ :=
    (@RCLike.conjLIE ℂ _).toContinuousLinearMap.integrable_comp ((integrable_pi_iff.mp hc) j)
  have hindep_ij : (fun ω ↦ s ω i) ⟂ᵢ[μ] (fun ω ↦ star (c ω j)) :=
    hindep.comp (continuous_apply i).measurable
      (continuous_star.comp (continuous_apply j)).measurable
  have hmul := hindep_ij.integral_fun_mul_eq_mul_integral hsi.aestronglyMeasurable
    hcj.aestronglyMeasurable
  change ∫ ω, s ω i * star (c ω j) ∂μ = 0
  rw [hmul, show (∫ ω, star (c ω j) ∂μ) = star (∫ ω, c ω j ∂μ) from integral_conj,
    hc_mean j, star_zero, mul_zero]

/-- Sample-averaged expected transmit covariance equals `W_r * W_rᴴ + W_c * W_cᴴ` when the radar
and communication blocks are normalized and have zero cross-covariance. -/
theorem expected_sample_covariance_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M K N : ℕ}
    (W_r : Matrix (Fin M) (Fin M) ℂ) (W_c : Matrix (Fin M) (Fin K) ℂ)
    {s : Fin N → Ω → Fin M → ℂ} {c : Fin N → Ω → Fin K → ℂ}
    (hs_int : ∀ n, Integrable (fun ω ↦ Matrix.vecMulVec (s n ω) (star (s n ω))) μ)
    (hc_int : ∀ n, Integrable (fun ω ↦ Matrix.vecMulVec (c n ω) (star (c n ω))) μ)
    (hsc_int : ∀ n, Integrable (fun ω ↦ Matrix.vecMulVec (s n ω) (star (c n ω))) μ)
    (hs_cov : (1 / (N : ℂ)) • ∑ n : Fin N, ∫ ω, Matrix.vecMulVec (s n ω) (star (s n ω)) ∂μ = 1)
    (hc_cov : (1 / (N : ℂ)) • ∑ n : Fin N, ∫ ω, Matrix.vecMulVec (c n ω) (star (c n ω)) ∂μ = 1)
    (hsc_cov : ∀ n, ∫ ω, Matrix.vecMulVec (s n ω) (star (c n ω)) ∂μ = 0) :
    ∫ ω, (1 / (N : ℂ)) • ∑ n : Fin N,
        Matrix.vecMulVec (transmitSignal W_r W_c (s n ω) (c n ω))
          (star (transmitSignal W_r W_c (s n ω) (c n ω))) ∂μ =
      W_r * W_rᴴ + W_c * W_cᴴ := by
  let T1 : Fin N → Ω → Matrix (Fin M) (Fin M) ℂ :=
    fun n ω ↦ W_r * Matrix.vecMulVec (s n ω) (star (s n ω)) * W_rᴴ
  let T2 : Fin N → Ω → Matrix (Fin M) (Fin M) ℂ :=
    fun n ω ↦ W_r * Matrix.vecMulVec (s n ω) (star (c n ω)) * W_cᴴ
  let T3 : Fin N → Ω → Matrix (Fin M) (Fin M) ℂ :=
    fun n ω ↦ W_c * Matrix.vecMulVec (c n ω) (star (s n ω)) * W_rᴴ
  let T4 : Fin N → Ω → Matrix (Fin M) (Fin M) ℂ :=
    fun n ω ↦ W_c * Matrix.vecMulVec (c n ω) (star (c n ω)) * W_cᴴ
  have hterm_eq : ∀ n ω,
      Matrix.vecMulVec (transmitSignal W_r W_c (s n ω) (c n ω))
        (star (transmitSignal W_r W_c (s n ω) (c n ω))) =
        T1 n ω + T2 n ω + T3 n ω + T4 n ω := by
    intro n ω
    simp only [T1, T2, T3, T4, transmitSignal_def, star_add, Matrix.add_vecMulVec,
      Matrix.vecMulVec_add, vecMulVec_mulVec_star]
    abel_nf
  simp_rw [hterm_eq]
  have h1 : ∀ n, Integrable (T1 n) μ := fun n ↦ integrable_mul_left_mul_right W_r W_rᴴ (hs_int n)
  have h2 : ∀ n, Integrable (T2 n) μ := fun n ↦ integrable_mul_left_mul_right W_r W_cᴴ (hsc_int n)
  have h3 : ∀ n, Integrable (T3 n) μ :=
    fun n ↦ integrable_mul_left_mul_right W_c W_rᴴ (integrable_vecMulVec_conjTranspose (hsc_int n))
  have h4 : ∀ n, Integrable (T4 n) μ := fun n ↦ integrable_mul_left_mul_right W_c W_cᴴ (hc_int n)
  have hterm_int : ∀ n, Integrable (fun ω ↦ T1 n ω + T2 n ω + T3 n ω + T4 n ω) μ :=
    fun n ↦ (((h1 n).add (h2 n)).add (h3 n)).add (h4 n)
  have hsmul : (1 / (N : ℂ)) • ∑ n : Fin N, ∫ ω, (T1 n ω + T2 n ω + T3 n ω + T4 n ω) ∂μ =
      W_r * W_rᴴ + W_c * W_cᴴ := by
    have hsum_term : ∀ n, ∫ ω, (T1 n ω + T2 n ω + T3 n ω + T4 n ω) ∂μ =
        W_r * (∫ ω, Matrix.vecMulVec (s n ω) (star (s n ω)) ∂μ) * W_rᴴ +
          W_c * (∫ ω, Matrix.vecMulVec (c n ω) (star (c n ω)) ∂μ) * W_cᴴ := by
      intro n
      have h12 : Integrable (fun ω ↦ T1 n ω + T2 n ω) μ := (h1 n).add (h2 n)
      have h123 : Integrable (fun ω ↦ T1 n ω + T2 n ω + T3 n ω) μ := h12.add (h3 n)
      rw [integral_add h123 (h4 n), integral_add h12 (h3 n), integral_add (h1 n) (h2 n)]
      simp only [T1, T2, T3, T4,
        integral_mul_left_mul_right W_r W_rᴴ (hs_int n),
        integral_mul_left_mul_right W_r W_cᴴ (hsc_int n),
        integral_mul_left_mul_right W_c W_rᴴ (integrable_vecMulVec_conjTranspose (hsc_int n)),
        integral_mul_left_mul_right W_c W_cᴴ (hc_int n),
        integral_vecMulVec_conjTranspose (hsc_int n), hsc_cov n]
      simp
    simp_rw [hsum_term, Finset.sum_add_distrib]
    have hs_pull : ∑ n : Fin N, W_r * (∫ ω, Matrix.vecMulVec (s n ω) (star (s n ω)) ∂μ) * W_rᴴ =
        W_r * (∑ n : Fin N, ∫ ω, Matrix.vecMulVec (s n ω) (star (s n ω)) ∂μ) * W_rᴴ := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hc_pull : ∑ n : Fin N, W_c * (∫ ω, Matrix.vecMulVec (c n ω) (star (c n ω)) ∂μ) * W_cᴴ =
        W_c * (∑ n : Fin N, ∫ ω, Matrix.vecMulVec (c n ω) (star (c n ω)) ∂μ) * W_cᴴ := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hs_pull, hc_pull, smul_add,
      ← Matrix.smul_mul, ← Matrix.mul_smul, hs_cov, Matrix.mul_one,
      ← Matrix.smul_mul, ← Matrix.mul_smul, hc_cov, Matrix.mul_one]
  rw [← hsmul]
  let L : Matrix (Fin M) (Fin M) ℂ →L[ℝ] Matrix (Fin M) (Fin M) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ (1 / (N : ℂ)) • X
        map_add' := fun X Y ↦ smul_add _ X Y
        map_smul' := fun r X ↦ (smul_comm r (1 / (N : ℂ)) X).symm }
  have hint_sum : Integrable (fun ω ↦ ∑ n : Fin N, (T1 n ω + T2 n ω + T3 n ω + T4 n ω)) μ :=
    integrable_finsetSum Finset.univ fun n _ ↦ hterm_int n
  calc ∫ ω, (1 / (N : ℂ)) • ∑ n : Fin N, _ ∂μ
      = ∫ ω, L (∑ n : Fin N, _) ∂μ := rfl
    _ = L (∫ ω, ∑ n : Fin N, _ ∂μ) := L.integral_comp_comm hint_sum
    _ = (1 / (N : ℂ)) • ∑ n : Fin N, ∫ ω, _ ∂μ := by
        rw [integral_finsetSum Finset.univ fun n _ ↦ hterm_int n]
        rfl

/-- Sample-averaged expected transmit covariance identity deriving zero cross-covariance directly
from statistical independence between `s n` and `c n` and zero mean of `c n`. -/
theorem expected_sample_covariance_eq_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M K N : ℕ}
    (W_r : Matrix (Fin M) (Fin M) ℂ) (W_c : Matrix (Fin M) (Fin K) ℂ)
    {s : Fin N → Ω → Fin M → ℂ} {c : Fin N → Ω → Fin K → ℂ}
    (hs_int_vec : ∀ n, Integrable (s n) μ)
    (hc_int_vec : ∀ n, Integrable (c n) μ)
    (hs_int : ∀ n, Integrable (fun ω ↦ Matrix.vecMulVec (s n ω) (star (s n ω))) μ)
    (hc_int : ∀ n, Integrable (fun ω ↦ Matrix.vecMulVec (c n ω) (star (c n ω))) μ)
    (hindep : ∀ n, IndepFun (s n) (c n) μ)
    (hc_mean : ∀ n j, ∫ ω, c n ω j ∂μ = 0)
    (hs_cov : (1 / (N : ℂ)) • ∑ n : Fin N, ∫ ω, Matrix.vecMulVec (s n ω) (star (s n ω)) ∂μ = 1)
    (hc_cov : (1 / (N : ℂ)) • ∑ n : Fin N, ∫ ω, Matrix.vecMulVec (c n ω) (star (c n ω)) ∂μ = 1) :
    ∫ ω, (1 / (N : ℂ)) • ∑ n : Fin N,
        Matrix.vecMulVec (transmitSignal W_r W_c (s n ω) (c n ω))
          (star (transmitSignal W_r W_c (s n ω) (c n ω))) ∂μ =
      W_r * W_rᴴ + W_c * W_cᴴ :=
  expected_sample_covariance_eq W_r W_c hs_int hc_int
    (fun n ↦ integrable_vecMulVec_star_of_indepFun (hindep n) (hs_int_vec n) (hc_int_vec n))
    hs_cov hc_cov
    (fun n ↦ integral_vecMulVec_star_eq_zero_of_indepFun (hindep n) (hs_int_vec n) (hc_int_vec n)
      (hc_mean n))

end Covariance

/-! ### Transmit Covariance Constraint and Effective Channel Covariance -/

section ChannelCovariance

/-- Transmit covariance constraint `R_o = W_r * W_rᴴ + W_c * W_cᴴ`. -/
def covConstraint {M K : ℕ} (R_o : Matrix (Fin M) (Fin M) ℂ) (W_c : Matrix (Fin M) (Fin K) ℂ)
    (W_r : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  R_o = W_r * W_rᴴ + W_c * W_cᴴ

/-- Definitional characterization of `covConstraint`. -/
theorem covConstraint_def {M K : ℕ} (R_o : Matrix (Fin M) (Fin M) ℂ)
    (W_c : Matrix (Fin M) (Fin K) ℂ) (W_r : Matrix (Fin M) (Fin M) ℂ) :
    covConstraint R_o W_c W_r ↔ R_o = W_r * W_rᴴ + W_c * W_cᴴ := by
  rw [covConstraint]

@[simp, grind =]
theorem covConstraint_iff {M K : ℕ} (R_o : Matrix (Fin M) (Fin M) ℂ)
    (W_c : Matrix (Fin M) (Fin K) ℂ) (W_r : Matrix (Fin M) (Fin M) ℂ) :
    covConstraint R_o W_c W_r ↔ R_o = W_r * W_rᴴ + W_c * W_cᴴ :=
  covConstraint_def R_o W_c W_r

/-- Effective downlink channel covariance matrix `R_h = H * R_o * Hᴴ`. -/
def effectiveChannelCov {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    (R_o : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  H * R_o * Hᴴ

/-- Definitional expansion of `effectiveChannelCov`. -/
theorem effectiveChannelCov_def {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    (R_o : Matrix (Fin M) (Fin M) ℂ) :
    effectiveChannelCov H R_o = H * R_o * Hᴴ := by
  rw [effectiveChannelCov]

/-- The effective channel covariance `H * R_o * Hᴴ` is positive semidefinite whenever `R_o` is
positive semidefinite. -/
theorem posSemidef_effectiveChannelCov {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef) :
    (effectiveChannelCov H R_o).PosSemidef := by
  rw [effectiveChannelCov_def]
  exact hR_o.mul_mul_conjTranspose_same H

/-- The effective channel covariance `H * R_o * Hᴴ` is Hermitian whenever `R_o` is Hermitian. -/
theorem isHermitian_effectiveChannelCov {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.IsHermitian) :
    (effectiveChannelCov H R_o).IsHermitian := by
  rw [effectiveChannelCov_def]
  exact Matrix.isHermitian_mul_mul_conjTranspose H hR_o

private lemma mul_conjTranspose_diag_re {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (k : Fin p) :
    ((A * Aᴴ) k k).re = ∑ i : Fin q, ‖A k i‖ ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma receivedSignalPower_matrix_eq {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} {W_c : Matrix (Fin M) (Fin K) ℂ}
    {W_r : Matrix (Fin M) (Fin M) ℂ} (hcov : covConstraint R_o W_c W_r) :
    (H * W_c) * (H * W_c)ᴴ + (H * W_r) * (H * W_r)ᴴ = effectiveChannelCov H R_o := by
  rw [effectiveChannelCov_def, (covConstraint_iff R_o W_c W_r).mp hcov]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [add_comm]

/-- Under the transmit covariance constraint `R_o = W_r * W_rᴴ + W_c * W_cᴴ`, the effective
precoded covariances `F * Fᴴ + G * Gᴴ` recover `effectiveChannelCov H R_o` and the per-user
total received signal power equals `(effectiveChannelCov H R_o k k).re`. -/
theorem receivedSignalPower_eq {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} {W_c : Matrix (Fin M) (Fin K) ℂ}
    {W_r : Matrix (Fin M) (Fin M) ℂ} (hcov : covConstraint R_o W_c W_r) (k : Fin K) :
    let F := H * W_c
    let G := H * W_r
    F * Fᴴ + G * Gᴴ = effectiveChannelCov H R_o ∧
      (∑ i : Fin K, ‖F k i‖ ^ 2) + (∑ i : Fin M, ‖G k i‖ ^ 2) =
        (effectiveChannelCov H R_o k k).re := by
  intro F G
  have hmat : F * Fᴴ + G * Gᴴ = effectiveChannelCov H R_o :=
    receivedSignalPower_matrix_eq H hcov
  refine ⟨hmat, ?_⟩
  rw [← mul_conjTranspose_diag_re F k, ← mul_conjTranspose_diag_re G k,
    ← Complex.add_re, ← Matrix.add_apply, hmat]

/-- Total received signal plus unit noise standard deviation `s_k = √((R_h k k).re + 1)`. -/
def totalRxPlusNoiseStd {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) : ℝ :=
  Real.sqrt ((R_h k k).re + 1)

/-- Definitional expansion of `totalRxPlusNoiseStd`. -/
theorem totalRxPlusNoiseStd_def {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) :
    totalRxPlusNoiseStd R_h k = Real.sqrt ((R_h k k).re + 1) := by
  rw [totalRxPlusNoiseStd]

private lemma posSemidef_diag_re_nonneg {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (hR_h : R_h.PosSemidef) (k : Fin K) : 0 ≤ (R_h k k).re :=
  (RCLike.nonneg_iff.mp (hR_h.diag_nonneg)).1

/-- Square of `totalRxPlusNoiseStd R_h k` equals `(R_h k k).re + 1` for `R_h.PosSemidef`. -/
theorem totalRxPlusNoiseStd_sq {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (hR_h : R_h.PosSemidef) (k : Fin K) :
    totalRxPlusNoiseStd R_h k ^ 2 = (R_h k k).re + 1 := by
  rw [totalRxPlusNoiseStd_def]; exact Real.sq_sqrt (by linarith [posSemidef_diag_re_nonneg hR_h k])

/-- Lower bound `1 ≤ totalRxPlusNoiseStd R_h k` for `R_h.PosSemidef`. -/
theorem one_le_totalRxPlusNoiseStd {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (hR_h : R_h.PosSemidef) (k : Fin K) : 1 ≤ totalRxPlusNoiseStd R_h k := by
  rw [totalRxPlusNoiseStd_def]
  exact Real.le_sqrt_of_sq_le (by linarith [posSemidef_diag_re_nonneg hR_h k])

/-- Strict positivity `0 < totalRxPlusNoiseStd R_h k` for `R_h.PosSemidef`. -/
theorem totalRxPlusNoiseStd_pos {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (hR_h : R_h.PosSemidef) (k : Fin K) : 0 < totalRxPlusNoiseStd R_h k :=
  lt_of_lt_of_le zero_lt_one (one_le_totalRxPlusNoiseStd hR_h k)

end ChannelCovariance

/-! ### SINRs and Utility Functions -/

section SINRAndUtilities

/-- Transmit beamforming SINR of the `k`-th user. -/
def tbfSINR {K M : ℕ} (F : Matrix (Fin K) (Fin K) ℂ) (G : Matrix (Fin K) (Fin M) ℂ)
    (k : Fin K) : ℝ :=
  ‖F k k‖ ^ 2 / ((∑ i ∈ Finset.univ.erase k, ‖F k i‖ ^ 2) + (∑ i : Fin M, ‖G k i‖ ^ 2) + 1)

/-- Definitional expansion of `tbfSINR`. -/
theorem tbfSINR_def {K M : ℕ} (F : Matrix (Fin K) (Fin K) ℂ) (G : Matrix (Fin K) (Fin M) ℂ)
    (k : Fin K) :
    tbfSINR F G k =
      ‖F k k‖ ^ 2 /
        ((∑ i ∈ Finset.univ.erase k, ‖F k i‖ ^ 2) + (∑ i : Fin M, ‖G k i‖ ^ 2) + 1) := by
  rw [tbfSINR]

/-- Transmit beamforming SINR expressed solely in terms of `R_h` and `F`. -/
def tbfSINROfF {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) : ℝ :=
  ‖F k k‖ ^ 2 / (totalRxPlusNoiseStd R_h k ^ 2 - ‖F k k‖ ^ 2)

/-- Definitional expansion of `tbfSINROfF`. -/
theorem tbfSINROfF_def {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) :
    tbfSINROfF R_h F k = ‖F k k‖ ^ 2 / (totalRxPlusNoiseStd R_h k ^ 2 - ‖F k k‖ ^ 2) := by
  rw [tbfSINROfF]

/-- Dirty-paper-coding SINR of the `k`-th user with encoding order `0 < 1 < ... < K - 1`. -/
def dpcSINR {K : ℕ} (F : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) : ℝ :=
  ‖F k k‖ ^ 2 / ((∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1)

/-- Definitional expansion of `dpcSINR`. -/
theorem dpcSINR_def {K : ℕ} (F : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) :
    dpcSINR F k = ‖F k k‖ ^ 2 / ((∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1) := by
  rw [dpcSINR]

/-- Worst-user SINR balancing utility `min_k γ_k`. -/
def worstSINR {K : ℕ} [Nonempty (Fin K)] (γ : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty γ

/-- Definitional expansion of `worstSINR`. -/
theorem worstSINR_def {K : ℕ} [Nonempty (Fin K)] (γ : Fin K → ℝ) :
    worstSINR γ = Finset.univ.inf' Finset.univ_nonempty γ := by
  rw [worstSINR]

/-- Sum-rate utility `∑ k, log (1 + γ_k)`. -/
def sumRate {K : ℕ} (γ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.log (1 + γ k)

/-- Definitional expansion of `sumRate`. -/
theorem sumRate_def {K : ℕ} (γ : Fin K → ℝ) :
    sumRate γ = ∑ k : Fin K, Real.log (1 + γ k) := by
  rw [sumRate]

/-- Nonnegativity of `tbfSINR F G k`. -/
theorem tbfSINR_nonneg {K M : ℕ} (F : Matrix (Fin K) (Fin K) ℂ) (G : Matrix (Fin K) (Fin M) ℂ)
    (k : Fin K) : 0 ≤ tbfSINR F G k := by rw [tbfSINR_def]; positivity

/-- Nonnegativity of `dpcSINR F k`. -/
theorem dpcSINR_nonneg {K : ℕ} (F : Matrix (Fin K) (Fin K) ℂ) (k : Fin K) :
    0 ≤ dpcSINR F k := by rw [dpcSINR_def]; positivity

/-- Pointwise monotonicity of `worstSINR`. -/
theorem worstSINR_monotone {K : ℕ} [Nonempty (Fin K)] :
    Monotone (worstSINR : (Fin K → ℝ) → ℝ) := fun x y hxy ↦ by
  rw [worstSINR_def, worstSINR_def, Finset.le_inf'_iff]
  exact fun k hk ↦ (Finset.inf'_le x hk).trans (hxy k)

/-- Monotonicity of `sumRate` on nonnegative SINR vectors. -/
theorem sumRate_monotoneOn_nonneg {K : ℕ} {x y : Fin K → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hxy : ∀ k, x k ≤ y k) : sumRate x ≤ sumRate y := by
  rw [sumRate_def, sumRate_def]
  exact Finset.sum_le_sum fun k _ ↦ Real.log_le_log (by linarith [hx k]) (by linarith [hxy k])

/-- Under `F * Fᴴ + G * Gᴴ = R_h`, the transmit beamforming SINR `tbfSINR F G k` equals
`tbfSINROfF R_h F k`. -/
theorem tbfSINR_eq_tbfSINROfF {K M : ℕ} {R_h F : Matrix (Fin K) (Fin K) ℂ}
    {G : Matrix (Fin K) (Fin M) ℂ} (hpow : F * Fᴴ + G * Gᴴ = R_h) (k : Fin K) :
    tbfSINR F G k = tbfSINROfF R_h F k := by
  have hR_h : R_h.PosSemidef := by
    have hF : (F * Fᴴ).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        Matrix.posSemidef_conjTranspose_mul_self Fᴴ
    have hG : (G * Gᴴ).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        Matrix.posSemidef_conjTranspose_mul_self Gᴴ
    exact hpow ▸ hF.add hG
  have hdiag : (∑ i : Fin K, ‖F k i‖ ^ 2) + (∑ i : Fin M, ‖G k i‖ ^ 2) = (R_h k k).re := by
    rw [← mul_conjTranspose_diag_re F k, ← mul_conjTranspose_diag_re G k,
      ← Complex.add_re, ← Matrix.add_apply, hpow]
  have hsplit : ∑ i : Fin K, ‖F k i‖ ^ 2 =
      ‖F k k‖ ^ 2 + ∑ i ∈ Finset.univ.erase k, ‖F k i‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ‖F k i‖ ^ 2) (Finset.mem_univ k)]
  rw [tbfSINR_def, tbfSINROfF_def, totalRxPlusNoiseStd_sq hR_h k]
  congr 1; linarith

/-- Under `tbfFFConstraint` `(R_h - F * Fᴴ).PosSemidef`, the denominator `s_k^2 - |F_{k,k}|^2` is
at least `1`. -/
theorem one_le_totalRxPlusNoiseStd_sq_sub_diag_sq {K : ℕ} {R_h F : Matrix (Fin K) (Fin K) ℂ}
    (hFF : (R_h - F * Fᴴ).PosSemidef) (k : Fin K) :
    1 ≤ totalRxPlusNoiseStd R_h k ^ 2 - ‖F k k‖ ^ 2 := by
  have hF : (F * Fᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Fᴴ
  have hR_h : R_h.PosSemidef := by simpa only [sub_add_cancel] using hFF.add hF
  have hre : 0 ≤ ((R_h - F * Fᴴ) k k).re := posSemidef_diag_re_nonneg hFF k
  rw [Matrix.sub_apply, Complex.sub_re, mul_conjTranspose_diag_re] at hre
  have hdiag : ‖F k k‖ ^ 2 ≤ ∑ i : Fin K, ‖F k i‖ ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖F k i‖) (Finset.mem_univ k)
  rw [totalRxPlusNoiseStd_sq hR_h k]; linarith

/-- Nonnegativity of `tbfSINROfF R_h F k` whenever `(R_h - F * Fᴴ).PosSemidef`. -/
theorem tbfSINROfF_nonneg {K : ℕ} {R_h F : Matrix (Fin K) (Fin K) ℂ}
    (hFF : (R_h - F * Fᴴ).PosSemidef) (k : Fin K) : 0 ≤ tbfSINROfF R_h F k := by
  have hden := one_le_totalRxPlusNoiseStd_sq_sub_diag_sq hFF k
  rw [tbfSINROfF_def]; exact div_nonneg (sq_nonneg _) (by linarith)

/-- Dirty paper coding achieves at least the transmit beamforming SINR for every user. -/
theorem tbfSINR_le_dpcSINR {K M : ℕ} (F : Matrix (Fin K) (Fin K) ℂ) (G : Matrix (Fin K) (Fin M) ℂ)
    (k : Fin K) : tbfSINR F G k ≤ dpcSINR F k := by
  rw [tbfSINR_def, dpcSINR_def]
  refine div_le_div_of_nonneg_left (sq_nonneg _) ?_ ?_
  · positivity
  · have hsub : Finset.univ.filter (fun i : Fin K ↦ k < i) ⊆ Finset.univ.erase k := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_erase.mpr ⟨hi.ne', Finset.mem_univ i⟩
    have hsum : ∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2 ≤
        ∑ i ∈ Finset.univ.erase k, ‖F k i‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hG : 0 ≤ ∑ i : Fin M, ‖G k i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- Equivalence between `γ ≤ tbfSINROfF R_h F k` and the second-order-cone magnitude bound
`√(γ / (1 + γ)) * s_k ≤ ‖F k k‖` for `γ ≥ 0` and `(R_h - F * Fᴴ).PosSemidef`. -/
theorem le_tbfSINROfF_iff {K : ℕ} {R_h F : Matrix (Fin K) (Fin K) ℂ}
    (hFF : (R_h - F * Fᴴ).PosSemidef) {k : Fin K} {γ : ℝ} (hγ : 0 ≤ γ) :
    γ ≤ tbfSINROfF R_h F k ↔
      Real.sqrt (γ / (1 + γ)) * totalRxPlusNoiseStd R_h k ≤ ‖F k k‖ := by
  have hF : (F * Fᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Fᴴ
  have hR_h : R_h.PosSemidef := by
    simpa only [sub_add_cancel] using hFF.add hF
  have hden : 1 ≤ totalRxPlusNoiseStd R_h k ^ 2 - ‖F k k‖ ^ 2 :=
    one_le_totalRxPlusNoiseStd_sq_sub_diag_sq hFF k
  have hden_pos : 0 < totalRxPlusNoiseStd R_h k ^ 2 - ‖F k k‖ ^ 2 := by linarith
  have hs_nonneg : 0 ≤ totalRxPlusNoiseStd R_h k := (totalRxPlusNoiseStd_pos hR_h k).le
  have h1γ : 0 < 1 + γ := by linarith
  have hfrac : 0 ≤ γ / (1 + γ) := div_nonneg hγ h1γ.le
  rw [tbfSINROfF_def, le_div_iff₀ hden_pos]
  have hmul : γ * (totalRxPlusNoiseStd R_h k ^ 2 - ‖F k k‖ ^ 2) ≤ ‖F k k‖ ^ 2 ↔
      (γ / (1 + γ)) * totalRxPlusNoiseStd R_h k ^ 2 ≤ ‖F k k‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1γ]
    constructor <;> intro h <;> nlinarith
  rw [hmul, ← Real.sqrt_le_sqrt_iff (sq_nonneg ‖F k k‖), Real.sqrt_mul hfrac,
    Real.sqrt_sq hs_nonneg, Real.sqrt_sq (norm_nonneg (F k k))]

/-- Equivalence between `γ ≤ dpcSINR F k` and `(1 / γ) * ‖F k k‖ ^ 2 ≥ ∑_{i > k} ‖F k i‖ ^ 2 + 1`
for strictly positive `γ > 0`. -/
theorem le_dpcSINR_iff {K : ℕ} {F : Matrix (Fin K) (Fin K) ℂ} {k : Fin K} {γ : ℝ} (hγ : 0 < γ) :
    γ ≤ dpcSINR F k ↔
      (∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1 ≤ (1 / γ) * ‖F k k‖ ^ 2 := by
  have hden : 0 < (∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1 := by positivity
  rw [dpcSINR_def, le_div_iff₀ hden, one_div, inv_mul_eq_div, le_div_iff₀' hγ]

/-- Cleared-denominator characterization of `γ ≤ dpcSINR F k` valid for all `γ : ℝ`. -/
theorem le_dpcSINR_iff_mul {K : ℕ} {F : Matrix (Fin K) (Fin K) ℂ} {k : Fin K} {γ : ℝ} :
    γ ≤ dpcSINR F k ↔
      γ * ((∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1) ≤ ‖F k k‖ ^ 2 := by
  have hden : 0 < (∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1 := by positivity
  rw [dpcSINR_def, le_div_iff₀ hden]

end SINRAndUtilities

/-! ### Schur Complement, Eq. (300) Recovery, and Optimization Equivalences -/

section SchurComplementAndRecovery

/-- Positive semidefinite constraint `R_h - F * Fᴴ ⪰ 0` on the effective precoder `F`. -/
def tbfFFConstraint {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) : Prop :=
  (R_h - F * Fᴴ).PosSemidef

/-- Definitional characterization of `tbfFFConstraint`. -/
theorem tbfFFConstraint_def {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) :
    tbfFFConstraint R_h F ↔ (R_h - F * Fᴴ).PosSemidef := by
  rw [tbfFFConstraint]

@[simp, grind =]
theorem tbfFFConstraint_iff {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) :
    tbfFFConstraint R_h F ↔ (R_h - F * Fᴴ).PosSemidef :=
  tbfFFConstraint_def R_h F

/-- Block Schur matrix `[[R_h, F], [Fᴴ, I]]` equivalent to `R_h - F * Fᴴ ⪰ 0`. -/
def schurBlock {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) :
    Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℂ :=
  Matrix.fromBlocks R_h F Fᴴ 1

/-- Definitional expansion of `schurBlock`. -/
theorem schurBlock_def {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) :
    schurBlock R_h F = Matrix.fromBlocks R_h F Fᴴ 1 := by
  rw [schurBlock]

private lemma one_hermitianPseudoInverse_eq_one {p : ℕ} :
    (1 : Matrix (Fin p) (Fin p) ℂ).hermitianPseudoInverse = 1 := by
  rw [Matrix.hermitianPseudoInverse_of_posDef Matrix.PosDef.one, inv_one]

/-- Equivalence `R_h - F * Fᴴ ⪰ 0 ↔ [[R_h, F], [Fᴴ, I]] ⪰ 0`. -/
theorem tbfFFConstraint_iff_posSemidef_schurBlock {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) :
    tbfFFConstraint R_h F ↔ (schurBlock R_h F).PosSemidef := by
  rw [tbfFFConstraint_def, schurBlock_def,
    Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂]
  simp only [(Matrix.PosDef.one (R := ℂ)).posSemidef, one_hermitianPseudoInverse_eq_one,
    Matrix.mul_one, sub_self, Matrix.mul_zero, true_and]

private lemma posSemidef_one_sub_mul_conjTranspose_iff {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) :
    (1 - X * Xᴴ).PosSemidef ↔ (1 - Xᴴ * X).PosSemidef := by
  have h1 : ((1 : Matrix (Fin q) (Fin q) ℂ) - Xᴴ * X).PosSemidef ↔
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) X Xᴴ 1).PosSemidef := by
    rw [Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁]
    simp only [(Matrix.PosDef.one (R := ℂ)).posSemidef, one_hermitianPseudoInverse_eq_one,
      Matrix.mul_one, sub_self, Matrix.zero_mul, true_and]
  have h2 : ((1 : Matrix (Fin p) (Fin p) ℂ) - X * Xᴴ).PosSemidef ↔
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) X Xᴴ 1).PosSemidef := by
    rw [Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂]
    simp only [(Matrix.PosDef.one (R := ℂ)).posSemidef, one_hermitianPseudoInverse_eq_one,
      Matrix.mul_one, sub_self, Matrix.mul_zero, true_and]
  exact h2.trans h1.symm

/-- Hermitian pseudoinverse of a Gram outer product `(A * Aᴴ)⁺ = A.pinvᴴ * A.pinv`. -/
theorem hermitianPseudoInverse_mul_conjTranspose_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℂ) :
    (A * Aᴴ).hermitianPseudoInverse = A.pinvᴴ * A.pinv := by
  classical
  have hM : (A * Aᴴ).IsHermitian := by
    simpa only [Matrix.mul_one] using
      Matrix.isHermitian_mul_mul_conjTranspose A Matrix.isHermitian_one
  have hpinv_mul_herm : (A.pinv * A)ᴴ = A.pinv * A := (Matrix.isHermitian_pinv_mul A).eq
  have hAAp : (A * Aᴴ) * (A.pinvᴴ * A.pinv) = A * A.pinv := by
    calc (A * Aᴴ) * (A.pinvᴴ * A.pinv)
        = A * (A.pinv * A)ᴴ * A.pinv := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = A * (A.pinv * A * A.pinv) := by rw [hpinv_mul_herm]; simp only [Matrix.mul_assoc]
      _ = A * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hApA : (A.pinvᴴ * A.pinv) * (A * Aᴴ) = A * A.pinv := by
    calc (A.pinvᴴ * A.pinv) * (A * Aᴴ)
        = A.pinvᴴ * (A.pinv * A)ᴴ * Aᴴ := by rw [hpinv_mul_herm]; simp only [Matrix.mul_assoc]
      _ = (A * (A.pinv * A * A.pinv))ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = A * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv, (Matrix.isHermitian_mul_pinv A).eq]
  symm
  refine Matrix.eq_hermitianPseudoInverse_of_penrose hM ?_ ?_ ?_ ?_
  · rw [hAAp, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  · rw [Matrix.mul_assoc, hAAp]
    calc (A.pinvᴴ * A.pinv) * (A * A.pinv)
        = A.pinvᴴ * (A.pinv * A * A.pinv) := by simp only [Matrix.mul_assoc]
      _ = A.pinvᴴ * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [hAAp]; exact Matrix.isHermitian_mul_pinv A
  · rw [hApA]; exact Matrix.isHermitian_mul_pinv A

/-- Moore–Penrose pseudoinverse normal-equation identity `A.pinv = Aᴴ * (A * Aᴴ)⁺`. -/
theorem pinv_eq_conjTranspose_mul_hermitianPseudoInverse {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℂ) :
    A.pinv = Aᴴ * (A * Aᴴ).hermitianPseudoInverse := by
  classical
  rw [hermitianPseudoInverse_mul_conjTranspose_self]
  calc A.pinv
      = (A.pinv * A) * A.pinv := (Matrix.pinv_mul_self_mul_pinv A).symm
    _ = (A.pinv * A)ᴴ * A.pinv := by rw [(Matrix.isHermitian_pinv_mul A).eq]
    _ = Aᴴ * (A.pinvᴴ * A.pinv) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Range inclusion `(1 - R_h * R_h⁺) * F = 0` implied by `tbfFFConstraint R_h F`. -/
theorem one_sub_mul_hermitianPseudoInverse_mul_eq_zero_of_tbfFFConstraint {K : ℕ}
    {R_h F : Matrix (Fin K) (Fin K) ℂ} (hFF : tbfFFConstraint R_h F) :
    (1 - R_h * R_h.hermitianPseudoInverse) * F = 0 := by
  have hschur := (tbfFFConstraint_iff_posSemidef_schurBlock R_h F).mp hFF
  rw [schurBlock_def, Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁] at hschur
  exact hschur.2.1

/-- Schur complement bound `(1 - Fᴴ * R_h⁺ * F).PosSemidef` implied by `tbfFFConstraint R_h F`. -/
theorem posSemidef_one_sub_conjTranspose_mul_hermitianPseudoInverse_mul_of_tbfFFConstraint
    {K : ℕ} {R_h F : Matrix (Fin K) (Fin K) ℂ} (hFF : tbfFFConstraint R_h F) :
    (1 - Fᴴ * R_h.hermitianPseudoInverse * F).PosSemidef := by
  have hschur := (tbfFFConstraint_iff_posSemidef_schurBlock R_h F).mp hFF
  rw [schurBlock_def, Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁] at hschur
  exact hschur.2.2

/-- Communication precoder recovery map `W_c = R_o^{1/2} * (H * R_o^{1/2})⁺ * F`. -/
def recoverWc {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ) (R_o : Matrix (Fin M) (Fin M) ℂ)
    (F : Matrix (Fin K) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  CFC.sqrt R_o * (H * CFC.sqrt R_o).pinv * F

/-- Definitional expansion of `recoverWc`. -/
theorem recoverWc_def {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ) (R_o : Matrix (Fin M) (Fin M) ℂ)
    (F : Matrix (Fin K) (Fin K) ℂ) :
    recoverWc H R_o F = CFC.sqrt R_o * (H * CFC.sqrt R_o).pinv * F := by
  rw [recoverWc]

/-- Radar precoder recovery map `W_r = (R_o - W_c * W_cᴴ)^{1/2}`. -/
def recoverWr {M K : ℕ} (R_o : Matrix (Fin M) (Fin M) ℂ) (W_c : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  CFC.sqrt (R_o - W_c * W_cᴴ)

/-- Definitional expansion of `recoverWr`. -/
theorem recoverWr_def {M K : ℕ} (R_o : Matrix (Fin M) (Fin M) ℂ) (W_c : Matrix (Fin M) (Fin K) ℂ) :
    recoverWr R_o W_c = CFC.sqrt (R_o - W_c * W_cᴴ) := by
  rw [recoverWr]

private lemma cfc_sqrt_isHermitian {M : ℕ} (R_o : Matrix (Fin M) (Fin M) ℂ) :
    (CFC.sqrt R_o).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R_o)).isHermitian

private lemma mul_cfc_sqrt_mul_conjTranspose_self {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef) :
    (H * CFC.sqrt R_o) * (H * CFC.sqrt R_o)ᴴ = effectiveChannelCov H R_o := by
  have hS_herm : (CFC.sqrt R_o)ᴴ = CFC.sqrt R_o := (cfc_sqrt_isHermitian R_o).eq
  have hSS : CFC.sqrt R_o * CFC.sqrt R_o = R_o :=
    CFC.sqrt_mul_sqrt_self R_o (Matrix.nonneg_iff_posSemidef.mpr hR_o)
  rw [effectiveChannelCov_def]
  calc (H * CFC.sqrt R_o) * (H * CFC.sqrt R_o)ᴴ
      = H * (CFC.sqrt R_o * (CFC.sqrt R_o)ᴴ) * Hᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = H * (CFC.sqrt R_o * CFC.sqrt R_o) * Hᴴ := by rw [hS_herm]
    _ = H * R_o * Hᴴ := by rw [hSS]

/-- Exact effective-precoder reconstruction `H * recoverWc H R_o F = F`. -/
theorem mul_recoverWc_eq {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} {F : Matrix (Fin K) (Fin K) ℂ}
    (hR_o : R_o.PosSemidef) (hFF : tbfFFConstraint (effectiveChannelCov H R_o) F) :
    H * recoverWc H R_o F = F := by
  let A : Matrix (Fin K) (Fin M) ℂ := H * CFC.sqrt R_o
  have hAA : A * Aᴴ = effectiveChannelCov H R_o := mul_cfc_sqrt_mul_conjTranspose_self H hR_o
  have hrange := one_sub_mul_hermitianPseudoInverse_mul_eq_zero_of_tbfFFConstraint hFF
  have hRF : effectiveChannelCov H R_o * (effectiveChannelCov H R_o).hermitianPseudoInverse * F =
      F := by
    have hsub : F - effectiveChannelCov H R_o *
        (effectiveChannelCov H R_o).hermitianPseudoInverse * F = 0 := by
      simpa only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using hrange
    exact (sub_eq_zero.mp hsub).symm
  rw [recoverWc_def]
  calc H * (CFC.sqrt R_o * A.pinv * F)
      = (A * A.pinv) * F := by simp only [A, Matrix.mul_assoc]
    _ = (A * (Aᴴ * (A * Aᴴ).hermitianPseudoInverse)) * F := by
          rw [pinv_eq_conjTranspose_mul_hermitianPseudoInverse A]
    _ = ((A * Aᴴ) * (A * Aᴴ).hermitianPseudoInverse) * F := by
          simp only [Matrix.mul_assoc]
    _ = effectiveChannelCov H R_o * (effectiveChannelCov H R_o).hermitianPseudoInverse * F := by
          rw [hAA]
    _ = F := hRF

/-- Positive semidefiniteness of the residual covariance `R_o - W_c * W_cᴴ` for
`W_c = recoverWc H R_o F`. -/
theorem posSemidef_sub_recoverWc_mul_conjTranspose {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} {F : Matrix (Fin K) (Fin K) ℂ}
    (hR_o : R_o.PosSemidef) (hFF : tbfFFConstraint (effectiveChannelCov H R_o) F) :
    (R_o - recoverWc H R_o F * (recoverWc H R_o F)ᴴ).PosSemidef := by
  let S : Matrix (Fin M) (Fin M) ℂ := CFC.sqrt R_o
  let A : Matrix (Fin K) (Fin M) ℂ := H * S
  let X : Matrix (Fin M) (Fin K) ℂ := A.pinv * F
  have hAA : A * Aᴴ = effectiveChannelCov H R_o := mul_cfc_sqrt_mul_conjTranspose_self H hR_o
  have hS_herm : Sᴴ = S := (cfc_sqrt_isHermitian R_o).eq
  have hSS : S * S = R_o := CFC.sqrt_mul_sqrt_self R_o (Matrix.nonneg_iff_posSemidef.mpr hR_o)
  have hX : Xᴴ * X = Fᴴ * (effectiveChannelCov H R_o).hermitianPseudoInverse * F := by
    calc Xᴴ * X
        = Fᴴ * (A.pinvᴴ * A.pinv) * F := by
            simp only [X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Fᴴ * (A * Aᴴ).hermitianPseudoInverse * F := by
            rw [hermitianPseudoInverse_mul_conjTranspose_self A]
      _ = Fᴴ * (effectiveChannelCov H R_o).hermitianPseudoInverse * F := by rw [hAA]
  have hpsd1 : (1 - Xᴴ * X).PosSemidef := by
    rw [hX]
    exact posSemidef_one_sub_conjTranspose_mul_hermitianPseudoInverse_mul_of_tbfFFConstraint hFF
  have hpsd2 : (1 - X * Xᴴ).PosSemidef :=
    (posSemidef_one_sub_mul_conjTranspose_iff X).mpr hpsd1
  have heq : R_o - recoverWc H R_o F * (recoverWc H R_o F)ᴴ = S * (1 - X * Xᴴ) * Sᴴ := by
    have hWc : recoverWc H R_o F = S * X := by
      rw [recoverWc_def]
      simp only [S, A, X, Matrix.mul_assoc]
    rw [hWc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS_herm, hSS]
    simp only [Matrix.conjTranspose_mul, hS_herm, Matrix.mul_assoc]
  rw [heq]
  exact hpsd2.mul_mul_conjTranspose_same S

/-- The recovered pair `(recoverWc H R_o F, recoverWr R_o (recoverWc H R_o F))` satisfies the
transmit covariance constraint `R_o = W_r * W_rᴴ + W_c * W_cᴴ`. -/
theorem covConstraint_recoverWc_recoverWr {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} {F : Matrix (Fin K) (Fin K) ℂ}
    (hR_o : R_o.PosSemidef) (hFF : tbfFFConstraint (effectiveChannelCov H R_o) F) :
    covConstraint R_o (recoverWc H R_o F) (recoverWr R_o (recoverWc H R_o F)) := by
  let W_c := recoverWc H R_o F
  let W_r := recoverWr R_o W_c
  have hres : (R_o - W_c * W_cᴴ).PosSemidef :=
    posSemidef_sub_recoverWc_mul_conjTranspose H hR_o hFF
  have hWr_herm : W_rᴴ = W_r := (cfc_sqrt_isHermitian (R_o - W_c * W_cᴴ)).eq
  have hWr_sq : W_r * W_r = R_o - W_c * W_cᴴ :=
    CFC.sqrt_mul_sqrt_self (R_o - W_c * W_cᴴ) (Matrix.nonneg_iff_posSemidef.mpr hres)
  rw [covConstraint_iff]
  change R_o = W_r * W_rᴴ + W_c * W_cᴴ
  rw [hWr_herm, hWr_sq, sub_add_cancel]

/-- Feasible `(F, γ)` predicate for the reformulated transmit-beamforming problem. -/
def tbfReformFeasible {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (γ : Fin K → ℝ) : Prop :=
  tbfFFConstraint R_h F ∧
    ∀ k, 0 ≤ γ k ∧ Real.sqrt (γ k / (1 + γ k)) * totalRxPlusNoiseStd R_h k ≤ ‖F k k‖

/-- Definitional characterization of `tbfReformFeasible`. -/
theorem tbfReformFeasible_def {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (γ : Fin K → ℝ) :
    tbfReformFeasible R_h F γ ↔
      tbfFFConstraint R_h F ∧
        ∀ k, 0 ≤ γ k ∧ Real.sqrt (γ k / (1 + γ k)) * totalRxPlusNoiseStd R_h k ≤ ‖F k k‖ := by
  rw [tbfReformFeasible]

theorem tbfReformFeasible_iff_le_tbfSINROfF {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ)
    (γ : Fin K → ℝ) :
    tbfReformFeasible R_h F γ ↔
      tbfFFConstraint R_h F ∧ ∀ k, 0 ≤ γ k ∧ γ k ≤ tbfSINROfF R_h F k := by
  rw [tbfReformFeasible_def]
  constructor
  · rintro ⟨hFF, hγ⟩
    refine ⟨hFF, fun k ↦ ⟨(hγ k).1, (le_tbfSINROfF_iff hFF (hγ k).1).mpr (hγ k).2⟩⟩
  · rintro ⟨hFF, hγ⟩
    refine ⟨hFF, fun k ↦ ⟨(hγ k).1, (le_tbfSINROfF_iff hFF (hγ k).1).mp (hγ k).2⟩⟩

/-- Feasible `(F, γ)` predicate for the reformulated dirty-paper-coding problem with `γ ≥ 0`. -/
def dpcReformFeasible {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (γ : Fin K → ℝ) : Prop :=
  tbfFFConstraint R_h F ∧
    ∀ k, 0 ≤ γ k ∧ γ k * ((∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1) ≤ ‖F k k‖ ^ 2

/-- Definitional characterization of `dpcReformFeasible`. -/
theorem dpcReformFeasible_def {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (γ : Fin K → ℝ) :
    dpcReformFeasible R_h F γ ↔
      tbfFFConstraint R_h F ∧
        ∀ k, 0 ≤ γ k ∧
          γ k * ((∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1) ≤ ‖F k k‖ ^ 2 := by
  rw [dpcReformFeasible]

theorem dpcReformFeasible_iff_le_dpcSINR {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ)
    (γ : Fin K → ℝ) :
    dpcReformFeasible R_h F γ ↔
      tbfFFConstraint R_h F ∧ ∀ k, 0 ≤ γ k ∧ γ k ≤ dpcSINR F k := by
  rw [dpcReformFeasible_def]
  simp_rw [le_dpcSINR_iff_mul]

/-- Strictly positive `(F, γ)` predicate matching
`(1 / γ_k) |F_{k,k}|^2 ≥ ∑_{i > k} |F_{k,i}|^2 + 1`. -/
def dpcReformPosFeasible {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (γ : Fin K → ℝ) : Prop :=
  tbfFFConstraint R_h F ∧
    ∀ k, 0 < γ k ∧ (∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1 ≤ (1 / γ k) * ‖F k k‖ ^ 2

/-- Definitional characterization of `dpcReformPosFeasible`. -/
theorem dpcReformPosFeasible_def {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ) (γ : Fin K → ℝ) :
    dpcReformPosFeasible R_h F γ ↔
      tbfFFConstraint R_h F ∧
        ∀ k, 0 < γ k ∧
          (∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2) + 1 ≤ (1 / γ k) * ‖F k k‖ ^ 2 := by
  rw [dpcReformPosFeasible]

theorem dpcReformPosFeasible_iff_le_dpcSINR {K : ℕ} (R_h F : Matrix (Fin K) (Fin K) ℂ)
    (γ : Fin K → ℝ) :
    dpcReformPosFeasible R_h F γ ↔
      tbfFFConstraint R_h F ∧ ∀ k, 0 < γ k ∧ γ k ≤ dpcSINR F k := by
  rw [dpcReformPosFeasible_def]
  constructor
  · rintro ⟨hFF, hγ⟩
    refine ⟨hFF, fun k ↦ ⟨(hγ k).1, (le_dpcSINR_iff (hγ k).1).mpr (hγ k).2⟩⟩
  · rintro ⟨hFF, hγ⟩
    refine ⟨hFF, fun k ↦ ⟨(hγ k).1, (le_dpcSINR_iff (hγ k).1).mp (hγ k).2⟩⟩

private lemma tbfFFConstraint_of_covConstraint {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} {W_c : Matrix (Fin M) (Fin K) ℂ}
    {W_r : Matrix (Fin M) (Fin M) ℂ} (hcov : covConstraint R_o W_c W_r) :
    tbfFFConstraint (effectiveChannelCov H R_o) (H * W_c) := by
  rw [tbfFFConstraint_def]
  have hpow := receivedSignalPower_matrix_eq H hcov
  have heq : effectiveChannelCov H R_o - (H * W_c) * (H * W_c)ᴴ = (H * W_r) * (H * W_r)ᴴ := by
    rw [← hpow]
    abel
  rw [heq]
  simpa only [Matrix.conjTranspose_conjTranspose] using
    Matrix.posSemidef_conjTranspose_mul_self (H * W_r)ᴴ

/-- Forward feasibility mapping from transmit beamforming `(W_c, W_r)` to `(F, γ)`. -/
theorem tbfReformFeasible_of_covConstraint {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} {W_c : Matrix (Fin M) (Fin K) ℂ}
    {W_r : Matrix (Fin M) (Fin M) ℂ} (hcov : covConstraint R_o W_c W_r) :
    tbfReformFeasible (effectiveChannelCov H R_o) (H * W_c) (tbfSINR (H * W_c) (H * W_r)) := by
  rw [tbfReformFeasible_iff_le_tbfSINROfF]
  refine ⟨tbfFFConstraint_of_covConstraint H hcov, fun k ↦ ?_⟩
  exact ⟨tbfSINR_nonneg _ _ k, (tbfSINR_eq_tbfSINROfF (receivedSignalPower_matrix_eq H hcov) k).le⟩

/-- Backward recovery from `(F, γ)` feasible in `tbfReformFeasible` to `(W_c, W_r)` satisfying
`covConstraint` and dominating `f γ ≤ f (tbfSINR (H * W_c) (H * W_r))`. -/
theorem exists_covConstraint_ge_of_tbfReformFeasible {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    {F : Matrix (Fin K) (Fin K) ℂ} {γ : Fin K → ℝ}
    (hfeas : tbfReformFeasible (effectiveChannelCov H R_o) F γ)
    {f : (Fin K → ℝ) → ℝ} (hf : MonotoneOn f {x : Fin K → ℝ | ∀ k, 0 ≤ x k}) :
    ∃ W_c W_r, covConstraint R_o W_c W_r ∧ f γ ≤ f (tbfSINR (H * W_c) (H * W_r)) := by
  rw [tbfReformFeasible_iff_le_tbfSINROfF] at hfeas
  rcases hfeas with ⟨hFF, hγ⟩
  refine ⟨recoverWc H R_o F, recoverWr R_o (recoverWc H R_o F),
    covConstraint_recoverWc_recoverWr H hR_o hFF, ?_⟩
  have hcov' := covConstraint_recoverWc_recoverWr H hR_o hFF
  have hFW : H * recoverWc H R_o F = F := mul_recoverWc_eq H hR_o hFF
  have hpow := receivedSignalPower_matrix_eq H hcov'
  refine hf (fun k ↦ (hγ k).1) (fun k ↦ tbfSINR_nonneg _ _ k) fun k ↦ ?_
  rw [tbfSINR_eq_tbfSINROfF hpow k, hFW]
  exact (hγ k).2

private lemma sSup_eq_of_subset_of_dom {S₁ S₂ : Set ℝ} (hne₁ : S₁.Nonempty) (hsub : S₁ ⊆ S₂)
    (hdom : ∀ u ∈ S₂, ∃ v ∈ S₁, u ≤ v) : sSup S₁ = sSup S₂ := by
  by_cases hbdd : BddAbove S₁
  · have hbdd₂ : BddAbove S₂ := by
      obtain ⟨B, hB⟩ := hbdd
      exact ⟨B, fun u hu ↦ by obtain ⟨v, hv₁, huv⟩ := hdom u hu; exact huv.trans (hB hv₁)⟩
    refine le_antisymm (csSup_le_csSup hbdd₂ hne₁ hsub) (csSup_le (hne₁.mono hsub) fun u hu ↦ ?_)
    obtain ⟨v, hv₁, huv⟩ := hdom u hu
    exact huv.trans (le_csSup hbdd hv₁)
  · have hnbdd₂ : ¬ BddAbove S₂ := fun h ↦ hbdd (h.mono hsub)
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnbdd₂]

private lemma covConstraint_zero_sqrt {M K : ℕ} {R_o : Matrix (Fin M) (Fin M) ℂ}
    (hR_o : R_o.PosSemidef) :
    covConstraint (K := K) R_o 0 (CFC.sqrt R_o) := by
  rw [covConstraint_iff, Matrix.zero_mul, add_zero, (cfc_sqrt_isHermitian R_o).eq,
    CFC.sqrt_mul_sqrt_self R_o (Matrix.nonneg_iff_posSemidef.mpr hR_o)]

/-- Supremum equivalence between the original transmit beamforming optimization problem and its
`F, γ` reformulation for any monotone utility `f` on nonnegative SINR vectors. -/
theorem sSup_tbf_eq_of_monotoneOn {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    {f : (Fin K → ℝ) → ℝ} (hf : MonotoneOn f {x : Fin K → ℝ | ∀ k, 0 ≤ x k}) :
    sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧ f (tbfSINR (H * W_c) (H * W_r)) = v} =
      sSup {v : ℝ | ∃ F γ, tbfReformFeasible (effectiveChannelCov H R_o) F γ ∧ f γ = v} := by
  refine sSup_eq_of_subset_of_dom ?_ ?_ ?_
  · exact ⟨f (tbfSINR (H * 0) (H * CFC.sqrt R_o)), 0, CFC.sqrt R_o,
      covConstraint_zero_sqrt hR_o, rfl⟩
  · rintro v ⟨W_c, W_r, hcov, rfl⟩
    exact ⟨H * W_c, tbfSINR (H * W_c) (H * W_r), tbfReformFeasible_of_covConstraint H hcov, rfl⟩
  · rintro u ⟨F, γ, hfeas, rfl⟩
    obtain ⟨W_c, W_r, hcov, hle⟩ := exists_covConstraint_ge_of_tbfReformFeasible H hR_o hfeas hf
    exact ⟨f (tbfSINR (H * W_c) (H * W_r)), ⟨W_c, W_r, hcov, rfl⟩, hle⟩

/-- Supremum equivalence between the original transmit beamforming optimization problem and its
`F, γ` reformulation for any globally monotone utility `f : (Fin K → ℝ) → ℝ`. -/
theorem sSup_tbf_eq {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    {f : (Fin K → ℝ) → ℝ} (hf : Monotone f) :
    sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧ f (tbfSINR (H * W_c) (H * W_r)) = v} =
      sSup {v : ℝ | ∃ F γ, tbfReformFeasible (effectiveChannelCov H R_o) F γ ∧ f γ = v} :=
  sSup_tbf_eq_of_monotoneOn H hR_o (hf.monotoneOn _)

/-- Forward feasibility mapping from dirty paper coding `(W_c, W_r)` to `(F, γ)`. -/
theorem dpcReformFeasible_of_covConstraint {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} {W_c : Matrix (Fin M) (Fin K) ℂ}
    {W_r : Matrix (Fin M) (Fin M) ℂ} (hcov : covConstraint R_o W_c W_r) :
    dpcReformFeasible (effectiveChannelCov H R_o) (H * W_c) (dpcSINR (H * W_c)) := by
  rw [dpcReformFeasible_iff_le_dpcSINR]
  exact ⟨tbfFFConstraint_of_covConstraint H hcov, fun k ↦ ⟨dpcSINR_nonneg _ k, le_rfl⟩⟩

/-- Backward recovery from `(F, γ)` feasible in `dpcReformFeasible` to `(W_c, W_r)` satisfying
`covConstraint` and dominating `f γ ≤ f (dpcSINR (H * W_c))`. -/
theorem exists_covConstraint_ge_of_dpcReformFeasible {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    {F : Matrix (Fin K) (Fin K) ℂ} {γ : Fin K → ℝ}
    (hfeas : dpcReformFeasible (effectiveChannelCov H R_o) F γ)
    {f : (Fin K → ℝ) → ℝ} (hf : MonotoneOn f {x : Fin K → ℝ | ∀ k, 0 ≤ x k}) :
    ∃ W_c W_r, covConstraint R_o W_c W_r ∧ f γ ≤ f (dpcSINR (H * W_c)) := by
  rw [dpcReformFeasible_iff_le_dpcSINR] at hfeas
  rcases hfeas with ⟨hFF, hγ⟩
  refine ⟨recoverWc H R_o F, recoverWr R_o (recoverWc H R_o F),
    covConstraint_recoverWc_recoverWr H hR_o hFF, ?_⟩
  have hFW : H * recoverWc H R_o F = F := mul_recoverWc_eq H hR_o hFF
  refine hf (fun k ↦ (hγ k).1) (fun k ↦ dpcSINR_nonneg _ k) fun k ↦ ?_
  rw [hFW]
  exact (hγ k).2

/-- Backward recovery for strictly positive DPC slack variables (`dpcReformPosFeasible`). -/
theorem exists_covConstraint_ge_of_dpcReformPosFeasible {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    {F : Matrix (Fin K) (Fin K) ℂ} {γ : Fin K → ℝ}
    (hfeas : dpcReformPosFeasible (effectiveChannelCov H R_o) F γ)
    {f : (Fin K → ℝ) → ℝ} (hf : MonotoneOn f {x : Fin K → ℝ | ∀ k, 0 ≤ x k}) :
    ∃ W_c W_r, covConstraint R_o W_c W_r ∧ f γ ≤ f (dpcSINR (H * W_c)) := by
  rw [dpcReformPosFeasible_iff_le_dpcSINR] at hfeas
  refine exists_covConstraint_ge_of_dpcReformFeasible H hR_o (F := F) ?_ hf
  rw [dpcReformFeasible_iff_le_dpcSINR]
  exact ⟨hfeas.1, fun k ↦ ⟨(hfeas.2 k).1.le, (hfeas.2 k).2⟩⟩

/-- Supremum equivalence between the original dirty-paper-coding optimization problem and its
`F, γ` reformulation for any monotone utility `f` on nonnegative SINR vectors. -/
theorem sSup_dpc_eq_of_monotoneOn {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    {f : (Fin K → ℝ) → ℝ} (hf : MonotoneOn f {x : Fin K → ℝ | ∀ k, 0 ≤ x k}) :
    sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧ f (dpcSINR (H * W_c)) = v} =
      sSup {v : ℝ | ∃ F γ, dpcReformFeasible (effectiveChannelCov H R_o) F γ ∧ f γ = v} := by
  refine sSup_eq_of_subset_of_dom ?_ ?_ ?_
  · exact ⟨f (dpcSINR (H * 0)), 0, CFC.sqrt R_o, covConstraint_zero_sqrt hR_o, rfl⟩
  · rintro v ⟨W_c, W_r, hcov, rfl⟩
    exact ⟨H * W_c, dpcSINR (H * W_c), dpcReformFeasible_of_covConstraint H hcov, rfl⟩
  · rintro u ⟨F, γ, hfeas, rfl⟩
    obtain ⟨W_c, W_r, hcov, hle⟩ := exists_covConstraint_ge_of_dpcReformFeasible H hR_o hfeas hf
    exact ⟨f (dpcSINR (H * W_c)), ⟨W_c, W_r, hcov, rfl⟩, hle⟩

/-- Supremum equivalence between the original dirty-paper-coding optimization problem and its
`F, γ` reformulation for any globally monotone utility `f : (Fin K → ℝ) → ℝ`. -/
theorem sSup_dpc_eq {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef)
    {f : (Fin K → ℝ) → ℝ} (hf : Monotone f) :
    sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧ f (dpcSINR (H * W_c)) = v} =
      sSup {v : ℝ | ∃ F γ, dpcReformFeasible (effectiveChannelCov H R_o) F γ ∧ f γ = v} :=
  sSup_dpc_eq_of_monotoneOn H hR_o (hf.monotoneOn _)

end SchurComplementAndRecovery

/-! ### Rank-Reduced Spectral Factorization and ZF-DPC Cholesky -/

section SpectralReductionAndZFDPC

/-- Compact eigendecomposition `R_h = U * diag(lam) * Uᴴ` keeping only strictly positive
eigenvalues `lam : Fin r → ℝ` and orthonormal eigenvector columns `U : Matrix (Fin K) (Fin r) ℂ`. -/
structure SpectralDecomposition {K : ℕ} (R_h : Matrix (Fin K) (Fin K) ℂ) where
  /-- Number of strictly positive eigenvalues (equals `R_h.rank`). -/
  r : ℕ
  /-- Semi-unitary matrix `U` whose `r` columns are orthonormal eigenvectors of `R_h`. -/
  U : Matrix (Fin K) (Fin r) ℂ
  /-- Vector of strictly positive eigenvalues of `R_h`. -/
  lam : Fin r → ℝ
  /-- Orthonormality of the columns of `U`: `Uᴴ * U = 1`. -/
  conjTranspose_U_mul_U : Uᴴ * U = 1
  /-- Strict positivity of every retained eigenvalue. -/
  lam_pos : ∀ i, 0 < lam i
  /-- Spectral reconstruction `R_h = U * diag(lam) * Uᴴ`. -/
  eq_mul : R_h = U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ

/-- Existence of a compact `SpectralDecomposition` of any positive-semidefinite matrix `R_h` with
inner dimension `r = R_h.rank`. -/
theorem exists_spectralDecomposition {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (hR_h : R_h.PosSemidef) :
    ∃ D : SpectralDecomposition R_h, D.r = R_h.rank := by
  classical
  let Q : Matrix (Fin K) (Fin K) ℂ := hR_h.isHermitian.eigenvectorUnitary
  have hQ_unit : Qᴴ * Q = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp hR_h.isHermitian.eigenvectorUnitary.property)
  let S_pos := {i : Fin K // hR_h.isHermitian.eigenvalues i ≠ 0}
  have hcard : Fintype.card S_pos = R_h.rank :=
    hR_h.isHermitian.rank_eq_card_non_zero_eigs.symm
  let e : Fin R_h.rank ≃ S_pos := (Fintype.equivFinOfCardEq hcard).symm
  let U : Matrix (Fin K) (Fin R_h.rank) ℂ := Matrix.of fun k j ↦ Q k (e j).1
  let lam : Fin R_h.rank → ℝ := fun j ↦ hR_h.isHermitian.eigenvalues (e j).1
  have hU_orth : Uᴴ * U = 1 := by
    ext j₁ j₂
    have hq : (Qᴴ * Q) (e j₁).1 (e j₂).1 = if (e j₁).1 = (e j₂).1 then 1 else 0 := by
      rw [hQ_unit, Matrix.one_apply]
    have hij : (Uᴴ * U) j₁ j₂ = (Qᴴ * Q) (e j₁).1 (e j₂).1 := by
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hij, hq, Matrix.one_apply]
    have heq : (e j₁).1 = (e j₂).1 ↔ j₁ = j₂ := by rw [Subtype.coe_inj, e.apply_eq_iff_eq]
    simp [heq]
  have hlam_pos : ∀ j, 0 < lam j :=
    fun j ↦ lt_of_le_of_ne (hR_h.eigenvalues_nonneg _) (e j).2.symm
  have heq_mul : R_h = U * Matrix.diagonal (fun j ↦ (lam j : ℂ)) * Uᴴ := by
    have hspec :
        R_h = Q * Matrix.diagonal (fun i ↦ (hR_h.isHermitian.eigenvalues i : ℂ)) * Qᴴ := by
      have hs := hR_h.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
      exact hs
    ext a b
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin K ↦ hR_h.isHermitian.eigenvalues i ≠ 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦
        ¬ hR_h.isHermitian.eigenvalues i ≠ 0),
        Q a i * (hR_h.isHermitian.eigenvalues i : ℂ) * star (Q b i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    rw [hzero, add_zero]
    have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ hR_h.isHermitian.eigenvalues i ≠ 0),
        Q a i * (hR_h.isHermitian.eigenvalues i : ℂ) * star (Q b i) =
        ∑ x : S_pos, Q a x.1 * (hR_h.isHermitian.eigenvalues x.1 : ℂ) * star (Q b x.1) :=
      Finset.sum_subtype (Finset.univ.filter (fun i : Fin K ↦
        hR_h.isHermitian.eigenvalues i ≠ 0)) (p := fun i ↦ hR_h.isHermitian.eigenvalues i ≠ 0)
        (fun _ ↦ by simp) _
    rw [hsub]
    refine (Fintype.sum_equiv e (fun j ↦ U a j * (lam j : ℂ) * star (U b j))
      (fun x ↦ Q a x.1 * (hR_h.isHermitian.eigenvalues x.1 : ℂ) * star (Q b x.1)) fun j ↦ ?_).symm
    simp [U, lam, Matrix.of_apply]
  exact ⟨⟨R_h.rank, U, lam, hU_orth, hlam_pos, heq_mul⟩, rfl⟩

namespace SpectralDecomposition

/-- Weighted eigenvector factor `U * Σ_r^{1/2}` of size `K × r`. -/
def userMatrix {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ} (D : SpectralDecomposition R_h) :
    Matrix (Fin K) (Fin D.r) ℂ :=
  D.U * Matrix.diagonal (fun i ↦ (Real.sqrt (D.lam i) : ℂ))

/-- Definitional expansion of `SpectralDecomposition.userMatrix`. -/
theorem userMatrix_def {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ} (D : SpectralDecomposition R_h) :
    D.userMatrix = D.U * Matrix.diagonal (fun i ↦ (Real.sqrt (D.lam i) : ℂ)) := by
  rw [userMatrix]

/-- Effective user channel vector `u_k` defined by `u_k j = star ((U * Σ_r^{1/2})_{k, j})`, so
that `(U * Σ_r^{1/2})_{k, ·} = u_kᴴ`. -/
def userVec {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ} (D : SpectralDecomposition R_h)
    (k : Fin K) (j : Fin D.r) : ℂ :=
  star (D.userMatrix k j)

/-- Definitional expansion of `SpectralDecomposition.userVec`. -/
theorem userVec_def {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ} (D : SpectralDecomposition R_h)
    (k : Fin K) (j : Fin D.r) :
    D.userVec k j = star (D.userMatrix k j) := by
  rw [userVec]

private lemma diag_ofReal_mul_inv {r : ℕ} (f : Fin r → ℝ) (hf : ∀ i, f i ≠ 0) :
    Matrix.diagonal (fun i ↦ (f i : ℂ)) * Matrix.diagonal (fun i ↦ ((f i : ℂ)⁻¹)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; simp [Complex.ofReal_ne_zero.mpr (hf i)]

private lemma diag_ofReal_inv_mul {r : ℕ} (f : Fin r → ℝ) (hf : ∀ i, f i ≠ 0) :
    Matrix.diagonal (fun i ↦ ((f i : ℂ)⁻¹)) * Matrix.diagonal (fun i ↦ (f i : ℂ)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; simp [Complex.ofReal_ne_zero.mpr (hf i)]

private lemma diag_ofReal_conjTranspose {r : ℕ} (f : Fin r → ℝ) :
    (Matrix.diagonal (fun i ↦ (f i : ℂ)))ᴴ = Matrix.diagonal (fun i ↦ (f i : ℂ)) := by
  rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp

private lemma diag_ofReal_inv_conjTranspose {r : ℕ} (f : Fin r → ℝ) :
    (Matrix.diagonal (fun i ↦ ((f i : ℂ)⁻¹)))ᴴ = Matrix.diagonal (fun i ↦ ((f i : ℂ)⁻¹)) := by
  rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp

/-- Gram identity `D.userMatrix * D.userMatrixᴴ = R_h`. -/
theorem userMatrix_mul_conjTranspose_self {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) :
    D.userMatrix * D.userMatrixᴴ = R_h := by
  rw [userMatrix_def, Matrix.conjTranspose_mul, diag_ofReal_conjTranspose, Matrix.mul_assoc]
  have hss :
      Matrix.diagonal (fun i ↦ (Real.sqrt (D.lam i) : ℂ)) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (D.lam i) : ℂ)) =
        Matrix.diagonal (fun i ↦ (D.lam i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (D.lam_pos i).le]
  conv_lhs => rw [← Matrix.mul_assoc (Matrix.diagonal _), hss]
  rw [← Matrix.mul_assoc, ← D.eq_mul]

/-- Left-inverse matrix `(Σ_r^{-1/2} * Uᴴ)` for `D.userMatrix`. -/
private def leftInvMatrix {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) : Matrix (Fin D.r) (Fin K) ℂ :=
  Matrix.diagonal (fun i ↦ ((Real.sqrt (D.lam i) : ℂ)⁻¹)) * D.Uᴴ

private lemma leftInvMatrix_mul_userMatrix {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) :
    D.leftInvMatrix * D.userMatrix = 1 := by
  rw [leftInvMatrix, userMatrix_def, Matrix.mul_assoc]
  conv_lhs => rhs; rw [← Matrix.mul_assoc D.Uᴴ, D.conjTranspose_U_mul_U, Matrix.one_mul]
  exact diag_ofReal_inv_mul (fun i ↦ Real.sqrt (D.lam i))
    (fun i ↦ (Real.sqrt_pos.mpr (D.lam_pos i)).ne')

/-- `D.userMatrix.mulVec` is injective because `D.Uᴴ * D.U = 1` and all eigenvalues `D.lam i`
are strictly positive. -/
theorem injective_mulVec_userMatrix {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) :
    Function.Injective D.userMatrix.mulVec := by
  intro x y hxy
  have hmul := congrArg D.leftInvMatrix.mulVec hxy
  simpa only [Matrix.mulVec_mulVec, D.leftInvMatrix_mul_userMatrix, Matrix.one_mulVec] using hmul

/-- The dimension `D.r` of any `SpectralDecomposition R_h` equals `R_h.rank`. -/
theorem rank_eq {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ} (D : SpectralDecomposition R_h) :
    R_h.rank = D.r := by
  conv_lhs => rw [← D.userMatrix_mul_conjTranspose_self]
  have h : D.userMatrix * D.userMatrixᴴ = D.userMatrixᴴᴴ * D.userMatrixᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
  rw [h, Matrix.rank_conjTranspose_mul_self, Matrix.rank_conjTranspose]
  refine le_antisymm (Matrix.rank_le_width D.userMatrix) ?_
  calc D.r = Fintype.card (Fin D.r) := (Fintype.card_fin D.r).symm
    _ = (1 : Matrix (Fin D.r) (Fin D.r) ℂ).rank := Matrix.rank_one.symm
    _ = (D.leftInvMatrix * D.userMatrix).rank := by rw [D.leftInvMatrix_mul_userMatrix]
    _ ≤ D.userMatrix.rank := Matrix.rank_mul_le_right _ _

/-- Any vector `x : Fin D.r → ℂ` orthogonal to all effective user vectors `D.userVec k` is zero.
-/
theorem forall_dotProduct_userVec_eq_zero {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (x : Fin D.r → ℂ)
    (hx : ∀ k, star (D.userVec k) ⬝ᵥ x = 0) : x = 0 := by
  refine D.injective_mulVec_userMatrix ?_
  rw [Matrix.mulVec_zero]
  ext k
  simpa only [Matrix.mulVec, dotProduct, userVec_def, Pi.star_apply, star_star,
    Pi.zero_apply] using hx k

private def pseudoInvMatrix {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) : Matrix (Fin K) (Fin K) ℂ :=
  D.U * Matrix.diagonal (fun i ↦ ((D.lam i : ℂ)⁻¹)) * D.Uᴴ

private lemma mul_pseudoInvMatrix {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) : R_h * D.pseudoInvMatrix = D.U * D.Uᴴ := by
  conv_lhs => arg 1; rw [D.eq_mul]
  have h1 : Matrix.diagonal (fun i ↦ (D.lam i : ℂ)) * (D.Uᴴ * D.U) *
      Matrix.diagonal (fun i ↦ ((D.lam i : ℂ)⁻¹)) = 1 := by
    rw [D.conjTranspose_U_mul_U, Matrix.mul_one]
    exact diag_ofReal_mul_inv D.lam (fun i ↦ (D.lam_pos i).ne')
  calc (D.U * Matrix.diagonal (fun i ↦ (D.lam i : ℂ)) * D.Uᴴ) * D.pseudoInvMatrix
      = D.U * (Matrix.diagonal (fun i ↦ (D.lam i : ℂ)) * (D.Uᴴ * D.U) *
          Matrix.diagonal (fun i ↦ ((D.lam i : ℂ)⁻¹))) * D.Uᴴ := by
          simp only [pseudoInvMatrix, Matrix.mul_assoc]
    _ = D.U * D.Uᴴ := by rw [h1, Matrix.mul_one]

private lemma hermitianPseudoInverse_eq_of_decomp {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) : R_h.hermitianPseudoInverse = D.pseudoInvMatrix := by
  have hR_herm : R_h.IsHermitian := by
    change R_hᴴ = R_h
    conv_lhs => arg 1; rw [← D.userMatrix_mul_conjTranspose_self]
    conv_rhs => rw [← D.userMatrix_mul_conjTranspose_self]
    simpa only [Matrix.mul_one] using
      (Matrix.isHermitian_mul_mul_conjTranspose D.userMatrix Matrix.isHermitian_one).eq
  have hP_herm : D.pseudoInvMatrix.IsHermitian := by
    have hdiag : (Matrix.diagonal (fun i ↦ ((D.lam i : ℂ)⁻¹))).IsHermitian := by
      rw [Matrix.IsHermitian, diag_ofReal_inv_conjTranspose]
    exact Matrix.isHermitian_mul_mul_conjTranspose D.U hdiag
  have hRP : R_h * D.pseudoInvMatrix = D.U * D.Uᴴ := D.mul_pseudoInvMatrix
  have hPR : D.pseudoInvMatrix * R_h = D.U * D.Uᴴ := by
    conv_lhs => arg 2; rw [D.eq_mul]
    have h1 : Matrix.diagonal (fun i ↦ ((D.lam i : ℂ)⁻¹)) * (D.Uᴴ * D.U) *
        Matrix.diagonal (fun i ↦ (D.lam i : ℂ)) = 1 := by
      rw [D.conjTranspose_U_mul_U, Matrix.mul_one]
      exact diag_ofReal_inv_mul D.lam (fun i ↦ (D.lam_pos i).ne')
    calc D.pseudoInvMatrix * (D.U * Matrix.diagonal (fun i ↦ (D.lam i : ℂ)) * D.Uᴴ)
        = D.U * (Matrix.diagonal (fun i ↦ ((D.lam i : ℂ)⁻¹)) * (D.Uᴴ * D.U) *
            Matrix.diagonal (fun i ↦ (D.lam i : ℂ))) * D.Uᴴ := by
            simp only [pseudoInvMatrix, Matrix.mul_assoc]
      _ = D.U * D.Uᴴ := by rw [h1, Matrix.mul_one]
  have hUU_herm : (D.U * D.Uᴴ).IsHermitian := by
    simpa only [Matrix.mul_one] using
      Matrix.isHermitian_mul_mul_conjTranspose D.U Matrix.isHermitian_one
  symm
  refine Matrix.eq_hermitianPseudoInverse_of_penrose hR_herm ?_ ?_ ?_ ?_
  · rw [hRP]
    conv_lhs => arg 2; rw [D.eq_mul]
    conv_rhs => rw [D.eq_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Uᴴ D.U, D.conjTranspose_U_mul_U, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hRP]
    simp only [pseudoInvMatrix, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Uᴴ D.U, D.conjTranspose_U_mul_U, Matrix.one_mul]
  · rw [hRP]; exact hUU_herm
  · rw [hPR]; exact hUU_herm

/-- Rank-reduced characterization of `R_h - F * Fᴴ ⪰ 0`: `F = D.userMatrix * F_u` for some
`F_u : Matrix (Fin D.r) (Fin K) ℂ` satisfying `I_r - F_u * F_uᴴ ⪰ 0`. -/
theorem tbfFFConstraint_iff_exists_reduced {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ}
    (D : SpectralDecomposition R_h) (F : Matrix (Fin K) (Fin K) ℂ) :
    tbfFFConstraint R_h F ↔
      ∃ F_u : Matrix (Fin D.r) (Fin K) ℂ,
        (1 - F_u * F_uᴴ).PosSemidef ∧ F = D.userMatrix * F_u := by
  constructor
  · intro hFF
    let F_u : Matrix (Fin D.r) (Fin K) ℂ := D.leftInvMatrix * F
    have hP := D.hermitianPseudoInverse_eq_of_decomp
    have hRP : R_h * R_h.hermitianPseudoInverse = D.U * D.Uᴴ := by
      rw [hP, D.mul_pseudoInvMatrix]
    have hUUF : (D.U * D.Uᴴ) * F = F := by
      have hrange := one_sub_mul_hermitianPseudoInverse_mul_eq_zero_of_tbfFFConstraint hFF
      have hsub : F - (R_h * R_h.hermitianPseudoInverse) * F = 0 := by
        simpa only [Matrix.sub_mul, Matrix.one_mul] using hrange
      rw [← hRP]; exact (sub_eq_zero.mp hsub).symm
    have hF_eq : F = D.userMatrix * F_u := by
      have hUL : D.userMatrix * D.leftInvMatrix = D.U * D.Uᴴ := by
        rw [userMatrix_def, leftInvMatrix, Matrix.mul_assoc]
        conv_lhs => rhs; rw [← Matrix.mul_assoc (Matrix.diagonal _),
          diag_ofReal_mul_inv (fun i ↦ Real.sqrt (D.lam i))
            (fun i ↦ (Real.sqrt_pos.mpr (D.lam_pos i)).ne'), Matrix.one_mul]
      calc F = (D.U * D.Uᴴ) * F := hUUF.symm
        _ = (D.userMatrix * D.leftInvMatrix) * F := by rw [hUL]
        _ = D.userMatrix * F_u := Matrix.mul_assoc _ _ _
    have hLL : D.leftInvMatrixᴴ * D.leftInvMatrix = R_h.hermitianPseudoInverse := by
      rw [leftInvMatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        diag_ofReal_inv_conjTranspose, hP, pseudoInvMatrix, Matrix.mul_assoc]
      have hsq : Matrix.diagonal (fun i ↦ ((Real.sqrt (D.lam i) : ℂ)⁻¹)) *
          Matrix.diagonal (fun i ↦ ((Real.sqrt (D.lam i) : ℂ)⁻¹)) =
          Matrix.diagonal (fun i ↦ ((D.lam i : ℂ)⁻¹)) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (D.lam_pos i).le]
      conv_lhs => rhs; rw [← Matrix.mul_assoc (Matrix.diagonal _), hsq]
      rw [← Matrix.mul_assoc]
    have hFu_psd : (1 - F_uᴴ * F_u).PosSemidef := by
      have heq : F_uᴴ * F_u = Fᴴ * R_h.hermitianPseudoInverse * F := by
        simp only [F_u, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc D.leftInvMatrixᴴ, hLL]
      rw [heq]
      exact posSemidef_one_sub_conjTranspose_mul_hermitianPseudoInverse_mul_of_tbfFFConstraint hFF
    exact ⟨F_u, (posSemidef_one_sub_mul_conjTranspose_iff F_u).mpr hFu_psd, hF_eq⟩
  · rintro ⟨F_u, hFu, rfl⟩
    rw [tbfFFConstraint_def]
    have heq : R_h - (D.userMatrix * F_u) * (D.userMatrix * F_u)ᴴ =
        D.userMatrix * (1 - F_u * F_uᴴ) * D.userMatrixᴴ := by
      conv_lhs => arg 1; rw [← D.userMatrix_mul_conjTranspose_self]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_assoc]
    rw [heq]
    exact hFu.mul_mul_conjTranspose_same D.userMatrix

end SpectralDecomposition

/-- Unique lower-triangular Cholesky factor `F` of a positive-definite effective channel covariance
`R_h` with strictly positive real diagonal entries (`F * Fᴴ = R_h`). -/
theorem zfDpc_cholesky_exists {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ} (hR_h : R_h.PosDef) :
    ∃! F : Matrix (Fin K) (Fin K) ℂ,
      F.IsLowerTriangular ∧ (∀ k, 0 < (F k k).re ∧ (F k k).im = 0) ∧ F * Fᴴ = R_h := by
  let R : Matrix (Fin K) (Fin K) ℂ := hR_h.choleskyUpper
  let F : Matrix (Fin K) (Fin K) ℂ := Rᴴ
  have hF_tri : F.IsLowerTriangular := fun i j hij ↦ by
    dsimp only [F, R]
    rw [Matrix.conjTranspose_apply, hR_h.isUpperTriangular_choleskyUpper (show i < j from hij),
      star_zero]
  have hF_diag : ∀ k, 0 < (F k k).re ∧ (F k k).im = 0 := fun k ↦ by
    have hk' := (RCLike.pos_iff (K := ℂ)).mp (hR_h.choleskyUpper_diag_pos k)
    have hstar : star (R k k) = R k k := RCLike.conj_eq_iff_im.mpr hk'.2
    change 0 < (star (R k k)).re ∧ (star (R k k)).im = 0
    rw [hstar]; exact hk'
  have hF_mul : F * Fᴴ = R_h := by
    change Rᴴ * Rᴴᴴ = R_h
    rw [Matrix.conjTranspose_conjTranspose]
    exact hR_h.conjTranspose_choleskyUpper_mul_self
  refine ⟨F, ⟨hF_tri, hF_diag, hF_mul⟩, ?_⟩
  rintro F' ⟨hF'_tri, hF'_diag, hF'_mul⟩
  have htri : F'ᴴ.IsUpperTriangular := fun i j hij ↦ by
    rw [Matrix.conjTranspose_apply, hF'_tri hij, star_zero]
  have hpos : ∀ k, 0 < F'ᴴ k k := fun k ↦ by
    have hk := (RCLike.pos_iff (K := ℂ)).mpr (hF'_diag k)
    have hstar : star (F' k k) = F' k k := RCLike.conj_eq_iff_im.mpr (hF'_diag k).2
    simpa only [Matrix.conjTranspose_apply, hstar] using hk
  have heq : F'ᴴ = R := hR_h.eq_choleskyUpper_of_isUpperTriangular htri hpos (by
    simpa only [Matrix.conjTranspose_conjTranspose] using hF'_mul)
  calc F' = (F'ᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose F').symm
    _ = Rᴴ := by rw [heq]

/-- Any lower-triangular factorization `F * Fᴴ = R_h` satisfies `tbfFFConstraint R_h F`, has zero
strictly upper-triangular entries (zero multiuser interference after dirty paper coding), and
achieves `dpcSINR F k = ‖F k k‖ ^ 2`. -/
theorem zfDpc_cholesky_properties {K : ℕ} {R_h F : Matrix (Fin K) (Fin K) ℂ}
    (hF_tri : F.IsLowerTriangular) (hF_mul : F * Fᴴ = R_h) :
    tbfFFConstraint R_h F ∧ (∀ k i, k < i → F k i = 0) ∧ (∀ k, dpcSINR F k = ‖F k k‖ ^ 2) := by
  refine ⟨?_, fun k i hki ↦ hF_tri hki, fun k ↦ ?_⟩
  · rw [tbfFFConstraint_def, hF_mul, sub_self]; exact Matrix.PosSemidef.zero
  · rw [dpcSINR_def]
    have hzero : ∑ i ∈ Finset.univ.filter (k < ·), ‖F k i‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hF_tri hi, norm_zero, sq, mul_zero]
    rw [hzero, zero_add, div_one]

/-- Specialization of `sSup_tbf_eq` to `worstSINR`. -/
theorem sSup_tbf_eq_worstSINR {M K : ℕ} [Nonempty (Fin K)] (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef) :
    sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧
        worstSINR (tbfSINR (H * W_c) (H * W_r)) = v} =
      sSup {v : ℝ | ∃ F γ, tbfReformFeasible (effectiveChannelCov H R_o) F γ ∧ worstSINR γ = v} :=
  sSup_tbf_eq H hR_o worstSINR_monotone

/-- Specialization of `sSup_tbf_eq_of_monotoneOn` to `sumRate`. -/
theorem sSup_tbf_eq_sumRate {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef) :
    sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧
        sumRate (tbfSINR (H * W_c) (H * W_r)) = v} =
      sSup {v : ℝ | ∃ F γ, tbfReformFeasible (effectiveChannelCov H R_o) F γ ∧ sumRate γ = v} :=
  sSup_tbf_eq_of_monotoneOn H hR_o fun _ hx _ _ hxy ↦ sumRate_monotoneOn_nonneg hx hxy

/-- Specialization of `sSup_dpc_eq` to `worstSINR`. -/
theorem sSup_dpc_eq_worstSINR {M K : ℕ} [Nonempty (Fin K)] (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef) :
    sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧ worstSINR (dpcSINR (H * W_c)) = v} =
      sSup {v : ℝ | ∃ F γ, dpcReformFeasible (effectiveChannelCov H R_o) F γ ∧ worstSINR γ = v} :=
  sSup_dpc_eq H hR_o worstSINR_monotone

/-- Specialization of `sSup_dpc_eq_of_monotoneOn` to `sumRate`. -/
theorem sSup_dpc_eq_sumRate {M K : ℕ} (H : Matrix (Fin K) (Fin M) ℂ)
    {R_o : Matrix (Fin M) (Fin M) ℂ} (hR_o : R_o.PosSemidef) :
    sSup {v : ℝ | ∃ W_c W_r, covConstraint R_o W_c W_r ∧ sumRate (dpcSINR (H * W_c)) = v} =
      sSup {v : ℝ | ∃ F γ, dpcReformFeasible (effectiveChannelCov H R_o) F γ ∧ sumRate γ = v} :=
  sSup_dpc_eq_of_monotoneOn H hR_o fun _ hx _ _ hxy ↦ sumRate_monotoneOn_nonneg hx hxy

end SpectralReductionAndZFDPC

end Papers.arxiv_2109_00779

end
