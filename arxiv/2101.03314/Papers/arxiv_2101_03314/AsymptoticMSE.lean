module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Ming-Min Zhao, Min-Jian Zhao,
   Yunlong Cai, "Channel Estimation for IRS-aided Multiuser Communications with Reduced Error
   Propagation", arXiv:2101.03314 (v1), https://arxiv.org/abs/2101.03314. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03314.MSEComparison
public import Papers.arxiv_2101_03314.MatrixProbabilityLemmas
public import Papers.arxiv_2101_03314.SystemModel
public import Papers.arxiv_2101_03314.TwoPhaseProtocol

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Second-Order Moments and Phase I Exact MSE Analysis

This module formalizes Section IV (lines 834–836), Section IV-A (`\eqref{A-8}`, `\eqref{E21}`),
and the Phase I Gram expectation in Appendix B (`\eqref{B-1}`, line 1868) of Yi Wei, Ming-Min Zhao,
Min-Jian Zhao, and Yunlong Cai, *"Channel Estimation for IRS-aided Multiuser Communications with
Reduced Error Propagation"* (`arXiv:2101.03314v1`).

We establish exact zero-mean white-noise and isotropic matrix covariance predicates on complex
random vectors and matrices, instantiate them on concrete proper complex Gaussian and Rayleigh
product probability spaces, derive the exact finite-antenna Phase I estimation error covariances
and MSEs, and establish reusable matrix pseudoinverse, trace-norm, and Borel measurability
identities used in the Phase II analysis (`Papers.«arxiv-2101.03314».PhaseIIMSE`).

## Main declarations

* `Papers.«arxiv-2101.03314».IsWhiteNoiseVec`,
  `Papers.«arxiv-2101.03314».IsWhiteNoiseMatrix`, and
  `Papers.«arxiv-2101.03314».HasIsoMatrixCov`: zero-mean white-noise and isotropic matrix
  covariance predicates, instantiated on concrete Gaussian and Rayleigh product laws via
  `isWhiteNoiseVec_awgnMeasure`, `isWhiteNoiseVec_pi_awgnMeasure`,
  `isWhiteNoiseMatrix_pi_awgnMeasure`, and `hasIsoMatrixCov_rayleighCascaded`, together with
  `expected_conjTranspose_mul_of_hasIsoMatrixCov` and
  `expected_mul_conjTranspose_of_hasIsoMatrixCov`.
* `Papers.«arxiv-2101.03314».phaseIErrorMat`,
  `Papers.«arxiv-2101.03314».phaseICompositeChannel_sub_phaseIEstimator`,
  `Papers.«arxiv-2101.03314».phaseIErrorMat_entry_cov`,
  `Papers.«arxiv-2101.03314».phaseIErrorMat_expected_mul_conjTranspose`,
  `Papers.«arxiv-2101.03314».phaseIDirectError_expected_norm_sq`,
  `Papers.«arxiv-2101.03314».phaseIReflectedError_expected_frobenius_sq`,
  `Papers.«arxiv-2101.03314».phaseIReflectedError_expected_gram`, and
  `Papers.«arxiv-2101.03314».expected_H1Hat_gram_eq`: Phase I error matrix, covariance, exact
  direct/reflected MSEs, and expected estimated Gram matrix.
* `Papers.«arxiv-2101.03314».pinv_mul_pinv_conjTranspose_of_mulVec_injective`,
  `Papers.«arxiv-2101.03314».inv_smul_matrix`,
  `Papers.«arxiv-2101.03314».sum_norm_sq_mulVec_eq_trace`,
  `Papers.«arxiv-2101.03314».sum_norm_sq_matrix_eq_trace`,
  `Papers.«arxiv-2101.03314».aemeasurable_matrix_inv`,
  `Papers.«arxiv-2101.03314».aemeasurable_pinv_of_mulVec_injective`, and
  `Papers.«arxiv-2101.03314».expected_add_mulVec_whiteNoise_norm_sq`: supporting Moore–Penrose
  pseudoinverse, trace-norm, Borel measurability, and Fubini white-noise lemmas.

## Source correspondence

* Section IV (`IRS_chaEst9_2.tex`, lines 834–836, `arXiv:2101.03314v1`): `IsWhiteNoiseVec`,
  `IsWhiteNoiseMatrix`, `HasIsoMatrixCov`, `isWhiteNoiseVec_awgnMeasure`,
  `isWhiteNoiseVec_pi_awgnMeasure`, `isWhiteNoiseMatrix_pi_awgnMeasure`,
  `hasIsoMatrixCov_rayleighCascaded`, `expected_conjTranspose_mul_of_hasIsoMatrixCov`,
  `expected_mul_conjTranspose_of_hasIsoMatrixCov`.
* Section IV-A (`\eqref{A-8}`, `\eqref{E21}`, lines 837–875): `phaseIErrorMat`,
  `phaseICompositeChannel_sub_phaseIEstimator`, `phaseIErrorMat_entry_cov`,
  `phaseIErrorMat_expected_mul_conjTranspose`, `phaseIDirectError_expected_norm_sq`,
  `phaseIReflectedError_expected_frobenius_sq`, `phaseIReflectedError_expected_gram`.
* Appendix B (`IRS_chaEst9_2.tex`, line 1868): `expected_H1Hat_gram_eq`.

## Formalization notes

1. **Sign in Phase I CSI error matrix (`arXiv:2101.03314v1`, Section IV-A, `\eqref{A-8}`,
   line 858)**: Equation `\eqref{eq86}` (line 849) gives
   $\hat{\mathbf{X}}^{\mathrm{I}} = \mathbf{X}^{\mathrm{I}} +
   \frac{\mathbf{N}^{\mathrm{I}}(\mathbf{V}^{\mathrm{I}})^H}{\sqrt{p}(N+1)}$, so
   $\Delta\mathbf{X}^{\mathrm{I}} \triangleq \mathbf{X}^{\mathrm{I}} -
   \hat{\mathbf{X}}^{\mathrm{I}} =
   -\frac{\mathbf{N}^{\mathrm{I}}(\mathbf{V}^{\mathrm{I}})^H}{\sqrt{p}(N+1)}$
   (`phaseICompositeChannel_sub_phaseIEstimator`), whereas `\eqref{A-8}` omits the minus sign
   (`phaseICompositeChannel_sub_phaseIEstimator_ne_pos`). Because all MSE expressions are
   quadratic in $\Delta\mathbf{X}^{\mathrm{I}}$, `\eqref{E21}` and subsequent results are
   unaffected.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix ENNReal

namespace Papers.arxiv_2101_03314

/-! ### Second-Order Moment Predicates and Gaussian Instantiations -/

section SecondOrderMoments

private lemma integrable_finset_sum_aux {Ω α E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset α) {f : α → Ω → E}
    (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ x ∈ insert a s, f x ω) = fun ω ↦ f a ω + ∑ x ∈ s, f x ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Zero-mean white-noise predicate on a complex random vector `v : Ω → ι → ℂ` with per-entry
variance `σSq`. -/
def IsWhiteNoiseVec {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (P : Measure Ω)
    (v : Ω → ι → ℂ) (σSq : ℝ) : Prop :=
  (∀ i, Integrable (fun ω ↦ v ω i) P) ∧
  (∀ i, ∫ ω, v ω i ∂P = 0) ∧
  (∀ i j, Integrable (fun ω ↦ v ω i * star (v ω j)) P) ∧
  (∀ i j, ∫ ω, v ω i * star (v ω j) ∂P = if i = j then (σSq : ℂ) else 0)

/-- Definitional unfolding of `IsWhiteNoiseVec`. -/
theorem isWhiteNoiseVec_def {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (P : Measure Ω)
    (v : Ω → ι → ℂ) (σSq : ℝ) :
    IsWhiteNoiseVec P v σSq ↔
      (∀ i, Integrable (fun ω ↦ v ω i) P) ∧
      (∀ i, ∫ ω, v ω i ∂P = 0) ∧
      (∀ i j, Integrable (fun ω ↦ v ω i * star (v ω j)) P) ∧
      (∀ i j, ∫ ω, v ω i * star (v ω j) ∂P = if i = j then (σSq : ℂ) else 0) :=
  Iff.rfl

/-- Characterization of `IsWhiteNoiseVec`. -/
@[simp, grind =]
theorem isWhiteNoiseVec_iff {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (P : Measure Ω)
    (v : Ω → ι → ℂ) (σSq : ℝ) :
    IsWhiteNoiseVec P v σSq ↔
      (∀ i, Integrable (fun ω ↦ v ω i) P) ∧
      (∀ i, ∫ ω, v ω i ∂P = 0) ∧
      (∀ i j, Integrable (fun ω ↦ v ω i * star (v ω j)) P) ∧
      (∀ i j, ∫ ω, v ω i * star (v ω j) ∂P = if i = j then (σSq : ℂ) else 0) :=
  Iff.rfl

/-- Entrywise integrability from `IsWhiteNoiseVec`. -/
theorem IsWhiteNoiseVec.integrable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {v : Ω → ι → ℂ} {σSq : ℝ} (hv : IsWhiteNoiseVec P v σSq) (i : ι) :
    Integrable (fun ω ↦ v ω i) P :=
  hv.1 i

/-- Entrywise zero mean from `IsWhiteNoiseVec`. -/
theorem IsWhiteNoiseVec.integral_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {v : Ω → ι → ℂ} {σSq : ℝ} (hv : IsWhiteNoiseVec P v σSq) (i : ι) :
    ∫ ω, v ω i ∂P = 0 :=
  hv.2.1 i

/-- Cross-product integrability from `IsWhiteNoiseVec`. -/
theorem IsWhiteNoiseVec.integrable_mul_star {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {v : Ω → ι → ℂ} {σSq : ℝ} (hv : IsWhiteNoiseVec P v σSq) (i j : ι) :
    Integrable (fun ω ↦ v ω i * star (v ω j)) P :=
  hv.2.2.1 i j

/-- Cross-moment evaluation from `IsWhiteNoiseVec`. -/
theorem IsWhiteNoiseVec.integral_mul_star {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} {v : Ω → ι → ℂ} {σSq : ℝ} (hv : IsWhiteNoiseVec P v σSq) (i j : ι) :
    ∫ ω, v ω i * star (v ω j) ∂P = if i = j then (σSq : ℂ) else 0 :=
  hv.2.2.2 i j

/-- Bilinear expectation of deterministic linear combinations of a white-noise vector. -/
theorem IsWhiteNoiseVec.integral_sum_mul_star_sum {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [Fintype ι] {P : Measure Ω} {v : Ω → ι → ℂ} {σSq : ℝ}
    (hv : IsWhiteNoiseVec P v σSq) (a b : ι → ℂ) :
    ∫ ω, (∑ i, a i * v ω i) * star (∑ j, b j * v ω j) ∂P =
      (σSq : ℂ) * ∑ i, a i * star (b i) := by
  have hint : ∀ i ∈ (Finset.univ : Finset ι), ∀ j ∈ (Finset.univ : Finset ι),
      Integrable (fun ω ↦ (a i * star (b j)) * (v ω i * star (v ω j))) P :=
    fun i _ j _ ↦ (hv.integrable_mul_star i j).const_mul (a i * star (b j))
  have hexp : ∀ ω, (∑ i, a i * v ω i) * star (∑ j, b j * v ω j) =
      ∑ i, ∑ j, (a i * star (b j)) * (v ω i * star (v ω j)) := by
    intro ω
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul]
    ring
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun i hi ↦ integrable_finset_sum_aux Finset.univ (hint i hi))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ (hint i hi)]
  simp_rw [MeasureTheory.integral_const_mul, hv.integral_mul_star]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    simp [hji.symm]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- Zero-mean white-noise predicate on a complex random matrix
`N_mat : Ω → Matrix (Fin m) (Fin n) ℂ` with i.i.d. entry variance `σSq`. -/
def IsWhiteNoiseMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m n : ℕ}
    (N_mat : Ω → Matrix (Fin m) (Fin n) ℂ) (σSq : ℝ) : Prop :=
  (∀ i j, Integrable (fun ω ↦ N_mat ω i j) P) ∧
  (∀ i j, ∫ ω, N_mat ω i j ∂P = 0) ∧
  (∀ i₁ j₁ i₂ j₂, Integrable (fun ω ↦ N_mat ω i₁ j₁ * star (N_mat ω i₂ j₂)) P) ∧
  (∀ i₁ j₁ i₂ j₂, ∫ ω, N_mat ω i₁ j₁ * star (N_mat ω i₂ j₂) ∂P =
    if i₁ = i₂ ∧ j₁ = j₂ then (σSq : ℂ) else 0)

/-- Definitional unfolding of `IsWhiteNoiseMatrix`. -/
theorem isWhiteNoiseMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m n : ℕ}
    (N_mat : Ω → Matrix (Fin m) (Fin n) ℂ) (σSq : ℝ) :
    IsWhiteNoiseMatrix P N_mat σSq ↔
      (∀ i j, Integrable (fun ω ↦ N_mat ω i j) P) ∧
      (∀ i j, ∫ ω, N_mat ω i j ∂P = 0) ∧
      (∀ i₁ j₁ i₂ j₂, Integrable (fun ω ↦ N_mat ω i₁ j₁ * star (N_mat ω i₂ j₂)) P) ∧
      (∀ i₁ j₁ i₂ j₂, ∫ ω, N_mat ω i₁ j₁ * star (N_mat ω i₂ j₂) ∂P =
        if i₁ = i₂ ∧ j₁ = j₂ then (σSq : ℂ) else 0) :=
  Iff.rfl

/-- Characterization of `IsWhiteNoiseMatrix`. -/
@[simp, grind =]
theorem isWhiteNoiseMatrix_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m n : ℕ}
    (N_mat : Ω → Matrix (Fin m) (Fin n) ℂ) (σSq : ℝ) :
    IsWhiteNoiseMatrix P N_mat σSq ↔
      (∀ i j, Integrable (fun ω ↦ N_mat ω i j) P) ∧
      (∀ i j, ∫ ω, N_mat ω i j ∂P = 0) ∧
      (∀ i₁ j₁ i₂ j₂, Integrable (fun ω ↦ N_mat ω i₁ j₁ * star (N_mat ω i₂ j₂)) P) ∧
      (∀ i₁ j₁ i₂ j₂, ∫ ω, N_mat ω i₁ j₁ * star (N_mat ω i₂ j₂) ∂P =
        if i₁ = i₂ ∧ j₁ = j₂ then (σSq : ℂ) else 0) :=
  Iff.rfl

/-- Entrywise integrability from `IsWhiteNoiseMatrix`. -/
theorem IsWhiteNoiseMatrix.integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {N_mat : Ω → Matrix (Fin m) (Fin n) ℂ} {σSq : ℝ}
    (hN : IsWhiteNoiseMatrix P N_mat σSq) (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ N_mat ω i j) P :=
  hN.1 i j

/-- Entrywise zero mean from `IsWhiteNoiseMatrix`. -/
theorem IsWhiteNoiseMatrix.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {N_mat : Ω → Matrix (Fin m) (Fin n) ℂ} {σSq : ℝ}
    (hN : IsWhiteNoiseMatrix P N_mat σSq) (i : Fin m) (j : Fin n) :
    ∫ ω, N_mat ω i j ∂P = 0 :=
  hN.2.1 i j

/-- Cross-product integrability from `IsWhiteNoiseMatrix`. -/
theorem IsWhiteNoiseMatrix.integrable_mul_star {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {N_mat : Ω → Matrix (Fin m) (Fin n) ℂ} {σSq : ℝ}
    (hN : IsWhiteNoiseMatrix P N_mat σSq) (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m) (j₂ : Fin n) :
    Integrable (fun ω ↦ N_mat ω i₁ j₁ * star (N_mat ω i₂ j₂)) P :=
  hN.2.2.1 i₁ j₁ i₂ j₂

/-- Cross-moment evaluation from `IsWhiteNoiseMatrix`. -/
theorem IsWhiteNoiseMatrix.integral_mul_star {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {N_mat : Ω → Matrix (Fin m) (Fin n) ℂ} {σSq : ℝ}
    (hN : IsWhiteNoiseMatrix P N_mat σSq) (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m) (j₂ : Fin n) :
    ∫ ω, N_mat ω i₁ j₁ * star (N_mat ω i₂ j₂) ∂P =
      if i₁ = i₂ ∧ j₁ = j₂ then (σSq : ℂ) else 0 :=
  hN.2.2.2 i₁ j₁ i₂ j₂

/-- Reindexing a white-noise matrix as a white-noise vector on `(Fin m × Fin n)`. -/
theorem IsWhiteNoiseMatrix.isWhiteNoiseVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {N_mat : Ω → Matrix (Fin m) (Fin n) ℂ} {σSq : ℝ}
    (hN : IsWhiteNoiseMatrix P N_mat σSq) :
    IsWhiteNoiseVec P (fun ω (ij : Fin m × Fin n) ↦ N_mat ω ij.1 ij.2) σSq :=
  ⟨fun ij ↦ hN.integrable ij.1 ij.2,
   fun ij ↦ hN.integral_eq_zero ij.1 ij.2,
   fun ij₁ ij₂ ↦ hN.integrable_mul_star ij₁.1 ij₁.2 ij₂.1 ij₂.2,
   fun ij₁ ij₂ ↦ by
     rw [hN.integral_mul_star]
     by_cases h : ij₁ = ij₂
     · subst h; simp
     · have hne : ¬ (ij₁.1 = ij₂.1 ∧ ij₁.2 = ij₂.2) := fun ⟨h1, h2⟩ ↦ h (Prod.ext h1 h2)
       simp [h, hne]⟩

/-- Isotropic second-order matrix covariance predicate: entries of `H` are integrable and satisfy
`E[H_{m₁, n₁} * conj(H_{m₂, n₂})] = v * δ_{m₁, m₂} * δ_{n₁, n₂}`. -/
def HasIsoMatrixCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M N : ℕ}
    (H : Ω → Matrix (Fin M) (Fin N) ℂ) (v : ℝ) : Prop :=
  (∀ m n, Integrable (fun ω ↦ H ω m n) P) ∧
  (∀ m₁ n₁ m₂ n₂, Integrable (fun ω ↦ H ω m₁ n₁ * star (H ω m₂ n₂)) P) ∧
  (∀ m₁ n₁ m₂ n₂, ∫ ω, H ω m₁ n₁ * star (H ω m₂ n₂) ∂P =
    if m₁ = m₂ ∧ n₁ = n₂ then (v : ℂ) else 0)

/-- Definitional unfolding of `HasIsoMatrixCov`. -/
theorem hasIsoMatrixCov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M N : ℕ}
    (H : Ω → Matrix (Fin M) (Fin N) ℂ) (v : ℝ) :
    HasIsoMatrixCov P H v ↔
      (∀ m n, Integrable (fun ω ↦ H ω m n) P) ∧
      (∀ m₁ n₁ m₂ n₂, Integrable (fun ω ↦ H ω m₁ n₁ * star (H ω m₂ n₂)) P) ∧
      (∀ m₁ n₁ m₂ n₂, ∫ ω, H ω m₁ n₁ * star (H ω m₂ n₂) ∂P =
        if m₁ = m₂ ∧ n₁ = n₂ then (v : ℂ) else 0) :=
  Iff.rfl

/-- Characterization of `HasIsoMatrixCov`. -/
@[simp, grind =]
theorem hasIsoMatrixCov_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {M N : ℕ}
    (H : Ω → Matrix (Fin M) (Fin N) ℂ) (v : ℝ) :
    HasIsoMatrixCov P H v ↔
      (∀ m n, Integrable (fun ω ↦ H ω m n) P) ∧
      (∀ m₁ n₁ m₂ n₂, Integrable (fun ω ↦ H ω m₁ n₁ * star (H ω m₂ n₂)) P) ∧
      (∀ m₁ n₁ m₂ n₂, ∫ ω, H ω m₁ n₁ * star (H ω m₂ n₂) ∂P =
        if m₁ = m₂ ∧ n₁ = n₂ then (v : ℂ) else 0) :=
  Iff.rfl

/-- Concrete instantiation of `IsWhiteNoiseVec` on the proper complex AWGN law `awgnMeasure m σSq`
for `0 ≤ σSq`. -/
theorem isWhiteNoiseVec_awgnMeasure (m : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    IsWhiteNoiseVec (awgnMeasure m σSq) id σSq := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [awgnMeasure_def]
    exact memLp_one_iff_integrable.mp
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        0 (properComplexIsoCov m σSq) i 1 ENNReal.one_ne_top)
  · intro i
    have hint : Integrable (id : (Fin m → ℂ) → (Fin m → ℂ)) (awgnMeasure m σSq) := by
      rw [awgnMeasure_def]
      exact integrable_pi_iff.mpr fun j ↦ memLp_one_iff_integrable.mp
        (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
          0 (properComplexIsoCov m σSq) j 1 ENNReal.one_ne_top)
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℂ) i).integral_comp_comm hint
    rw [awgnMeasure_def] at hproj ⊢
    simpa [TauCeti.Probability.integral_id_properComplexGaussianMeasure] using hproj
  · intro i j
    rw [awgnMeasure_def]
    simpa using TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin m → ℂ) (properComplexIsoCov m σSq) i j
  · intro i j
    exact integral_mul_conj_awgnMeasure m hσ i j

/-- Concrete instantiation of `IsWhiteNoiseVec` on an arbitrary finite product of `awgnMeasure`
laws `Measure.pi (fun _ : ι ↦ awgnMeasure m σSq)` for `0 ≤ σSq`. -/
theorem isWhiteNoiseVec_pi_awgnMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    IsWhiteNoiseVec (Measure.pi fun _ : ι ↦ awgnMeasure m σSq)
      (fun ω (im : ι × Fin m) ↦ ω im.1 im.2) σSq := by
  have hw := isWhiteNoiseVec_awgnMeasure m hσ
  have hw1 : ∀ k : Fin m, Integrable (fun z : Fin m → ℂ ↦ z k) (awgnMeasure m σSq) :=
    fun k ↦ hw.integrable k
  have hw0 : ∀ k : Fin m, ∫ z : Fin m → ℂ, z k ∂awgnMeasure m σSq = 0 :=
    fun k ↦ hw.integral_eq_zero k
  have hw2 : ∀ k₁ k₂ : Fin m,
      Integrable (fun z : Fin m → ℂ ↦ z k₁ * star (z k₂)) (awgnMeasure m σSq) :=
    fun k₁ k₂ ↦ hw.integrable_mul_star k₁ k₂
  let μ : ι → Measure (Fin m → ℂ) := fun _ ↦ awgnMeasure m σSq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨i, k⟩
    exact MeasureTheory.integrable_comp_eval (μ := μ) (hw1 k)
  · rintro ⟨i, k⟩
    exact (MeasureTheory.integral_comp_eval (μ := μ) (hw1 k).1).trans (hw0 k)
  · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      exact MeasureTheory.integrable_comp_eval (μ := μ) (hw2 k₁ k₂)
    · let f : ι → (Fin m → ℂ) → ℂ := fun i z ↦
        if i = i₁ then z k₁ else if i = i₂ then star (z k₂) else 1
      have hf : ∀ i, Integrable (f i) (awgnMeasure m σSq) := by
        intro i
        dsimp only [f]
        split_ifs
        · exact hw1 k₁
        · exact ⟨continuous_star.comp_aestronglyMeasurable (hw1 k₂).1,
            by simpa [HasFiniteIntegral] using (hw1 k₂).2⟩
        · exact integrable_const (1 : ℂ)
      have hprod : ∀ ω : ι → Fin m → ℂ,
          ω i₁ k₁ * star (ω i₂ k₂) = ∏ i : ι, f i (ω i) := by
        intro ω
        rw [Finset.prod_eq_mul i₁ i₂ hi
          (fun i _ ⟨hi1, hi2⟩ ↦ by simp [f, hi1, hi2])
          (fun h ↦ absurd (Finset.mem_univ i₁) h)
          (fun h ↦ absurd (Finset.mem_univ i₂) h)]
        simp [f, Ne.symm hi]
      simp_rw [hprod]
      exact MeasureTheory.Integrable.fintype_prod hf
  · rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    by_cases hi : i₁ = i₂
    · subst hi
      dsimp only
      rw [MeasureTheory.integral_comp_eval (μ := μ) (hw2 k₁ k₂).1]
      dsimp only [μ]
      rw [integral_mul_conj_awgnMeasure m hσ k₁ k₂]
      simp
    · let f : ι → (Fin m → ℂ) → ℂ := fun i z ↦
        if i = i₁ then z k₁ else if i = i₂ then star (z k₂) else 1
      have hprod : ∀ ω : ι → Fin m → ℂ,
          ω i₁ k₁ * star (ω i₂ k₂) = ∏ i : ι, f i (ω i) := by
        intro ω
        rw [Finset.prod_eq_mul i₁ i₂ hi
          (fun i _ ⟨hi1, hi2⟩ ↦ by simp [f, hi1, hi2])
          (fun h ↦ absurd (Finset.mem_univ i₁) h)
          (fun h ↦ absurd (Finset.mem_univ i₂) h)]
        simp [f, Ne.symm hi]
      simp_rw [hprod]
      rw [MeasureTheory.integral_fintype_prod_eq_prod f]
      have hzero : ∫ z, f i₁ z ∂awgnMeasure m σSq = 0 := by
        simpa [f] using hw0 k₁
      rw [Finset.prod_eq_zero (Finset.mem_univ i₁) hzero]
      simp [hi]

/-- Concrete instantiation of `IsWhiteNoiseMatrix` on the product measure
`Measure.pi (fun _ : Fin n ↦ awgnMeasure m σSq)` for `0 ≤ σSq`. -/
theorem isWhiteNoiseMatrix_pi_awgnMeasure (m n : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    IsWhiteNoiseMatrix (Measure.pi fun _ : Fin n ↦ awgnMeasure m σSq)
      (fun ω ↦ Matrix.of fun i j ↦ ω j i) σSq := by
  have hv := isWhiteNoiseVec_pi_awgnMeasure (ι := Fin n) m hσ
  refine ⟨fun i j ↦ hv.integrable (j, i), fun i j ↦ hv.integral_eq_zero (j, i),
    fun i₁ j₁ i₂ j₂ ↦ hv.integrable_mul_star (j₁, i₁) (j₂, i₂),
    fun i₁ j₁ i₂ j₂ ↦ ?_⟩
  simpa [Matrix.of_apply, and_comm] using hv.integral_mul_star (j₁, i₁) (j₂, i₂)

/-- Concrete instantiation of `HasIsoMatrixCov` on the independent Rayleigh product space
`(Measure.pi (fun _ : Fin N ↦ rayleighVecMeasure M lIB)).prod (rayleighVecMeasure N lUI1)`
for `cascadedReflectedChannel`. -/
theorem hasIsoMatrixCov_rayleighCascaded (M N : ℕ) {lIB lUI1 : ℝ}
    (hlIB : 0 ≤ lIB) (hlUI1 : 0 ≤ lUI1) :
    HasIsoMatrixCov
      ((Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB).prod (rayleighVecMeasure N lUI1))
      (fun ω ↦ cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1 n m) ω.2)
      (lUI1 * lIB) := by
  let P_G := Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB
  let P_r := rayleighVecMeasure N lUI1
  have hG : IsWhiteNoiseVec P_G (fun x (nm : Fin N × Fin M) ↦ x nm.1 nm.2) lIB := by
    simpa [P_G, rayleighVecMeasure_def, awgnMeasure_def] using
      isWhiteNoiseVec_pi_awgnMeasure (ι := Fin N) M hlIB
  have hr : IsWhiteNoiseVec P_r id lUI1 := by
    simpa [P_r, rayleighVecMeasure_def, awgnMeasure_def] using
      isWhiteNoiseVec_awgnMeasure N hlUI1
  refine ⟨?_, ?_, ?_⟩
  · intro m n
    simp only [cascadedReflectedChannel_apply, Matrix.of_apply]
    exact (hG.integrable (n, m)).mul_prod (hr.integrable n)
  · intro m₁ n₁ m₂ n₂
    have heq : (fun ω : (Fin N → Fin M → ℂ) × (Fin N → ℂ) ↦
        cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1 n m) ω.2 m₁ n₁ *
          star (cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1 n m) ω.2 m₂ n₂)) =
        fun ω ↦ (ω.1 n₁ m₁ * star (ω.1 n₂ m₂)) * (ω.2 n₁ * star (ω.2 n₂)) := by
      ext ω
      simp only [cascadedReflectedChannel_apply, Matrix.of_apply, star_mul]
      ring
    rw [heq]
    exact (hG.integrable_mul_star (n₁, m₁) (n₂, m₂)).mul_prod (hr.integrable_mul_star n₁ n₂)
  · intro m₁ n₁ m₂ n₂
    have heq : (fun ω : (Fin N → Fin M → ℂ) × (Fin N → ℂ) ↦
        cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1 n m) ω.2 m₁ n₁ *
          star (cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1 n m) ω.2 m₂ n₂)) =
        fun ω ↦ (ω.1 n₁ m₁ * star (ω.1 n₂ m₂)) * (ω.2 n₁ * star (ω.2 n₂)) := by
      ext ω
      simp only [cascadedReflectedChannel_apply, Matrix.of_apply, star_mul]
      ring
    rw [heq, MeasureTheory.integral_prod_mul
      (fun x : Fin N → Fin M → ℂ ↦ x n₁ m₁ * star (x n₂ m₂))
      (fun y : Fin N → ℂ ↦ y n₁ * star (y n₂)),
      hG.integral_mul_star (n₁, m₁) (n₂, m₂),
      integral_mul_conj_rayleighVecMeasure N hlUI1 n₁ n₂]
    by_cases hn : n₁ = n₂
    · subst hn
      by_cases hm : m₁ = m₂
      · subst hm
        simp [mul_comm]
      · simp [hm]
    · simp [hn]

/-- Expected Gram matrix `E[H^H * H] = (M * v) • I_N` under `HasIsoMatrixCov P H v`. -/
theorem expected_conjTranspose_mul_of_hasIsoMatrixCov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} {H : Ω → Matrix (Fin M) (Fin N) ℂ} {v : ℝ}
    (hH : HasIsoMatrixCov P H v) :
    Matrix.of (fun n₁ n₂ ↦ ∫ ω, ((H ω)ᴴ * H ω) n₁ n₂ ∂P) =
      (((M : ℝ) * v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext n₁ n₂
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hcomm : ∀ ω, (∑ m : Fin M, star (H ω m n₁) * H ω m n₂) =
      ∑ m : Fin M, H ω m n₂ * star (H ω m n₁) :=
    fun ω ↦ Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  simp_rw [hcomm]
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun m _ ↦ hH.2.1 m n₂ m n₁)]
  simp_rw [hH.2.2]
  by_cases hn : n₁ = n₂
  · subst hn
    simp [mul_comm]
  · simp [hn, Ne.symm hn]

/-- Expected outer-product matrix `E[H * H^H] = (N * v) • I_M` under `HasIsoMatrixCov P H v`. -/
theorem expected_mul_conjTranspose_of_hasIsoMatrixCov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} {H : Ω → Matrix (Fin M) (Fin N) ℂ} {v : ℝ}
    (hH : HasIsoMatrixCov P H v) :
    Matrix.of (fun m₁ m₂ ↦ ∫ ω, (H ω * (H ω)ᴴ) m₁ m₂ ∂P) =
      (((N : ℝ) * v : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  ext m₁ m₂
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun n _ ↦ hH.2.1 m₁ n m₂ n)]
  simp_rw [hH.2.2]
  by_cases hm : m₁ = m₂
  · subst hm
    simp [mul_comm]
  · simp [hm]

end SecondOrderMoments

/-! ### Phase I Exact MSE Analysis -/

section PhaseIMSE

/-- Phase I composite channel estimation error matrix
$\Delta\mathbf{X}^{\mathrm{I}} \triangleq \mathbf{X}^{\mathrm{I}} - \hat{\mathbf{X}}^{\mathrm{I}}
= -\frac{\mathbf{N}^{\mathrm{I}}(\mathbf{V}^{\mathrm{I}})^H}{\sqrt{p}(N+1)}$. -/
def phaseIErrorMat {M N : ℕ} (p : ℝ) (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    Matrix (Fin M) (Fin (N + 1)) ℂ :=
  -(((Real.sqrt p : ℂ) * ((N + 1 : ℕ) : ℂ))⁻¹) • (N_mat * (phaseIDFTMatrix N)ᴴ)

/-- Definitional unfolding of `phaseIErrorMat`. -/
theorem phaseIErrorMat_def {M N : ℕ} (p : ℝ) (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    phaseIErrorMat p N_mat =
      -(((Real.sqrt p : ℂ) * ((N + 1 : ℕ) : ℂ))⁻¹) • (N_mat * (phaseIDFTMatrix N)ᴴ) :=
  rfl

/-- Entrywise expansion of `phaseIErrorMat`. -/
@[simp, grind =]
theorem phaseIErrorMat_apply {M N : ℕ} (p : ℝ) (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ)
    (m : Fin M) (j : Fin (N + 1)) :
    phaseIErrorMat p N_mat m j =
      -(((Real.sqrt p : ℂ) * ((N + 1 : ℕ) : ℂ))⁻¹) *
        ∑ i : Fin (N + 1), N_mat m i * star (phaseIDFTMatrix N j i) := by
  simp [phaseIErrorMat, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Phase I direct-channel estimation error $\Delta\mathbf{h}_{d,1} \triangleq \mathbf{h}_{d,1} -
\hat{\mathbf{h}}_{d,1} \in \mathbb{C}^M$. -/
def phaseIDirectError {M N : ℕ} (p : ℝ) (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) : Fin M → ℂ :=
  (phaseIErrorMat p N_mat).col 0

/-- Definitional unfolding of `phaseIDirectError`. -/
theorem phaseIDirectError_def {M N : ℕ} (p : ℝ) (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    phaseIDirectError p N_mat = (phaseIErrorMat p N_mat).col 0 :=
  rfl

/-- Entrywise evaluation of `phaseIDirectError`. -/
@[simp, grind =]
theorem phaseIDirectError_apply {M N : ℕ} (p : ℝ) (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ)
    (m : Fin M) :
    phaseIDirectError p N_mat m = phaseIErrorMat p N_mat m 0 :=
  rfl

/-- Phase I reflected-channel estimation error $\Delta\mathbf{H}_1 \triangleq \mathbf{H}_1 -
\hat{\mathbf{H}}_1 \in \mathbb{C}^{M \times N}$. -/
def phaseIReflectedError {M N : ℕ} (p : ℝ) (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ phaseIErrorMat p N_mat m n.succ

/-- Definitional unfolding of `phaseIReflectedError`. -/
theorem phaseIReflectedError_def {M N : ℕ} (p : ℝ) (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    phaseIReflectedError p N_mat = Matrix.of fun m n ↦ phaseIErrorMat p N_mat m n.succ :=
  rfl

/-- Entrywise evaluation of `phaseIReflectedError`. -/
@[simp, grind =]
theorem phaseIReflectedError_apply {M N : ℕ} (p : ℝ) (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ)
    (m : Fin M) (n : Fin N) :
    phaseIReflectedError p N_mat m n = phaseIErrorMat p N_mat m n.succ :=
  rfl

/-- Exact Phase I composite estimation error identity:
$\mathbf{X}^{\mathrm{I}} - \hat{\mathbf{X}}^{\mathrm{I}} = \Delta\mathbf{X}^{\mathrm{I}}$. -/
theorem phaseICompositeChannel_sub_phaseIEstimator {K M N : ℕ} [NeZero K]
    (h_d : Fin K → Fin M → ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    {p : ℝ} (hp : 0 < p) (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    phaseICompositeChannel (h_d 0) (H 0) -
      phaseIEstimator p (phaseIReceivedMatrix h_d H p N_mat) =
      phaseIErrorMat p N_mat := by
  rw [phaseIEstimator_eq_add_noise h_d H hp N_mat, sub_add_cancel_left, phaseIErrorMat,
    neg_smul]

/-- Phase I reflected-channel estimate decomposition $\hat{\mathbf{H}}_1 = \mathbf{H}_1 -
\Delta\mathbf{H}_1$. -/
theorem phaseIReflectedEst_eq_sub_error {K M N : ℕ} [NeZero K]
    (h_d : Fin K → Fin M → ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    {p : ℝ} (hp : 0 < p) (N_mat : Matrix (Fin M) (Fin (N + 1)) ℂ) :
    phaseIReflectedEst p (phaseIReceivedMatrix h_d H p N_mat) =
      H 0 - phaseIReflectedError p N_mat := by
  ext m n
  have hsub := congrFun (congrFun
    (phaseICompositeChannel_sub_phaseIEstimator h_d H hp N_mat) m) n.succ
  have hrefl : phaseIReflectedEst p (phaseIReceivedMatrix h_d H p N_mat) m n =
      phaseIEstimator p (phaseIReceivedMatrix h_d H p N_mat) m n.succ := rfl
  rw [hrefl]
  simp only [Matrix.sub_apply, phaseICompositeChannel_apply_succ,
    phaseIReflectedError_apply] at hsub ⊢
  linear_combination -hsub

/-- Concrete multiuser IRS sign witness for the Phase I CSI error matrix: at
$K = 2, M = 2, N = 2, p = 1$, nonzero channels, and all-one noise matrix $\mathbf{N}^{\mathrm{I}}$,
$\mathbf{X}^{\mathrm{I}} - \hat{\mathbf{X}}^{\mathrm{I}} \neq
\frac{\mathbf{N}^{\mathrm{I}}(\mathbf{V}^{\mathrm{I}})^H}{\sqrt{p}(N+1)}$ (`(0, 0)` entry is `-1`
rather than `+1`). -/
theorem phaseICompositeChannel_sub_phaseIEstimator_ne_pos :
    let h_d : Fin 2 → Fin 2 → ℂ := fun _ _ ↦ 1
    let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let N_mat : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of fun _ _ ↦ 1
    phaseICompositeChannel (h_d 0) (H 0) -
      phaseIEstimator 1 (phaseIReceivedMatrix h_d H 1 N_mat) ≠
      (((Real.sqrt 1 : ℂ) * ((2 + 1 : ℕ) : ℂ))⁻¹) • (N_mat * (phaseIDFTMatrix 2)ᴴ) := by
  intro h_d H N_mat hEq
  rw [phaseICompositeChannel_sub_phaseIEstimator h_d H zero_lt_one N_mat, phaseIErrorMat] at hEq
  have h00 := congrFun (congrFun hEq 0) 0
  have hdft0 : ∀ j : Fin 3, phaseIDFTMatrix 2 0 j = 1 := by
    intro j
    rw [phaseIDFTMatrix_def, dftMatrixUnnorm_apply]
    simp
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hdft0, star_one, mul_one, N_mat, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at h00
  norm_num at h00

/-- Under white-noise `N_mat` with entry variance `σSq`, the Phase I error matrix
`phaseIErrorMat p N_mat` is itself a zero-mean white-noise matrix with entry variance
`σSq / (p * (N + 1))`. -/
theorem phaseIErrorMat_isWhiteNoiseMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} {N_mat : Ω → Matrix (Fin M) (Fin (N + 1)) ℂ}
    {p σSq : ℝ} (hp : 0 < p) (hN : IsWhiteNoiseMatrix P N_mat σSq) :
    IsWhiteNoiseMatrix P (fun ω ↦ phaseIErrorMat p (N_mat ω)) (σSq / (p * ((N : ℝ) + 1))) := by
  let c : ℂ := -(((Real.sqrt p : ℂ) * ((N + 1 : ℕ) : ℂ))⁻¹)
  let a : Fin M → Fin (N + 1) → (Fin M × Fin (N + 1)) → ℂ :=
    fun m j ij ↦ if ij.1 = m then c * star (phaseIDFTMatrix N j ij.2) else 0
  have hv := hN.isWhiteNoiseVec
  have hlin : ∀ ω m j, phaseIErrorMat p (N_mat ω) m j =
      ∑ ij : Fin M × Fin (N + 1), a m j ij * N_mat ω ij.1 ij.2 := by
    intro ω m j
    rw [phaseIErrorMat_apply, Fintype.sum_prod_type, Finset.sum_eq_single m]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [a, ↓reduceIte, c]
      ring
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [a, hm']
    · intro hmem
      exact absurd (Finset.mem_univ m) hmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m j
    simp_rw [hlin]
    exact integrable_finset_sum_aux Finset.univ
      fun ij _ ↦ (hv.integrable ij).const_mul (a m j ij)
  · intro m j
    simp_rw [hlin]
    rw [MeasureTheory.integral_finsetSum Finset.univ
      fun ij _ ↦ (hv.integrable ij).const_mul (a m j ij)]
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, hv.integral_eq_zero ij, mul_zero]
  · intro m₁ j₁ m₂ j₂
    simp_rw [hlin]
    have hexp : ∀ ω,
        (∑ ij₁ : Fin M × Fin (N + 1), a m₁ j₁ ij₁ * N_mat ω ij₁.1 ij₁.2) *
          star (∑ ij₂ : Fin M × Fin (N + 1), a m₂ j₂ ij₂ * N_mat ω ij₂.1 ij₂.2) =
        ∑ ij₁ : Fin M × Fin (N + 1), ∑ ij₂ : Fin M × Fin (N + 1),
          (a m₁ j₁ ij₁ * star (a m₂ j₂ ij₂)) *
            (N_mat ω ij₁.1 ij₁.2 * star (N_mat ω ij₂.1 ij₂.2)) := by
      intro ω
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij₂ _ ↦ ?_
      rw [star_mul]
      ring
    simp_rw [hexp]
    refine integrable_finset_sum_aux Finset.univ fun ij₁ _ ↦ ?_
    exact integrable_finset_sum_aux Finset.univ fun ij₂ _ ↦
      (hv.integrable_mul_star ij₁ ij₂).const_mul (a m₁ j₁ ij₁ * star (a m₂ j₂ ij₂))
  · intro m₁ j₁ m₂ j₂
    simp_rw [hlin]
    rw [hv.integral_sum_mul_star_sum (a m₁ j₁) (a m₂ j₂), Fintype.sum_prod_type]
    by_cases hm : m₁ = m₂
    · subst hm
      rw [Finset.sum_eq_single m₁]
      · have hinner : (∑ i : Fin (N + 1),
            a m₁ j₁ (m₁, i) * star (a m₁ j₂ (m₁, i))) =
            (c * star c) * ∑ i : Fin (N + 1),
              star (dftMatrixUnnorm (N + 1) i j₁) * dftMatrixUnnorm (N + 1) i j₂ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsym₁ : phaseIDFTMatrix N j₁ i = dftMatrixUnnorm (N + 1) i j₁ := by
            rw [phaseIDFTMatrix_def]
            exact (congrFun (congrFun (dftMatrixUnnorm_transpose (N + 1)) j₁) i).symm
          have hsym₂ : phaseIDFTMatrix N j₂ i = dftMatrixUnnorm (N + 1) i j₂ := by
            rw [phaseIDFTMatrix_def]
            exact (congrFun (congrFun (dftMatrixUnnorm_transpose (N + 1)) j₂) i).symm
          simp only [a, ↓reduceIte, hsym₁, hsym₂, star_mul, star_star]
          ring
        rw [hinner, dftMatrixUnnorm_col_inner]
        have hcsq : c * star c = ((Real.sqrt p : ℂ) * ((N : ℂ) + 1))⁻¹ *
            ((Real.sqrt p : ℂ) * ((N : ℂ) + 1))⁻¹ := by
          dsimp only [c]
          push_cast
          simp [Complex.conj_ofReal]
        by_cases hj : j₁ = j₂
        · subst hj
          simp only [↓reduceIte, true_and]
          rw [hcsq]
          have hsqrt : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
            exact_mod_cast Real.mul_self_sqrt hp.le
          have hprod : ((Real.sqrt p : ℂ) * ((N : ℂ) + 1)) *
              ((Real.sqrt p : ℂ) * ((N : ℂ) + 1)) =
              (p : ℂ) * (((N : ℂ) + 1) * ((N : ℂ) + 1)) := by
            calc ((Real.sqrt p : ℂ) * ((N : ℂ) + 1)) *
                  ((Real.sqrt p : ℂ) * ((N : ℂ) + 1))
                = ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) *
                    (((N : ℂ) + 1) * ((N : ℂ) + 1)) := by ring
              _ = (p : ℂ) * (((N : ℂ) + 1) * ((N : ℂ) + 1)) := by rw [hsqrt]
          push_cast
          rw [← mul_inv, hprod]
          have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
          have hN0 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < N + 1).ne'
          field_simp [hp0, hN0]
        · simp [hj]
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [a, hm']
      · intro hmem
        exact absurd (Finset.mem_univ m₁) hmem
    · have hzero : (∑ m : Fin M, ∑ i : Fin (N + 1),
          a m₁ j₁ (m, i) * star (a m₂ j₂ (m, i))) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        dsimp only [a]
        split_ifs with hm1 hm2
        · exact absurd (hm1.symm.trans hm2) hm
        · simp
        · simp
        · simp
      rw [hzero]
      simp [hm]

/-- Entrywise second-order covariance of `phaseIErrorMat p N_mat`:
$\mathbb{E}[(\Delta\mathbf{X}^{\mathrm{I}})_{m_1, j_1}
\overline{(\Delta\mathbf{X}^{\mathrm{I}})_{m_2, j_2}}] =
\frac{\sigma^2}{p(N+1)} \delta_{m_1, m_2}\delta_{j_1, j_2}$. -/
theorem phaseIErrorMat_entry_cov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} {N_mat : Ω → Matrix (Fin M) (Fin (N + 1)) ℂ}
    {p σSq : ℝ} (hp : 0 < p) (hN : IsWhiteNoiseMatrix P N_mat σSq)
    (m₁ m₂ : Fin M) (j₁ j₂ : Fin (N + 1)) :
    ∫ ω, phaseIErrorMat p (N_mat ω) m₁ j₁ *
      star (phaseIErrorMat p (N_mat ω) m₂ j₂) ∂P =
      if m₁ = m₂ ∧ j₁ = j₂ then ((σSq / (p * ((N : ℝ) + 1)) : ℝ) : ℂ) else 0 :=
  (phaseIErrorMat_isWhiteNoiseMatrix hp hN).integral_mul_star m₁ j₁ m₂ j₂

/-- Expected outer product
$\mathbb{E}[\Delta\mathbf{X}^{\mathrm{I}}(\Delta\mathbf{X}^{\mathrm{I}})^H] =
\frac{\sigma^2}{p} \mathbf{I}_M$. -/
theorem phaseIErrorMat_expected_mul_conjTranspose {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} {N_mat : Ω → Matrix (Fin M) (Fin (N + 1)) ℂ}
    {p σSq : ℝ} (hp : 0 < p) (hN : IsWhiteNoiseMatrix P N_mat σSq) :
    Matrix.of (fun m₁ m₂ ↦
      ∫ ω, (phaseIErrorMat p (N_mat ω) * (phaseIErrorMat p (N_mat ω))ᴴ) m₁ m₂ ∂P) =
      ((σSq / p : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  have herr := phaseIErrorMat_isWhiteNoiseMatrix hp hN
  ext m₁ m₂
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun j _ ↦ herr.integrable_mul_star m₁ j m₂ j)]
  simp_rw [herr.integral_mul_star]
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [↓reduceIte, true_and, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hN0 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < N + 1).ne'
    have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    push_cast
    field_simp [hp0, hN0]
  · simp [hm]

/-- Exact Phase I direct-channel MSE:
$\mathbb{E}[\|\Delta\mathbf{h}_{d,1}\|^2] = \frac{M\sigma^2}{p(N+1)} =
\mathrm{mseDirect1\_2P}(M, N, p, \sigma^2)$. -/
theorem phaseIDirectError_expected_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} {N_mat : Ω → Matrix (Fin M) (Fin (N + 1)) ℂ}
    {p σSq : ℝ} (hp : 0 < p) (hN : IsWhiteNoiseMatrix P N_mat σSq) :
    ∫ ω, ∑ m : Fin M, ‖phaseIDirectError p (N_mat ω) m‖ ^ 2 ∂P =
      mseDirect1_2P M N p σSq := by
  have herr := phaseIErrorMat_isWhiteNoiseMatrix hp hN
  have hterm : ∀ m : Fin M,
      (fun ω ↦ ‖phaseIDirectError p (N_mat ω) m‖ ^ 2) =
        fun ω ↦ RCLike.re (phaseIErrorMat p (N_mat ω) m 0 *
          star (phaseIErrorMat p (N_mat ω) m 0)) := by
    intro m; ext ω
    simp only [phaseIDirectError_apply, RCLike.re_eq_complex_re, Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hint : ∀ m : Fin M, Integrable (fun ω ↦ ‖phaseIDirectError p (N_mat ω) m‖ ^ 2) P := by
    intro m
    rw [hterm m]
    exact (herr.integrable_mul_star m 0 m 0).re
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun m _ ↦ hint m)]
  have hentry : ∀ m : Fin M,
      ∫ ω, ‖phaseIDirectError p (N_mat ω) m‖ ^ 2 ∂P = σSq / (p * ((N : ℝ) + 1)) := by
    intro m
    rw [hterm m, integral_re (herr.integrable_mul_star m 0 m 0), herr.integral_mul_star m 0 m 0]
    simp only [↓reduceIte, true_and, RCLike.re_eq_complex_re]
    norm_cast
  simp_rw [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mseDirect1_2P_def]
  ring

/-- Exact Phase I reflected-channel MSE:
$\mathbb{E}[\|\Delta\mathbf{H}_1\|_F^2] = \frac{MN\sigma^2}{p(N+1)} =
\mathrm{mseReflected1\_2P}(M, N, p, \sigma^2)$. -/
theorem phaseIReflectedError_expected_frobenius_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} {N_mat : Ω → Matrix (Fin M) (Fin (N + 1)) ℂ}
    {p σSq : ℝ} (hp : 0 < p) (hN : IsWhiteNoiseMatrix P N_mat σSq) :
    ∫ ω, frobeniusSqNorm (phaseIReflectedError p (N_mat ω)) ∂P =
      mseReflected1_2P M N p σSq := by
  have herr := phaseIErrorMat_isWhiteNoiseMatrix hp hN
  have hterm : ∀ m : Fin M, ∀ n : Fin N,
      (fun ω ↦ ‖phaseIReflectedError p (N_mat ω) m n‖ ^ 2) =
        fun ω ↦ RCLike.re (phaseIErrorMat p (N_mat ω) m n.succ *
          star (phaseIErrorMat p (N_mat ω) m n.succ)) := by
    intro m n; ext ω
    simp only [phaseIReflectedError_apply, RCLike.re_eq_complex_re, Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hint_n : ∀ m : Fin M, ∀ n : Fin N,
      Integrable (fun ω ↦ ‖phaseIReflectedError p (N_mat ω) m n‖ ^ 2) P := by
    intro m n
    rw [hterm m n]
    exact (herr.integrable_mul_star m n.succ m n.succ).re
  have hint_m : ∀ m : Fin M,
      Integrable (fun ω ↦ ∑ n : Fin N, ‖phaseIReflectedError p (N_mat ω) m n‖ ^ 2) P :=
    fun m ↦ integrable_finset_sum_aux Finset.univ fun n _ ↦ hint_n m n
  simp_rw [frobeniusSqNorm_def]
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun m _ ↦ hint_m m)]
  have hentry : ∀ m : Fin M, ∀ n : Fin N,
      ∫ ω, ‖phaseIReflectedError p (N_mat ω) m n‖ ^ 2 ∂P = σSq / (p * ((N : ℝ) + 1)) := by
    intro m n
    rw [hterm m n, integral_re (herr.integrable_mul_star m n.succ m n.succ),
      herr.integral_mul_star m n.succ m n.succ]
    simp only [↓reduceIte, true_and, RCLike.re_eq_complex_re]
    norm_cast
  have hsum_m : ∀ m : Fin M,
      (∫ ω, ∑ n : Fin N, ‖phaseIReflectedError p (N_mat ω) m n‖ ^ 2 ∂P) =
        (N : ℝ) * (σSq / (p * ((N : ℝ) + 1))) := by
    intro m
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun n _ ↦ hint_n m n)]
    simp_rw [hentry m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hsum_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mseReflected1_2P_def]
  ring

/-- Expected Gram matrix of the Phase I reflected-channel error:
$\mathbb{E}[\Delta\mathbf{H}_1^H \Delta\mathbf{H}_1] = \frac{M\sigma^2}{p(N+1)} \mathbf{I}_N$. -/
theorem phaseIReflectedError_expected_gram {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M N : ℕ} {N_mat : Ω → Matrix (Fin M) (Fin (N + 1)) ℂ}
    {p σSq : ℝ} (hp : 0 < p) (hN : IsWhiteNoiseMatrix P N_mat σSq) :
    Matrix.of (fun n₁ n₂ ↦
      ∫ ω, ((phaseIReflectedError p (N_mat ω))ᴴ *
        phaseIReflectedError p (N_mat ω)) n₁ n₂ ∂P) =
      ((mseDirect1_2P M N p σSq : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have herr := phaseIErrorMat_isWhiteNoiseMatrix hp hN
  ext n₁ n₂
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    phaseIReflectedError_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hcomm : ∀ ω,
      (∑ m : Fin M, star (phaseIErrorMat p (N_mat ω) m n₁.succ) *
        phaseIErrorMat p (N_mat ω) m n₂.succ) =
      ∑ m : Fin M, phaseIErrorMat p (N_mat ω) m n₂.succ *
        star (phaseIErrorMat p (N_mat ω) m n₁.succ) :=
    fun ω ↦ Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  simp_rw [hcomm]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun m _ ↦ herr.integrable_mul_star m n₂.succ m n₁.succ)]
  simp_rw [herr.integral_mul_star]
  by_cases hn : n₁ = n₂
  · subst hn
    simp only [↓reduceIte, true_and, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mseDirect1_2P_def]
    push_cast
    ring
  · have hsucc : n₂.succ ≠ n₁.succ := Fin.succ_injective N |>.ne (Ne.symm hn)
    simp [hn, hsucc]

/-- Expected Gram matrix of the Phase I estimated reflected channel $\hat{\mathbf{H}}_1 =
\mathbf{H}_1 - \Delta\mathbf{H}_1$ on an independent product space:
$\mathbb{E}[\hat{\mathbf{H}}_1^H \hat{\mathbf{H}}_1] =
\frac{M(p(N+1)l_1^{\mathrm{UI}}l^{\mathrm{IB}} + \sigma^2)}{p(N+1)} \mathbf{I}_N$. -/
theorem expected_H1Hat_gram_eq {Ω_H Ω_N : Type*}
    [MeasurableSpace Ω_H] [MeasurableSpace Ω_N]
    {P_H : Measure Ω_H} {P_N : Measure Ω_N}
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_N]
    {M N : ℕ} {H1 : Ω_H → Matrix (Fin M) (Fin N) ℂ}
    {N_mat : Ω_N → Matrix (Fin M) (Fin (N + 1)) ℂ}
    {p σSq lUI1 lIB : ℝ} (hp : 0 < p)
    (hH1 : HasIsoMatrixCov P_H H1 (lUI1 * lIB))
    (hN : IsWhiteNoiseMatrix P_N N_mat σSq) :
    let H1_hat := fun ω : Ω_H × Ω_N ↦ H1 ω.1 - phaseIReflectedError p (N_mat ω.2)
    Matrix.of (fun n₁ n₂ ↦
      ∫ ω, ((H1_hat ω)ᴴ * H1_hat ω) n₁ n₂ ∂(P_H.prod P_N)) =
      (((M : ℝ) * (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) /
        (p * ((N : ℝ) + 1)) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  dsimp only
  let ΔH1 := fun ω₂ : Ω_N ↦ phaseIReflectedError p (N_mat ω₂)
  have herr := phaseIErrorMat_isWhiteNoiseMatrix hp hN
  have hΔ_int : ∀ m n, Integrable (fun ω₂ ↦ ΔH1 ω₂ m n) P_N :=
    fun m n ↦ herr.integrable m n.succ
  have hΔ_zero : ∀ m n, ∫ ω₂, ΔH1 ω₂ m n ∂P_N = 0 :=
    fun m n ↦ herr.integral_eq_zero m n.succ
  have hgram_H := expected_conjTranspose_mul_of_hasIsoMatrixCov hH1
  have hgram_Δ := phaseIReflectedError_expected_gram hp hN
  ext n₁ n₂
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
    star_sub]
  have hterm_eq : ∀ (m : Fin M) (ω : Ω_H × Ω_N),
      (star (H1 ω.1 m n₁) - star (ΔH1 ω.2 m n₁)) * (H1 ω.1 m n₂ - ΔH1 ω.2 m n₂) =
        (H1 ω.1 m n₂ * star (H1 ω.1 m n₁)) * (1 : ℂ) -
        H1 ω.1 m n₂ * star (ΔH1 ω.2 m n₁) -
        star (H1 ω.1 m n₁) * ΔH1 ω.2 m n₂ +
        (1 : ℂ) * (ΔH1 ω.2 m n₂ * star (ΔH1 ω.2 m n₁)) := by
    intro m ω; ring
  have hint_t1 : ∀ m : Fin M, Integrable
      (fun ω : Ω_H × Ω_N ↦ (H1 ω.1 m n₂ * star (H1 ω.1 m n₁)) * (1 : ℂ)) (P_H.prod P_N) :=
    fun m ↦ (hH1.2.1 m n₂ m n₁).mul_prod (integrable_const (1 : ℂ))
  have hint_t2 : ∀ m : Fin M, Integrable
      (fun ω : Ω_H × Ω_N ↦ H1 ω.1 m n₂ * star (ΔH1 ω.2 m n₁)) (P_H.prod P_N) := by
    intro m
    refine (hH1.1 m n₂).mul_prod ⟨continuous_star.comp_aestronglyMeasurable (hΔ_int m n₁).1, ?_⟩
    simpa [HasFiniteIntegral] using (hΔ_int m n₁).2
  have hint_t3 : ∀ m : Fin M, Integrable
      (fun ω : Ω_H × Ω_N ↦ star (H1 ω.1 m n₁) * ΔH1 ω.2 m n₂) (P_H.prod P_N) := by
    intro m
    refine Integrable.mul_prod ⟨continuous_star.comp_aestronglyMeasurable (hH1.1 m n₁).1, ?_⟩
      (hΔ_int m n₂)
    simpa [HasFiniteIntegral] using (hH1.1 m n₁).2
  have hint_t4 : ∀ m : Fin M, Integrable
      (fun ω : Ω_H × Ω_N ↦ (1 : ℂ) * (ΔH1 ω.2 m n₂ * star (ΔH1 ω.2 m n₁))) (P_H.prod P_N) :=
    fun m ↦ (integrable_const (1 : ℂ)).mul_prod (herr.integrable_mul_star m n₂.succ m n₁.succ)
  have hint_sum : ∀ m : Fin M, Integrable
      (fun ω : Ω_H × Ω_N ↦
        (star (H1 ω.1 m n₁) - star (ΔH1 ω.2 m n₁)) * (H1 ω.1 m n₂ - ΔH1 ω.2 m n₂))
      (P_H.prod P_N) := by
    intro m
    simp_rw [hterm_eq m]
    exact (((hint_t1 m).sub (hint_t2 m)).sub (hint_t3 m)).add (hint_t4 m)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun m _ ↦ hint_sum m)]
  have hint_m : ∀ m : Fin M,
      (∫ ω : Ω_H × Ω_N,
        (star (H1 ω.1 m n₁) - star (ΔH1 ω.2 m n₁)) * (H1 ω.1 m n₂ - ΔH1 ω.2 m n₂)
        ∂(P_H.prod P_N)) =
      (∫ ω₁, H1 ω₁ m n₂ * star (H1 ω₁ m n₁) ∂P_H) +
        (∫ ω₂, ΔH1 ω₂ m n₂ * star (ΔH1 ω₂ m n₁) ∂P_N) := by
    intro m
    simp_rw [hterm_eq m]
    have hadd1 := MeasureTheory.integral_add (((hint_t1 m).sub (hint_t2 m)).sub (hint_t3 m))
      (hint_t4 m)
    have hsub1 := MeasureTheory.integral_sub ((hint_t1 m).sub (hint_t2 m)) (hint_t3 m)
    have hsub2 := MeasureTheory.integral_sub (hint_t1 m) (hint_t2 m)
    simp only [Pi.sub_apply] at hadd1 hsub1 hsub2
    rw [hadd1, hsub1, hsub2]
    have hi1 : ∫ ω : Ω_H × Ω_N, (H1 ω.1 m n₂ * star (H1 ω.1 m n₁)) * (1 : ℂ) ∂(P_H.prod P_N) =
        ∫ ω₁, H1 ω₁ m n₂ * star (H1 ω₁ m n₁) ∂P_H := by
      rw [MeasureTheory.integral_prod_mul (fun ω₁ ↦ H1 ω₁ m n₂ * star (H1 ω₁ m n₁))
        (fun _ : Ω_N ↦ (1 : ℂ))]
      simp
    have hi2 : ∫ ω : Ω_H × Ω_N, H1 ω.1 m n₂ * star (ΔH1 ω.2 m n₁) ∂(P_H.prod P_N) = 0 := by
      rw [MeasureTheory.integral_prod_mul (fun ω₁ ↦ H1 ω₁ m n₂) (fun ω₂ ↦ star (ΔH1 ω₂ m n₁))]
      have hconj : ∫ ω₂, star (ΔH1 ω₂ m n₁) ∂P_N = 0 := by
        simpa only [RCLike.star_def, hΔ_zero m n₁, map_zero] using
          (integral_conj (f := fun ω₂ ↦ ΔH1 ω₂ m n₁) (μ := P_N))
      rw [hconj, mul_zero]
    have hi3 : ∫ ω : Ω_H × Ω_N, star (H1 ω.1 m n₁) * ΔH1 ω.2 m n₂ ∂(P_H.prod P_N) = 0 := by
      rw [MeasureTheory.integral_prod_mul (fun ω₁ ↦ star (H1 ω₁ m n₁)) (fun ω₂ ↦ ΔH1 ω₂ m n₂),
        hΔ_zero m n₂, mul_zero]
    have hi4 : ∫ ω : Ω_H × Ω_N, (1 : ℂ) * (ΔH1 ω.2 m n₂ * star (ΔH1 ω.2 m n₁)) ∂(P_H.prod P_N) =
        ∫ ω₂, ΔH1 ω₂ m n₂ * star (ΔH1 ω₂ m n₁) ∂P_N := by
      rw [MeasureTheory.integral_prod_mul (fun _ : Ω_H ↦ (1 : ℂ))
        (fun ω₂ ↦ ΔH1 ω₂ m n₂ * star (ΔH1 ω₂ m n₁))]
      simp
    rw [hi1, hi2, hi3, hi4]
    ring
  simp_rw [hint_m, Finset.sum_add_distrib]
  have h1_entry := congrFun (congrFun hgram_H n₁) n₂
  have h2_entry := congrFun (congrFun hgram_Δ n₁) n₂
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] at h1_entry h2_entry
  simp only [phaseIReflectedError_apply] at h2_entry
  have hcomm1 : (fun ω₁ ↦ ∑ m : Fin M, H1 ω₁ m n₂ * star (H1 ω₁ m n₁)) =
      fun ω₁ ↦ ∑ m : Fin M, star (H1 ω₁ m n₁) * H1 ω₁ m n₂ := by
    ext ω₁; refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hs1 : (∑ m : Fin M, ∫ ω₁, H1 ω₁ m n₂ * star (H1 ω₁ m n₁) ∂P_H) =
      if n₁ = n₂ then (((M : ℝ) * (lUI1 * lIB) : ℝ) : ℂ) else 0 := by
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun m _ ↦ hH1.2.1 m n₂ m n₁)]
    rw [hcomm1, h1_entry]
    split_ifs <;> simp
  have hs2 : (∑ m : Fin M, ∫ ω₂, ΔH1 ω₂ m n₂ * star (ΔH1 ω₂ m n₁) ∂P_N) =
      if n₁ = n₂ then ((mseDirect1_2P M N p σSq : ℝ) : ℂ) else 0 := by
    dsimp only [ΔH1]
    simp only [phaseIReflectedError_apply]
    rw [← MeasureTheory.integral_finsetSum Finset.univ
      (fun m _ ↦ herr.integrable_mul_star m n₂.succ m n₁.succ)]
    have hcomm2 : (fun ω₂ ↦ ∑ m : Fin M,
        phaseIErrorMat p (N_mat ω₂) m n₂.succ * star (phaseIErrorMat p (N_mat ω₂) m n₁.succ)) =
        fun ω₂ ↦ ∑ m : Fin M,
          star (phaseIErrorMat p (N_mat ω₂) m n₁.succ) *
            phaseIErrorMat p (N_mat ω₂) m n₂.succ := by
      ext ω₂; refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hcomm2, h2_entry]
    split_ifs <;> simp
  rw [hs1, hs2]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hn : n₁ = n₂
  · subst hn
    simp only [↓reduceIte, mul_one]
    rw [mseDirect1_2P_def]
    have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hN0 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < N + 1).ne'
    push_cast
    field_simp [hp0, hN0]
  · simp [hn]

/-- Concrete proper complex AWGN evaluation of the Phase I direct-channel MSE over
`Measure.pi (fun _ : Fin (N + 1) ↦ awgnMeasure M σSq)`. -/
theorem phaseIDirectError_expected_norm_sq_awgn (M N : ℕ) {p σSq : ℝ} (hp : 0 < p)
    (hσ : 0 ≤ σSq) :
    ∫ ω, ∑ m : Fin M, ‖phaseIDirectError p (Matrix.of fun i j ↦ ω j i) m‖ ^ 2
      ∂(Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq) =
      mseDirect1_2P M N p σSq :=
  phaseIDirectError_expected_norm_sq hp (isWhiteNoiseMatrix_pi_awgnMeasure M (N + 1) hσ)

/-- Concrete proper complex AWGN evaluation of the Phase I reflected-channel MSE over
`Measure.pi (fun _ : Fin (N + 1) ↦ awgnMeasure M σSq)`. -/
theorem phaseIReflectedError_expected_frobenius_sq_awgn (M N : ℕ) {p σSq : ℝ} (hp : 0 < p)
    (hσ : 0 ≤ σSq) :
    ∫ ω, frobeniusSqNorm (phaseIReflectedError p (Matrix.of fun i j ↦ ω j i))
      ∂(Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq) =
      mseReflected1_2P M N p σSq :=
  phaseIReflectedError_expected_frobenius_sq hp (isWhiteNoiseMatrix_pi_awgnMeasure M (N + 1) hσ)

/-- Concrete Rayleigh/AWGN product-measure evaluation of the expected Gram matrix
$\mathbb{E}[\hat{\mathbf{H}}_1^H \hat{\mathbf{H}}_1]$ for `cascadedReflectedChannel` and
proper complex AWGN. -/
theorem expected_H1Hat_gram_eq_rayleigh (M N : ℕ) {p σSq lUI1 lIB : ℝ} (hp : 0 < p)
    (hσ : 0 ≤ σSq) (hlUI1 : 0 ≤ lUI1) (hlIB : 0 ≤ lIB) :
    Matrix.of (fun n₁ n₂ ↦ ∫ ω,
      (((cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1.1 n m) ω.1.2 -
          phaseIReflectedError p (Matrix.of fun m j ↦ ω.2 j m))ᴴ *
        (cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1.1 n m) ω.1.2 -
          phaseIReflectedError p (Matrix.of fun m j ↦ ω.2 j m))) n₁ n₂)
      ∂(((Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB).prod
          (rayleighVecMeasure N lUI1)).prod
        (Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq))) =
      (((M : ℝ) * (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) /
        (p * ((N : ℝ) + 1)) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  exact expected_H1Hat_gram_eq
    (P_H := (Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB).prod
      (rayleighVecMeasure N lUI1))
    (P_N := Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq)
    (H1 := fun ω₁ ↦ cascadedReflectedChannel (Matrix.of fun m n ↦ ω₁.1 n m) ω₁.2)
    (N_mat := fun ω₂ ↦ Matrix.of fun m j ↦ ω₂ j m)
    hp (hasIsoMatrixCov_rayleighCascaded M N hlIB hlUI1)
    (isWhiteNoiseMatrix_pi_awgnMeasure M (N + 1) hσ)

end PhaseIMSE

/-! ### Matrix Pseudoinverse, Trace-Norm, and Measurability Helpers -/

section MatrixTraceHelpers

/-- For a full-column-rank matrix `A`, `A.pinv * A.pinvᴴ = (Aᴴ * A)⁻¹`. -/
theorem pinv_mul_pinv_conjTranspose_of_mulVec_injective {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : Function.Injective A.mulVec) :
    A.pinv * A.pinvᴴ = (Aᴴ * A)⁻¹ := by
  have hunit : IsUnit (Aᴴ * A) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
  have hdet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det (Aᴴ * A)).mp hunit
  have hherm : (Aᴴ * A)⁻¹.IsHermitian := (Matrix.isHermitian_conjTranspose_mul_self A).inv
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hherm.eq,
    Matrix.mul_assoc ((Aᴴ * A)⁻¹) Aᴴ _, ← Matrix.mul_assoc Aᴴ A _,
    ← Matrix.mul_assoc ((Aᴴ * A)⁻¹) (Aᴴ * A) _,
    Matrix.nonsing_inv_mul (Aᴴ * A) hdet, Matrix.one_mul]

/-- Nonsingular inverse commutes with nonzero scalar multiplication for all square matrices. -/
theorem inv_smul_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℂ} (hc : c ≠ 0) (A : Matrix n n ℂ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · let _ : Invertible c := invertibleOfNonzero hc
    rw [Matrix.inv_smul (A := A) c hA, invOf_eq_inv]
  · have hnot : ¬ IsUnit (c • A).det := by
      intro hunit
      rw [Matrix.det_smul] at hunit
      exact hA (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (isUnit_iff_ne_zero.mp hunit)))
    rw [Matrix.nonsing_inv_apply_not_isUnit A hA,
      Matrix.nonsing_inv_apply_not_isUnit (c • A) hnot, smul_zero]

/-- Squared Euclidean norm of `A *ᵥ x` expressed as the real part of the quadratic trace
`trace(A * (x ⊗ xᴴ) * Aᴴ)`. -/
theorem sum_norm_sq_mulVec_eq_trace {N K : ℕ}
    (A : Matrix (Fin N) (Fin K) ℂ) (x : Fin K → ℂ) :
    ∑ n : Fin N, ‖(A *ᵥ x) n‖ ^ 2 =
      (A * Matrix.vecMulVec x (star x) * Aᴴ).trace.re := by
  have hterm : ∀ n : Fin N,
      ‖(A *ᵥ x) n‖ ^ 2 = ((A *ᵥ x) n * star ((A *ᵥ x) n)).re := by
    intro n
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, ← Complex.re_sum]
  congr 1
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, star_sum, star_mul, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  ring

/-- Sum of squared moduli of entries of `A` expressed as `(A * Aᴴ).trace.re`. -/
theorem sum_norm_sq_matrix_eq_trace {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) :
    ∑ n : Fin N, ∑ m : Fin M, ‖A n m‖ ^ 2 = (A * Aᴴ).trace.re := by
  have hterm : ∀ n : Fin N, ∀ m : Fin M,
      ‖A n m‖ ^ 2 = (A n m * star (A n m)).re := by
    intro n m
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, ← Complex.re_sum]
  rfl

private lemma aemeasurable_finset_sum_aux {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℂ} (hf : ∀ a ∈ s, AEMeasurable (f a) P) :
    AEMeasurable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ x ∈ insert a s, f x ω) = fun ω ↦ f a ω + ∑ x ∈ s, f x ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma aemeasurable_comp_fst {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {f : Ω₁ → ℂ} (hf : AEMeasurable f P₁) :
    AEMeasurable (fun ω : Ω₁ × Ω₂ ↦ f ω.1) (P₁.prod P₂) :=
  hf.aestronglyMeasurable.comp_fst.aemeasurable

private lemma aemeasurable_comp_snd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {f : Ω₂ → ℂ} (hf : AEMeasurable f P₂) :
    AEMeasurable (fun ω : Ω₁ × Ω₂ ↦ f ω.2) (P₁.prod P₂) :=
  hf.aestronglyMeasurable.comp_snd.aemeasurable

private lemma aemeasurable_finset_prod_aux {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset α) {f : α → Ω → ℂ} (hf : ∀ a ∈ s, AEMeasurable (f a) P) :
    AEMeasurable (fun ω ↦ ∏ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∏ x ∈ insert a s, f x ω) = fun ω ↦ f a ω * ∏ x ∈ s, f x ω :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma aemeasurable_matrix_det {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i j, AEMeasurable (fun ω ↦ A ω i j) P) :
    AEMeasurable (fun ω ↦ (A ω).det) P := by
  simp_rw [Matrix.det_apply]
  refine aemeasurable_finset_sum_aux Finset.univ fun σ _ ↦ ?_
  have hprod : AEMeasurable (fun ω ↦ ∏ i : Fin N, A ω (σ i) i) P :=
    aemeasurable_finset_prod_aux Finset.univ fun i _ ↦ hA (σ i) i
  have hsmul : (fun ω ↦ Equiv.Perm.sign σ • ∏ i : Fin N, A ω (σ i) i) =
      fun ω ↦ (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, A ω (σ i) i) :=
    funext fun _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [hsmul]
  exact hprod.const_mul _

/-- Entrywise `AEMeasurable` stability under matrix inversion on `Matrix (Fin N) (Fin N) ℂ`. -/
theorem aemeasurable_matrix_inv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i j, AEMeasurable (fun ω ↦ A ω i j) P) :
    ∀ i j, AEMeasurable (fun ω ↦ (A ω)⁻¹ i j) P := by
  have hdet : AEMeasurable (fun ω ↦ (A ω).det) P := aemeasurable_matrix_det P hA
  have hrinv : AEMeasurable (fun ω ↦ Ring.inverse (A ω).det) P := by
    rw [Ring.inverse_eq_inv']; exact measurable_inv.comp_aemeasurable hdet
  intro i j
  have hadj : AEMeasurable (fun ω ↦ (A ω).adjugate i j) P := by
    simp_rw [Matrix.adjugate_apply]
    refine aemeasurable_matrix_det P fun r c ↦ ?_
    simp only [Matrix.updateRow_apply]
    by_cases hr : r = j
    · subst hr; simp
    · simpa [hr] using hA r c
  have hentry : (fun ω ↦ (A ω)⁻¹ i j) =
      fun ω ↦ Ring.inverse (A ω).det * (A ω).adjugate i j :=
    funext fun _ ↦ by simp [Matrix.inv_def]
  rw [hentry]
  exact hrinv.mul hadj

/-- Entrywise `AEMeasurable` stability of `Matrix.pinv` for matrices with almost-everywhere
injective `mulVec`. -/
theorem aemeasurable_pinv_of_ae_mulVec_injective {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : ℕ} {H : Ω → Matrix (Fin M) (Fin N) ℂ}
    (hH_inj : ∀ᵐ ω ∂P, Function.Injective (H ω).mulVec)
    (hH_meas : ∀ m n, AEMeasurable (fun ω ↦ H ω m n) P) :
    ∀ n m, AEMeasurable (fun ω ↦ (H ω).pinv n m) P := by
  have hgram_meas : ∀ n₁ n₂, AEMeasurable (fun ω ↦ ((H ω)ᴴ * H ω) n₁ n₂) P := by
    intro n₁ n₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine aemeasurable_finset_sum_aux Finset.univ fun m _ ↦ ?_
    exact (continuous_star.measurable.comp_aemeasurable (hH_meas m n₁)).mul (hH_meas m n₂)
  have hinv_meas := aemeasurable_matrix_inv P hgram_meas
  intro n m
  have heq : (fun ω ↦ ∑ n' : Fin N, ((H ω)ᴴ * H ω)⁻¹ n n' * star (H ω m n')) =ᵐ[P]
      fun ω ↦ (H ω).pinv n m := by
    filter_upwards [hH_inj] with ω hω
    rw [Matrix.pinv_eq_of_mulVec_injective hω]
    simp [Matrix.mul_apply]
  exact (aemeasurable_finset_sum_aux Finset.univ fun n' _ ↦
    (hinv_meas n n').mul (continuous_star.measurable.comp_aemeasurable (hH_meas m n'))).congr heq

/-- Entrywise `AEMeasurable` stability of `Matrix.pinv` for matrices with injective `mulVec`. -/
theorem aemeasurable_pinv_of_mulVec_injective {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M N : ℕ} {H : Ω → Matrix (Fin M) (Fin N) ℂ}
    (hH_inj : ∀ ω, Function.Injective (H ω).mulVec)
    (hH_meas : ∀ m n, AEMeasurable (fun ω ↦ H ω m n) P) :
    ∀ n m, AEMeasurable (fun ω ↦ (H ω).pinv n m) P :=
  aemeasurable_pinv_of_ae_mulVec_injective P (Filter.Eventually.of_forall hH_inj) hH_meas

private lemma complex_norm_sq_add (z₁ z₂ : ℂ) :
    ‖z₁ + z₂‖ ^ 2 = ‖z₁‖ ^ 2 + 2 * (z₁ * star z₂).re + ‖z₂‖ ^ 2 := by
  have h1 : ‖z₁ + z₂‖ ^ 2 = ((z₁ + z₂) * star (z₁ + z₂)).re := by
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h2 : ‖z₁‖ ^ 2 = (z₁ * star z₁).re := by
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h3 : ‖z₂‖ ^ 2 = (z₂ * star z₂).re := by
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hconj : (z₂ * star z₁).re = (z₁ * star z₂).re := by
    have : star (z₁ * star z₂) = z₂ * star z₁ := by simp [mul_comm]
    rw [← this, Complex.star_def, Complex.conj_re]
  rw [h1, h2, h3, star_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re,
    Complex.add_re, hconj]
  ring

private lemma complex_norm_sq_add_le (z₁ z₂ : ℂ) :
    ‖z₁ + z₂‖ ^ 2 ≤ 2 * ‖z₁‖ ^ 2 + 2 * ‖z₂‖ ^ 2 := by
  have h1 : ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_add_le z₁ z₂
  nlinarith [norm_nonneg z₁, norm_nonneg z₂, norm_nonneg (z₁ + z₂), sq_nonneg (‖z₁‖ - ‖z₂‖)]

/-- Exact product-space expectation of `‖a(ω₁) + B(ω₁) *ᵥ w(ω₂)‖²` when `w` is an independent
zero-mean white-noise vector with per-entry variance `v_w`. -/
theorem expected_add_mulVec_whiteNoise_norm_sq {Ω_H Ω_N : Type*}
    [MeasurableSpace Ω_H] [MeasurableSpace Ω_N]
    {P_H : Measure Ω_H} {P_N : Measure Ω_N}
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_N]
    {N M : ℕ} {a : Ω_H → Fin N → ℂ} {B : Ω_H → Matrix (Fin N) (Fin M) ℂ}
    {w : Ω_N → Fin M → ℂ} {v_w : ℝ}
    (ha_meas : ∀ n, AEMeasurable (fun ω₁ ↦ a ω₁ n) P_H)
    (hB_meas : ∀ n m, AEMeasurable (fun ω₁ ↦ B ω₁ n m) P_H)
    (ha_int_sq : Integrable (fun ω₁ ↦ ∑ n : Fin N, ‖a ω₁ n‖ ^ 2) P_H)
    (hB_int_sq : Integrable (fun ω₁ ↦ (B ω₁ * (B ω₁)ᴴ).trace.re) P_H)
    (hw : IsWhiteNoiseVec P_N w v_w) :
    ∫ ω : Ω_H × Ω_N, ∑ n : Fin N, ‖a ω.1 n + (B ω.1 *ᵥ w ω.2) n‖ ^ 2 ∂(P_H.prod P_N) =
      v_w * ∫ ω₁, (B ω₁ * (B ω₁)ᴴ).trace.re ∂P_H +
        ∫ ω₁, ∑ n : Fin N, ‖a ω₁ n‖ ^ 2 ∂P_H := by
  let f : Ω_H × Ω_N → ℝ := fun ω ↦ ∑ n : Fin N, ‖a ω.1 n + (B ω.1 *ᵥ w ω.2) n‖ ^ 2
  have hw_meas : ∀ m, AEMeasurable (fun ω₂ ↦ w ω₂ m) P_N :=
    fun m ↦ (hw.integrable m).1.aemeasurable
  have hf_meas : AEStronglyMeasurable f (P_H.prod P_N) := by
    have hsum : AEMeasurable (∑ n : Fin N, fun ω : Ω_H × Ω_N ↦
        ‖a ω.1 n + (B ω.1 *ᵥ w ω.2) n‖ ^ 2) (P_H.prod P_N) := by
      refine Finset.aemeasurable_sum Finset.univ fun n _ ↦ ?_
      have hent : AEMeasurable (fun ω : Ω_H × Ω_N ↦ a ω.1 n + (B ω.1 *ᵥ w ω.2) n)
          (P_H.prod P_N) := by
        refine (aemeasurable_comp_fst (ha_meas n)).add ?_
        simp only [Matrix.mulVec, dotProduct]
        refine aemeasurable_finset_sum_aux Finset.univ fun m _ ↦ ?_
        exact (aemeasurable_comp_fst (hB_meas n m)).mul (aemeasurable_comp_snd (hw_meas m))
      exact hent.norm.pow_const 2
    have heq : f = ∑ n : Fin N, fun ω : Ω_H × Ω_N ↦ ‖a ω.1 n + (B ω.1 *ᵥ w ω.2) n‖ ^ 2 := by
      ext ω; simp [f]
    rw [heq]
    exact hsum.aestronglyMeasurable
  have hw_sq_int : Integrable (fun ω₂ ↦ ∑ m : Fin M, ‖w ω₂ m‖ ^ 2) P_N := by
    have hterm : ∀ m : Fin M, Integrable (fun ω₂ ↦ ‖w ω₂ m‖ ^ 2) P_N := by
      intro m
      have heq : (fun ω₂ ↦ ‖w ω₂ m‖ ^ 2) = fun ω₂ ↦ RCLike.re (w ω₂ m * star (w ω₂ m)) := by
        ext ω₂
        simp only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [heq]
      exact (hw.integrable_mul_star m m).re
    exact integrable_finset_sum_aux Finset.univ fun m _ ↦ hterm m
  have hf_bound_int : Integrable
      (fun ω : Ω_H × Ω_N ↦
        (2 * ∑ n : Fin N, ‖a ω.1 n‖ ^ 2) * (1 : ℝ) +
          (2 * (M : ℝ) * (B ω.1 * (B ω.1)ᴴ).trace.re) * (∑ m : Fin M, ‖w ω.2 m‖ ^ 2))
      (P_H.prod P_N) :=
    ((ha_int_sq.const_mul 2).mul_prod (integrable_const (1 : ℝ))).add
      ((hB_int_sq.const_mul (2 * (M : ℝ))).mul_prod hw_sq_int)
  have hf_int : Integrable f (P_H.prod P_N) := by
    refine hf_bound_int.mono' hf_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnonneg : 0 ≤ f ω := Finset.sum_nonneg fun n _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    have hle1 : f ω ≤ 2 * (∑ n : Fin N, ‖a ω.1 n‖ ^ 2) +
        2 * (∑ n : Fin N, ‖(B ω.1 *ᵥ w ω.2) n‖ ^ 2) := by
      have hsum_eq : 2 * (∑ n : Fin N, ‖a ω.1 n‖ ^ 2) +
          2 * (∑ n : Fin N, ‖(B ω.1 *ᵥ w ω.2) n‖ ^ 2) =
          ∑ n : Fin N, (2 * ‖a ω.1 n‖ ^ 2 + 2 * ‖(B ω.1 *ᵥ w ω.2) n‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hsum_eq]
      exact Finset.sum_le_sum (N := ℝ) fun n _ ↦
        complex_norm_sq_add_le (a ω.1 n) ((B ω.1 *ᵥ w ω.2) n)
    have hle2 : ∑ n : Fin N, ‖(B ω.1 *ᵥ w ω.2) n‖ ^ 2 ≤
        (M : ℝ) * (B ω.1 * (B ω.1)ᴴ).trace.re * (∑ m : Fin M, ‖w ω.2 m‖ ^ 2) := by
      rw [← sum_norm_sq_matrix_eq_trace (B ω.1), mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum (N := ℝ) fun n _ ↦ ?_
      have hcs : ‖(B ω.1 *ᵥ w ω.2) n‖ ^ 2 ≤
          (M : ℝ) * ∑ m : Fin M, ‖B ω.1 n m * w ω.2 m‖ ^ 2 := by
        have htri : ‖(B ω.1 *ᵥ w ω.2) n‖ ≤ ∑ m : Fin M, ‖B ω.1 n m * w ω.2 m‖ := by
          simpa [Matrix.mulVec, dotProduct] using
            norm_sum_le (Finset.univ : Finset (Fin M)) (fun m ↦ B ω.1 n m * w ω.2 m)
        have hsq : ‖(B ω.1 *ᵥ w ω.2) n‖ ^ 2 ≤ (∑ m : Fin M, ‖B ω.1 n m * w ω.2 m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcard : ∀ s : Finset (Fin M),
            (∑ m ∈ s, ‖B ω.1 n m * w ω.2 m‖) ^ 2 ≤
              (s.card : ℝ) * ∑ m ∈ s, ‖B ω.1 n m * w ω.2 m‖ ^ 2 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
              Nat.cast_add, Nat.cast_one]
            have hdiff : 0 ≤ ∑ m ∈ s, (‖B ω.1 n a * w ω.2 a‖ - ‖B ω.1 n m * w ω.2 m‖) ^ 2 :=
              Finset.sum_nonneg fun m _ ↦ sq_nonneg _
            have hexp : ∑ m ∈ s, (‖B ω.1 n a * w ω.2 a‖ - ‖B ω.1 n m * w ω.2 m‖) ^ 2 =
                (s.card : ℝ) * ‖B ω.1 n a * w ω.2 a‖ ^ 2 -
                  2 * ‖B ω.1 n a * w ω.2 a‖ * (∑ m ∈ s, ‖B ω.1 n m * w ω.2 m‖) +
                  ∑ m ∈ s, ‖B ω.1 n m * w ω.2 m‖ ^ 2 := by
              have hterm : ∀ m ∈ s,
                  (‖B ω.1 n a * w ω.2 a‖ - ‖B ω.1 n m * w ω.2 m‖) ^ 2 =
                    ‖B ω.1 n a * w ω.2 a‖ ^ 2 -
                      2 * ‖B ω.1 n a * w ω.2 a‖ * ‖B ω.1 n m * w ω.2 m‖ +
                      ‖B ω.1 n m * w ω.2 m‖ ^ 2 := fun m _ ↦ by ring
              rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            nlinarith
        have hcard_univ := hcard Finset.univ
        simp only [Finset.card_univ, Fintype.card_fin] at hcard_univ
        exact hsq.trans hcard_univ
      have hprod_le : ∑ m : Fin M, ‖B ω.1 n m * w ω.2 m‖ ^ 2 ≤
          (∑ m : Fin M, ‖B ω.1 n m‖ ^ 2) * (∑ m : Fin M, ‖w ω.2 m‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (N := ℝ) fun m _ ↦ ?_
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun m' : Fin M ↦ ‖B ω.1 n m'‖ ^ 2)
            (fun m' _ ↦ sq_nonneg _) (Finset.mem_univ m)) (sq_nonneg _)
      exact hcs.trans (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg M))
    linarith
  have hinner : ∀ ω₁ : Ω_H,
      (∫ ω₂, f (ω₁, ω₂) ∂P_N) =
        v_w * (B ω₁ * (B ω₁)ᴴ).trace.re + ∑ n : Fin N, ‖a ω₁ n‖ ^ 2 := by
    intro ω₁
    have hsplit : ∀ ω₂ : Ω_N, f (ω₁, ω₂) =
        ∑ n : Fin N, (‖a ω₁ n‖ ^ 2 + 2 * RCLike.re (a ω₁ n * star ((B ω₁ *ᵥ w ω₂) n)) +
          ‖(B ω₁ *ᵥ w ω₂) n‖ ^ 2) := by
      intro ω₂
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [RCLike.re_eq_complex_re]
        exact complex_norm_sq_add _ _
    have h1 : ∀ n : Fin N, Integrable (fun _ : Ω_N ↦ ‖a ω₁ n‖ ^ 2) P_N :=
      fun _ ↦ integrable_const _
    have h2_c : ∀ n : Fin N, Integrable (fun ω₂ ↦ a ω₁ n * star ((B ω₁ *ᵥ w ω₂) n)) P_N := by
      intro n
      have heq : (fun ω₂ ↦ a ω₁ n * star ((B ω₁ *ᵥ w ω₂) n)) =
          fun ω₂ ↦ ∑ m : Fin M, (a ω₁ n * star (B ω₁ n m)) * star (w ω₂ m) := by
        ext ω₂
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [heq]
      refine integrable_finset_sum_aux Finset.univ fun m _ ↦ ?_
      have hstar : Integrable (fun ω₂ ↦ star (w ω₂ m)) P_N :=
        ⟨continuous_star.comp_aestronglyMeasurable (hw.integrable m).1,
          by simpa [HasFiniteIntegral] using (hw.integrable m).2⟩
      exact hstar.const_mul _
    have h3_c : ∀ n : Fin N, Integrable
        (fun ω₂ ↦ (B ω₁ *ᵥ w ω₂) n * star ((B ω₁ *ᵥ w ω₂) n)) P_N := by
      intro n
      have heq : (fun ω₂ ↦ (B ω₁ *ᵥ w ω₂) n * star ((B ω₁ *ᵥ w ω₂) n)) =
          fun ω₂ ↦ ∑ m₁ : Fin M, ∑ m₂ : Fin M,
            (B ω₁ n m₁ * star (B ω₁ n m₂)) * (w ω₂ m₁ * star (w ω₂ m₂)) := by
        ext ω₂
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ by ring
      rw [heq]
      exact integrable_finset_sum_aux Finset.univ fun m₁ _ ↦
        integrable_finset_sum_aux Finset.univ fun m₂ _ ↦
          (hw.integrable_mul_star m₁ m₂).const_mul _
    have h3 : ∀ n : Fin N, Integrable (fun ω₂ ↦ ‖(B ω₁ *ᵥ w ω₂) n‖ ^ 2) P_N := by
      intro n
      have heq : (fun ω₂ ↦ ‖(B ω₁ *ᵥ w ω₂) n‖ ^ 2) =
          fun ω₂ ↦ RCLike.re ((B ω₁ *ᵥ w ω₂) n * star ((B ω₁ *ᵥ w ω₂) n)) := by
        ext ω₂
        simp only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [heq]
      exact (h3_c n).re
    have hint_n : ∀ n : Fin N, Integrable
        (fun ω₂ ↦ ‖a ω₁ n‖ ^ 2 + 2 * RCLike.re (a ω₁ n * star ((B ω₁ *ᵥ w ω₂) n)) +
          ‖(B ω₁ *ᵥ w ω₂) n‖ ^ 2) P_N :=
      fun n ↦ ((h1 n).add (((h2_c n).re).const_mul 2)).add (h3 n)
    simp_rw [hsplit]
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun n _ ↦ hint_n n)]
    have hterm_n : ∀ n : Fin N,
        (∫ ω₂, (‖a ω₁ n‖ ^ 2 + 2 * RCLike.re (a ω₁ n * star ((B ω₁ *ᵥ w ω₂) n)) +
          ‖(B ω₁ *ᵥ w ω₂) n‖ ^ 2) ∂P_N) =
        v_w * (∑ m : Fin M, B ω₁ n m * star (B ω₁ n m)).re + ‖a ω₁ n‖ ^ 2 := by
      intro n
      have ha_add := MeasureTheory.integral_add ((h1 n).add (((h2_c n).re).const_mul 2)) (h3 n)
      have hb_add := MeasureTheory.integral_add (h1 n) (((h2_c n).re).const_mul 2)
      simp only [Pi.add_apply] at ha_add hb_add
      rw [ha_add, hb_add]
      have hi1 : ∫ _ : Ω_N, ‖a ω₁ n‖ ^ 2 ∂P_N = ‖a ω₁ n‖ ^ 2 := by simp
      have hi2 : ∫ ω₂, 2 * RCLike.re (a ω₁ n * star ((B ω₁ *ᵥ w ω₂) n)) ∂P_N = 0 := by
        rw [MeasureTheory.integral_const_mul, integral_re (h2_c n)]
        have hzero : ∫ ω₂, a ω₁ n * star ((B ω₁ *ᵥ w ω₂) n) ∂P_N = 0 := by
          have heq : (fun ω₂ ↦ a ω₁ n * star ((B ω₁ *ᵥ w ω₂) n)) =
              fun ω₂ ↦ ∑ m : Fin M, (a ω₁ n * star (B ω₁ n m)) * star (w ω₂ m) := by
            ext ω₂
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
          rw [heq, MeasureTheory.integral_finsetSum Finset.univ (fun m _ ↦ ?_)]
          · refine Finset.sum_eq_zero fun m _ ↦ ?_
            rw [MeasureTheory.integral_const_mul]
            have hconj : ∫ ω₂, star (w ω₂ m) ∂P_N = 0 := by
              simpa only [RCLike.star_def, hw.integral_eq_zero m, map_zero] using
                (integral_conj (f := fun ω₂ ↦ w ω₂ m) (μ := P_N))
            rw [hconj, mul_zero]
          · have hstar : Integrable (fun ω₂ ↦ star (w ω₂ m)) P_N :=
              ⟨continuous_star.comp_aestronglyMeasurable (hw.integrable m).1,
                by simpa [HasFiniteIntegral] using (hw.integrable m).2⟩
            exact hstar.const_mul _
        rw [hzero]
        simp
      have hi3 : ∫ ω₂, ‖(B ω₁ *ᵥ w ω₂) n‖ ^ 2 ∂P_N =
          v_w * (∑ m : Fin M, B ω₁ n m * star (B ω₁ n m)).re := by
        have heq : (fun ω₂ ↦ ‖(B ω₁ *ᵥ w ω₂) n‖ ^ 2) =
            fun ω₂ ↦ RCLike.re ((B ω₁ *ᵥ w ω₂) n * star ((B ω₁ *ᵥ w ω₂) n)) := by
          ext ω₂
          simp only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
            Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [heq, integral_re (h3_c n)]
        have hmul_eq : (fun ω₂ ↦ (B ω₁ *ᵥ w ω₂) n * star ((B ω₁ *ᵥ w ω₂) n)) =
            fun ω₂ ↦ (∑ m : Fin M, B ω₁ n m * w ω₂ m) * star (∑ m : Fin M, B ω₁ n m * w ω₂ m) := by
          ext ω₂; simp [Matrix.mulVec, dotProduct]
        rw [hmul_eq, hw.integral_sum_mul_star_sum (fun m ↦ B ω₁ n m) (fun m ↦ B ω₁ n m)]
        rw [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.re_sum]
      rw [hi1, hi2, hi3]
      ring
    simp_rw [hterm_n, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]
    rfl
  change ∫ ω : Ω_H × Ω_N, f ω ∂(P_H.prod P_N) = _
  rw [MeasureTheory.integral_prod f hf_int]
  simp_rw [hinner]
  have hadd := MeasureTheory.integral_add (hB_int_sq.const_mul v_w) ha_int_sq
  rw [hadd, MeasureTheory.integral_const_mul]

end MatrixTraceHelpers

end Papers.arxiv_2101_03314

