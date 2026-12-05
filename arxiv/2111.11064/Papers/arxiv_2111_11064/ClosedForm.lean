module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Koller, Benedikt Fesl, Nurettin
   Turan, Wolfgang Utschick, "An Asymptotically Optimal Approximation of the Conditional Mean
   Channel Estimator based on Gaussian Mixture Models", arXiv:2111.11064 (v1),
   https://arxiv.org/abs/2111.11064. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11064.Defs
public import PaperLib.Probability.Distributions.GaussianMixture.ProperComplex

/-!
# Closed-Form GMM Channel Estimator via Responsibilities and Component LMMSE

This module formalizes the `K`-component proper complex Gaussian mixture model (GMM) channel
density `f_h^(K)`, its induced marginal receive-signal density `f_y^(K)` and posterior channel
density `f_{h|y}^(K)`, the conditional mean estimator `ĥ^(K)(y) = ∫ h f_{h|y}^(K)(h | y) dh`,
and its exact closed-form evaluation as a responsibility-weighted sum of component linear minimum
mean-square error (LMMSE) estimators under standard Lean axioms. It also establishes the
single-component (`K = 1`) zero-mean Wiener/LMMSE specialization `(C₀ (C₀ + S)⁻¹) y`.

## Main declarations

* `Papers.arxiv_2111_11064.pos_of_stdSimplex`: existence of a simplex weight vector on `Fin K`
  forces `0 < K`.
* `Papers.arxiv_2111_11064.gmmChannelPDF`: `K`-component proper complex Gaussian mixture channel
  density `f_h^(K)`.
* `Papers.arxiv_2111_11064.gmmObsPDF`, `Papers.arxiv_2111_11064.gmmCondChannelPDF`, and
  `Papers.arxiv_2111_11064.gmmCondMeanEstimator`: receive-signal density `f_y^(K)`, posterior
  channel density `f_{h|y}^(K)`, and integral conditional mean estimator `ĥ^(K)`.
* `Papers.arxiv_2111_11064.gmmObsPDF_eq_sum` and
  `Papers.arxiv_2111_11064.gmmObsPDF_eq_gmmChannelPDF`: closed-form Gaussian mixture identity
  for the marginal observation density `f_y^(K)` with component covariances `C_k + S`.
* `Papers.arxiv_2111_11064.componentLMMSE` and
  `Papers.arxiv_2111_11064.condMeanEstimator_singleGaussian_eq_componentLMMSE`: component LMMSE
  formula `(C_k (C_k + S)⁻¹) (y - μ_k) + μ_k` derived from the conditional expectation integral.
* `Papers.arxiv_2111_11064.gmmResponsibility` and
  `Papers.arxiv_2111_11064.sum_gmmResponsibility_eq_one`: posterior component responsibilities
  `p(k | y)` and their simplex normalization.
* `Papers.arxiv_2111_11064.gmmClosedFormEstimator`,
  `Papers.arxiv_2111_11064.gmmCondMeanEstimator_eq_sum`, and
  `Papers.arxiv_2111_11064.gmmCondMeanEstimator_eq_closedForm`: closed-form total-expectation
  theorem identifying the integral estimator `ĥ^(K)` with the responsibility-weighted LMMSE sum.
* `Papers.arxiv_2111_11064.gmmCondMeanEstimator_fin_one_zero`: `K = 1` zero-mean LMMSE
  specialization `ĥ^(1)(y) = C₀ (C₀ + S)⁻¹ y`.

## Source correspondence

* `arXiv:2111.11064v1`, Section 3.1 (``, ``,
  ``, ``, ``,
  ``, lines 227–277) and Section 4.2–4.3 (single-Gaussian LMMSE
  baseline and `K = 1` specialization, lines 476–478, 506, 583).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_11064

open Convexity MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology
open TauCeti TauCeti.Probability

/-! ### Simplex Weight Preliminaries and `K`-Component GMM Channel PDF -/

private lemma sum_weights_eq_one {κ : Type*} [Fintype κ] (p : StdSimplex ℝ≥0 κ) :
    ∑ k : κ, p.weights k = 1 := by simp

/-- Any standard simplex weight vector on `Fin K` witnesses `0 < K`. -/
theorem pos_of_stdSimplex {K : ℕ} (p : StdSimplex ℝ≥0 (Fin K)) : 0 < K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hsum := sum_weights_eq_one p; simp at hsum
  · exact hK

private lemma exists_pos_weight {K : ℕ} (p : StdSimplex ℝ≥0 (Fin K)) :
    ∃ k : Fin K, 0 < p.weights k := by
  by_contra! hall
  have hzero : ∀ k : Fin K, p.weights k = 0 := fun k ↦ nonpos_iff_eq_zero.mp (hall k)
  have hsum := sum_weights_eq_one p; simp [hzero] at hsum

private lemma integrable_sum_finset {α κ E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {ν : Measure α} (s : Finset κ) {f : κ → α → E} (hf : ∀ k ∈ s, Integrable (f k) ν) :
    Integrable (fun a ↦ ∑ k ∈ s, f k a) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k₀ s hk₀ ih =>
    simp_rw [Finset.sum_insert hk₀]
    exact (hf k₀ (Finset.mem_insert_self k₀ s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integral_sum_finset {α κ E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure α} (s : Finset κ) {f : κ → α → E}
    (hf : ∀ k ∈ s, Integrable (f k) ν) :
    ∫ a, (∑ k ∈ s, f k a) ∂ν = ∑ k ∈ s, ∫ a, f k a ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k₀ s hk₀ ih =>
    have hk := hf k₀ (Finset.mem_insert_self k₀ s)
    have hs : ∀ k ∈ s, Integrable (f k) ν := fun k h ↦ hf k (Finset.mem_insert_of_mem h)
    simp_rw [Finset.sum_insert hk₀]
    rw [integral_add hk (integrable_sum_finset s hs), ih hs]

/-- `K`-component proper complex Gaussian mixture channel probability density
`f_h^(K)(h) = ∑_{k=1}^K p(k) 𝒩_ℂ(h; μ_k, C_k)`. -/
noncomputable def gmmChannelPDF {N K : ℕ} (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ)
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (h : Fin N → ℂ) : ℝ :=
  ProbabilityTheory.properComplexGaussianMixturePDFReal p μ C h

/-- Equality of `gmmChannelPDF` and `ProbabilityTheory.properComplexGaussianMixturePDFReal`. -/
theorem gmmChannelPDF_eq_properComplexGaussianMixturePDFReal {N K : ℕ}
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    gmmChannelPDF p μ C = ProbabilityTheory.properComplexGaussianMixturePDFReal p μ C := by rfl
theorem gmmChannelPDF_def {N K : ℕ} (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ)
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) : gmmChannelPDF p μ C =
      fun h ↦ ∑ k : Fin K, (p.weights k : ℝ) * properComplexGaussianPDFReal (μ k) (C k) h :=
  ProbabilityTheory.properComplexGaussianMixturePDFReal_def p μ C
@[simp] theorem gmmChannelPDF_apply {N K : ℕ} (p : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (h : Fin N → ℂ) :
    gmmChannelPDF p μ C h =
      ∑ k : Fin K, (p.weights k : ℝ) * properComplexGaussianPDFReal (μ k) (C k) h :=
  ProbabilityTheory.properComplexGaussianMixturePDFReal_apply p μ C h

/-- The GMM channel density `gmmChannelPDF` is everywhere nonnegative. -/
theorem gmmChannelPDF_nonneg {N K : ℕ} (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ)
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (h : Fin N → ℂ) : 0 ≤ gmmChannelPDF p μ C h :=
  ProbabilityTheory.properComplexGaussianMixturePDFReal_nonneg p μ C h

/-- Strict positivity everywhere of `gmmChannelPDF` when every positive-weight component has
positive-definite covariance. -/
theorem gmmChannelPDF_pos {N K : ℕ} {p : StdSimplex ℝ≥0 (Fin K)} (μ : Fin K → Fin N → ℂ)
    {C : Fin K → Matrix (Fin N) (Fin N) ℂ} (hC : ∀ k, 0 < p.weights k → (C k).PosDef)
    (h : Fin N → ℂ) : 0 < gmmChannelPDF p μ C h := by
  obtain ⟨k, hk⟩ := exists_pos_weight p
  exact ProbabilityTheory.properComplexGaussianMixturePDFReal_pos ⟨k, hk, hC k hk⟩ h

/-- Continuity of `gmmChannelPDF` on `ℂ^N`. -/
@[fun_prop] theorem continuous_gmmChannelPDF {N K : ℕ} (p : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    Continuous (gmmChannelPDF p μ C) :=
  ProbabilityTheory.continuous_properComplexGaussianMixturePDFReal p μ C

/-- Measurability of `gmmChannelPDF` on `ℂ^N`. -/
@[fun_prop] theorem measurable_gmmChannelPDF {N K : ℕ} (p : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    Measurable (gmmChannelPDF p μ C) :=
  ProbabilityTheory.measurable_properComplexGaussianMixturePDFReal p μ C

/-- Upper boundedness of the range of `gmmChannelPDF`. -/
theorem bddAbove_range_gmmChannelPDF {N K : ℕ} (p : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    BddAbove (Set.range (gmmChannelPDF p μ C)) :=
  ProbabilityTheory.bddAbove_range_properComplexGaussianMixturePDFReal p μ C

/-- Uniform global upper bound on `|gmmChannelPDF p μ C h|` across `ℂ^N`. -/
theorem exists_abs_gmmChannelPDF_le {N K : ℕ} (p : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    ∃ M ≥ 0, ∀ h, |gmmChannelPDF p μ C h| ≤ M := by
  refine ⟨∑ k : Fin K, (p.weights k : ℝ) * properComplexGaussianPDFReal (μ k) (C k) (μ k),
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (NNReal.coe_nonneg _)
      (properComplexGaussianPDFReal_nonneg (μ k) (C k) (μ k)), fun h ↦ ?_⟩
  rw [abs_of_nonneg (gmmChannelPDF_nonneg p μ C h), gmmChannelPDF_apply]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (properComplexGaussianPDFReal_le (μ k) (C k) h) (NNReal.coe_nonneg _)

/-- Decay of `gmmChannelPDF` to zero along the cocompact filter on `ℂ^N`. -/
theorem tendsto_gmmChannelPDF_cocompact {N K : ℕ} (p : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    Tendsto (gmmChannelPDF p μ C) (cocompact (Fin N → ℂ)) (𝓝 0) :=
  ProbabilityTheory.tendsto_properComplexGaussianMixturePDFReal_cocompact p μ C

/-- Lebesgue integrability of `gmmChannelPDF` on `ℂ^N`. -/
theorem integrable_gmmChannelPDF {N K : ℕ} (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ)
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) : Integrable (gmmChannelPDF p μ C) volume :=
  ProbabilityTheory.integrable_properComplexGaussianMixturePDFReal p μ C

/-- Unit Lebesgue integral `∫ h, gmmChannelPDF p μ C h = 1` when every positive-weight component
has positive-definite covariance. -/
theorem integral_gmmChannelPDF_eq_one {N K : ℕ} {p : StdSimplex ℝ≥0 (Fin K)}
    (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hC : ∀ k, 0 < p.weights k → (C k).PosDef) : ∫ h, gmmChannelPDF p μ C h = 1 :=
  ProbabilityTheory.integral_properComplexGaussianMixturePDFReal_eq_one (m := μ) hC

/-! ### GMM Receive-Signal PDF, Posterior Channel PDF, and Integral Estimator -/

/-- Marginal receive-signal probability density `f_y^(K)` under the `K`-component GMM channel
prior `gmmChannelPDF p μ C` and additive noise covariance `S`. -/
noncomputable def gmmObsPDF {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (y : Fin N → ℂ) : ℝ := obsPDF S (gmmChannelPDF p μ C) y
theorem gmmObsPDF_def {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (p : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    gmmObsPDF S p μ C = obsPDF S (gmmChannelPDF p μ C) := by rfl
@[simp] theorem gmmObsPDF_apply {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (y : Fin N → ℂ) : gmmObsPDF S p μ C y = obsPDF S (gmmChannelPDF p μ C) y := by rfl

/-- Convolution-integral representation of `gmmObsPDF`. -/
theorem gmmObsPDF_eq_integral {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (y : Fin N → ℂ) : gmmObsPDF S p μ C y = ∫ h, noisePDF S (y - h) * gmmChannelPDF p μ C h :=
  obsPDF_apply S (gmmChannelPDF p μ C) y

/-- Nonnegativity of `gmmObsPDF` across `ℂ^N`. -/
theorem gmmObsPDF_nonneg {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (p : StdSimplex ℝ≥0 (Fin K))
    (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) :
    0 ≤ gmmObsPDF S p μ C y :=
  obsPDF_nonneg S (gmmChannelPDF_nonneg p μ C) y

/-- Continuity of `gmmObsPDF` on `ℂ^N`. -/
@[fun_prop] theorem continuous_gmmObsPDF {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    Continuous (gmmObsPDF S p μ C) :=
  continuous_obsPDF S (integrable_gmmChannelPDF p μ C)

/-- Posterior channel density `f_{h|y}^(K)(h | y) = f_n(y - h) f_h^(K)(h) / f_y^(K)(y)` induced by
the `K`-component GMM channel model. -/
noncomputable def gmmCondChannelPDF {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h y : Fin N → ℂ) : ℝ := condChannelPDF S (gmmChannelPDF p μ C) h y
theorem gmmCondChannelPDF_def {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    gmmCondChannelPDF S p μ C = condChannelPDF S (gmmChannelPDF p μ C) := by rfl
@[simp] theorem gmmCondChannelPDF_apply {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h y : Fin N → ℂ) : gmmCondChannelPDF S p μ C h y =
      noisePDF S (y - h) * gmmChannelPDF p μ C h / gmmObsPDF S p μ C y :=
  condChannelPDF_apply S (gmmChannelPDF p μ C) h y

/-- Nonnegativity of `gmmCondChannelPDF`. -/
theorem gmmCondChannelPDF_nonneg {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (h y : Fin N → ℂ) : 0 ≤ gmmCondChannelPDF S p μ C h y :=
  condChannelPDF_nonneg S (gmmChannelPDF_nonneg p μ C) h y

/-- GMM-based conditional mean channel estimator `ĥ^(K)(y) = ∫ f_{h|y}^(K)(h | y) • h dh`. -/
noncomputable def gmmCondMeanEstimator {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (y : Fin N → ℂ) : Fin N → ℂ := condMeanEstimator S (gmmChannelPDF p μ C) y
theorem gmmCondMeanEstimator_def {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    gmmCondMeanEstimator S p μ C = condMeanEstimator S (gmmChannelPDF p μ C) := by rfl
@[simp] theorem gmmCondMeanEstimator_apply {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (y : Fin N → ℂ) : gmmCondMeanEstimator S p μ C y = ∫ h, gmmCondChannelPDF S p μ C h y • h :=
  condMeanEstimator_apply S (gmmChannelPDF p μ C) y

/-- Integrability of `h ↦ gmmCondChannelPDF S p μ C h y • h` for every `y ∈ ℂ^N` when `S` is
positive definite. -/
theorem integrable_gmmCondChannelPDF_smul {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ)
    (C : Fin K → Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) :
    Integrable (fun h ↦ gmmCondChannelPDF S p μ C h y • h) volume := by
  obtain ⟨M, _, hM⟩ := exists_abs_gmmChannelPDF_le p μ C
  rw [gmmCondChannelPDF_def]
  exact integrable_condChannelPDF_smul_of_bdd hS
    (continuous_gmmChannelPDF p μ C).aestronglyMeasurable ⟨M, hM⟩ y

/-! ### Closed-Form GMM Observation Density -/

/-- Closed-form finite-sum evaluation of the GMM receive-signal density `gmmObsPDF` as a weighted
sum of proper complex Gaussian densities with component covariances `C k + S`. -/
theorem gmmObsPDF_eq_sum {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {p : StdSimplex ℝ≥0 (Fin K)} (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, 0 < p.weights k → (C k).PosDef) (y : Fin N → ℂ) :
    gmmObsPDF S p μ C y =
      ∑ k : Fin K, (p.weights k : ℝ) * properComplexGaussianPDFReal (μ k) (C k + S) y := by
  rw [gmmObsPDF_eq_integral]
  have heq : (fun h : Fin N → ℂ ↦ noisePDF S (y - h) * gmmChannelPDF p μ C h) =
      fun h ↦ ∑ k : Fin K, (p.weights k : ℝ) *
        (noisePDF S (y - h) * properComplexGaussianPDFReal (μ k) (C k) h) := by
    ext h; rw [gmmChannelPDF_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun h : Fin N → ℂ ↦ (p.weights k : ℝ) *
        (noisePDF S (y - h) * properComplexGaussianPDFReal (μ k) (C k) h)) volume :=
    fun k _ ↦ (integrable_noisePDF_sub_mul S
      (integrable_properComplexGaussianPDFReal (μ k) (C k)) y).const_mul (p.weights k : ℝ)
  rw [heq, integral_sum_finset Finset.univ hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : 0 < p.weights k
  · rw [integral_const_mul]; simp only [noisePDF_apply]
    rw [ProbabilityTheory.integral_properComplexGaussianPDFReal_zero_sub_mul (hC k hk) hS (μ k) y]
  · simp [nonpos_iff_eq_zero.mp (not_lt.mp hk)]

/-- Specialization of `gmmObsPDF_eq_sum` when all component covariances `C k` are positive
definite. -/
theorem gmmObsPDF_eq_sum_of_posDef {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, (C k).PosDef) (y : Fin N → ℂ) :
    gmmObsPDF S p μ C y =
      ∑ k : Fin K, (p.weights k : ℝ) * properComplexGaussianPDFReal (μ k) (C k + S) y :=
  gmmObsPDF_eq_sum μ hS (fun k _ ↦ hC k) y

/-- The receive-signal density `gmmObsPDF S p μ C` is itself a `K`-component proper complex
Gaussian mixture density with mixing weights `p`, means `μ`, and covariances `C k + S`. -/
theorem gmmObsPDF_eq_gmmChannelPDF {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {p : StdSimplex ℝ≥0 (Fin K)} (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, 0 < p.weights k → (C k).PosDef) (y : Fin N → ℂ) :
    gmmObsPDF S p μ C y = gmmChannelPDF p μ (fun k ↦ C k + S) y := by
  rw [gmmObsPDF_eq_sum μ hS hC y, gmmChannelPDF_apply]

/-- Strict positivity everywhere of `gmmObsPDF S p μ C` when `S` is positive definite and every
positive-weight component covariance `C k` is positive definite. -/
theorem gmmObsPDF_pos {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {p : StdSimplex ℝ≥0 (Fin K)} (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, 0 < p.weights k → (C k).PosDef) (y : Fin N → ℂ) :
    0 < gmmObsPDF S p μ C y := by
  rw [gmmObsPDF_eq_gmmChannelPDF μ hS hC y]
  exact gmmChannelPDF_pos μ (fun k hk ↦ (hC k hk).add hS) y

/-- Specialization of `gmmObsPDF_pos` when all component covariances `C k` are positive
definite. -/
theorem gmmObsPDF_pos_of_posDef {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, (C k).PosDef) (y : Fin N → ℂ) : 0 < gmmObsPDF S p μ C y :=
  gmmObsPDF_pos μ hS (fun k _ ↦ hC k) y

/-! ### Component LMMSE Conditional Mean -/

/-- Component linear minimum mean-square error (LMMSE) estimator
`E^(K)[h | y, k] = C_k (C_k + S)⁻¹ (y - μ_k) + μ_k` for a proper complex Gaussian component with
mean `μ_k` and covariance `C_k` under additive noise covariance `S`. -/
noncomputable def componentLMMSE {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (μ_k : Fin N → ℂ)
    (C_k : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) : Fin N → ℂ :=
  (C_k * (C_k + S)⁻¹) *ᵥ (y - μ_k) + μ_k
theorem componentLMMSE_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (μ_k : Fin N → ℂ)
    (C_k : Matrix (Fin N) (Fin N) ℂ) :
    componentLMMSE S μ_k C_k = fun y ↦ (C_k * (C_k + S)⁻¹) *ᵥ (y - μ_k) + μ_k := by rfl
@[simp] theorem componentLMMSE_apply {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (μ_k : Fin N → ℂ)
    (C_k : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) :
    componentLMMSE S μ_k C_k y = (C_k * (C_k + S)⁻¹) *ᵥ (y - μ_k) + μ_k := by rfl

/-- Equality of `componentLMMSE` and `ProbabilityTheory.properComplexGaussianPosteriorMean`. -/
theorem componentLMMSE_eq_posteriorMean {N : ℕ} (S : Matrix (Fin N) (Fin N) ℂ) (μ_k : Fin N → ℂ)
    (C_k : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) : componentLMMSE S μ_k C_k y =
      ProbabilityTheory.properComplexGaussianPosteriorMean C_k S μ_k y := by
  rw [componentLMMSE_apply, ProbabilityTheory.properComplexGaussianPosteriorMean_def]

/-- Exact evaluation of the single-component Gaussian posterior mean integral to
`componentLMMSE`. -/
theorem integral_singleGaussian_condMean_eq_componentLMMSE {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (μ_k : Fin N → ℂ) {C_k : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosDef) (hCk : C_k.PosDef)
    (y : Fin N → ℂ) :
    ∫ h, (noisePDF S (y - h) * properComplexGaussianPDFReal μ_k C_k h /
        properComplexGaussianPDFReal μ_k (C_k + S) y) • h = componentLMMSE S μ_k C_k y := by
  simp only [noisePDF_apply]
  rw [ProbabilityTheory.integral_properComplexGaussianPDFReal_condMean_eq hCk hS μ_k y,
    ← componentLMMSE_eq_posteriorMean]

/-- For a single proper complex Gaussian channel density `𝒩_ℂ(μ_k, C_k)` with positive-definite
`C_k` and noise covariance `S`, `condMeanEstimator` equals `componentLMMSE S μ_k C_k`. -/
theorem condMeanEstimator_singleGaussian_eq_componentLMMSE {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (μ_k : Fin N → ℂ) {C_k : Matrix (Fin N) (Fin N) ℂ} (hS : S.PosDef) (hCk : C_k.PosDef)
    (y : Fin N → ℂ) : condMeanEstimator S (properComplexGaussianPDFReal μ_k C_k) y =
      componentLMMSE S μ_k C_k y := by
  have hobs : obsPDF S (properComplexGaussianPDFReal μ_k C_k) y =
      properComplexGaussianPDFReal μ_k (C_k + S) y := by
    rw [obsPDF_apply]; simp only [noisePDF_apply]
    exact ProbabilityTheory.integral_properComplexGaussianPDFReal_zero_sub_mul hCk hS μ_k y
  rw [condMeanEstimator_apply]; simp_rw [condChannelPDF_apply, hobs]
  exact integral_singleGaussian_condMean_eq_componentLMMSE μ_k hS hCk y

/-! ### Posterior Component Responsibilities -/

/-- Posterior responsibility `p(k | y)` of GMM component `k` given observation `y`:
`p(k) 𝒩_ℂ(y; μ_k, C_k + S) / ∑_i p(i) 𝒩_ℂ(y; μ_i, C_i + S)`. -/
noncomputable def gmmResponsibility {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) (y : Fin N → ℂ) : ℝ :=
  (p.weights k : ℝ) * properComplexGaussianPDFReal (μ k) (C k + S) y /
    ∑ i : Fin K, (p.weights i : ℝ) * properComplexGaussianPDFReal (μ i) (C i + S) y
theorem gmmResponsibility_def {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) : gmmResponsibility S p μ C k = fun y ↦
      (p.weights k : ℝ) * properComplexGaussianPDFReal (μ k) (C k + S) y /
        ∑ i : Fin K, (p.weights i : ℝ) * properComplexGaussianPDFReal (μ i) (C i + S) y := by rfl
@[simp] theorem gmmResponsibility_apply {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) (y : Fin N → ℂ) : gmmResponsibility S p μ C k y =
      (p.weights k : ℝ) * properComplexGaussianPDFReal (μ k) (C k + S) y /
        ∑ i : Fin K, (p.weights i : ℝ) * properComplexGaussianPDFReal (μ i) (C i + S) y := by rfl

/-- Representation of `gmmResponsibility` with denominator `gmmObsPDF S p μ C y`. -/
theorem gmmResponsibility_eq_div_gmmObsPDF {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {p : StdSimplex ℝ≥0 (Fin K)} (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, 0 < p.weights k → (C k).PosDef) (k : Fin K) (y : Fin N → ℂ) :
    gmmResponsibility S p μ C k y =
      (p.weights k : ℝ) * properComplexGaussianPDFReal (μ k) (C k + S) y /
        gmmObsPDF S p μ C y := by
  rw [gmmResponsibility_apply, gmmObsPDF_eq_sum μ hS hC y]

/-- Nonnegativity of posterior responsibilities `gmmResponsibility`. -/
theorem gmmResponsibility_nonneg {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) (y : Fin N → ℂ) : 0 ≤ gmmResponsibility S p μ C k y :=
  div_nonneg
    (mul_nonneg (NNReal.coe_nonneg _) (properComplexGaussianPDFReal_nonneg (μ k) (C k + S) y))
    (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (properComplexGaussianPDFReal_nonneg (μ i) (C i + S) y))

/-- Every posterior responsibility `gmmResponsibility` is bounded above by `1`. -/
theorem gmmResponsibility_le_one {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) (y : Fin N → ℂ) : gmmResponsibility S p μ C k y ≤ 1 := by
  rw [gmmResponsibility_apply]
  refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (properComplexGaussianPDFReal_nonneg (μ i) (C i + S) y))
  exact Finset.single_le_sum (fun i _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (properComplexGaussianPDFReal_nonneg (μ i) (C i + S) y))
    (Finset.mem_univ k)

/-- Any zero-weight component has zero posterior responsibility everywhere. -/
theorem gmmResponsibility_eq_zero_of_weight_eq_zero {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    {p : StdSimplex ℝ≥0 (Fin K)} (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    {k : Fin K} (hk : p.weights k = 0) (y : Fin N → ℂ) : gmmResponsibility S p μ C k y = 0 := by
  simp [hk]

/-- For every `y ∈ ℂ^N`, the posterior responsibilities `gmmResponsibility S p μ C k y` sum to `1`
across `k : Fin K` when `S` and all positive-weight `C k` are positive definite. -/
theorem sum_gmmResponsibility_eq_one {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {p : StdSimplex ℝ≥0 (Fin K)} (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, 0 < p.weights k → (C k).PosDef) (y : Fin N → ℂ) :
    ∑ k : Fin K, gmmResponsibility S p μ C k y = 1 := by
  simp_rw [gmmResponsibility_eq_div_gmmObsPDF μ hS hC _ y, ← Finset.sum_div,
    ← gmmObsPDF_eq_sum μ hS hC y]
  exact div_self (gmmObsPDF_pos μ hS hC y).ne'

/-- Specialization of `sum_gmmResponsibility_eq_one` when all component covariances `C k` are
positive definite. -/
theorem sum_gmmResponsibility_eq_one_of_posDef {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, (C k).PosDef) (y : Fin N → ℂ) :
    ∑ k : Fin K, gmmResponsibility S p μ C k y = 1 :=
  sum_gmmResponsibility_eq_one μ hS (fun k _ ↦ hC k) y

/-! ### Closed-Form Total-Expectation Theorem -/

/-- Closed-form GMM channel estimator `∑_{k=1}^K p(k | y) • (C_k (C_k + S)⁻¹ (y - μ_k) + μ_k)`. -/
noncomputable def gmmClosedFormEstimator {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (y : Fin N → ℂ) : Fin N → ℂ :=
  ∑ k : Fin K, gmmResponsibility S p μ C k y • componentLMMSE S (μ k) (C k) y
theorem gmmClosedFormEstimator_def {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    gmmClosedFormEstimator S p μ C =
      fun y ↦ ∑ k : Fin K, gmmResponsibility S p μ C k y • componentLMMSE S (μ k) (C k) y := by
  rfl
@[simp] theorem gmmClosedFormEstimator_apply {N K : ℕ} (S : Matrix (Fin N) (Fin N) ℂ)
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) (C : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (y : Fin N → ℂ) : gmmClosedFormEstimator S p μ C y =
      ∑ k : Fin K, gmmResponsibility S p μ C k y • componentLMMSE S (μ k) (C k) y := by rfl

/-- **Closed-Form GMM Channel Estimator Theorem**: for positive-definite noise covariance `S` and
positive-definite covariances `C k` on all positive-weight components, the conditional mean
integral estimator `gmmCondMeanEstimator S p μ C y` equals the responsibility-weighted sum of
component LMMSE estimators at every observation `y ∈ ℂ^N`. -/
theorem gmmCondMeanEstimator_eq_sum {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {p : StdSimplex ℝ≥0 (Fin K)} (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, 0 < p.weights k → (C k).PosDef) (y : Fin N → ℂ) :
    gmmCondMeanEstimator S p μ C y =
      ∑ k : Fin K, gmmResponsibility S p μ C k y • componentLMMSE S (μ k) (C k) y := by
  let term : Fin K → (Fin N → ℂ) → (Fin N → ℂ) := fun k h ↦
    ((p.weights k : ℝ) * (noisePDF S (y - h) * properComplexGaussianPDFReal (μ k) (C k) h) /
      gmmObsPDF S p μ C y) • h
  have hpoint : (fun h : Fin N → ℂ ↦ gmmCondChannelPDF S p μ C h y • h) =
      fun h ↦ ∑ k : Fin K, term k h := by
    ext h i
    rw [gmmCondChannelPDF_apply, gmmChannelPDF_apply, Finset.mul_sum, Finset.sum_div,
      Finset.sum_smul]
    simp only [term, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_left_comm]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin K)), Integrable (term k) volume := by
    intro k _
    by_cases hk : 0 < p.weights k
    · have hbase := ProbabilityTheory.integrable_properComplexGaussianPDFReal_zero_sub_mul_smul
        (hC k hk) hS (μ k) y
      have hrew : term k = fun h ↦ ((p.weights k : ℝ) / gmmObsPDF S p μ C y) •
          ((properComplexGaussianPDFReal 0 S (y - h) *
            properComplexGaussianPDFReal (μ k) (C k) h) • h) :=
        funext fun h ↦ by
          dsimp only [term]; rw [noisePDF_apply, smul_smul]; exact congrArg (· • h) (by ring)
      rw [hrew]; exact hbase.smul ((p.weights k : ℝ) / gmmObsPDF S p μ C y)
    · have hw0 : p.weights k = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hk)
      have hzero : term k = fun _ ↦ 0 := by ext h i; simp [term, hw0]
      rw [hzero]; exact integrable_zero _ _ _
  rw [gmmCondMeanEstimator_apply, hpoint, integral_sum_finset Finset.univ hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : 0 < p.weights k
  · have hCk : (C k).PosDef := hC k hk
    have hpk_ne : properComplexGaussianPDFReal (μ k) (C k + S) y ≠ 0 :=
      (properComplexGaussianPDFReal_pos (μ k) y (hCk.add hS)).ne'
    have hfactor : term k = fun h ↦ gmmResponsibility S p μ C k y •
        ((noisePDF S (y - h) * properComplexGaussianPDFReal (μ k) (C k) h /
          properComplexGaussianPDFReal (μ k) (C k + S) y) • h) :=
      funext fun h ↦ by
        dsimp only [term]; rw [smul_smul, gmmResponsibility_eq_div_gmmObsPDF μ hS hC k y]
        exact congrArg (· • h) (by field_simp [hpk_ne])
    rw [hfactor, integral_smul, integral_singleGaussian_condMean_eq_componentLMMSE (μ k) hS hCk y]
  · have hw0 : p.weights k = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hk)
    have hzero : term k = fun _ ↦ 0 := by ext h i; simp [term, hw0]
    rw [hzero, integral_zero, gmmResponsibility_eq_zero_of_weight_eq_zero S μ C hw0 y, zero_smul]

/-- Function-level identity equating `gmmCondMeanEstimator` and `gmmClosedFormEstimator`. -/
theorem gmmCondMeanEstimator_eq_closedForm {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    {p : StdSimplex ℝ≥0 (Fin K)} (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, 0 < p.weights k → (C k).PosDef) :
    gmmCondMeanEstimator S p μ C = gmmClosedFormEstimator S p μ C :=
  funext fun y ↦ gmmCondMeanEstimator_eq_sum μ hS hC y

/-- Specialization of `gmmCondMeanEstimator_eq_sum` when all component covariances `C k` are
positive definite. -/
theorem gmmCondMeanEstimator_eq_sum_of_posDef {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, (C k).PosDef) (y : Fin N → ℂ) :
    gmmCondMeanEstimator S p μ C y =
      ∑ k : Fin K, gmmResponsibility S p μ C k y • componentLMMSE S (μ k) (C k) y :=
  gmmCondMeanEstimator_eq_sum μ hS (fun k _ ↦ hC k) y

/-- Specialization of `gmmCondMeanEstimator_eq_closedForm` when all component covariances `C k`
are positive definite. -/
theorem gmmCondMeanEstimator_eq_closedForm_of_posDef {N K : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (p : StdSimplex ℝ≥0 (Fin K)) (μ : Fin K → Fin N → ℂ) {C : Fin K → Matrix (Fin N) (Fin N) ℂ}
    (hS : S.PosDef) (hC : ∀ k, (C k).PosDef) :
    gmmCondMeanEstimator S p μ C = gmmClosedFormEstimator S p μ C :=
  gmmCondMeanEstimator_eq_closedForm μ hS (fun k _ ↦ hC k)

/-! ### Single-Component (`K = 1`) LMMSE Specializations -/

/-- For a single-component (`K = 1`) GMM with mean `μ₀` and positive-definite covariance `C₀`, the
GMM conditional mean estimator reduces to `componentLMMSE S μ₀ C₀`. -/
theorem gmmCondMeanEstimator_fin_one {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (p : StdSimplex ℝ≥0 (Fin 1)) (μ₀ : Fin N → ℂ) {C₀ : Matrix (Fin N) (Fin N) ℂ}
    (hC₀ : C₀.PosDef) (hS : S.PosDef) (y : Fin N → ℂ) :
    gmmCondMeanEstimator S p (fun _ ↦ μ₀) (fun _ ↦ C₀) y = componentLMMSE S μ₀ C₀ y := by
  have hresp : gmmResponsibility S p (fun _ ↦ μ₀) (fun _ ↦ C₀) 0 y = 1 := by
    simpa only [Fin.sum_univ_one] using
      sum_gmmResponsibility_eq_one_of_posDef p (fun _ ↦ μ₀) hS (fun _ ↦ hC₀) y
  rw [gmmCondMeanEstimator_eq_sum_of_posDef p (fun _ ↦ μ₀) hS (fun _ ↦ hC₀) y, Fin.sum_univ_one,
    hresp, one_smul]

/-- For a single-component (`K = 1`) zero-mean GMM with positive-definite covariance `C₀`, the GMM
conditional mean channel estimator equals the linear Wiener / LMMSE filter
`(C₀ * (C₀ + S)⁻¹) *ᵥ y`. -/
theorem gmmCondMeanEstimator_fin_one_zero {N : ℕ} {S : Matrix (Fin N) (Fin N) ℂ}
    (p : StdSimplex ℝ≥0 (Fin 1)) {C₀ : Matrix (Fin N) (Fin N) ℂ}
    (hC₀ : C₀.PosDef) (hS : S.PosDef) (y : Fin N → ℂ) :
    gmmCondMeanEstimator S p (fun _ ↦ 0) (fun _ ↦ C₀) y = (C₀ * (C₀ + S)⁻¹) *ᵥ y := by
  rw [gmmCondMeanEstimator_fin_one p 0 hC₀ hS y, componentLMMSE_apply]; simp

end Papers.arxiv_2111_11064
end
