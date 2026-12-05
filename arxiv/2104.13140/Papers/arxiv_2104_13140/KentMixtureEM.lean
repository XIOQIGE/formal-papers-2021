module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanti V. Mardia, Stuart Barber, Philippa M.
   Burdett, John T. Kent, Thomas Hamelryck, "Mixture models for spherical data with applications
   to protein bioinformatics", arXiv:2104.13140, https://arxiv.org/abs/2104.13140. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13140.KentDistribution
public import Papers.arxiv_2104_13140.KentMLE

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Kent Mixture Models, EM Algorithm Monotonicity, AIC Selection, and Classification Metrics

Formalization of the finite Kent mixture model (Eq. (9)), latent membership complete-data
log-likelihood (Eq. (10)), E-step posterior responsibilities (Eq. (11)), M-step weighted sample
moments (Eq. (12)) and mixing-weight updates (Eq. (13)), exact EM monotonicity via Gibbs'
inequality, non-normalization of the bivariate normal approximate normalizing constant, AIC
parameter counts, hardened classification misclassification rate, and Hubert–Arabie Adjusted
Rand Index from Mardia, Barber, Burdett, Kent, and Hamelryck (*Mixture models for spherical data
with applications to protein bioinformatics*, `arXiv:2104.13140`, §§1, 3, 4.1, 5.2).

## Main declarations

* `Papers.arxiv_2104_13140.KentComponentParam`,
  `Papers.arxiv_2104_13140.KentComponentParam.uniform`,
  `Papers.arxiv_2104_13140.kentComponentPDF`,
  `Papers.arxiv_2104_13140.kentMixturePDF`,
  `Papers.arxiv_2104_13140.integral_toSphere_kentMixturePDF_eq_one`,
  `Papers.arxiv_2104_13140.kentMixtureMeasure`,
  `Papers.arxiv_2104_13140.isProbabilityMeasure_kentMixtureMeasure`: parameter bundle for a
  Kent (or spherical uniform) mixture component, single-component density `f(x; Ψ_i)`, `g`-component
  mixture density `f(x; Ψ, π)` (Eq. (9)), and its normalized probability measure on `S²`.
* `Papers.arxiv_2104_13140.mixtureLogLik`, `Papers.arxiv_2104_13140.completeDataLogLik`,
  `Papers.arxiv_2104_13140.expectedCompleteLogLik`: observed-data log-likelihood, complete-data
  log-likelihood (Eq. (10)), and expected complete-data log-likelihood `Q`.
* `Papers.arxiv_2104_13140.eStepResp`, `Papers.arxiv_2104_13140.mStepWeights`,
  `Papers.arxiv_2104_13140.mStepWeightedMean`,
  `Papers.arxiv_2104_13140.mStepWeightedSecondMoment`: E-step responsibilities `τ_{ji}`
  (Eq. (11)), M-step mixing proportions `π_i^{(ν+1)}` (Eq. (13)), and weighted sample moments
  (Eq. (12)).
* `Papers.arxiv_2104_13140.sum_mul_log_kentComponentPDF_eq_weighted_sufficient`,
  `Papers.arxiv_2104_13140.expectedCompleteLogLik_eq_sum_weighted_sufficient`,
  `Papers.arxiv_2104_13140.mStepWeights_maximizes_expectedCompleteLogLik`,
  `Papers.arxiv_2104_13140.mixtureLogLik_sub_eq_q_sub_add_kl`,
  `Papers.arxiv_2104_13140.mixtureLogLik_le_of_mStep_ge`,
  `Papers.arxiv_2104_13140.mixtureLogLik_le_emStep`: decomposition of `Q`, exact simplex
  optimality of `mStepWeights`, Dempster–Laird–Rubin identity, and unconditional EM monotonicity.
* `Papers.arxiv_2104_13140.approxKentNormConst`,
  `Papers.arxiv_2104_13140.kentNormConst_zero_lt_approxKentNormConst`,
  `Papers.arxiv_2104_13140.integral_toSphere_approxKentPDF_zero_lt_one`: strict overestimation
  of `c(κ, 0)` and strict sub-unit spherical integral of the bivariate normal approximate density
  (`§1`, `§2.3`).
* `Papers.arxiv_2104_13140.kentMixtureAIC`, `Papers.arxiv_2104_13140.kentOnlyParamCount`,
  `Papers.arxiv_2104_13140.kentPlusUniformParamCount`,
  `Papers.arxiv_2104_13140.paperUniformParamCount`: AIC criterion and parameter counts (`§3.2`).
* `Papers.arxiv_2104_13140.hardenedLabel`, `Papers.arxiv_2104_13140.misclassificationRate`,
  `Papers.arxiv_2104_13140.adjustedRandIndex`: hardened classification, misclassification rate
  (`§4.1`), and Hubert–Arabie Adjusted Rand Index (`§5.2`).

## Source correspondence

* `d23-for-arxiv.tex`, §1 & §2.3 (lines 158–165, 412–414):
  `approxKentNormConst`, `kentNormConst_zero_lt_approxKentNormConst`,
  `integral_toSphere_approxKentPDF_zero_lt_one`.
* `d23-for-arxiv.tex`, §3.1 (Eq. (9), Eq. (10), Eq. (11), lines 453–492): `KentComponentParam`,
  `KentComponentParam.uniform`, `kentComponentPDF`, `kentMixturePDF`,
  `integral_toSphere_kentMixturePDF_eq_one`, `kentMixtureMeasure`,
  `isProbabilityMeasure_kentMixtureMeasure`, `mixtureLogLik`, `completeDataLogLik`, `eStepResp`.
* `d23-for-arxiv.tex`, §3.2 (Eq. (12), Eq. (13), lines 500–550):
  `mStepWeights`, `mStepWeightedMean`, `mStepWeightedSecondMoment`,
  `sum_mul_log_kentComponentPDF_eq_weighted_sufficient`,
  `expectedCompleteLogLik_eq_sum_weighted_sufficient`,
  `mStepWeights_maximizes_expectedCompleteLogLik`, `mixtureLogLik_le_of_mStep_ge`,
  `mixtureLogLik_le_emStep`, `kentMixtureAIC`, `kentOnlyParamCount`,
  `kentPlusUniformParamCount`, `paperUniformParamCount`.
* `d23-for-arxiv.tex`, §4.1 (lines 568–575) & §5.2 (lines
  984–986): `hardenedLabel`, `misclassificationRate`, `adjustedRandIndex`.

## Formalization notes

* In §3.2 (lines 547–549 of `d23-for-arxiv.tex`), when one of `g` mixture components is the
  parameter-free spherical uniform distribution (`f_0(x) = 1/(4π)`) and the remaining `g - 1`
  components are 5-parameter Kent distributions, the text writes `k* = 4g + g - 1 = 5g - 1`
  rather than `5(g - 1) + (g - 1) = 6g - 6` (equivalently `6 g_Kent` for `g_Kent` Kent components
  plus one uniform component, i.e. `g = g_Kent + 1` total components).
  `kentPlusUniformParamCount_zero_ne_paperUniformParamCount_one`,
  `kentPlusUniformParamCount_one_ne_paperUniformParamCount_two`, and
  `kentPlusUniformParamCount_eq_paperUniformParamCount_iff` record this discrepancy.
* In §5.2 Table 5 (lines 956–961 of `d23-for-arxiv.tex`), the `Δ_L = 3`
  row counts `[11, 10, 244, 0]` sum to `265 ≠ 263`, and the printed row totals sum to
  `3625 ≠ 3627`. `table4_row3_sum_ne_printed` and `table4_row_totals_sum_ne_grand_total`
  (retaining the `table4*` identifier prefix) certify these arithmetic discrepancies.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2104_13140

/-! ### 1. Kent Mixture Distribution (Eq. (9)) -/

/-- Parameter vector `Ψ_i = (κ_i, β_i, Γ_i)` for a Kent mixture component. -/
@[ext]
structure KentComponentParam where
  /-- Concentration parameter `κ`. -/
  κ : ℝ
  /-- Ovalness parameter `β`. -/
  β : ℝ
  /-- `3 × 3` orientation matrix `Γ`. -/
  Γ : Matrix (Fin 3) (Fin 3) ℝ

namespace KentComponentParam

/-- Parameter specification `(κ, β, Γ) = (0, 0, I)` corresponding to the spherical uniform
component with constant density `f_0(x) = 1 / (4π)` on `S²` (`§3.1`). -/
def uniform : KentComponentParam where
  κ := 0
  β := 0
  Γ := 1

@[simp] theorem uniform_κ : uniform.κ = 0 := rfl
@[simp] theorem uniform_β : uniform.β = 0 := rfl
@[simp] theorem uniform_Γ : uniform.Γ = 1 := rfl

end KentComponentParam

/-- Unnormalized Kent exponential kernel `exp(κ γ_{(3)}ᵀ x + β ((γ_{(1)}ᵀ x)² - (γ_{(2)}ᵀ x)²))`. -/
noncomputable def kentComponentKernel (Ψ : KentComponentParam)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  kentKernel Ψ.κ Ψ.β Ψ.Γ x

/-- Single-component Kent density `f(x; Ψ_i)` on `S²` (Eq. (2)). -/
noncomputable def kentComponentPDF (Ψ : KentComponentParam)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  kentPDF Ψ.κ Ψ.β Ψ.Γ x

/-- Definitional unfolding of `kentComponentPDF`. -/
theorem kentComponentPDF_def (Ψ : KentComponentParam) (x : EuclideanSpace ℝ (Fin 3)) :
    kentComponentPDF Ψ x = kentComponentKernel Ψ x / kentNormConst Ψ.κ Ψ.β := rfl

/-- `kentComponentPDF Ψ x` is strictly positive for all `Ψ` and `x`. -/
theorem kentComponentPDF_pos (Ψ : KentComponentParam) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < kentComponentPDF Ψ x :=
  kentPDF_pos Ψ.κ Ψ.β Ψ.Γ x

/-- For the uniform component `KentComponentParam.uniform`, `f_0(x) = 1 / (4π)` (`§3.1`). -/
@[simp]
theorem kentComponentPDF_uniform (x : EuclideanSpace ℝ (Fin 3)) :
    kentComponentPDF KentComponentParam.uniform x = (4 * Real.pi)⁻¹ := by
  simp [kentComponentPDF, kentPDF_zero_zero]

/-- Finite `g`-component Kent mixture density `f(x; Ψ, π) = ∑_{i=1}^g π_i f(x; Ψ_i)`
(Eq. (9)). -/
noncomputable def kentMixturePDF {g : ℕ} (π : Fin g → ℝ) (Ψ : Fin g → KentComponentParam)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin g, π i * kentComponentPDF (Ψ i) x

/-- Definitional unfolding of `kentMixturePDF`. -/
theorem kentMixturePDF_def {g : ℕ} (π : Fin g → ℝ) (Ψ : Fin g → KentComponentParam)
    (x : EuclideanSpace ℝ (Fin 3)) :
    kentMixturePDF π Ψ x = ∑ i : Fin g, π i * kentComponentPDF (Ψ i) x := rfl

/-- `kentMixturePDF π Ψ x` is strictly positive whenever `g ≥ 1` and all weights `π_i > 0`. -/
theorem kentMixturePDF_pos {g : ℕ} [NeZero g] {π : Fin g → ℝ} (hπ : ∀ i, 0 < π i)
    (Ψ : Fin g → KentComponentParam) (x : EuclideanSpace ℝ (Fin 3)) :
    0 < kentMixturePDF π Ψ x := by
  rw [kentMixturePDF_def]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hπ i) (kentComponentPDF_pos (Ψ i) x))
    Finset.univ_nonempty

/-- Continuity of `x ↦ kentMixturePDF π Ψ x` on `ℝ³`. -/
theorem continuous_kentMixturePDF {g : ℕ} (π : Fin g → ℝ) (Ψ : Fin g → KentComponentParam) :
    Continuous (kentMixturePDF π Ψ) := by
  have h : ∀ s : Finset (Fin g),
      Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ ∑ i ∈ s, π i * kentComponentPDF (Ψ i) x := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      have ha : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
          π a * kentComponentPDF (Ψ a) x :=
        Continuous.mul continuous_const (continuous_kentPDF (Ψ a).κ (Ψ a).β (Ψ a).Γ)
      exact ha.add ih
  exact h Finset.univ

/-- **Exact spherical normalization of the Kent mixture density (Eq. (9))**: if `∑_i π_i = 1`
and each component orientation `Γ_i ∈ O(3)`, then `∫_{S²} f(x; Ψ, π) dσ(x) = 1`. -/
theorem integral_toSphere_kentMixturePDF_eq_one {g : ℕ}
    {π : Fin g → ℝ} (hπsum : ∑ i : Fin g, π i = 1)
    {Ψ : Fin g → KentComponentParam}
    (hΓ : ∀ i : Fin g, (Ψ i).Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      kentMixturePDF π Ψ (x : EuclideanSpace ℝ (Fin 3)) ∂MeasureTheory.volume.toSphere = 1 := by
  have hsum : ∀ s : Finset (Fin g),
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (∑ i ∈ s, π i * kentComponentPDF (Ψ i) (x : EuclideanSpace ℝ (Fin 3)))
        ∂MeasureTheory.volume.toSphere = ∑ i ∈ s, π i := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      have hcont_a : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          π a * kentComponentPDF (Ψ a) (x : EuclideanSpace ℝ (Fin 3)) :=
        Continuous.mul continuous_const
          ((continuous_kentPDF (Ψ a).κ (Ψ a).β (Ψ a).Γ).comp continuous_subtype_val)
      have hcont_s : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ∑ i ∈ s, π i * kentComponentPDF (Ψ i) (x : EuclideanSpace ℝ (Fin 3)) := by
        have hs : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
            ∑ i ∈ s, π i * kentComponentPDF (Ψ i) x := by
          clear ih ha
          induction s using Finset.cons_induction with
          | empty => simpa using continuous_const
          | cons b t _ iht =>
            simp only [Finset.sum_cons]
            have hb : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
                π b * kentComponentPDF (Ψ b) x :=
              Continuous.mul continuous_const (continuous_kentPDF (Ψ b).κ (Ψ b).β (Ψ b).Γ)
            exact hb.add iht
        exact hs.comp continuous_subtype_val
      simp only [Finset.sum_cons]
      rw [MeasureTheory.integral_add
        (hcont_a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hcont_s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        MeasureTheory.integral_const_mul, ih]
      simp_rw [kentComponentPDF]
      rw [integral_toSphere_kentPDF_eq_one (Ψ a).κ (Ψ a).β (hΓ a), mul_one]
  simpa only [kentMixturePDF_def, hπsum] using hsum Finset.univ

/-- The finite Kent mixture measure on `S² = Metric.sphere 0 1` with density `kentMixturePDF π Ψ`
with respect to the spherical surface measure `MeasureTheory.volume.toSphere` (Eq. (9)). -/
noncomputable def kentMixtureMeasure {g : ℕ} (π : Fin g → ℝ) (Ψ : Fin g → KentComponentParam) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  MeasureTheory.volume.toSphere.withDensity fun x ↦
    ENNReal.ofReal (kentMixturePDF π Ψ (x : EuclideanSpace ℝ (Fin 3)))

/-- Definitional unfolding of `kentMixtureMeasure`. -/
theorem kentMixtureMeasure_def {g : ℕ} (π : Fin g → ℝ) (Ψ : Fin g → KentComponentParam) :
    kentMixtureMeasure π Ψ = MeasureTheory.volume.toSphere.withDensity fun x ↦
      ENNReal.ofReal (kentMixturePDF π Ψ (x : EuclideanSpace ℝ (Fin 3))) := rfl

/-- If `π_i ≥ 0`, `∑_i π_i = 1`, and `Γ_i ∈ O(3)` for all `i`, then `kentMixtureMeasure π Ψ`
is a probability measure on `S²`. -/
theorem isProbabilityMeasure_kentMixtureMeasure {g : ℕ}
    {π : Fin g → ℝ} (hπ : ∀ i, 0 ≤ π i) (hπsum : ∑ i : Fin g, π i = 1)
    {Ψ : Fin g → KentComponentParam}
    (hΓ : ∀ i : Fin g, (Ψ i).Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    IsProbabilityMeasure (kentMixtureMeasure π Ψ) := by
  refine ⟨?_⟩
  rw [kentMixtureMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      kentMixturePDF π Ψ (x : EuclideanSpace ℝ (Fin 3))) MeasureTheory.volume.toSphere :=
    ((continuous_kentMixturePDF π Ψ).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnonneg : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 ≤ kentMixturePDF π Ψ (x : EuclideanSpace ℝ (Fin 3)) := fun x ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ i) (kentComponentPDF_pos (Ψ i) _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg),
    integral_toSphere_kentMixturePDF_eq_one hπsum hΓ, ENNReal.ofReal_one]

/-! ### 2. Observed-Data and Complete-Data Log-Likelihoods (Eq. (10)) -/

/-- Observed-data log-likelihood `ℓ(Ψ, π; x) = ∑_{j=1}^n log f(x_j; Ψ, π)` for a `g`-component
Kent mixture. -/
noncomputable def mixtureLogLik {n g : ℕ} (π : Fin g → ℝ) (Ψ : Fin g → KentComponentParam)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin n, Real.log (kentMixturePDF π Ψ (x j))

/-- Complete-data log-likelihood
`ℓ_c(Ψ, π) = ∑_{i=1}^g ∑_{j=1}^n z_{ji} (log π_i + log f(x_j; Ψ_i))` (Eq. (10)). -/
noncomputable def completeDataLogLik {n g : ℕ} (z : Fin n → Fin g → ℝ)
    (π : Fin g → ℝ) (Ψ : Fin g → KentComponentParam)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin g, ∑ j : Fin n, z j i * (Real.log (π i) + Real.log (kentComponentPDF (Ψ i) (x j)))

/-- Expected complete-data log-likelihood `Q(Ψ, π | Ψ^{(ν)}, π^{(ν)})` given current
posterior membership probabilities `τ_{ji}^{(ν)}`. -/
noncomputable def expectedCompleteLogLik {n g : ℕ} (τ : Fin n → Fin g → ℝ)
    (π : Fin g → ℝ) (Ψ : Fin g → KentComponentParam)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  completeDataLogLik τ π Ψ x

/-! ### 3. E-Step Responsibilities (Eq. (11)) and M-Step Updates (Eq. (13)) -/

/-- E-step posterior membership probability `τ_{ji} = π_i f(x_j; Ψ_i) / ∑_h π_h f(x_j; Ψ_h)`
(Eq. (11)). -/
noncomputable def eStepResp {n g : ℕ} (π : Fin g → ℝ) (Ψ : Fin g → KentComponentParam)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (j : Fin n) (i : Fin g) : ℝ :=
  π i * kentComponentPDF (Ψ i) (x j) / kentMixturePDF π Ψ (x j)

/-- Definitional unfolding of `eStepResp`. -/
theorem eStepResp_def {n g : ℕ} (π : Fin g → ℝ) (Ψ : Fin g → KentComponentParam)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (j : Fin n) (i : Fin g) :
    eStepResp π Ψ x j i = π i * kentComponentPDF (Ψ i) (x j) / kentMixturePDF π Ψ (x j) := rfl

/-- E-step responsibilities are strictly positive when all mixing proportions are positive. -/
theorem eStepResp_pos {n g : ℕ} [NeZero g] {π : Fin g → ℝ} (hπ : ∀ i, 0 < π i)
    (Ψ : Fin g → KentComponentParam) (x : Fin n → EuclideanSpace ℝ (Fin 3))
    (j : Fin n) (i : Fin g) :
    0 < eStepResp π Ψ x j i :=
  div_pos (mul_pos (hπ i) (kentComponentPDF_pos (Ψ i) (x j)))
    (kentMixturePDF_pos hπ Ψ (x j))

/-- For each observation `j`, the E-step responsibilities sum to `1` across components `i`. -/
theorem sum_eStepResp_eq_one {n g : ℕ} [NeZero g] {π : Fin g → ℝ} (hπ : ∀ i, 0 < π i)
    (Ψ : Fin g → KentComponentParam) (x : Fin n → EuclideanSpace ℝ (Fin 3)) (j : Fin n) :
    ∑ i : Fin g, eStepResp π Ψ x j i = 1 := by
  simp only [eStepResp_def, ← Finset.sum_div, ← kentMixturePDF_def]
  exact div_self (kentMixturePDF_pos hπ Ψ (x j)).ne'

/-- M-step mixing proportion update `π_i^{(ν+1)} = (1 / n) ∑_{j=1}^n τ_{ji}^{(ν)}` (Eq. (13)). -/
noncomputable def mStepWeights {n g : ℕ} (τ : Fin n → Fin g → ℝ) (i : Fin g) : ℝ :=
  (∑ j : Fin n, τ j i) / n

/-- Definitional unfolding of `mStepWeights`. -/
theorem mStepWeights_def {n g : ℕ} (τ : Fin n → Fin g → ℝ) (i : Fin g) :
    mStepWeights τ i = (∑ j : Fin n, τ j i) / n := rfl

/-- If `n ≥ 1` and `τ_{ji} > 0` for all `j, i`, then `mStepWeights τ i > 0`. -/
theorem mStepWeights_pos {n g : ℕ} [NeZero n] {τ : Fin n → Fin g → ℝ}
    (hτ : ∀ j i, 0 < τ j i) (i : Fin g) :
    0 < mStepWeights τ i :=
  div_pos (Finset.sum_pos (fun j _ ↦ hτ j i) Finset.univ_nonempty)
    (Nat.cast_pos.mpr (NeZero.pos n))

/-- If `n ≥ 1` and each row `τ j` sums to `1`, then `∑_i mStepWeights τ i = 1`. -/
theorem sum_mStepWeights_eq_one {n g : ℕ} [NeZero n] {τ : Fin n → Fin g → ℝ}
    (hsum : ∀ j : Fin n, ∑ i : Fin g, τ j i = 1) :
    ∑ i : Fin g, mStepWeights τ i = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [mStepWeights_def, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [hsum]

/-- M-step weighted sample mean `x̄_i^{(ν)} = (∑_j τ_{ji} x_j) / (∑_j τ_{ji})` (`§3.2`). -/
noncomputable def mStepWeightedMean {n : ℕ} (w : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (∑ j : Fin n, w j)⁻¹ • ∑ j : Fin n, w j • x j

/-- M-step weighted sample second moment `S_i^{(ν)} = (∑_j τ_{ji} x_j x_j^T) / (∑_j τ_{ji})`
(`§3.2`). -/
noncomputable def mStepWeightedSecondMoment {n : ℕ} (w : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (∑ j : Fin n, w j)⁻¹ • ∑ j : Fin n, w j • Matrix.vecMulVec (x j).ofLp (x j).ofLp

private theorem dotProduct_mulVec_mStepWeightedSecondMoment {n : ℕ} (w : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (mStepWeightedSecondMoment w x *ᵥ v) =
      (∑ j : Fin n, w j)⁻¹ * ∑ j : Fin n, w j * (v ⬝ᵥ (x j).ofLp) ^ 2 := by
  simp only [mStepWeightedSecondMoment, Matrix.smul_mulVec, Matrix.sum_mulVec,
    dotProduct_smul, dotProduct_sum, smul_eq_mul]
  refine congrArg ((∑ j : Fin n, w j)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_three]
  ring

/-- **M-step sufficient-statistic decomposition (`§3.2`)**: for positive component weights `w_j`
with `W = ∑_j w_j > 0`, the weighted component log-likelihood `∑_j w_j log f(x_j; Ψ)` equals
`W * (κ γ_{(3)}ᵀ x̄_w + β (γ_{(1)}ᵀ S_w γ_{(1)} - γ_{(2)}ᵀ S_w γ_{(2)}) - log c(κ, β))`. -/
theorem sum_mul_log_kentComponentPDF_eq_weighted_sufficient {n : ℕ} {w : Fin n → ℝ}
    (hw : ∑ j : Fin n, w j ≠ 0) (Ψ : KentComponentParam)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    ∑ j : Fin n, w j * Real.log (kentComponentPDF Ψ (x j)) =
      (∑ j : Fin n, w j) * (Ψ.κ * (Ψ.Γ.col 2 ⬝ᵥ (mStepWeightedMean w x).ofLp) +
        Ψ.β * ((Ψ.Γ.col 0 ⬝ᵥ (mStepWeightedSecondMoment w x *ᵥ Ψ.Γ.col 0)) -
          (Ψ.Γ.col 1 ⬝ᵥ (mStepWeightedSecondMoment w x *ᵥ Ψ.Γ.col 1))) -
        Real.log (kentNormConst Ψ.κ Ψ.β)) := by
  have hlog : ∀ j : Fin n, Real.log (kentComponentPDF Ψ (x j)) =
      Ψ.κ * (Ψ.Γ.col 2 ⬝ᵥ (x j).ofLp) +
        Ψ.β * ((Ψ.Γ.col 0 ⬝ᵥ (x j).ofLp) ^ 2 - (Ψ.Γ.col 1 ⬝ᵥ (x j).ofLp) ^ 2) -
        Real.log (kentNormConst Ψ.κ Ψ.β) := fun j ↦ by
    rw [kentComponentPDF_def, kentComponentKernel, kentKernel_def,
      Real.log_div (Real.exp_pos _).ne' (kentNormConst_pos _ _).ne', Real.log_exp]
  simp_rw [hlog, mul_sub, mul_add]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    dotProduct_mulVec_mStepWeightedSecondMoment, dotProduct_mulVec_mStepWeightedSecondMoment]
  have hmean : Ψ.Γ.col 2 ⬝ᵥ (mStepWeightedMean w x).ofLp =
      (∑ j : Fin n, w j)⁻¹ * ∑ j : Fin n, w j * (Ψ.Γ.col 2 ⬝ᵥ (x j).ofLp) := by
    rw [mStepWeightedMean, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul]
    have hsum : (∑ j : Fin n, w j • x j).ofLp = ∑ j : Fin n, w j • (x j).ofLp := by
      ext i; simp
    rw [hsum, dotProduct_sum]
    refine congrArg ((∑ j : Fin n, w j)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [dotProduct_smul, smul_eq_mul]
  rw [hmean]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  field_simp [hw]
  simp only [Finset.mul_sum, mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact congrArg (· - (∑ i, w i) * Real.log (kentNormConst Ψ.κ Ψ.β))
    (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- **Full M-step sufficient-statistic decomposition (`§3.2`, lines 515–525)**: the expected
complete-data log-likelihood splits into the mixing-weight term plus per-component weighted Kent
log-likelihoods evaluated through `(mStepWeightedMean, mStepWeightedSecondMoment)`. -/
theorem expectedCompleteLogLik_eq_sum_weighted_sufficient {n g : ℕ}
    {τ : Fin n → Fin g → ℝ} (hτ : ∀ i : Fin g, ∑ j : Fin n, τ j i ≠ 0)
    (π : Fin g → ℝ) (Ψ : Fin g → KentComponentParam)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    expectedCompleteLogLik τ π Ψ x =
      (∑ i : Fin g, (∑ j : Fin n, τ j i) * Real.log (π i)) +
      ∑ i : Fin g, (∑ j : Fin n, τ j i) *
        ((Ψ i).κ * ((Ψ i).Γ.col 2 ⬝ᵥ (mStepWeightedMean (fun j ↦ τ j i) x).ofLp) +
          (Ψ i).β * (((Ψ i).Γ.col 0 ⬝ᵥ
              (mStepWeightedSecondMoment (fun j ↦ τ j i) x *ᵥ (Ψ i).Γ.col 0)) -
            ((Ψ i).Γ.col 1 ⬝ᵥ
              (mStepWeightedSecondMoment (fun j ↦ τ j i) x *ᵥ (Ψ i).Γ.col 1))) -
          Real.log (kentNormConst (Ψ i).κ (Ψ i).β)) := by
  simp only [expectedCompleteLogLik, completeDataLogLik]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_mul_log_kentComponentPDF_eq_weighted_sufficient (hτ i) (Ψ i) x]

/-! ### 4. Gibbs' Inequality and Exact EM Monotonicity (`§1`, `§2.3`, `§3.2`) -/

/-- **Gibbs' inequality**: for positive probability vectors `p, q` on `Fin g`,
`0 ≤ ∑_i p_i log (p_i / q_i)`. -/
theorem gibbs_inequality_fin {g : ℕ} {p q : Fin g → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpsum : ∑ i : Fin g, p i = 1) (hqsum : ∑ i : Fin g, q i = 1) :
    0 ≤ ∑ i : Fin g, p i * Real.log (p i / q i) := by
  have hterm : ∀ i : Fin g, p i - q i ≤ p i * Real.log (p i / q i) := fun i ↦ by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have hneg : -Real.log (q i / p i) = Real.log (p i / q i) := by
      rw [← Real.log_inv, inv_div]
    have hmul : p i * (1 - q i / p i) ≤ p i * Real.log (p i / q i) := by
      refine mul_le_mul_of_nonneg_left ?_ (hp i).le
      linarith
    have hlin : p i * (1 - q i / p i) = p i - q i := by
      field_simp [(hp i).ne']
    linarith
  calc (0 : ℝ) = ∑ i : Fin g, (p i - q i) := by
        rw [Finset.sum_sub_distrib, hpsum, hqsum, sub_self]
    _ ≤ ∑ i : Fin g, p i * Real.log (p i / q i) :=
        Finset.sum_le_sum fun i _ ↦ hterm i

/-- **Exact M-step optimality of `mStepWeights` (Eq. (13))**: among all positive mixing-weight
vectors `π'` summing to `1`, `π̂_i = (1 / n) ∑_j τ_{ji}` maximizes `∑_i (∑_j τ_{ji}) log π'_i`. -/
theorem mStepWeights_maximizes_expectedCompleteLogLik {n g : ℕ} [NeZero n]
    {τ : Fin n → Fin g → ℝ} (hτ : ∀ j i, 0 < τ j i) (hτsum : ∀ j, ∑ i : Fin g, τ j i = 1)
    {π' : Fin g → ℝ} (hπ' : ∀ i, 0 < π' i) (hπ'sum : ∑ i : Fin g, π' i = 1)
    (Ψ : Fin g → KentComponentParam) (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    expectedCompleteLogLik τ π' Ψ x ≤ expectedCompleteLogLik τ (mStepWeights τ) Ψ x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let πhat := mStepWeights τ
  have hπhat_pos : ∀ i, 0 < πhat i := fun i ↦ mStepWeights_pos hτ i
  have hπhat_sum : ∑ i : Fin g, πhat i = 1 := sum_mStepWeights_eq_one hτsum
  have hgibbs := gibbs_inequality_fin hπhat_pos hπ' hπhat_sum hπ'sum
  have hdiff : expectedCompleteLogLik τ πhat Ψ x - expectedCompleteLogLik τ π' Ψ x =
      (n : ℝ) * ∑ i : Fin g, πhat i * Real.log (πhat i / π' i) := by
    simp only [expectedCompleteLogLik, completeDataLogLik, ← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∑ j : Fin n,
        (τ j i * (Real.log (πhat i) + Real.log (kentComponentPDF (Ψ i) (x j))) -
          τ j i * (Real.log (π' i) + Real.log (kentComponentPDF (Ψ i) (x j)))) =
        (∑ j : Fin n, τ j i) * (Real.log (πhat i) - Real.log (π' i)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner, ← Real.log_div (hπhat_pos i).ne' (hπ' i).ne']
    have hw : ∑ j : Fin n, τ j i = (n : ℝ) * πhat i := by
      dsimp only [πhat, mStepWeights_def]
      field_simp [hn_pos.ne']
    rw [hw]; ring
  linarith [mul_nonneg hn_pos.le hgibbs]

/-- **Dempster–Laird–Rubin identity (`§1`, `§3.2`)**: for any current positive parameters
`(π₀, Ψ₀)` with responsibilities `τ₀ = eStepResp π₀ Ψ₀ x` and any candidate positive `(π, Ψ)`,
`ℓ(Ψ, π) - ℓ(Ψ₀, π₀) = (Q(Ψ, π | Ψ₀, π₀) - Q(Ψ₀, π₀ | Ψ₀, π₀)) + ∑_j KL(τ₀_j ‖ τ_j(Ψ, π))`. -/
theorem mixtureLogLik_sub_eq_q_sub_add_kl {n g : ℕ} [NeZero g]
    {π₀ π : Fin g → ℝ} (hπ₀ : ∀ i, 0 < π₀ i) (hπ : ∀ i, 0 < π i)
    (Ψ₀ Ψ : Fin g → KentComponentParam) (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    mixtureLogLik π Ψ x - mixtureLogLik π₀ Ψ₀ x =
      (expectedCompleteLogLik (eStepResp π₀ Ψ₀ x) π Ψ x -
        expectedCompleteLogLik (eStepResp π₀ Ψ₀ x) π₀ Ψ₀ x) +
      ∑ j : Fin n, ∑ i : Fin g,
        eStepResp π₀ Ψ₀ x j i * Real.log (eStepResp π₀ Ψ₀ x j i / eStepResp π Ψ x j i) := by
  let τ₀ := eStepResp π₀ Ψ₀ x
  let τ := eStepResp π Ψ x
  have hsingle : ∀ (π' : Fin g → ℝ) (hπ' : ∀ i, 0 < π' i) (Ψ' : Fin g → KentComponentParam),
      expectedCompleteLogLik τ₀ π' Ψ' x -
        ∑ j : Fin n, ∑ i : Fin g, τ₀ j i * Real.log (eStepResp π' Ψ' x j i) =
      mixtureLogLik π' Ψ' x := by
    intro π' hπ' Ψ'
    simp only [expectedCompleteLogLik, completeDataLogLik, mixtureLogLik]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin g,
        τ₀ j i * (Real.log (π' i) + Real.log (kentComponentPDF (Ψ' i) (x j))) -
          τ₀ j i * Real.log (eStepResp π' Ψ' x j i) =
        τ₀ j i * Real.log (kentMixturePDF π' Ψ' (x j)) := fun i ↦ by
      have hnum : 0 < π' i * kentComponentPDF (Ψ' i) (x j) :=
        mul_pos (hπ' i) (kentComponentPDF_pos (Ψ' i) (x j))
      have hden : 0 < kentMixturePDF π' Ψ' (x j) := kentMixturePDF_pos hπ' Ψ' (x j)
      rw [eStepResp_def, Real.log_div hnum.ne' hden.ne',
        Real.log_mul (hπ' i).ne' (kentComponentPDF_pos (Ψ' i) (x j)).ne']
      ring
    have hsum_j : ∑ i : Fin g,
        (τ₀ j i * (Real.log (π' i) + Real.log (kentComponentPDF (Ψ' i) (x j))) -
          τ₀ j i * Real.log (eStepResp π' Ψ' x j i)) =
        ∑ i : Fin g, τ₀ j i * Real.log (kentMixturePDF π' Ψ' (x j)) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [hsum_j, ← Finset.sum_mul, sum_eStepResp_eq_one hπ₀ Ψ₀ x j, one_mul]
  have h1 := hsingle π hπ Ψ
  have h0 := hsingle π₀ hπ₀ Ψ₀
  have hkl : ∑ j : Fin n, ∑ i : Fin g, τ₀ j i * Real.log (τ₀ j i / τ j i) =
      (∑ j : Fin n, ∑ i : Fin g, τ₀ j i * Real.log (τ₀ j i)) -
        (∑ j : Fin n, ∑ i : Fin g, τ₀ j i * Real.log (τ j i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_div (eStepResp_pos hπ₀ Ψ₀ x j i).ne' (eStepResp_pos hπ Ψ x j i).ne']
    ring
  linarith

/-- **EM Monotonicity Theorem (`§1` lines 160–162, `§3.2`)**: whenever an M-step update `(π, Ψ)`
does not decrease the expected complete-data log-likelihood `Q(· | Ψ₀, π₀)`, the exact observed
mixture log-likelihood satisfies `ℓ(Ψ₀, π₀) ≤ ℓ(Ψ, π)`. -/
theorem mixtureLogLik_le_of_mStep_ge {n g : ℕ} [NeZero g]
    {π₀ π : Fin g → ℝ} (hπ₀ : ∀ i, 0 < π₀ i) (hπ : ∀ i, 0 < π i)
    {Ψ₀ Ψ : Fin g → KentComponentParam} {x : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hq : expectedCompleteLogLik (eStepResp π₀ Ψ₀ x) π₀ Ψ₀ x ≤
      expectedCompleteLogLik (eStepResp π₀ Ψ₀ x) π Ψ x) :
    mixtureLogLik π₀ Ψ₀ x ≤ mixtureLogLik π Ψ x := by
  have hkl_nonneg : 0 ≤ ∑ j : Fin n, ∑ i : Fin g,
      eStepResp π₀ Ψ₀ x j i * Real.log (eStepResp π₀ Ψ₀ x j i / eStepResp π Ψ x j i) :=
    Finset.sum_nonneg fun j _ ↦ gibbs_inequality_fin
      (eStepResp_pos hπ₀ Ψ₀ x j) (eStepResp_pos hπ Ψ x j)
      (sum_eStepResp_eq_one hπ₀ Ψ₀ x j) (sum_eStepResp_eq_one hπ Ψ x j)
  linarith [mixtureLogLik_sub_eq_q_sub_add_kl hπ₀ hπ Ψ₀ Ψ x]

/-- **Full EM Iteration Monotonicity (`§3.2`)**: updating the mixing proportions via `mStepWeights`
(Eq. (13)) and updating the component parameters `Ψ` to improve the component `Q`-objective
guarantees `mixtureLogLik π₀ Ψ₀ x ≤ mixtureLogLik (mStepWeights τ₀) Ψ x`. -/
theorem mixtureLogLik_le_emStep {n g : ℕ} [NeZero n] [NeZero g]
    {π₀ : Fin g → ℝ} (hπ₀ : ∀ i, 0 < π₀ i) (hπ₀sum : ∑ i : Fin g, π₀ i = 1)
    {Ψ₀ Ψ : Fin g → KentComponentParam} {x : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hcomp : expectedCompleteLogLik (eStepResp π₀ Ψ₀ x) π₀ Ψ₀ x ≤
      expectedCompleteLogLik (eStepResp π₀ Ψ₀ x) π₀ Ψ x) :
    mixtureLogLik π₀ Ψ₀ x ≤
      mixtureLogLik (mStepWeights (eStepResp π₀ Ψ₀ x)) Ψ x := by
  let τ₀ := eStepResp π₀ Ψ₀ x
  have hπ1 : ∀ i, 0 < mStepWeights τ₀ i := fun i ↦
    mStepWeights_pos (eStepResp_pos hπ₀ Ψ₀ x) i
  have hw_opt := mStepWeights_maximizes_expectedCompleteLogLik
    (eStepResp_pos hπ₀ Ψ₀ x) (sum_eStepResp_eq_one hπ₀ Ψ₀ x) hπ₀ hπ₀sum Ψ x
  exact mixtureLogLik_le_of_mStep_ge hπ₀ hπ1 (le_trans hcomp hw_opt)

/-! ### 5. Non-Normalization of the Bivariate Normal Approximate Constant (`§1`, `§2.3`) -/

/-- Kent's (1982) high-concentration bivariate normal normalizing constant approximation
`c_approx(κ, β) = 2π exp(κ) / √((κ - 2β)(κ + 2β))` (`§1`, `§2.3`). -/
noncomputable def approxKentNormConst (κ β : ℝ) : ℝ :=
  2 * Real.pi * Real.exp κ / Real.sqrt ((κ - 2 * β) * (κ + 2 * β))

/-- At `β = 0` and every `κ > 0`, the exact Kent normalizing constant `c(κ, 0) = 4π sinh κ / κ`
is strictly smaller than the bivariate normal approximation `c_approx(κ, 0) = 2π exp(κ) / κ`
(`§1` lines 158–165). -/
theorem kentNormConst_zero_lt_approxKentNormConst {κ : ℝ} (hκ : 0 < κ) :
    kentNormConst κ 0 < approxKentNormConst κ 0 := by
  rw [kentNormConst_zero_beta hκ, approxKentNormConst]
  simp only [mul_zero, sub_zero, add_zero, Real.sqrt_mul_self hκ.le]
  have hsinh : 2 * Real.sinh κ < Real.exp κ := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-κ)]
  rw [div_lt_div_iff_of_pos_right hκ]
  nlinarith [Real.pi_pos]

/-- Replacing `c(κ, 0)` by the bivariate normal approximation `approxKentNormConst κ 0` yields a
function on `S²` whose spherical integral is strictly less than `1` for every `κ > 0` and
`Γ ∈ O(3)` (`§1` lines 158–165, `§2.3` lines 406–414). -/
theorem integral_toSphere_approxKentPDF_zero_lt_one {κ : ℝ} (hκ : 0 < κ)
    {Γ : Matrix (Fin 3) (Fin 3) ℝ} (hΓ : Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      kentKernel κ 0 Γ (x : EuclideanSpace ℝ (Fin 3)) / approxKentNormConst κ 0
      ∂MeasureTheory.volume.toSphere < 1 := by
  rw [MeasureTheory.integral_div, integral_toSphere_kentKernel_eq_kentNormConst κ 0 hΓ]
  have hpos : 0 < approxKentNormConst κ 0 :=
    lt_trans (kentNormConst_pos κ 0) (kentNormConst_zero_lt_approxKentNormConst hκ)
  exact (div_lt_one hpos).mpr (kentNormConst_zero_lt_approxKentNormConst hκ)

/-! ### 6. AIC Model Selection (`§3.2`) -/

/-- Akaike Information Criterion `AIC = 2 k* - ℓ̂_g` as defined in `§3.2` (line 542). -/
def kentMixtureAIC (kStar : ℕ) (maxLogLik : ℝ) : ℝ :=
  2 * (kStar : ℝ) - maxLogLik

/-- Total number of free parameters `k* = 5g + (g - 1) = 6g - 1` for a mixture of `g ≥ 1` Kent
components (`§3.2`, line 546). -/
def kentOnlyParamCount (g : ℕ) : ℕ :=
  5 * g + (g - 1)

/-- Exact total number of free parameters `k* = 5 g_Kent + g_Kent = 6 g_Kent` for a mixture of
`g_Kent` Kent components plus one parameter-free spherical uniform component (`g = g_Kent + 1`
total components). -/
def kentPlusUniformParamCount (gKent : ℕ) : ℕ :=
  5 * gKent + gKent

/-- Parameter count formula `k* = 4g + g - 1` printed in `§3.2` (line 549) for a `g`-component
mixture containing one uniform component. -/
def paperUniformParamCount (g : ℕ) : ℕ :=
  4 * g + g - 1

/-- Counterexample witnessing that for a `1`-component model (`0` Kent components plus `1`
spherical uniform component), the exact parameter count `kentPlusUniformParamCount 0 = 0` differs
from the printed formula `paperUniformParamCount 1 = 4` in `§3.2` (line 549). -/
theorem kentPlusUniformParamCount_zero_ne_paperUniformParamCount_one :
    kentPlusUniformParamCount 0 ≠ paperUniformParamCount 1 := by
  decide

/-- Counterexample witnessing that for a `2`-component mixture (`1` Kent component plus `1`
spherical uniform component), the exact parameter count `kentPlusUniformParamCount 1 = 6` differs
from the printed formula `paperUniformParamCount 2 = 9` in `§3.2` (line 549). -/
theorem kentPlusUniformParamCount_one_ne_paperUniformParamCount_two :
    kentPlusUniformParamCount 1 ≠ paperUniformParamCount 2 := by
  decide

/-- For a `g`-component mixture (`g ≥ 1`) with one uniform component and `g - 1` Kent components,
the exact count `kentPlusUniformParamCount (g - 1) = 6 g - 6` coincides with the printed formula
`paperUniformParamCount g = 5 g - 1` if and only if `g = 5` (`§3.2`, line 549). -/
theorem kentPlusUniformParamCount_eq_paperUniformParamCount_iff {g : ℕ} (hg : 1 ≤ g) :
    kentPlusUniformParamCount (g - 1) = paperUniformParamCount g ↔ g = 5 := by
  simp only [kentPlusUniformParamCount, paperUniformParamCount]
  omega

/-! ### 7. Hardened Classification, Misclassification Rate, and Adjusted Rand Index
(`§4.1`, `§5.2`) -/

/-- Hardened group assignment selecting a component achieving `max_i τ_i` (`§4.1`). -/
noncomputable def hardenedLabel {g : ℕ} [NeZero g] (τ : Fin g → ℝ) : Fin g :=
  Classical.choose (Finset.exists_max_image Finset.univ τ Finset.univ_nonempty)

/-- `hardenedLabel τ` achieves the maximum posterior probability across all components. -/
theorem le_hardenedLabel {g : ℕ} [NeZero g] (τ : Fin g → ℝ) (i : Fin g) :
    τ i ≤ τ (hardenedLabel τ) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ τ Finset.univ_nonempty)).2 i
    (Finset.mem_univ i)

/-- Number of misclassified observations `#{j | ŷ_j ≠ y_j}` (`§4.1`). -/
def misclassificationCount {n g : ℕ} (yHat yTrue : Fin n → Fin g) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ yHat j ≠ yTrue j).card

/-- Overall misclassification rate `(1 / n) #{j | ŷ_j ≠ y_j}` (`§4.1`). -/
noncomputable def misclassificationRate {n g : ℕ} (yHat yTrue : Fin n → Fin g) : ℝ :=
  (misclassificationCount yHat yTrue : ℝ) / n

/-- Overall misclassification rate is nonnegative. -/
theorem misclassificationRate_nonneg {n g : ℕ} (yHat yTrue : Fin n → Fin g) :
    0 ≤ misclassificationRate yHat yTrue :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Overall misclassification rate is at most `1`. -/
theorem misclassificationRate_le_one {n g : ℕ} (yHat yTrue : Fin n → Fin g) :
    misclassificationRate yHat yTrue ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [misclassificationRate]
  have hcard : misclassificationCount yHat yTrue ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hcard)

/-- For `n ≥ 1`, the misclassification rate vanishes if and only if every observation is
classified into its true component (`§4.4`). -/
theorem misclassificationRate_eq_zero_iff {n g : ℕ} [NeZero n] (yHat yTrue : Fin n → Fin g) :
    misclassificationRate yHat yTrue = 0 ↔ ∀ j : Fin n, yHat j = yTrue j := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [misclassificationRate, div_eq_zero_iff, or_iff_left hn, Nat.cast_eq_zero,
    misclassificationCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Hubert–Arabie (1985) Adjusted Rand Index `ARI` for an `R × C` contingency table `table`
(`§5.2`, line 985). -/
noncomputable def adjustedRandIndex {R C : ℕ} (table : Fin R → Fin C → ℕ) : ℝ :=
  let total : ℕ := ∑ r : Fin R, ∑ c : Fin C, table r c
  let sumCombCell : ℝ := ∑ r : Fin R, ∑ c : Fin C, ((table r c).choose 2 : ℝ)
  let sumCombRow : ℝ := ∑ r : Fin R, ((∑ c : Fin C, table r c).choose 2 : ℝ)
  let sumCombCol : ℝ := ∑ c : Fin C, ((∑ r : Fin R, table r c).choose 2 : ℝ)
  let expectedIndex : ℝ := sumCombRow * sumCombCol / (total.choose 2 : ℝ)
  let maxIndex : ℝ := (sumCombRow + sumCombCol) / 2
  (sumCombCell - expectedIndex) / (maxIndex - expectedIndex)

/-- Symmetry of the Hubert–Arabie Adjusted Rand Index under transposing the contingency table. -/
theorem adjustedRandIndex_transpose {R C : ℕ} (table : Fin R → Fin C → ℕ) :
    adjustedRandIndex (fun c r ↦ table r c) = adjustedRandIndex table := by
  simp only [adjustedRandIndex]
  have htot : (∑ c : Fin C, ∑ r : Fin R, table r c) = ∑ r : Fin R, ∑ c : Fin C, table r c :=
    Finset.sum_comm
  have hcell : (∑ c : Fin C, ∑ r : Fin R, ((table r c).choose 2 : ℝ)) =
      ∑ r : Fin R, ∑ c : Fin C, ((table r c).choose 2 : ℝ) :=
    Finset.sum_comm
  rw [htot, hcell, mul_comm (∑ c : Fin C, _), add_comm (∑ c : Fin C, _)]

/-- On any square diagonal contingency table `table r c = if r = c then d r else 0` with nonzero
denominator, the Adjusted Rand Index equals `1`. -/
theorem adjustedRandIndex_diag_eq_one {K : ℕ} (d : Fin K → ℕ)
    (hden : (∑ r : Fin K, ((d r).choose 2 : ℝ)) -
      (∑ r : Fin K, ((d r).choose 2 : ℝ)) ^ 2 / ((∑ r : Fin K, d r).choose 2 : ℝ) ≠ 0) :
    adjustedRandIndex (fun r c : Fin K ↦ if r = c then d r else 0) = 1 := by
  simp only [adjustedRandIndex]
  have htot : (∑ r : Fin K, ∑ c : Fin K, if r = c then d r else 0) = ∑ r : Fin K, d r := by
    refine Finset.sum_congr rfl fun r _ ↦ by simp
  have hrow : (∑ r : Fin K, ((∑ c : Fin K, if r = c then d r else 0).choose 2 : ℝ)) =
      ∑ r : Fin K, ((d r).choose 2 : ℝ) := by
    refine Finset.sum_congr rfl fun r _ ↦ by simp
  have hcol : (∑ c : Fin K, ((∑ r : Fin K, if r = c then d r else 0).choose 2 : ℝ)) =
      ∑ r : Fin K, ((d r).choose 2 : ℝ) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hinner : (∑ r : Fin K, if r = c then d r else 0) = d c := by
      simp [eq_comm]
    rw [hinner]
  have hcell : (∑ r : Fin K, ∑ c : Fin K, ((if r = c then d r else 0 : ℕ).choose 2 : ℝ)) =
      ∑ r : Fin K, ((d r).choose 2 : ℝ) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hinner : (∑ c : Fin K, ((if r = c then d r else 0 : ℕ).choose 2 : ℝ)) =
        ((d r).choose 2 : ℝ) := by
      refine (Finset.sum_eq_single r (fun c _ hc ↦ by simp [Ne.symm hc])
        (fun hr ↦ absurd (Finset.mem_univ r) hr)).trans (by simp)
    exact hinner
  rw [htot, hrow, hcol, hcell, add_self_div_two, ← sq]
  exact div_self hden

/-- Contingency table counts from `§5.2` Table 5 (lines 956–959) cross-tabulating
sequence separation `Δ_L ∈ {2, 3, 4, 5+}` against allocated component `{uniform, h, d, i}`.
(The Lean identifier retains the `table4Counts` name.) -/
def table4Counts : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 8 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 94
  | 1, 0 => 11 | 1, 1 => 10 | 1, 2 => 244 | 1, 3 => 0
  | 2, 0 => 43 | 2, 1 => 3170 | 2, 2 => 22 | 2, 3 => 0
  | 3, 0 => 19 | 3, 1 => 6 | 3, 2 => 0 | 3, 3 => 0

/-- Counterexample witnessing that in `§5.2` Table 5 (line 957), the `Δ_L = 3` row
counts `[11, 10, 244, 0]` sum to `265`, disagreeing with the printed row total `263`. -/
theorem table4_row3_sum_ne_printed :
    (∑ c : Fin 4, table4Counts 1 c) ≠ 263 := by
  decide

/-- Counterexample witnessing that in `§5.2` Table 5 (lines 956–961), the printed
row totals `[102, 263, 3235, 25]` sum to `3625`, disagreeing with the column totals
`[81, 3186, 266, 94]` and grand total `3627`. -/
theorem table4_row_totals_sum_ne_grand_total :
    102 + 263 + 3235 + 25 ≠ (∑ r : Fin 4, ∑ c : Fin 4, table4Counts r c) := by
  decide

/-- Non-degenerate concrete witness (`g = 2`: one anisotropic Kent component `(κ = 2, β = 1/2, I)`
plus one uniform component, equal weights `π₀ = ![1/2, 1/2]`, and two distinct unit-sphere
observations) verifying the joint hypotheses of `isProbabilityMeasure_kentMixtureMeasure` and
`mixtureLogLik_le_emStep`. -/
theorem kentMixture_nonvacuity_witness :
    let π₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Ψ₀ : Fin 2 → KentComponentParam := ![⟨2, 1 / 2, 1⟩, KentComponentParam.uniform]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![1, 0, 0]]
    IsProbabilityMeasure (kentMixtureMeasure π₀ Ψ₀) ∧
      mixtureLogLik π₀ Ψ₀ x ≤ mixtureLogLik (mStepWeights (eStepResp π₀ Ψ₀ x)) Ψ₀ x := by
  intro π₀ Ψ₀ x
  have hπpos : ∀ i : Fin 2, 0 < π₀ i := fun i ↦ by fin_cases i <;> norm_num [π₀]
  have hπsum : ∑ i : Fin 2, π₀ i = 1 := by simp [π₀, Fin.sum_univ_two]; norm_num
  have hΓ : ∀ i : Fin 2, (Ψ₀ i).Γ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := fun i ↦ by
    fin_cases i <;> exact Submonoid.one_mem _
  exact ⟨isProbabilityMeasure_kentMixtureMeasure (fun i ↦ (hπpos i).le) hπsum hΓ,
    mixtureLogLik_le_emStep hπpos hπsum le_rfl⟩

end Papers.arxiv_2104_13140
