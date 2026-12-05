module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold D. Kim, Chrysoula Tsogka,
   "High-resolution, quantitative signal subspace imaging for synthetic aperture radar",
   arXiv:2112.12270, https://arxiv.org/abs/2112.12270. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Travel Time Uncertainty Stability (`arXiv:2112.12270`, §6)

Formalization of the local quadratic travel-time uncertainty stability analysis, stretched
coordinate bias and variance bounds, equispaced frequency-sum kernel Taylor expansions, and
regularization parameter selection for quantitative signal subspace SAR imaging following Kim and
Tsogka (`arXiv:2112.12270`, §6).

## Main declarations

All declarations live in `Papers.arxiv_2112_12270`:

* Random travel-time model and local quadratic functionals: `perturbedTravelTime`,
  `maxPerturbationVariance`, `stretchedAlpha`, `normalizedHomogImage`, `localHomogImage`,
  `localQuadF`, `localImage`, `localQuadF_inv_eq_localImage`.
* Non-asymptotic and asymptotic `O(σ² / ε)` stability bounds for the local quadratic model:
  `localImage_expectation_sub_le`, `localImage_variance_le`, `localImage_second_moment_sub_le`,
  `localImage_random_stability`, `localImage_expectation_isBigO`, `localImage_variance_isBigO`.
* Exact trigonometric frequency-sum kernel and Taylor expansions: `phiSqExact`, `phiSqReal`,
  `phiSqDerivReal`, `equispacedFreqs`, `one_sub_phiSqReal_le`, `abs_phiSqDerivReal_le`,
  `abs_phiSqReal_taylor_le`, `phiSqExact_equispaced_taylor`.
* Regularization selection and second-moment derivative check: `localImage_tune_epsilon`,
  `localImage_sigma_epsilon_exists`, `thmRandom_secondMoment_hasDerivAt_zero`,
  `thmRandom_taylor_coeff_erratum_witness`.

## Source correspondence

Corresponds to `KimTsogka2021-arxiv.tex`:
* `\label{sec:random}`:
  `perturbedTravelTime`, `maxPerturbationVariance`, `stretchedAlpha`, `normalizedHomogImage`,
  `localHomogImage`, `localQuadF`, `localImage`, `localImage_expectation_sub_le`,
  `localImage_variance_le`, `localImage_second_moment_sub_le`, `localImage_random_stability`,
  `localImage_expectation_isBigO`, `localImage_variance_isBigO`.
* `\label{thm:sigma-epsilon}`: `localImage_tune_epsilon`, `localImage_sigma_epsilon_exists`.
* `\label{sec:resolution}` (`\label{eq:Phi_n}` fourth-order bandwidth expansion): `phiSqExact`,
  `phiSqReal`, `phiSqDerivReal`, `equispacedFreqs`, `phiSqExact_equispaced_taylor`.

## Formalization Notes

* In the proof of `\label{thm:random}` (`KimTsogka2021-arxiv.tex`, `arXiv:2112.12270`), the
  first-order Taylor expansion of `[1 + α (1 - ε) (1 / N) ∑ (ΔTₙ + δ ηₙ)²]⁻²` about `δ = 0`
  is written with linear term `-δ α (1 - ε) I₀³ (∑ ΔTₙ ηₙ)` instead of
  `-4 δ α (1 - ε) I₀³ (1 / N) ∑ ΔTₙ ηₙ` (omitting the factor `4 / N`).
  Because `𝔼[ηₙ] = 0`, the zero-mean integral cancellation and the `O(σ² / ε)` stability
  conclusions of `\label{thm:random}` remain unchanged.
  See `thmRandom_secondMoment_hasDerivAt_zero` and `thmRandom_taylor_coeff_erratum_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology

noncomputable section

namespace Papers.arxiv_2112_12270

/-! ### Section 1: Travel-time uncertainty model and stretched local quadratic functional -/

section LocalModel

/-- Perturbed round-trip travel-time differences `Δτ₀ n + ν n ω`. -/
def perturbedTravelTime {Ω : Type*} {N : ℕ} (Δτ₀ : Fin N → ℝ) (ν : Fin N → Ω → ℝ)
    (n : Fin N) (ω : Ω) : ℝ :=
  Δτ₀ n + ν n ω

/-- Definitional unfolding of `perturbedTravelTime`. -/
lemma perturbedTravelTime_def {Ω : Type*} {N : ℕ} (Δτ₀ : Fin N → ℝ) (ν : Fin N → Ω → ℝ)
    (n : Fin N) (ω : Ω) :
    perturbedTravelTime Δτ₀ ν n ω = Δτ₀ n + ν n ω :=
  rfl

/-- Evaluation of `perturbedTravelTime`. -/
@[simp, grind =]
lemma perturbedTravelTime_apply {Ω : Type*} {N : ℕ} (Δτ₀ : Fin N → ℝ) (ν : Fin N → Ω → ℝ)
    (n : Fin N) (ω : Ω) :
    perturbedTravelTime Δτ₀ ν n ω = Δτ₀ n + ν n ω :=
  rfl

/-- Maximum variance `max_n Var[ν_n]` of the random travel-time perturbations across `N > 0`
aperture positions. -/
def maxPerturbationVariance {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (hN : 0 < N)
    (ν : Fin N → Ω → ℝ) (P : Measure Ω) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n ↦ Var[ν n; P])

/-- Definitional unfolding of `maxPerturbationVariance`. -/
lemma maxPerturbationVariance_def {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (hN : 0 < N)
    (ν : Fin N → Ω → ℝ) (P : Measure Ω) :
    maxPerturbationVariance N hN ν P =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n ↦ Var[ν n; P]) := rfl

/-- Nonnegativity of the maximum perturbation variance `maxPerturbationVariance`. -/
lemma maxPerturbationVariance_nonneg {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (hN : 0 < N)
    (ν : Fin N → Ω → ℝ) (P : Measure Ω) :
    0 ≤ maxPerturbationVariance N hN ν P := by
  rw [maxPerturbationVariance_def]
  have h1 : ∀ n : Fin N, Var[ν n; P] ≤
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun k ↦ Var[ν k; P]) :=
    fun n ↦ Finset.le_sup' (fun k ↦ Var[ν k; P]) (Finset.mem_univ n)
  exact le_trans (variance_nonneg (ν ⟨0, hN⟩) P) (h1 ⟨0, hN⟩)

/-- For zero-mean perturbations in `L²`, each individual second moment is bounded by
`maxPerturbationVariance`. -/
lemma integral_sq_le_maxPerturbationVariance {Ω : Type*} [MeasurableSpace Ω] (N : ℕ)
    (hN : 0 < N) (ν : Fin N → Ω → ℝ) (P : Measure Ω) (hν_mem : ∀ n, MemLp (ν n) 2 P)
    (hν_mean : ∀ n, ∫ ω, ν n ω ∂P = 0) (n : Fin N) :
    ∫ ω, ν n ω ^ 2 ∂P ≤ maxPerturbationVariance N hN ν P := by
  rw [maxPerturbationVariance_def,
    ← variance_of_integral_eq_zero (hν_mem n).aemeasurable (hν_mean n)]
  exact Finset.le_sup' (fun k ↦ Var[ν k; P]) (Finset.mem_univ n)

/-- Bandwidth curvature factor `π² B² (M + 1) / (3 (M - 1))` appearing in the local
expansion of the frequency-sum kernel. -/
def stretchedAlpha (B : ℝ) (M : ℕ) : ℝ :=
  Real.pi ^ 2 * B ^ 2 * ((M : ℝ) + 1) / (3 * ((M : ℝ) - 1))

/-- Definitional unfolding of `stretchedAlpha`. -/
lemma stretchedAlpha_def (B : ℝ) (M : ℕ) :
    stretchedAlpha B M = Real.pi ^ 2 * B ^ 2 * ((M : ℝ) + 1) / (3 * ((M : ℝ) - 1)) :=
  rfl

/-- Nonnegativity of `stretchedAlpha B M` for `2 ≤ M`. -/
lemma stretchedAlpha_nonneg (B : ℝ) {M : ℕ} (hM : 2 ≤ M) : 0 ≤ stretchedAlpha B M := by
  have hM' : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  unfold stretchedAlpha; positivity

/-- Strict positivity of `stretchedAlpha B M` when `B ≠ 0` and `2 ≤ M`. -/
lemma stretchedAlpha_pos {B : ℝ} (hB : B ≠ 0) {M : ℕ} (hM : 2 ≤ M) :
    0 < stretchedAlpha B M := by
  have hM' : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hBsq : 0 < B ^ 2 := sq_pos_of_ne_zero hB
  unfold stretchedAlpha; positivity

/-- Normalized homogeneous local image `I₀ = (1 + α (1 - ε) (1 / N) ∑ ΔT_n²)⁻¹`. -/
def normalizedHomogImage (N : ℕ) (α ε : ℝ) (ΔT : Fin N → ℝ) : ℝ :=
  (1 + α * (1 - ε) * ((1 / (N : ℝ)) * ∑ n : Fin N, ΔT n ^ 2))⁻¹

/-- Definitional unfolding of `normalizedHomogImage`. -/
lemma normalizedHomogImage_def (N : ℕ) (α ε : ℝ) (ΔT : Fin N → ℝ) :
    normalizedHomogImage N α ε ΔT =
      (1 + α * (1 - ε) * ((1 / (N : ℝ)) * ∑ n : Fin N, ΔT n ^ 2))⁻¹ := rfl

/-- Homogeneous local image `|ρ₀| * I₀` in the stretched coordinates `Δτ⁰ = √ε ΔT`. -/
def localHomogImage (N : ℕ) (absρ₀ α ε : ℝ) (ΔT : Fin N → ℝ) : ℝ :=
  absρ₀ * normalizedHomogImage N α ε ΔT

/-- Definitional unfolding of `localHomogImage`. -/
lemma localHomogImage_def (N : ℕ) (absρ₀ α ε : ℝ) (ΔT : Fin N → ℝ) :
    localHomogImage N absρ₀ α ε ΔT = absρ₀ * normalizedHomogImage N α ε ΔT := rfl

/-- Local quadratic approximation to the imaging functional `F_ε` in travel-time coordinates. -/
def localQuadF (N : ℕ) (absρ₀ α ε : ℝ) (Δτ : Fin N → ℝ) : ℝ :=
  absρ₀⁻¹ * (1 + α * (ε⁻¹ - 1) * ((1 / (N : ℝ)) * ∑ n : Fin N, Δτ n ^ 2))

/-- Definitional unfolding of `localQuadF`. -/
lemma localQuadF_def (N : ℕ) (absρ₀ α ε : ℝ) (Δτ : Fin N → ℝ) :
    localQuadF N absρ₀ α ε Δτ =
      absρ₀⁻¹ * (1 + α * (ε⁻¹ - 1) * ((1 / (N : ℝ)) * ∑ n : Fin N, Δτ n ^ 2)) := rfl

/-- Perturbed local image `1 / F_ε(y; ν)` in stretched coordinates `Δτ = √ε ΔT + ν`. -/
def localImage {Ω : Type*} (N : ℕ) (absρ₀ α ε : ℝ) (ΔT : Fin N → ℝ)
    (ν : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  absρ₀ *
    (1 + α * (1 - ε) * ((1 / (N : ℝ)) * ∑ n : Fin N, (ΔT n + ν n ω / Real.sqrt ε) ^ 2))⁻¹

/-- Definitional unfolding of `localImage`. -/
lemma localImage_def {Ω : Type*} (N : ℕ) (absρ₀ α ε : ℝ) (ΔT : Fin N → ℝ)
    (ν : Fin N → Ω → ℝ) (ω : Ω) :
    localImage N absρ₀ α ε ΔT ν ω = absρ₀ *
      (1 + α * (1 - ε) * ((1 / (N : ℝ)) * ∑ n : Fin N, (ΔT n + ν n ω / Real.sqrt ε) ^ 2))⁻¹ :=
  rfl

/-- Exact algebraic equivalence between `(localQuadF ...)⁻¹` evaluated at stretched travel times
`√ε ΔT + ν` and `localImage`. -/
lemma localQuadF_inv_eq_localImage {Ω : Type*} (N : ℕ) (absρ₀ α : ℝ) {ε : ℝ} (hε : 0 < ε)
    (ΔT : Fin N → ℝ) (ν : Fin N → Ω → ℝ) (ω : Ω) :
    (localQuadF N absρ₀ α ε (fun n ↦ Real.sqrt ε * ΔT n + ν n ω))⁻¹ =
      localImage N absρ₀ α ε ΔT ν ω := by
  unfold localQuadF localImage
  have hsq_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hterm : ∀ n : Fin N,
      (Real.sqrt ε * ΔT n + ν n ω) ^ 2 = ε * (ΔT n + ν n ω / Real.sqrt ε) ^ 2 := fun n ↦ by
    calc (Real.sqrt ε * ΔT n + ν n ω) ^ 2
        = (Real.sqrt ε * (ΔT n + ν n ω / Real.sqrt ε)) ^ 2 := by congr 1; field_simp [hsq_ne]
      _ = Real.sqrt ε ^ 2 * (ΔT n + ν n ω / Real.sqrt ε) ^ 2 := mul_pow _ _ 2
      _ = ε * (ΔT n + ν n ω / Real.sqrt ε) ^ 2 := by rw [Real.sq_sqrt hε.le]
  have hsum :
      (ε⁻¹ - 1) * ((1 / (N : ℝ)) * ∑ n : Fin N, (Real.sqrt ε * ΔT n + ν n ω) ^ 2) =
        (1 - ε) * ((1 / (N : ℝ)) * ∑ n : Fin N, (ΔT n + ν n ω / Real.sqrt ε) ^ 2) := by
    simp_rw [hterm, ← Finset.mul_sum]
    rw [show (1 / (N : ℝ)) * (ε * ∑ n : Fin N, (ΔT n + ν n ω / Real.sqrt ε) ^ 2) =
        ε * ((1 / (N : ℝ)) * ∑ n : Fin N, (ΔT n + ν n ω / Real.sqrt ε) ^ 2) by ring,
      ← mul_assoc, sub_mul, inv_mul_cancel₀ hε.ne', one_mul]
  rw [mul_inv, inv_inv]
  congr 2
  rw [mul_assoc, hsum, ← mul_assoc]

private lemma one_add_scaled_sum_sq_ge_one (N : ℕ) {α ε : ℝ} (hα : 0 ≤ α) (hε : ε ≤ 1)
    (x : Fin N → ℝ) :
    1 ≤ 1 + α * (1 - ε) * ((1 / (N : ℝ)) * ∑ n : Fin N, x n ^ 2) := by
  have h1 : 0 ≤ 1 - ε := sub_nonneg.mpr hε
  have h2 : 0 ≤ (1 / (N : ℝ)) * ∑ n : Fin N, x n ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [mul_nonneg (mul_nonneg hα h1) h2]

/-- Nonnegativity of `localImage` for `0 ≤ absρ₀`, `0 ≤ α`, and `ε ≤ 1`. -/
lemma localImage_nonneg {Ω : Type*} (N : ℕ) {absρ₀ α ε : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α)
    (hε : ε ≤ 1) (ΔT : Fin N → ℝ) (ν : Fin N → Ω → ℝ) (ω : Ω) :
    0 ≤ localImage N absρ₀ α ε ΔT ν ω := by
  have h := one_add_scaled_sum_sq_ge_one N hα hε (fun n ↦ ΔT n + ν n ω / Real.sqrt ε)
  exact mul_nonneg hρ (inv_nonneg.mpr (by linarith))

/-- Uniform pointwise upper bound `localImage ≤ absρ₀` for `0 ≤ absρ₀`, `0 ≤ α`, `ε ≤ 1`. -/
lemma localImage_le {Ω : Type*} (N : ℕ) {absρ₀ α ε : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α)
    (hε : ε ≤ 1) (ΔT : Fin N → ℝ) (ν : Fin N → Ω → ℝ) (ω : Ω) :
    localImage N absρ₀ α ε ΔT ν ω ≤ absρ₀ := by
  unfold localImage
  have hden := one_add_scaled_sum_sq_ge_one N hα hε (fun n ↦ ΔT n + ν n ω / Real.sqrt ε)
  simpa using mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hden) hρ

/-- Nonnegativity of `localHomogImage` for `0 ≤ absρ₀`, `0 ≤ α`, and `ε ≤ 1`. -/
lemma localHomogImage_nonneg (N : ℕ) {absρ₀ α ε : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α)
    (hε : ε ≤ 1) (ΔT : Fin N → ℝ) :
    0 ≤ localHomogImage N absρ₀ α ε ΔT :=
  mul_nonneg hρ (inv_nonneg.mpr (by linarith [one_add_scaled_sum_sq_ge_one N hα hε ΔT]))

/-- Uniform upper bound `localHomogImage ≤ absρ₀` for `0 ≤ absρ₀`, `0 ≤ α`, and `ε ≤ 1`. -/
lemma localHomogImage_le (N : ℕ) {absρ₀ α ε : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α) (hε : ε ≤ 1)
    (ΔT : Fin N → ℝ) :
    localHomogImage N absρ₀ α ε ΔT ≤ absρ₀ := by
  unfold localHomogImage normalizedHomogImage
  simpa using mul_le_mul_of_nonneg_left
    (inv_le_one_of_one_le₀ (one_add_scaled_sum_sq_ge_one N hα hε ΔT)) hρ

/-- Exact global squared Lipschitz bound for `v ↦ (1 + ∑ v_n²)⁻¹`. -/
lemma inv_one_add_sum_sq_sub_sq_le {N : ℕ} (u w : Fin N → ℝ) :
    ((1 + ∑ n : Fin N, (u n + w n) ^ 2)⁻¹ - (1 + ∑ n : Fin N, u n ^ 2)⁻¹) ^ 2 ≤
      ∑ n : Fin N, w n ^ 2 := by
  set U := ∑ n : Fin N, u n ^ 2
  set W := ∑ n : Fin N, w n ^ 2
  set V := ∑ n : Fin N, (u n + w n) ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set A := 1 + U; set B := 1 + V
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hVU : V - U = ∑ n : Fin N, w n * ((u n + w n) + u n) := by
    simp only [V, U, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hCS : (V - U) ^ 2 ≤ W * ∑ n : Fin N, ((u n + w n) + u n) ^ 2 := by
    rw [hVU]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun n ↦ (u n + w n) + u n)
  have hsum_sq : ∑ n : Fin N, ((u n + w n) + u n) ^ 2 ≤ 2 * V + 2 * U := by
    calc ∑ n : Fin N, ((u n + w n) + u n) ^ 2
        ≤ ∑ n : Fin N, (2 * (u n + w n) ^ 2 + 2 * u n ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ by nlinarith [sq_nonneg ((u n + w n) - u n)]
      _ = 2 * V + 2 * U := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, V, U]
  have h2VU : 2 * V + 2 * U ≤ A ^ 2 * B ^ 2 := by
    nlinarith [sq_nonneg U, sq_nonneg V, mul_nonneg hU hV]
  have hnum : (V - U) ^ 2 ≤ W * (A ^ 2 * B ^ 2) :=
    hCS.trans (mul_le_mul_of_nonneg_left (hsum_sq.trans h2VU) hW)
  have hid : B⁻¹ - A⁻¹ = (U - V) / (A * B) := by
    field_simp [hA_pos.ne', hB_pos.ne']; simp only [A, B]; ring
  rw [hid, div_pow, mul_pow, div_le_iff₀ (mul_pos (sq_pos_of_pos hA_pos) (sq_pos_of_pos hB_pos))]
  nlinarith

/-- Global Euclidean Lipschitz bound for `v ↦ (1 + ∑ v_n²)⁻¹`. -/
lemma inv_one_add_sum_sq_sub_abs_le {N : ℕ} (u w : Fin N → ℝ) :
    |(1 + ∑ n : Fin N, (u n + w n) ^ 2)⁻¹ - (1 + ∑ n : Fin N, u n ^ 2)⁻¹| ≤
      Real.sqrt (∑ n : Fin N, w n ^ 2) :=
  (Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt (inv_one_add_sum_sq_sub_sq_le u w)

/-- Global second-order Taylor remainder bound for `v ↦ (1 + ∑ v_n²)⁻¹`. -/
lemma inv_one_add_sum_sq_taylor_abs_le {N : ℕ} (u w : Fin N → ℝ) :
    |(1 + ∑ n : Fin N, (u n + w n) ^ 2)⁻¹ - (1 + ∑ n : Fin N, u n ^ 2)⁻¹ +
        2 * (∑ n : Fin N, u n * w n) / (1 + ∑ n : Fin N, u n ^ 2) ^ 2| ≤
      4 * ∑ n : Fin N, w n ^ 2 := by
  set U := ∑ n : Fin N, u n ^ 2; set W := ∑ n : Fin N, w n ^ 2
  set UW := ∑ n : Fin N, u n * w n; set V := ∑ n : Fin N, (u n + w n) ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set A := 1 + U; set B := 1 + V
  have hA : 1 ≤ A := by linarith
  have hB : 1 ≤ B := by linarith
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hVU_expand : V = U + 2 * UW + W := by
    calc V = ∑ n : Fin N, (u n ^ 2 + 2 * (u n * w n) + w n ^ 2) :=
          Finset.sum_congr rfl fun n _ ↦ by ring
      _ = U + 2 * UW + W := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, U, UW, W]
  have hid : B⁻¹ - A⁻¹ + 2 * UW / A ^ 2 = (4 * UW ^ 2 + 2 * UW * W - A * W) / (A ^ 2 * B) := by
    field_simp [hA_pos.ne', hB_pos.ne']
    rw [show B = A + 2 * UW + W by simp only [B, A, hVU_expand]; ring]; ring
  have hCS : UW ^ 2 ≤ U * W := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  have hW_bound : W ≤ 2 * V + 2 * U := by
    calc W ≤ ∑ n : Fin N, (2 * (u n + w n) ^ 2 + 2 * u n ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ by nlinarith [sq_nonneg (2 * u n + w n)]
      _ = 2 * V + 2 * U := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, V, U]
  have hW_AB : W ≤ 2 * A * B :=
    by nlinarith [mul_nonneg (by linarith : 0 ≤ A - 1) (by linarith : 0 ≤ B - 1)]
  have h4U : 4 * U ≤ A ^ 2 := by nlinarith [sq_nonneg (1 - U)]
  have hterm1 : 4 * UW ^ 2 ≤ A ^ 2 * B * W := by
    calc 4 * UW ^ 2 ≤ 4 * U * W := by nlinarith
      _ ≤ A ^ 2 * W := mul_le_mul_of_nonneg_right h4U hW
      _ = A ^ 2 * 1 * W := by ring
      _ ≤ A ^ 2 * B * W := by gcongr
  have hterm2_base : 2 * |UW| ≤ 2 * A ^ 2 * B := by
    have hsq : (2 * |UW|) ^ 2 ≤ (2 * A ^ 2 * B) ^ 2 := by
      have h1 : (2 * |UW|) ^ 2 = 4 * UW ^ 2 := by rw [mul_pow, sq_abs]; ring
      have h2 : 4 * UW ^ 2 ≤ A ^ 2 * (2 * A * B) :=
        le_trans (by nlinarith) (mul_le_mul_of_nonneg_left hW_AB (sq_nonneg A))
      have hA34 : A ^ 3 ≤ A ^ 4 := by nlinarith [sq_nonneg A]
      have hB2 : B ≤ B ^ 2 := by nlinarith [sq_nonneg B]
      have h4 : A ^ 2 * (2 * A * B) ≤ (2 * A ^ 2 * B) ^ 2 := by
        calc A ^ 2 * (2 * A * B) = 2 * A ^ 3 * B := by ring
          _ ≤ 4 * A ^ 4 * B ^ 2 := by gcongr; norm_num
          _ = (2 * A ^ 2 * B) ^ 2 := by ring
      linarith
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hterm2 : 2 * |UW| * W ≤ 2 * A ^ 2 * B * W :=
    (mul_le_mul_of_nonneg_right hterm2_base hW).trans_eq (by ring)
  have hterm3 : A * W ≤ A ^ 2 * B * W := by
    have hA_sq : A ≤ A ^ 2 := by nlinarith
    calc A * W = A * 1 * W := by ring
      _ ≤ A ^ 2 * B * W := by gcongr
  have hnum : |4 * UW ^ 2 + 2 * UW * W - A * W| ≤ 4 * (A ^ 2 * B) * W := by
    calc |4 * UW ^ 2 + 2 * UW * W - A * W|
        ≤ |4 * UW ^ 2| + |2 * UW * W| + |A * W| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = 4 * UW ^ 2 + 2 * |UW| * W + A * W := by
          rw [abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg hW, abs_of_nonneg (mul_nonneg hA_pos.le hW)]
      _ ≤ 4 * (A ^ 2 * B) * W := by linarith
  rw [hid, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hA_pos) hB_pos),
    div_le_iff₀ (mul_pos (sq_pos_of_pos hA_pos) hB_pos)]
  linarith

end LocalModel

/-! ### Section 2: Non-asymptotic and asymptotic stability for the local quadratic model -/

section LocalStability

/-- Almost-everywhere strong measurability of `localImage` under measurable travel-time noise. -/
lemma aestronglyMeasurable_localImage {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {absρ₀ α ε : ℝ} (hα : 0 ≤ α) (hε : ε ≤ 1)
    (ΔT : Fin N → ℝ) {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P) :
    AEStronglyMeasurable (localImage N absρ₀ α ε ΔT ν) P := by
  have hsum : AEStronglyMeasurable
      (fun ω ↦ ∑ n : Fin N, (ΔT n + ν n ω / Real.sqrt ε) ^ 2) P :=
    Finset.univ.aestronglyMeasurable_fun_sum fun n _ ↦
      ((continuous_const.add (continuous_id.div_const (Real.sqrt ε))).pow 2
        ).comp_aestronglyMeasurable (hν_meas n)
  have hden : AEStronglyMeasurable
      (fun ω ↦ 1 + α * (1 - ε) * ((1 / (N : ℝ)) *
        ∑ n : Fin N, (ΔT n + ν n ω / Real.sqrt ε) ^ 2)) P :=
    aestronglyMeasurable_const.add ((hsum.const_mul _).const_mul _)
  have hinv_cont : Continuous (fun x : ℝ ↦ absρ₀ * (max 1 x)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (continuous_const.max continuous_id)
      fun x ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 x)).ne')
  refine (hinv_cont.comp_aestronglyMeasurable hden).congr (Eventually.of_forall fun ω ↦ ?_)
  have hge := one_add_scaled_sum_sq_ge_one N hα hε (fun n ↦ ΔT n + ν n ω / Real.sqrt ε)
  simp only [localImage]; rw [max_eq_right hge]

/-- `L²` membership of `localImage` on any probability space under measurable noise. -/
lemma memLp_localImage {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {absρ₀ α ε : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α) (hε : ε ≤ 1)
    (ΔT : Fin N → ℝ) {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P) :
    MemLp (localImage N absρ₀ α ε ΔT ν) 2 P :=
  memLp_of_bounded (a := 0) (b := absρ₀)
    (Eventually.of_forall fun ω ↦
      ⟨localImage_nonneg N hρ hα hε ΔT ν ω, localImage_le N hρ hα hε ΔT ν ω⟩)
    (aestronglyMeasurable_localImage hα hε ΔT hν_meas) 2

/-- Integrability of `localImage` on any probability space under measurable noise. -/
lemma integrable_localImage {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {absρ₀ α ε : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α) (hε : ε ≤ 1)
    (ΔT : Fin N → ℝ) {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P) :
    Integrable (localImage N absρ₀ α ε ΔT ν) P :=
  (memLp_localImage hρ hα hε ΔT hν_meas).integrable one_le_two

private lemma localScaledNoise_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {ε : ℝ} (hε_pos : 0 < ε) (c : ℝ) {ν : Fin N → Ω → ℝ}
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P) :
    Integrable (fun ω ↦ ∑ n : Fin N, (c * (ν n ω / Real.sqrt ε)) ^ 2) P := by
  refine integrable_finsetSum Finset.univ fun n _ ↦ ?_
  rw [show (fun ω ↦ (c * (ν n ω / Real.sqrt ε)) ^ 2) =
      fun ω ↦ (c ^ 2 / ε) * ν n ω ^ 2 from by
    ext ω; rw [mul_pow, div_pow, Real.sq_sqrt hε_pos.le]; ring]
  exact (hν_sq_int n).const_mul _

private lemma localScaledNoise_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {P : Measure Ω} {α ε σ : ℝ} (hα : 0 ≤ α) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (c : ℝ) (hc_sq : c ^ 2 = α * (1 - ε) / N) {ν : Fin N → Ω → ℝ}
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P)
    (hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ σ ^ 2) :
    ∫ ω, ∑ n : Fin N, (c * (ν n ω / Real.sqrt ε)) ^ 2 ∂P ≤ α * (1 - ε) * (σ ^ 2 / ε) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm : ∀ n : Fin N, (fun ω ↦ (c * (ν n ω / Real.sqrt ε)) ^ 2) =
      fun ω ↦ (c ^ 2 / ε) * ν n ω ^ 2 := fun n ↦ by
    ext ω; rw [mul_pow, div_pow, Real.sq_sqrt hε_pos.le]; ring
  rw [integral_finsetSum Finset.univ (fun n _ ↦ by
    rw [hterm n]; exact (hν_sq_int n).const_mul _)]
  simp_rw [hterm, integral_const_mul, ← Finset.mul_sum, hc_sq]
  have hfac_nn : 0 ≤ α * (1 - ε) / N / ε :=
    div_nonneg (div_nonneg (mul_nonneg hα (sub_nonneg.mpr hε_le)) hN_pos.le) hε_pos.le
  calc (α * (1 - ε) / N / ε) * ∑ n : Fin N, ∫ ω, ν n ω ^ 2 ∂P
      ≤ (α * (1 - ε) / N / ε) * ∑ _n : Fin N, σ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hν_var n) hfac_nn
    _ = α * (1 - ε) * (σ ^ 2 / ε) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne', hε_pos.ne']

/-- Non-asymptotic expectation error bound for the stretched local quadratic functional under
zero-mean second-moment travel-time perturbations. -/
theorem localImage_expectation_sub_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {absρ₀ α ε σ : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (ΔT : Fin N → ℝ) {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P)
    (hν_mean : ∀ n, ∫ ω, ν n ω ∂P = 0)
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P)
    (hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ σ ^ 2) :
    |∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P - localHomogImage N absρ₀ α ε ΔT| ≤
      4 * absρ₀ * α * (1 - ε) * (σ ^ 2 / ε) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set c : ℝ := Real.sqrt (α * (1 - ε) / N)
  have hc_sq : c ^ 2 = α * (1 - ε) / N :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hα (sub_nonneg.mpr hε_le)) hN_pos.le)
  let u : Fin N → ℝ := fun n ↦ c * ΔT n
  let w : Ω → Fin N → ℝ := fun ω n ↦ c * (ν n ω / Real.sqrt ε)
  set A : ℝ := 1 + ∑ n : Fin N, u n ^ 2
  have hhomog : localHomogImage N absρ₀ α ε ΔT = absρ₀ * A⁻¹ := by
    have ht : ∀ n, (c * ΔT n) ^ 2 = (α * (1 - ε) / N) * ΔT n ^ 2 := fun n ↦ by rw [mul_pow, hc_sq]
    rw [localHomogImage, normalizedHomogImage]; simp only [A, u, ht, ← Finset.mul_sum]; ring_nf
  have himg : ∀ ω, localImage N absρ₀ α ε ΔT ν ω =
      absρ₀ * (1 + ∑ n : Fin N, (u n + w ω n) ^ 2)⁻¹ := fun ω ↦ by
    unfold localImage; congr 2
    have ht : ∀ n, (u n + w ω n) ^ 2 =
        (α * (1 - ε) / N) * (ΔT n + ν n ω / Real.sqrt ε) ^ 2 := fun n ↦ by
      simp only [u, w, ← mul_add, mul_pow, hc_sq]
    simp_rw [ht, ← Finset.mul_sum]; ring
  let lin : Ω → ℝ := fun ω ↦ 2 * absρ₀ * (∑ n : Fin N, u n * w ω n) / A ^ 2
  have hν_int : ∀ n, Integrable (ν n) P := fun n ↦
    ((memLp_two_iff_integrable_sq (hν_meas n)).mpr (hν_sq_int n)).integrable one_le_two
  have hlin_int : Integrable lin P := by
    have hs : Integrable (fun ω ↦ ∑ n : Fin N, u n * w ω n) P :=
      integrable_finsetSum Finset.univ fun n _ ↦ by
        rw [show (fun ω ↦ u n * w ω n) = fun ω ↦ (u n * c / Real.sqrt ε) * ν n ω from by
          ext ω; simp [w]; ring]
        exact (hν_int n).const_mul _
    simpa [lin, mul_div_assoc] using (hs.const_mul (2 * absρ₀)).div_const (A ^ 2)
  have hlin_mean : ∫ ω, lin ω ∂P = 0 := by
    have hs : ∫ ω, ∑ n : Fin N, u n * w ω n ∂P = 0 := by
      rw [integral_finsetSum Finset.univ fun n _ ↦ by
        rw [show (fun ω ↦ u n * w ω n) = fun ω ↦ (u n * c / Real.sqrt ε) * ν n ω from by
          ext ω; simp [w]; ring]
        exact (hν_int n).const_mul _]
      exact Finset.sum_eq_zero fun n _ ↦ by
        rw [show (fun ω ↦ u n * w ω n) = fun ω ↦ (u n * c / Real.sqrt ε) * ν n ω from by
          ext ω; simp [w]; ring, integral_const_mul, hν_mean n, mul_zero]
    simp only [lin, mul_div_assoc, integral_div, integral_const_mul, hs, mul_zero, zero_div]
  have himg_int := integrable_localImage hρ hα hε_le ΔT hν_meas
  let rem : Ω → ℝ := fun ω ↦
    localImage N absρ₀ α ε ΔT ν ω - localHomogImage N absρ₀ α ε ΔT + lin ω
  have hsub_int : Integrable (fun ω ↦
      localImage N absρ₀ α ε ΔT ν ω - localHomogImage N absρ₀ α ε ΔT) P :=
    himg_int.sub (integrable_const _)
  have hrem_eq : ∫ ω, rem ω ∂P =
      ∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P - localHomogImage N absρ₀ α ε ΔT := by
    rw [integral_add (f := fun ω ↦ localImage N absρ₀ α ε ΔT ν ω -
        localHomogImage N absρ₀ α ε ΔT) (g := lin) hsub_int hlin_int, hlin_mean, add_zero,
      integral_sub himg_int (integrable_const _), integral_const]
    simp
  have hpt : ∀ ω, |rem ω| ≤ 4 * absρ₀ * ∑ n : Fin N, w ω n ^ 2 := fun ω ↦ by
    have hfac : rem ω = absρ₀ *
        ((1 + ∑ n : Fin N, (u n + w ω n) ^ 2)⁻¹ - (1 + ∑ n : Fin N, u n ^ 2)⁻¹ +
          2 * (∑ n : Fin N, u n * w ω n) / (1 + ∑ n : Fin N, u n ^ 2) ^ 2) := by
      simp only [rem, himg ω, hhomog, lin, A]; ring
    rw [hfac, abs_mul, abs_of_nonneg hρ]
    exact (mul_le_mul_of_nonneg_left (inv_one_add_sum_sq_taylor_abs_le u (w ω)) hρ).trans_eq
      (by ring)
  rw [← hrem_eq]
  calc |∫ ω, rem ω ∂P| ≤ ∫ ω, |rem ω| ∂P := norm_integral_le_integral_norm rem
    _ ≤ ∫ ω, 4 * absρ₀ * ∑ n : Fin N, w ω n ^ 2 ∂P :=
        integral_mono (hsub_int.add hlin_int).abs
          ((localScaledNoise_sq_integrable hε_pos c hν_sq_int).const_mul _) hpt
    _ = 4 * absρ₀ * ∫ ω, ∑ n : Fin N, w ω n ^ 2 ∂P := integral_const_mul _ _
    _ ≤ 4 * absρ₀ * (α * (1 - ε) * (σ ^ 2 / ε)) :=
        mul_le_mul_of_nonneg_left
          (localScaledNoise_sq_integral_le hN hα hε_pos hε_le c hc_sq hν_sq_int hν_var)
          (by positivity)
    _ = 4 * absρ₀ * α * (1 - ε) * (σ ^ 2 / ε) := by ring

/-- Non-asymptotic variance bound for the stretched local quadratic functional under
second-moment-bounded travel-time perturbations. -/
theorem localImage_variance_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {absρ₀ α ε σ : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (ΔT : Fin N → ℝ) {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P)
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P)
    (hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ σ ^ 2) :
    Var[fun ω ↦ localImage N absρ₀ α ε ΔT ν ω; P] ≤
      absρ₀ ^ 2 * α * (1 - ε) * (σ ^ 2 / ε) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set c : ℝ := Real.sqrt (α * (1 - ε) / N)
  have hc_sq : c ^ 2 = α * (1 - ε) / N :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hα (sub_nonneg.mpr hε_le)) hN_pos.le)
  let u : Fin N → ℝ := fun n ↦ c * ΔT n
  let w : Ω → Fin N → ℝ := fun ω n ↦ c * (ν n ω / Real.sqrt ε)
  have hhomog : localHomogImage N absρ₀ α ε ΔT = absρ₀ * (1 + ∑ n : Fin N, u n ^ 2)⁻¹ := by
    have ht : ∀ n, (c * ΔT n) ^ 2 = (α * (1 - ε) / N) * ΔT n ^ 2 := fun n ↦ by rw [mul_pow, hc_sq]
    rw [localHomogImage, normalizedHomogImage]; simp_rw [u, ht, ← Finset.mul_sum]; ring_nf
  have himg : ∀ ω, localImage N absρ₀ α ε ΔT ν ω =
      absρ₀ * (1 + ∑ n : Fin N, (u n + w ω n) ^ 2)⁻¹ := fun ω ↦ by
    unfold localImage; congr 2
    have ht : ∀ n, (u n + w ω n) ^ 2 =
        (α * (1 - ε) / N) * (ΔT n + ν n ω / Real.sqrt ε) ^ 2 := fun n ↦ by
      simp only [u, w, ← mul_add, mul_pow, hc_sq]
    simp_rw [ht, ← Finset.mul_sum]; ring
  have hm := aestronglyMeasurable_localImage (absρ₀ := absρ₀) hα hε_le ΔT hν_meas
  have hdiff_int : Integrable
      (fun ω ↦ (localImage N absρ₀ α ε ΔT ν ω - localHomogImage N absρ₀ α ε ΔT) ^ 2) P :=
    ((memLp_localImage hρ hα hε_le ΔT hν_meas).sub (memLp_const _)).integrable_sq
  have hpt : ∀ ω, (localImage N absρ₀ α ε ΔT ν ω - localHomogImage N absρ₀ α ε ΔT) ^ 2 ≤
      absρ₀ ^ 2 * ∑ n : Fin N, w ω n ^ 2 := fun ω ↦ by
    rw [show (localImage N absρ₀ α ε ΔT ν ω - localHomogImage N absρ₀ α ε ΔT) ^ 2 =
        absρ₀ ^ 2 * ((1 + ∑ n : Fin N, (u n + w ω n) ^ 2)⁻¹ -
          (1 + ∑ n : Fin N, u n ^ 2)⁻¹) ^ 2 from by rw [himg ω, hhomog]; ring]
    exact mul_le_mul_of_nonneg_left (inv_one_add_sum_sq_sub_sq_le u (w ω)) (sq_nonneg absρ₀)
  calc Var[fun ω ↦ localImage N absρ₀ α ε ΔT ν ω; P]
      = Var[fun ω ↦ localImage N absρ₀ α ε ΔT ν ω - localHomogImage N absρ₀ α ε ΔT; P] :=
        (variance_sub_const hm _).symm
    _ ≤ ∫ ω, (localImage N absρ₀ α ε ΔT ν ω - localHomogImage N absρ₀ α ε ΔT) ^ 2 ∂P :=
        variance_le_expectation_sq (hm.sub aestronglyMeasurable_const)
    _ ≤ ∫ ω, absρ₀ ^ 2 * ∑ n : Fin N, w ω n ^ 2 ∂P :=
        integral_mono hdiff_int
          ((localScaledNoise_sq_integrable hε_pos c hν_sq_int).const_mul _) hpt
    _ = absρ₀ ^ 2 * ∫ ω, ∑ n : Fin N, w ω n ^ 2 ∂P := integral_const_mul _ _
    _ ≤ absρ₀ ^ 2 * (α * (1 - ε) * (σ ^ 2 / ε)) :=
        mul_le_mul_of_nonneg_left
          (localScaledNoise_sq_integral_le hN hα hε_pos hε_le c hc_sq hν_sq_int hν_var)
          (sq_nonneg absρ₀)
    _ = absρ₀ ^ 2 * α * (1 - ε) * (σ ^ 2 / ε) := by ring

/-- Non-asymptotic second-moment error bound `|𝔼[I²] - (|ρ₀| I₀)²| ≤ 9 |ρ₀|² α (1 - ε) σ² / ε`. -/
theorem localImage_second_moment_sub_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {absρ₀ α ε σ : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (ΔT : Fin N → ℝ) {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P)
    (hν_mean : ∀ n, ∫ ω, ν n ω ∂P = 0)
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P)
    (hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ σ ^ 2) :
    |∫ ω, localImage N absρ₀ α ε ΔT ν ω ^ 2 ∂P - localHomogImage N absρ₀ α ε ΔT ^ 2| ≤
      9 * absρ₀ ^ 2 * α * (1 - ε) * (σ ^ 2 / ε) := by
  have hvar_eq := variance_eq_sub (memLp_localImage hρ hα hε_le ΔT hν_meas)
  simp only [Pi.pow_apply] at hvar_eq
  have hmean_nn : 0 ≤ ∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P :=
    integral_nonneg (localImage_nonneg N hρ hα hε_le ΔT ν)
  have hmean_le : ∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P ≤ absρ₀ :=
    (integral_mono (integrable_localImage hρ hα hε_le ΔT hν_meas) (integrable_const absρ₀)
      (localImage_le N hρ hα hε_le ΔT ν)).trans_eq (by simp)
  have hhom_nn := localHomogImage_nonneg N hρ hα hε_le ΔT
  have hhom_le := localHomogImage_le N hρ hα hε_le ΔT
  have hbias := localImage_expectation_sub_le hN hρ hα hε_pos hε_le ΔT hν_meas hν_mean hν_sq_int
    hν_var
  have hvar := localImage_variance_le hN hρ hα hε_pos hε_le ΔT hν_meas hν_sq_int hν_var
  have hsum_abs : |∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P + localHomogImage N absρ₀ α ε ΔT| ≤
      2 * absρ₀ := by rw [abs_of_nonneg (by linarith)]; linarith
  rw [show ∫ ω, localImage N absρ₀ α ε ΔT ν ω ^ 2 ∂P - localHomogImage N absρ₀ α ε ΔT ^ 2 =
      Var[localImage N absρ₀ α ε ΔT ν; P] +
        (∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P - localHomogImage N absρ₀ α ε ΔT) *
          (∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P + localHomogImage N absρ₀ α ε ΔT) from by
    rw [hvar_eq]; ring]
  calc |Var[localImage N absρ₀ α ε ΔT ν; P] + _ * _|
      ≤ |Var[localImage N absρ₀ α ε ΔT ν; P]| +
          |∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P - localHomogImage N absρ₀ α ε ΔT| *
            |∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P + localHomogImage N absρ₀ α ε ΔT| := by
        grw [abs_add_le, abs_mul]
    _ ≤ absρ₀ ^ 2 * α * (1 - ε) * (σ ^ 2 / ε) +
          (4 * absρ₀ * α * (1 - ε) * (σ ^ 2 / ε)) * (2 * absρ₀) := by
        rw [abs_of_nonneg (variance_nonneg _ _)]; gcongr
    _ = 9 * absρ₀ ^ 2 * α * (1 - ε) * (σ ^ 2 / ε) := by ring

/-- Combined non-asymptotic expectation and variance stability for the local quadratic model,
using the exact maximum perturbation variance `σ² = max_n Var[ν_n]`. -/
theorem localImage_random_stability {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {absρ₀ α ε : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (ΔT : Fin N → ℝ) {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin N → Ω → ℝ}
    (hν_mem : ∀ n, MemLp (ν n) 2 P)
    (hν_mean : ∀ n, ∫ ω, ν n ω ∂P = 0) :
    let σsq := maxPerturbationVariance N hN ν P
    |∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P - localHomogImage N absρ₀ α ε ΔT| ≤
        4 * absρ₀ * α * (1 - ε) * (σsq / ε) ∧
      Var[fun ω ↦ localImage N absρ₀ α ε ΔT ν ω; P] ≤
        absρ₀ ^ 2 * α * (1 - ε) * (σsq / ε) := by
  intro σsq
  have hσ_sqrt : (Real.sqrt σsq) ^ 2 = σsq :=
    Real.sq_sqrt (maxPerturbationVariance_nonneg N hN ν P)
  have hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ (Real.sqrt σsq) ^ 2 := fun n ↦
    (integral_sq_le_maxPerturbationVariance N hN ν P hν_mem hν_mean n).trans_eq hσ_sqrt.symm
  have h1 := localImage_expectation_sub_le hN hρ hα hε_pos hε_le ΔT
    (fun n ↦ (hν_mem n).aestronglyMeasurable) hν_mean (fun n ↦ (hν_mem n).integrable_sq) hν_var
  have h2 := localImage_variance_le hN hρ hα hε_pos hε_le ΔT
    (fun n ↦ (hν_mem n).aestronglyMeasurable) (fun n ↦ (hν_mem n).integrable_sq) hν_var
  rw [hσ_sqrt] at h1 h2
  exact ⟨h1, h2⟩

/-- Asymptotic `O(σ² / ε)` expectation bias bound for the stretched local quadratic model. -/
theorem localImage_expectation_isBigO {ι : Type*} {l : Filter ι} {N : ℕ} (hN : 0 < N)
    {absρ₀ α : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α)
    {ε σ : ι → ℝ} {ΔT : ι → Fin N → ℝ}
    {Ω_ι : ι → Type*} {mΩ_ι : ∀ i, MeasurableSpace (Ω_ι i)}
    {P_ι : ∀ i, Measure (Ω_ι i)} {ν_ι : ∀ i, Fin N → Ω_ι i → ℝ}
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (P_ι i))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_le : ∀ᶠ i in l, ε i ≤ 1)
    (hν_meas : ∀ᶠ i in l, ∀ n, AEStronglyMeasurable (ν_ι i n) (P_ι i))
    (hν_mean : ∀ᶠ i in l, ∀ n, ∫ ω, ν_ι i n ω ∂(P_ι i) = 0)
    (hν_sq_int : ∀ᶠ i in l, ∀ n, Integrable (fun ω ↦ ν_ι i n ω ^ 2) (P_ι i))
    (hν_var : ∀ᶠ i in l, ∀ n, ∫ ω, ν_ι i n ω ^ 2 ∂(P_ι i) ≤ σ i ^ 2) :
    (fun i ↦ ∫ ω, localImage N absρ₀ α (ε i) (ΔT i) (ν_ι i) ω ∂(P_ι i) -
      localHomogImage N absρ₀ α (ε i) (ΔT i)) =O[l] (fun i ↦ σ i ^ 2 / ε i) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * absρ₀ * α, ?_⟩
  filter_upwards [hprob, hε_pos, hε_le, hν_meas, hν_mean, hν_sq_int, hν_var] with
    i _ hεp hεl hm hmean hsq hvar
  have hb := localImage_expectation_sub_le hN hρ hα hεp hεl (ΔT i) hm hmean hsq hvar
  have h1m : 1 - ε i ≤ 1 := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hεp.le)]
  calc |∫ ω, localImage N absρ₀ α (ε i) (ΔT i) (ν_ι i) ω ∂(P_ι i) -
          localHomogImage N absρ₀ α (ε i) (ΔT i)|
      ≤ 4 * absρ₀ * α * (1 - ε i) * (σ i ^ 2 / ε i) := hb
    _ ≤ 4 * absρ₀ * α * 1 * (σ i ^ 2 / ε i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1m (by positivity))
          (div_nonneg (sq_nonneg _) hεp.le)
    _ = 4 * absρ₀ * α * (σ i ^ 2 / ε i) := by ring

/-- Asymptotic `O(σ² / ε)` variance bound for the stretched local quadratic model. -/
theorem localImage_variance_isBigO {ι : Type*} {l : Filter ι} {N : ℕ} (hN : 0 < N)
    {absρ₀ α : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α)
    {ε σ : ι → ℝ} {ΔT : ι → Fin N → ℝ}
    {Ω_ι : ι → Type*} {mΩ_ι : ∀ i, MeasurableSpace (Ω_ι i)}
    {P_ι : ∀ i, Measure (Ω_ι i)} {ν_ι : ∀ i, Fin N → Ω_ι i → ℝ}
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (P_ι i))
    (hε_pos : ∀ᶠ i in l, 0 < ε i) (hε_le : ∀ᶠ i in l, ε i ≤ 1)
    (hν_meas : ∀ᶠ i in l, ∀ n, AEStronglyMeasurable (ν_ι i n) (P_ι i))
    (hν_sq_int : ∀ᶠ i in l, ∀ n, Integrable (fun ω ↦ ν_ι i n ω ^ 2) (P_ι i))
    (hν_var : ∀ᶠ i in l, ∀ n, ∫ ω, ν_ι i n ω ^ 2 ∂(P_ι i) ≤ σ i ^ 2) :
    (fun i ↦ Var[fun ω ↦ localImage N absρ₀ α (ε i) (ΔT i) (ν_ι i) ω; P_ι i]) =O[l]
      (fun i ↦ σ i ^ 2 / ε i) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨absρ₀ ^ 2 * α, ?_⟩
  filter_upwards [hprob, hε_pos, hε_le, hν_meas, hν_sq_int, hν_var] with
    i _ hεp hεl hm hsq hvar
  have hb := localImage_variance_le hN hρ hα hεp hεl (ΔT i) hm hsq hvar
  have h1m : 1 - ε i ≤ 1 := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _),
    abs_of_nonneg (div_nonneg (sq_nonneg _) hεp.le)]
  calc Var[fun ω ↦ localImage N absρ₀ α (ε i) (ΔT i) (ν_ι i) ω; P_ι i]
      ≤ absρ₀ ^ 2 * α * (1 - ε i) * (σ i ^ 2 / ε i) := hb
    _ ≤ absρ₀ ^ 2 * α * 1 * (σ i ^ 2 / ε i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1m (by positivity))
          (div_nonneg (sq_nonneg _) hεp.le)
    _ = absρ₀ ^ 2 * α * (σ i ^ 2 / ε i) := by ring

end LocalStability

/-! ### Section 3: Exact frequency-sum imaging functional `1 / F_ε` and Taylor stability -/

section ExactFunctional

/-- Squared modulus `|Φ_n|²` of the exact normalized frequency-sum kernel. -/
def phiSqExact {M N : ℕ} (ω_freq : Fin M → ℝ) (Δτ : Fin N → ℝ) (n : Fin N) : ℝ :=
  ‖(1 / (M : ℂ)) *
    ∑ m : Fin M, Complex.exp (Complex.I * ((ω_freq m : ℂ) * (Δτ n : ℂ)))‖ ^ 2

/-- Definitional unfolding of `phiSqExact`. -/
lemma phiSqExact_def {M N : ℕ} (ω_freq : Fin M → ℝ) (Δτ : Fin N → ℝ) (n : Fin N) :
    phiSqExact ω_freq Δτ n =
      ‖(1 / (M : ℂ)) *
        ∑ m : Fin M, Complex.exp (Complex.I * ((ω_freq m : ℂ) * (Δτ n : ℂ)))‖ ^ 2 := rfl

/-- Real cosine double-sum representation of `|Φ(t)|²`. -/
def phiSqReal {M : ℕ} (ω_freq : Fin M → ℝ) (t : ℝ) : ℝ :=
  (1 / (M : ℝ) ^ 2) * ∑ m : Fin M, ∑ k : Fin M, Real.cos ((ω_freq m - ω_freq k) * t)

/-- Definitional unfolding of `phiSqReal`. -/
lemma phiSqReal_def {M : ℕ} (ω_freq : Fin M → ℝ) (t : ℝ) :
    phiSqReal ω_freq t =
      (1 / (M : ℝ) ^ 2) * ∑ m : Fin M, ∑ k : Fin M, Real.cos ((ω_freq m - ω_freq k) * t) := rfl

/-- Derivative `d/dt |Φ(t)|²` of the real cosine double-sum kernel. -/
def phiSqDerivReal {M : ℕ} (ω_freq : Fin M → ℝ) (t : ℝ) : ℝ :=
  -(1 / (M : ℝ) ^ 2) * ∑ m : Fin M, ∑ k : Fin M,
    (ω_freq m - ω_freq k) * Real.sin ((ω_freq m - ω_freq k) * t)

/-- Definitional unfolding of `phiSqDerivReal`. -/
lemma phiSqDerivReal_def {M : ℕ} (ω_freq : Fin M → ℝ) (t : ℝ) :
    phiSqDerivReal ω_freq t =
      -(1 / (M : ℝ) ^ 2) * ∑ m : Fin M, ∑ k : Fin M,
        (ω_freq m - ω_freq k) * Real.sin ((ω_freq m - ω_freq k) * t) := rfl

private lemma normSq_sum_exp_I_eq_sum_cos {M : ℕ} (θ : Fin M → ℝ) :
    Complex.normSq (∑ m : Fin M, Complex.exp (Complex.I * (θ m : ℂ))) =
      ∑ m : Fin M, ∑ k : Fin M, Real.cos (θ m - θ k) := by
  have hre : ∀ z : ℂ, Complex.normSq z = (z * star z).re := fun z ↦ by
    simpa [RCLike.star_def] using (congr_arg Complex.re (Complex.mul_conj z)).symm
  rw [hre, star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hstar : star (Complex.exp (Complex.I * (θ k : ℂ))) =
      Complex.exp (-Complex.I * (θ k : ℂ)) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; simp [mul_comm]
  rw [hstar, ← Complex.exp_add, show Complex.I * (θ m : ℂ) + -Complex.I * (θ k : ℂ) =
      ((θ m - θ k : ℝ) : ℂ) * Complex.I from by push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- Equivalence between `phiSqExact` and `phiSqReal` evaluated at `Δτ n`. -/
lemma phiSqExact_eq_phiSqReal {M N : ℕ} (hM : 0 < M) (ω_freq : Fin M → ℝ) (Δτ : Fin N → ℝ)
    (n : Fin N) :
    phiSqExact ω_freq Δτ n = phiSqReal ω_freq (Δτ n) := by
  unfold phiSqExact phiSqReal
  set z : ℂ := ∑ m : Fin M, Complex.exp (Complex.I * ((ω_freq m : ℂ) * (Δτ n : ℂ)))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hscale : ‖(1 / (M : ℂ))‖ ^ 2 = 1 / (M : ℝ) ^ 2 := by
    rw [show (1 / (M : ℂ)) = (((1 / (M : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_pow, one_div]
  have hz : z = ∑ m : Fin M, Complex.exp (Complex.I * ((ω_freq m * Δτ n : ℝ) : ℂ)) := by
    simp [z]
  rw [norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq z, hscale, hz,
    normSq_sum_exp_I_eq_sum_cos (fun m ↦ ω_freq m * Δτ n)]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring_nf

/-- Value `phiSqReal ω_freq 0 = 1` at zero travel-time difference for `0 < M`. -/
lemma phiSqReal_zero {M : ℕ} (hM : 0 < M) (ω_freq : Fin M → ℝ) :
    phiSqReal ω_freq 0 = 1 := by
  unfold phiSqReal
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp [(Nat.cast_pos.mpr hM).ne']

/-- Nonnegativity of `phiSqExact`. -/
lemma phiSqExact_nonneg {M N : ℕ} (ω_freq : Fin M → ℝ) (Δτ : Fin N → ℝ) (n : Fin N) :
    0 ≤ phiSqExact ω_freq Δτ n :=
  sq_nonneg _

/-- Universal upper bound `phiSqExact ≤ 1` for `0 < M`. -/
lemma phiSqExact_le_one {M N : ℕ} (hM : 0 < M) (ω_freq : Fin M → ℝ) (Δτ : Fin N → ℝ)
    (n : Fin N) :
    phiSqExact ω_freq Δτ n ≤ 1 := by
  unfold phiSqExact
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 : ‖(1 / (M : ℂ))‖ = 1 / (M : ℝ) := by
    rw [show (1 / (M : ℂ)) = (((1 / (M : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 : ‖∑ m : Fin M, Complex.exp (Complex.I * ((ω_freq m : ℂ) * (Δτ n : ℂ)))‖ ≤ M := by
    calc ‖∑ m : Fin M, _‖
        ≤ ∑ m : Fin M, ‖Complex.exp (Complex.I * ((ω_freq m : ℂ) * (Δτ n : ℂ)))‖ :=
          norm_sum_le _ _
      _ = ∑ _m : Fin M, (1 : ℝ) := Finset.sum_congr rfl fun m _ ↦ by
          rw [show Complex.I * ((ω_freq m : ℂ) * (Δτ n : ℂ)) =
              ((ω_freq m * Δτ n : ℝ) : ℂ) * Complex.I from by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      _ = M := by simp
  have hnorm : ‖(1 / (M : ℂ)) *
      ∑ m : Fin M, Complex.exp (Complex.I * ((ω_freq m : ℂ) * (Δτ n : ℂ)))‖ ≤ 1 := by
    rw [norm_mul, h1]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (one_div_mul_cancel hM_pos.ne')
  nlinarith [norm_nonneg ((1 / (M : ℂ)) *
    ∑ m : Fin M, Complex.exp (Complex.I * ((ω_freq m : ℂ) * (Δτ n : ℂ))))]

/-- Nonnegativity of `phiSqReal` for `0 < M`. -/
lemma phiSqReal_nonneg {M : ℕ} (hM : 0 < M) (ω_freq : Fin M → ℝ) (t : ℝ) :
    0 ≤ phiSqReal ω_freq t :=
  (phiSqExact_eq_phiSqReal hM ω_freq (fun _ ↦ t) ⟨0, zero_lt_one⟩).symm ▸
    phiSqExact_nonneg _ _ _

/-- Universal upper bound `phiSqReal ≤ 1` for `0 < M`. -/
lemma phiSqReal_le_one {M : ℕ} (hM : 0 < M) (ω_freq : Fin M → ℝ) (t : ℝ) :
    phiSqReal ω_freq t ≤ 1 :=
  (phiSqExact_eq_phiSqReal hM ω_freq (fun _ ↦ t) ⟨0, zero_lt_one⟩).symm ▸
    phiSqExact_le_one hM _ _ _

/-- Quadratic lower-deviation bound `1 - phiSqReal ω_freq t ≤ BΔ² t² / 2`. -/
lemma one_sub_phiSqReal_le {M : ℕ} (hM : 0 < M) (ω_freq : Fin M → ℝ)
    {BΔ : ℝ} (hB : ∀ m k, |ω_freq m - ω_freq k| ≤ BΔ) (t : ℝ) :
    1 - phiSqReal ω_freq t ≤ BΔ ^ 2 * t ^ 2 / 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsum1 : ∑ _m : Fin M, ∑ _k : Fin M, (1 : ℝ) = (M : ℝ) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, sq]
  have h1 : (1 : ℝ) - phiSqReal ω_freq t =
      (1 / (M : ℝ) ^ 2) * ∑ m : Fin M, ∑ k : Fin M,
        (1 - Real.cos ((ω_freq m - ω_freq k) * t)) := by
    unfold phiSqReal
    set S := ∑ m : Fin M, ∑ k : Fin M, Real.cos ((ω_freq m - ω_freq k) * t)
    have hid : 1 - 1 / (M : ℝ) ^ 2 * S = 1 / (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - S) := by
      field_simp [hM_pos.ne']
    rw [hid, ← hsum1]
    simp_rw [S, ← Finset.sum_sub_distrib]
  rw [h1]
  have hpt : ∀ m k : Fin M, 1 - Real.cos ((ω_freq m - ω_freq k) * t) ≤ BΔ ^ 2 * t ^ 2 / 2 := by
    intro m k
    have hsq : ((ω_freq m - ω_freq k) * t) ^ 2 ≤ BΔ ^ 2 * t ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_nonneg (le_trans (abs_nonneg _) (hB m k))]; exact hB m k))
        (sq_nonneg t)
    linarith [Real.one_sub_sq_div_two_le_cos (x := (ω_freq m - ω_freq k) * t)]
  calc (1 / (M : ℝ) ^ 2) * ∑ m : Fin M, ∑ k : Fin M, (1 - Real.cos ((ω_freq m - ω_freq k) * t))
      ≤ (1 / (M : ℝ) ^ 2) * ∑ _m : Fin M, ∑ _k : Fin M, (BΔ ^ 2 * t ^ 2 / 2) := by
        gcongr with m _ k _; exact hpt m k
    _ = BΔ ^ 2 * t ^ 2 / 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hM_pos.ne']

/-- Linear derivative bound `|phiSqDerivReal ω_freq t| ≤ BΔ² |t|`. -/
lemma abs_phiSqDerivReal_le {M : ℕ} (hM : 0 < M) (ω_freq : Fin M → ℝ)
    {BΔ : ℝ} (hB : ∀ m k, |ω_freq m - ω_freq k| ≤ BΔ) (t : ℝ) :
    |phiSqDerivReal ω_freq t| ≤ BΔ ^ 2 * |t| := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  unfold phiSqDerivReal
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hsum : |∑ m : Fin M, ∑ k : Fin M,
      (ω_freq m - ω_freq k) * Real.sin ((ω_freq m - ω_freq k) * t)| ≤
      (M : ℝ) ^ 2 * (BΔ ^ 2 * |t|) := by
    calc |∑ m : Fin M, ∑ k : Fin M, _|
        ≤ ∑ m : Fin M, ∑ k : Fin M,
            |(ω_freq m - ω_freq k) * Real.sin ((ω_freq m - ω_freq k) * t)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun m _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _m : Fin M, ∑ _k : Fin M, (BΔ ^ 2 * |t|) := by
          refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          have h2 : |Real.sin ((ω_freq m - ω_freq k) * t)| ≤ BΔ * |t| :=
            Real.abs_sin_le_abs.trans
              (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB m k) (abs_nonneg t))
          exact (mul_le_mul (hB m k) h2 (abs_nonneg _) (le_trans (abs_nonneg _) (hB m k))).trans_eq
            (by ring)
      _ = (M : ℝ) ^ 2 * (BΔ ^ 2 * |t|) := by simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
  calc (1 / (M : ℝ) ^ 2) * |∑ m : Fin M, ∑ k : Fin M, _|
      ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) ^ 2 * (BΔ ^ 2 * |t|)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = BΔ ^ 2 * |t| := by field_simp [hM_pos.ne']

private lemma abs_cos_taylor_le (x δ : ℝ) :
    |Real.cos (x + δ) - Real.cos x + δ * Real.sin x| ≤ δ ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ Real.cos (x + s * δ) - Real.cos x + s * δ * Real.sin x
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g ((-Real.sin (x + s * δ) + Real.sin x) * δ) (Set.Icc 0 1) s := by
    intro s _
    have h1 : HasDerivAt (fun u ↦ x + u * δ) (1 * δ) s :=
      ((hasDerivAt_id s).mul_const δ).const_add x
    have hlin : HasDerivAt (fun u ↦ u * δ * Real.sin x) ((1 * δ) * Real.sin x) s :=
      ((hasDerivAt_id s).mul_const δ).mul_const (Real.sin x)
    exact (by convert (h1.cos.sub (hasDerivAt_const s (Real.cos x))).add hlin using 1; ring :
      HasDerivAt g ((-Real.sin (x + s * δ) + Real.sin x) * δ) s).hasDerivWithinAt
  have hg_bound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖(-Real.sin (x + s * δ) + Real.sin x) * δ‖ ≤ δ ^ 2 := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul]
    have hsin : |-Real.sin (x + s * δ) + Real.sin x| ≤ |s * δ| := by
      rw [show -Real.sin (x + s * δ) + Real.sin x = Real.sin x - Real.sin (x + s * δ) by ring]
      simpa [sub_add_cancel_left, abs_neg] using Real.abs_sin_sub_sin_le x (x + s * δ)
    have hs_abs : |s * δ| ≤ |δ| := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (abs_nonneg δ) hs.2.le
    calc |-Real.sin (x + s * δ) + Real.sin x| * |δ|
        ≤ |δ| * |δ| := mul_le_mul_of_nonneg_right (hsin.trans hs_abs) (abs_nonneg δ)
      _ = δ ^ 2 := by rw [← sq, sq_abs]
  simpa [g, Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hg_bound

/-- Second-order Taylor remainder bound for `phiSqReal` in terms of `phiSqDerivReal`. -/
lemma abs_phiSqReal_taylor_le {M : ℕ} (hM : 0 < M) (ω_freq : Fin M → ℝ)
    {BΔ : ℝ} (hB : ∀ m k, |ω_freq m - ω_freq k| ≤ BΔ) (t h : ℝ) :
    |phiSqReal ω_freq (t + h) - phiSqReal ω_freq t - phiSqDerivReal ω_freq t * h| ≤
      BΔ ^ 2 * h ^ 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hid : phiSqReal ω_freq (t + h) - phiSqReal ω_freq t - phiSqDerivReal ω_freq t * h =
      (1 / (M : ℝ) ^ 2) * ∑ m : Fin M, ∑ k : Fin M,
        (Real.cos ((ω_freq m - ω_freq k) * t + (ω_freq m - ω_freq k) * h) -
          Real.cos ((ω_freq m - ω_freq k) * t) +
          ((ω_freq m - ω_freq k) * h) * Real.sin ((ω_freq m - ω_freq k) * t)) := by
    unfold phiSqReal phiSqDerivReal
    have hpt : ∀ m k : Fin M,
        (ω_freq m - ω_freq k) * (t + h) =
          (ω_freq m - ω_freq k) * t + (ω_freq m - ω_freq k) * h := fun m k ↦ by ring
    simp_rw [hpt]
    have hmul : (∑ m : Fin M, ∑ k : Fin M,
        (ω_freq m - ω_freq k) * Real.sin ((ω_freq m - ω_freq k) * t)) * h =
        ∑ m : Fin M, ∑ k : Fin M,
          ((ω_freq m - ω_freq k) * h) * Real.sin ((ω_freq m - ω_freq k) * t) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [mul_assoc (-(1 / (M : ℝ) ^ 2)) _ h, hmul]
    set S1 := ∑ m : Fin M, ∑ k : Fin M,
      Real.cos ((ω_freq m - ω_freq k) * t + (ω_freq m - ω_freq k) * h)
    set S2 := ∑ m : Fin M, ∑ k : Fin M, Real.cos ((ω_freq m - ω_freq k) * t)
    set S3 := ∑ m : Fin M, ∑ k : Fin M,
      ((ω_freq m - ω_freq k) * h) * Real.sin ((ω_freq m - ω_freq k) * t)
    rw [show (1 / (M : ℝ) ^ 2) * S1 - (1 / (M : ℝ) ^ 2) * S2 - -(1 / (M : ℝ) ^ 2) * S3 =
        (1 / (M : ℝ) ^ 2) * (S1 - S2 + S3) by ring]
    congr 1
    simp only [S1, S2, S3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hid, abs_mul, abs_of_nonneg (by positivity)]
  have hsum : |∑ m : Fin M, ∑ k : Fin M,
      (Real.cos ((ω_freq m - ω_freq k) * t + (ω_freq m - ω_freq k) * h) -
        Real.cos ((ω_freq m - ω_freq k) * t) +
        ((ω_freq m - ω_freq k) * h) * Real.sin ((ω_freq m - ω_freq k) * t))| ≤
      (M : ℝ) ^ 2 * (BΔ ^ 2 * h ^ 2) := by
    calc |∑ m : Fin M, ∑ k : Fin M, _|
        ≤ ∑ m : Fin M, ∑ k : Fin M,
            |Real.cos ((ω_freq m - ω_freq k) * t + (ω_freq m - ω_freq k) * h) -
              Real.cos ((ω_freq m - ω_freq k) * t) +
              ((ω_freq m - ω_freq k) * h) * Real.sin ((ω_freq m - ω_freq k) * t)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun m _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _m : Fin M, ∑ _k : Fin M, (BΔ ^ 2 * h ^ 2) := by
          refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          have hsq : ((ω_freq m - ω_freq k) * h) ^ 2 ≤ BΔ ^ 2 * h ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right
              (sq_le_sq.mpr (by
                rw [abs_of_nonneg (le_trans (abs_nonneg _) (hB m k))]
                exact hB m k))
              (sq_nonneg h)
          exact (abs_cos_taylor_le _ _).trans hsq
      _ = (M : ℝ) ^ 2 * (BΔ ^ 2 * h ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
  calc (1 / (M : ℝ) ^ 2) * |∑ m : Fin M, ∑ k : Fin M, _|
      ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) ^ 2 * (BΔ ^ 2 * h ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = BΔ ^ 2 * h ^ 2 := by field_simp [hM_pos.ne']

/-- Equispaced frequency grid `ω_m = ω₀ (1 + β (m / (M - 1) - 1 / 2))` over `M` frequencies. -/
def equispacedFreqs (ω₀ β : ℝ) (M : ℕ) (m : Fin M) : ℝ :=
  ω₀ * (1 + β * ((m : ℝ) / ((M : ℝ) - 1) - 1 / 2))

/-- Definitional unfolding of `equispacedFreqs`. -/
lemma equispacedFreqs_def (ω₀ β : ℝ) (M : ℕ) (m : Fin M) :
    equispacedFreqs ω₀ β M m = ω₀ * (1 + β * ((m : ℝ) / ((M : ℝ) - 1) - 1 / 2)) := rfl

/-- Entry formula for `equispacedFreqs`. -/
@[simp, grind =]
lemma equispacedFreqs_apply (ω₀ β : ℝ) (M : ℕ) (m : Fin M) :
    equispacedFreqs ω₀ β M m = ω₀ * (1 + β * ((m : ℝ) / ((M : ℝ) - 1) - 1 / 2)) := rfl

private lemma sum_fin_id (M : ℕ) :
    ∑ m : Fin M, (m : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; push_cast; ring

private lemma sum_fin_sq (M : ℕ) :
    ∑ m : Fin M, (m : ℝ) ^ 2 = (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; push_cast; ring

/-- Closed form `∑_{m,k < M} (m - k)² = M² (M² - 1) / 6`. -/
lemma sum_fin_sub_sq_eq (M : ℕ) :
    (∑ m : Fin M, ∑ k : Fin M, ((m : ℝ) - (k : ℝ)) ^ 2) =
      (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6 := by
  have hpt : ∀ m k : Fin M,
      ((m : ℝ) - (k : ℝ)) ^ 2 = (m : ℝ) ^ 2 - 2 * ((m : ℝ) * (k : ℝ)) + (k : ℝ) ^ 2 :=
    fun m k ↦ by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sum_fin_id, sum_fin_sq]
  ring

/-- Exact fourth-order Taylor approximation of `|Φ_n|²` for equispaced frequencies, linking
the full functional directly to `stretchedAlpha`. -/
theorem phiSqExact_equispaced_taylor {M N : ℕ} (hM : 2 ≤ M) (ω₀ β B : ℝ)
    (hbw : ω₀ * β = 2 * Real.pi * B) (Δτ : Fin N → ℝ) (n : Fin N) :
    |phiSqExact (equispacedFreqs ω₀ β M) Δτ n - (1 - stretchedAlpha B M * Δτ n ^ 2)| ≤
      (2 / 3) * Real.pi ^ 4 * B ^ 4 * Δτ n ^ 4 := by
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega) hM
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
    linarith
  rw [phiSqExact_eq_phiSqReal hM_pos]
  have hdiff : ∀ m k : Fin M,
      equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k =
        (2 * Real.pi * B / ((M : ℝ) - 1)) * ((m : ℝ) - (k : ℝ)) := by
    intro m k; unfold equispacedFreqs
    calc _ = (ω₀ * β) * (((m : ℝ) - (k : ℝ)) / ((M : ℝ) - 1)) := by ring
      _ = (2 * Real.pi * B / ((M : ℝ) - 1)) * ((m : ℝ) - (k : ℝ)) := by rw [hbw]; ring
  have hquad_sum :
      (1 / (2 * (M : ℝ) ^ 2)) * ∑ m : Fin M, ∑ k : Fin M,
        ((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n) ^ 2 =
        stretchedAlpha B M * Δτ n ^ 2 := by
    have ht : ∀ m k : Fin M,
        ((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n) ^ 2 =
          (2 * Real.pi * B / ((M : ℝ) - 1) * Δτ n) ^ 2 * ((m : ℝ) - (k : ℝ)) ^ 2 :=
      fun m k ↦ by rw [hdiff m k]; ring
    simp_rw [ht, ← Finset.mul_sum, sum_fin_sub_sq_eq]; unfold stretchedAlpha
    rw [show (M : ℝ) ^ 2 - 1 = ((M : ℝ) + 1) * ((M : ℝ) - 1) by ring]
    field_simp [hM_real.ne', hM1.ne']; ring
  have hid : phiSqReal (equispacedFreqs ω₀ β M) (Δτ n) - (1 - stretchedAlpha B M * Δτ n ^ 2) =
      (1 / (M : ℝ) ^ 2) * ∑ m : Fin M, ∑ k : Fin M,
        ((((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n) ^ 2 / 2) -
          (1 - Real.cos ((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n))) := by
    have hsum1 : ∑ _m : Fin M, ∑ _k : Fin M, (1 : ℝ) = (M : ℝ) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, sq]
    unfold phiSqReal; rw [← hquad_sum]
    set A := ∑ m : Fin M, ∑ k : Fin M,
      ((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n) ^ 2
    set C := ∑ m : Fin M, ∑ k : Fin M,
      Real.cos ((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n)
    have hsum_A : ∑ m : Fin M, ∑ k : Fin M,
        ((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n) ^ 2 / 2 = A / 2 := by
      simp_rw [← Finset.sum_div, A]
    have hsum_C : ∑ m : Fin M, ∑ k : Fin M,
        (1 - Real.cos ((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n)) =
        (M : ℝ) ^ 2 - C := by
      simp_rw [Finset.sum_sub_distrib, hsum1, C]
    have hpull_sum : ∑ m : Fin M, ∑ k : Fin M,
        ((((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n) ^ 2 / 2) -
          (1 - Real.cos ((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n))) =
        A / 2 - ((M : ℝ) ^ 2 - C) := by
      rw [Finset.sum_congr rfl fun m _ ↦ by rw [Finset.sum_sub_distrib]]
      rw [Finset.sum_sub_distrib, hsum_A, hsum_C]
    rw [hpull_sum]
    change (1 / (M : ℝ) ^ 2) * C - (1 - (1 / (2 * (M : ℝ) ^ 2)) * A) =
      (1 / (M : ℝ) ^ 2) * (A / 2 - ((M : ℝ) ^ 2 - C))
    field_simp [hM_real.ne']; ring
  have hcos_fourth : ∀ x : ℝ, |x ^ 2 / 2 - (1 - Real.cos x)| ≤ x ^ 4 / 24 := by
    intro x
    have hsin : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h2
      linarith [Real.cos_sq_add_sin_sq (x / 2)]
    rw [show x ^ 2 / 2 - (1 - Real.cos x) =
        2 * (((x / 2) - Real.sin (x / 2)) * ((x / 2) + Real.sin (x / 2))) by rw [hsin]; ring,
      abs_mul, abs_of_nonneg (by positivity), abs_mul]
    have h2 : |x / 2 + Real.sin (x / 2)| ≤ 2 * |x / 2| :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_abs (x := x / 2)])
    calc 2 * (|x / 2 - Real.sin (x / 2)| * |x / 2 + Real.sin (x / 2)|)
        ≤ 2 * ((|x / 2| ^ 3 / 6) * (2 * |x / 2|)) := by gcongr; exact Real.abs_sub_sin_le (x / 2)
      _ = |x| ^ 4 / 24 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
      _ = x ^ 4 / 24 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have hfreq_bd : ∀ m k : Fin M,
      |equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k| ≤ 2 * Real.pi * |B| := fun m k ↦ by
    have hm_le : (m : ℝ) ≤ (M : ℝ) - 1 := by
      have : (m : ℝ) + 1 ≤ M := by exact_mod_cast m.isLt
      linarith
    have hk_le : (k : ℝ) ≤ (M : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ M := by exact_mod_cast k.isLt
      linarith
    have hmk : |(m : ℝ) - (k : ℝ)| ≤ (M : ℝ) - 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [hdiff m k, abs_mul, abs_div, abs_of_pos hM1, abs_mul, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left hmk (by positivity)).trans_eq (div_mul_cancel₀ _ hM1.ne')
  rw [hid, abs_mul, abs_of_nonneg (by positivity)]
  have hsum_bd : |∑ m : Fin M, ∑ k : Fin M,
      ((((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n) ^ 2 / 2) -
        (1 - Real.cos ((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n)))| ≤
      (M : ℝ) ^ 2 * ((2 / 3) * Real.pi ^ 4 * B ^ 4 * Δτ n ^ 4) := by
    calc |∑ m : Fin M, ∑ k : Fin M, _|
        ≤ ∑ m : Fin M, ∑ k : Fin M,
            |(((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n) ^ 2 / 2) -
              (1 - Real.cos ((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun m _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _m : Fin M, ∑ _k : Fin M, ((2 / 3) * Real.pi ^ 4 * B ^ 4 * Δτ n ^ 4) := by
          refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          have h2 : |equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k| ^ 4 ≤
              (2 * Real.pi * |B|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hfreq_bd m k) 4
          have h3 : ((equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) * Δτ n) ^ 4 ≤
              (2 * Real.pi * |B|) ^ 4 * Δτ n ^ 4 := by
            rw [mul_pow, show (equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k) ^ 4 =
                |equispacedFreqs ω₀ β M m - equispacedFreqs ω₀ β M k| ^ 4 from by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
          have h4 : (2 * Real.pi * |B|) ^ 4 = 16 * Real.pi ^ 4 * B ^ 4 := by
            rw [mul_pow, mul_pow, show |B| ^ 4 = B ^ 4 from by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]; ring
          exact (hcos_fourth _).trans ((div_le_div_of_nonneg_right h3 (by norm_num)).trans_eq
            (by rw [h4]; ring))
      _ = (M : ℝ) ^ 2 * ((2 / 3) * Real.pi ^ 4 * B ^ 4 * Δτ n ^ 4) := by
          simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
  calc (1 / (M : ℝ) ^ 2) * |∑ m : Fin M, ∑ k : Fin M, _|
      ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) ^ 2 * ((2 / 3) * Real.pi ^ 4 * B ^ 4 * Δτ n ^ 4)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = (2 / 3) * Real.pi ^ 4 * B ^ 4 * Δτ n ^ 4 := by field_simp [hM_real.ne']

end ExactFunctional

/-! ### Section 4: Local regularization tuning and second-moment derivative -/

section ParameterSelection

/-- Any choice of `ε ∈ (0, 1]` satisfying `max (4 |ρ₀| α σ², |ρ₀|² α σ²) / δ ≤ ε` ensures
that both expectation bias and variance of the local quadratic image are bounded by `δ`. -/
theorem localImage_tune_epsilon {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {absρ₀ α σ δ ε : ℝ} (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (htune1 : 4 * absρ₀ * α * σ ^ 2 / δ ≤ ε)
    (htune2 : absρ₀ ^ 2 * α * σ ^ 2 / δ ≤ ε)
    (ΔT : Fin N → ℝ) {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin N → Ω → ℝ}
    (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P)
    (hν_mean : ∀ n, ∫ ω, ν n ω ∂P = 0)
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P)
    (hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ σ ^ 2) :
    |∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P - localHomogImage N absρ₀ α ε ΔT| ≤ δ ∧
      Var[fun ω ↦ localImage N absρ₀ α ε ΔT ν ω; P] ≤ δ := by
  have hbias := localImage_expectation_sub_le hN hρ hα hε_pos hε_le ΔT hν_meas hν_mean hν_sq_int
    hν_var
  have hvar := localImage_variance_le hN hρ hα hε_pos hε_le ΔT hν_meas hν_sq_int hν_var
  have h1m : 1 - ε ≤ 1 := by linarith
  have hε_bias : 4 * absρ₀ * α * σ ^ 2 ≤ δ * ε :=
    ((div_le_iff₀ hδ).mp htune1).trans_eq (mul_comm _ _)
  have hε_var : absρ₀ ^ 2 * α * σ ^ 2 ≤ δ * ε :=
    ((div_le_iff₀ hδ).mp htune2).trans_eq (mul_comm _ _)
  constructor
  · calc |∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P - localHomogImage N absρ₀ α ε ΔT|
        ≤ 4 * absρ₀ * α * (1 - ε) * (σ ^ 2 / ε) := hbias
      _ ≤ 4 * absρ₀ * α * 1 * (σ ^ 2 / ε) := by gcongr
      _ = (4 * absρ₀ * α * σ ^ 2) / ε := by ring
      _ ≤ (δ * ε) / ε := div_le_div_of_nonneg_right hε_bias hε_pos.le
      _ = δ := mul_div_cancel_right₀ δ hε_pos.ne'
  · calc Var[fun ω ↦ localImage N absρ₀ α ε ΔT ν ω; P]
        ≤ absρ₀ ^ 2 * α * (1 - ε) * (σ ^ 2 / ε) := hvar
      _ ≤ absρ₀ ^ 2 * α * 1 * (σ ^ 2 / ε) := by gcongr
      _ = (absρ₀ ^ 2 * α * σ ^ 2) / ε := by ring
      _ ≤ (δ * ε) / ε := div_le_div_of_nonneg_right hε_var hε_pos.le
      _ = δ := mul_div_cancel_right₀ δ hε_pos.ne'

/-- Explicit selection of `ε ∈ (0, 1)` given `σ² < r` (`0 < r`): setting
`ε = max (σ² / r) (r' / 2)` (`ε = 1 / 2` when `σ = 0`, `ε = σ² / r` when `σ > 0`) enforces
`ε < 1`, `σ² / ε ≤ r`, and `σ / √r ≤ √ε`, preventing degenerate `ε = 1` subspace collapse. -/
theorem localImage_sigma_epsilon_exists {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {absρ₀ α σ : ℝ} (r : ℝ) (hρ : 0 ≤ absρ₀) (hα : 0 ≤ α) (hσ : 0 ≤ σ) (hr : 0 < r)
    (hσr : σ ^ 2 < r) (ΔT : Fin N → ℝ) {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin N → Ω → ℝ} (hν_meas : ∀ n, AEStronglyMeasurable (ν n) P)
    (hν_mean : ∀ n, ∫ ω, ν n ω ∂P = 0)
    (hν_sq_int : ∀ n, Integrable (fun ω ↦ ν n ω ^ 2) P)
    (hν_var : ∀ n, ∫ ω, ν n ω ^ 2 ∂P ≤ σ ^ 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ σ ^ 2 / ε ≤ r ∧ σ / Real.sqrt r ≤ Real.sqrt ε ∧
      |∫ ω, localImage N absρ₀ α ε ΔT ν ω ∂P - localHomogImage N absρ₀ α ε ΔT| ≤
        4 * absρ₀ * α * (1 - ε) * r ∧
      Var[fun ω ↦ localImage N absρ₀ α ε ΔT ν ω; P] ≤ absρ₀ ^ 2 * α * (1 - ε) * r := by
  by_cases hσ0 : σ = 0
  · have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
    refine ⟨1 / 2, hhalf_pos, hhalf_lt, by simp [hσ0, hr.le], by simp [hσ0], ?_, ?_⟩
    · refine (localImage_expectation_sub_le hN hρ hα hhalf_pos hhalf_lt.le ΔT hν_meas hν_mean
        hν_sq_int hν_var).trans ?_
      simp only [hσ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ) hα)
        (sub_nonneg.mpr hhalf_lt.le)) hr.le
    · refine (localImage_variance_le hN hρ hα hhalf_pos hhalf_lt.le ΔT hν_meas hν_sq_int
        hν_var).trans ?_
      simp only [hσ0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hα) (sub_nonneg.mpr hhalf_lt.le))
        hr.le
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    have hε_pos : 0 < σ ^ 2 / r := div_pos (sq_pos_of_pos hσ_pos) hr
    have hε_lt : σ ^ 2 / r < 1 := (div_lt_one hr).mpr hσr
    have hr_eq : σ ^ 2 / (σ ^ 2 / r) = r := by field_simp [hσ_pos.ne', hr.ne']
    have hb := localImage_expectation_sub_le hN hρ hα hε_pos hε_lt.le ΔT hν_meas hν_mean
      hν_sq_int hν_var
    have hv := localImage_variance_le hN hρ hα hε_pos hε_lt.le ΔT hν_meas hν_sq_int hν_var
    rw [hr_eq] at hb hv
    exact ⟨σ ^ 2 / r, hε_pos, hε_lt, hr_eq.le,
      by rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ], hb, hv⟩

/-- Exact first-order derivative at `δ = 0` of the squared inverse local denominator
`(1 + α (1 - ε) (1 / N) ∑ (ΔT_n + δ η_n)²)⁻²`. Its value is
`-4 α (1 - ε) I₀³ (1 / N) ∑ ΔT_n η_n` (showing the missing factor `4 / N` in the linear Taylor
term in the proof of Theorem `thm:random`). -/
theorem thmRandom_secondMoment_hasDerivAt_zero (N : ℕ) {α ε : ℝ} (hα : 0 ≤ α) (hε : ε ≤ 1)
    (ΔT η : Fin N → ℝ) :
    HasDerivAt
      (fun δ : ℝ ↦
        ((1 + α * (1 - ε) * ((1 / (N : ℝ)) * ∑ n : Fin N, (ΔT n + δ * η n) ^ 2)) ^ 2)⁻¹)
      (-4 * α * (1 - ε) * normalizedHomogImage N α ε ΔT ^ 3 *
        ((1 / (N : ℝ)) * ∑ n : Fin N, ΔT n * η n)) 0 := by
  let q : ℝ → ℝ := fun δ ↦
    1 + α * (1 - ε) * ((1 / (N : ℝ)) * ∑ n : Fin N, (ΔT n + δ * η n) ^ 2)
  have hterm : ∀ n : Fin N,
      HasDerivAt (fun δ : ℝ ↦ (ΔT n + δ * η n) ^ 2) (2 * (ΔT n * η n)) 0 := fun n ↦ by
    have hlin : HasDerivAt (fun δ : ℝ ↦ ΔT n + δ * η n) (1 * η n) 0 :=
      ((hasDerivAt_id 0).mul_const (η n)).const_add (ΔT n)
    exact (hlin.pow 2).congr_deriv (by simp; ring)
  have hsum : HasDerivAt (fun δ : ℝ ↦ ∑ n : Fin N, (ΔT n + δ * η n) ^ 2)
      (∑ n : Fin N, 2 * (ΔT n * η n)) 0 :=
    HasDerivAt.fun_sum fun n _ ↦ hterm n
  have hq : HasDerivAt q
      (2 * α * (1 - ε) * ((1 / (N : ℝ)) * ∑ n : Fin N, ΔT n * η n)) 0 := by
    have hlin := ((hsum.const_mul (1 / (N : ℝ))).const_mul (α * (1 - ε))).const_add 1
    refine hlin.congr_deriv ?_
    simp_rw [← Finset.mul_sum]; ring
  have hq0 : q 0 = (normalizedHomogImage N α ε ΔT)⁻¹ := by
    simp [q, normalizedHomogImage_def, zero_mul, add_zero]
  have hq0_pos : 0 < q 0 := by
    have hge := one_add_scaled_sum_sq_ge_one N hα hε ΔT
    dsimp only [q]
    simp only [zero_mul, add_zero]
    linarith
  have hqsq_ne : q 0 ^ 2 ≠ 0 := pow_ne_zero 2 hq0_pos.ne'
  have hq_sq : HasDerivAt (fun δ : ℝ ↦ q δ ^ 2)
      (2 * q 0 * (2 * α * (1 - ε) * ((1 / (N : ℝ)) * ∑ n : Fin N, ΔT n * η n))) 0 :=
    (hq.pow 2).congr_deriv (by simp [pow_one, mul_assoc])
  have hinv := hq_sq.inv hqsq_ne
  refine hinv.congr_deriv ?_
  have hI₀ : normalizedHomogImage N α ε ΔT = (q 0)⁻¹ := by rw [hq0, inv_inv]
  rw [hI₀]; field_simp [hq0_pos.ne']; ring

/-- Sharpness witness for the missing `4 / N` factor in the proof of Theorem `thm:random` under
standing parameters `2 ≤ N` and `0 < ε < 1`: for `N = 3`, `α = 1`, `ε = 1 / 2`, `ΔT = ![1, 0, 0]`,
`η = ![1, 0, 0]` (where `I₀ = 6 / 7`), the true first-order derivative at `δ = 0` is `-144 / 343`,
whereas `-α (1 - ε) I₀³ ∑ ΔT_n η_n = -108 / 343`. -/
theorem thmRandom_taylor_coeff_erratum_witness :
    let ε : ℝ := 1 / 2
    let ΔT : Fin 3 → ℝ := ![1, 0, 0]
    let η : Fin 3 → ℝ := ![1, 0, 0]
    let dExact : ℝ := -4 * 1 * (1 - ε) * normalizedHomogImage 3 1 ε ΔT ^ 3 *
      ((1 / (3 : ℝ)) * ∑ n : Fin 3, ΔT n * η n)
    let dSource : ℝ := -(1 * (1 - ε) * normalizedHomogImage 3 1 ε ΔT ^ 3 *
      ∑ n : Fin 3, ΔT n * η n)
    0 < ε ∧ ε < 1 ∧
      HasDerivAt
          (fun δ : ℝ ↦
            ((1 + 1 * (1 - ε) * ((1 / (3 : ℝ)) * ∑ n : Fin 3, (ΔT n + δ * η n) ^ 2)) ^ 2)⁻¹)
          dExact 0 ∧
      dExact = -(144 / 343 : ℝ) ∧ dSource = -(108 / 343 : ℝ) ∧ dExact ≠ dSource := by
  intro ε ΔT η dExact dSource
  have hε_pos : (0 : ℝ) < ε := by dsimp [ε]; norm_num
  have hε_lt : ε < 1 := by dsimp [ε]; norm_num
  have hd : HasDerivAt
      (fun δ : ℝ ↦
        ((1 + 1 * (1 - ε) * ((1 / (3 : ℝ)) * ∑ n : Fin 3, (ΔT n + δ * η n) ^ 2)) ^ 2)⁻¹)
      dExact 0 := by
    simpa only [Nat.cast_ofNat] using
      thmRandom_secondMoment_hasDerivAt_zero 3 zero_le_one hε_lt.le ΔT η
  have hI₀ : normalizedHomogImage 3 1 ε ΔT = 6 / 7 := by
    rw [normalizedHomogImage_def]; dsimp [ε, ΔT]; norm_num [Fin.sum_univ_three]
  have hd_eq : dExact = -(144 / 343 : ℝ) := by
    dsimp [dExact, ε]; rw [hI₀]; norm_num [ΔT, η, Fin.sum_univ_three]
  have hs_eq : dSource = -(108 / 343 : ℝ) := by
    dsimp [dSource, ε]; rw [hI₀]; norm_num [ΔT, η, Fin.sum_univ_three]
  exact ⟨hε_pos, hε_lt, hd, hd_eq, hs_eq, by norm_num [hd_eq, hs_eq]⟩

end ParameterSelection

end Papers.arxiv_2112_12270
