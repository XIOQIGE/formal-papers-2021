module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kiessling, Emanuel Ström, Raúl
   Tempone, "Wind Field Reconstruction with Adaptive Random Fourier Features", arXiv:2102.02365,
   https://arxiv.org/abs/2102.02365, DOI: https://doi.org/10.1098/rspa.2021.0236. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02365.Defs
public import Papers.arxiv_2102_02365.GeneralizationBound
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Optimal Frequency Sampling Density and Convexity

Formalizes Appendix Proposition (b) of Kiessling, Ström, and Tempone (2021) — global optimality
and uniqueness of $\rho^*(\omega) = \|\hat{f}(\omega)\| / \sum_{\omega'} \|\hat{f}(\omega')\|$
for both `fourthRatioSum` and `rffGeneralizationUpperBound`, together with convexity of the
moment-bounded domain $\mathcal{P}(C, d)$ and the fourth-ratio objective, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2102_02365.optimalSamplingPMF`,
  `Papers.arxiv_2102_02365.optimalSamplingPMF_pos`,
  `Papers.arxiv_2102_02365.optimalSamplingPMF_toReal`,
  `Papers.arxiv_2102_02365.fourthRatioSum`: optimal importance density $\rho^*$ and the
  objective $\sum_{\omega \in \mathbb{Z}^2} \|\hat{f}(\omega)\|^4 / \rho(\omega)^3$.
* `Papers.arxiv_2102_02365.fourthRatioSum_ge_optimal`,
  `Papers.arxiv_2102_02365.fourthRatioSum_eq_optimal_iff`,
  `Papers.arxiv_2102_02365.rff_upperBound_minimized_at_optimal`,
  `Papers.arxiv_2102_02365.rff_upperBound_eq_optimal_iff`: unique global minimization of the
  generalization upper bound at $\rho^*$.
* `Papers.arxiv_2102_02365.boundedMomentDistDensitySet`,
  `Papers.arxiv_2102_02365.convex_boundedMomentDistDensitySet`,
  `Papers.arxiv_2102_02365.convexOn_fourthRatioSum`: convexity of $\mathcal{P}(C, d)$ and of
  the fourth-ratio objective.

## Source correspondence

* Section `\label{sec: Appendix}` (`main.tex`, lines 474–478 and
  524–549): Proposition part (b), optimal density uniqueness, and convexity argument.
-/

public section

namespace Papers.arxiv_2102_02365

open MeasureTheory
open scoped InnerProductSpace BigOperators

private abbrev Z2 := Fin 2 → ℤ

private lemma aesm_disc {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] {μ : Measure α} {f : α → β} :
    AEStronglyMeasurable f μ := Measurable.of_discrete.aestronglyMeasurable

private lemma pmf_toReal_pos {ρ : PMF Z2} (hρ : ∀ ω, 0 < ρ ω) (ω : Z2) :
    0 < (ρ ω).toReal :=
  ENNReal.toReal_pos (hρ ω).ne' (ρ.apply_ne_top ω)

private lemma int_pmf_real {ρ : PMF Z2} {f : Z2 → ℝ}
    (hf : Summable (fun ω : Z2 ↦ (ρ ω).toReal * ‖f ω‖)) : Integrable f ρ.toMeasure := by
  refine ⟨aesm_disc, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_countable']
  simp_rw [fun ω ↦ show ‖f ω‖ₑ * ρ.toMeasure {ω} = ENNReal.ofReal ((ρ ω).toReal * ‖f ω‖) by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), ← ofReal_norm, mul_comm,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ρ.apply_ne_top _)],
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hf]
  exact ENNReal.ofReal_lt_top

section OptimalSamplingDensity

/-- Normalized optimal sampling PMF
$\rho^*(\omega) = \|\hat{f}(\omega)\| / \sum_{\omega' \in \mathbb{Z}^2} \|\hat{f}(\omega')\|$
when `fHat` is summable and everywhere nonzero. -/
noncomputable def optimalSamplingPMF (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (hf_ne : ∀ ω : Fin 2 → ℤ, fHat ω ≠ 0) (hf_sum : Summable (fun ω : Fin 2 → ℤ ↦ ‖fHat ω‖)) :
    PMF (Fin 2 → ℤ) :=
  PMF.normalize (fun ω : Fin 2 → ℤ ↦ ENNReal.ofReal ‖fHat ω‖)
    (by
      intro h0
      have hne : ENNReal.ofReal ‖fHat 0‖ ≠ 0 := by
        simpa [ENNReal.ofReal_eq_zero] using norm_pos_iff.mpr (hf_ne 0)
      exact hne (tsum_eq_zero_iff.mp h0 0))
    (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hf_sum]
      exact ENNReal.ofReal_ne_top)

/-- `optimalSamplingPMF` assigns strictly positive mass to every frequency
$\omega \in \mathbb{Z}^2$. -/
lemma optimalSamplingPMF_pos (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (hf_ne : ∀ ω : Fin 2 → ℤ, fHat ω ≠ 0) (hf_sum : Summable (fun ω : Fin 2 → ℤ ↦ ‖fHat ω‖))
    (ω : Fin 2 → ℤ) :
    0 < optimalSamplingPMF fHat hf_ne hf_sum ω := by
  rw [optimalSamplingPMF, PMF.normalize_apply]
  refine ENNReal.mul_pos ?_ ?_
  · simpa [ENNReal.ofReal_eq_zero] using norm_pos_iff.mpr (hf_ne ω)
  · rw [ne_eq, ENNReal.inv_eq_zero, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ norm_nonneg _) hf_sum]
    exact ENNReal.ofReal_ne_top

/-- Exact real-valued formula for `optimalSamplingPMF`. -/
@[simp, grind =]
lemma optimalSamplingPMF_toReal (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (hf_ne : ∀ ω : Fin 2 → ℤ, fHat ω ≠ 0) (hf_sum : Summable (fun ω : Fin 2 → ℤ ↦ ‖fHat ω‖))
    (ω : Fin 2 → ℤ) :
    (optimalSamplingPMF fHat hf_ne hf_sum ω).toReal =
      ‖fHat ω‖ / ∑' ω' : Fin 2 → ℤ, ‖fHat ω'‖ := by
  rw [optimalSamplingPMF, PMF.normalize_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hf_sum,
    ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _), div_eq_mul_inv]

/-- Total $\ell^1$ norm of Fourier coefficients
$\sum_{\omega \in \mathbb{Z}^2} \|\hat{f}(\omega)\|$ is strictly positive when `fHat` is
everywhere nonzero and summable. -/
lemma tsum_norm_fHat_pos {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)}
    (hf_ne : ∀ ω : Fin 2 → ℤ, fHat ω ≠ 0) (hf_sum : Summable (fun ω : Fin 2 → ℤ ↦ ‖fHat ω‖)) :
    0 < ∑' ω : Fin 2 → ℤ, ‖fHat ω‖ :=
  lt_of_lt_of_le (norm_pos_iff.mpr (hf_ne 0))
    (hf_sum.le_tsum 0 fun _ _ ↦ norm_nonneg _)

/-- At `optimalSamplingPMF`, the fourth-ratio summability hypothesis holds automatically. -/
lemma summable_fourthRatio_optimal (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (hf_ne : ∀ ω : Fin 2 → ℤ, fHat ω ≠ 0) (hf_sum : Summable (fun ω : Fin 2 → ℤ ↦ ‖fHat ω‖)) :
    Summable (fun ω : Fin 2 → ℤ ↦
      ‖fHat ω‖ ^ 4 / (optimalSamplingPMF fHat hf_ne hf_sum ω).toReal ^ 3) := by
  set S := ∑' ω' : Fin 2 → ℤ, ‖fHat ω'‖
  have hS : 0 < S := tsum_norm_fHat_pos hf_ne hf_sum
  refine (hf_sum.mul_left (S ^ 3)).congr fun ω ↦ ?_
  have hn : ‖fHat ω‖ ≠ 0 := (norm_pos_iff.mpr (hf_ne ω)).ne'
  have hto : (optimalSamplingPMF fHat hf_ne hf_sum ω).toReal = ‖fHat ω‖ / S :=
    optimalSamplingPMF_toReal fHat hf_ne hf_sum ω
  rw [hto]
  field_simp [hn, hS.ne']

/-- Objective $\sum_{\omega \in \mathbb{Z}^2} \|\hat{f}(\omega)\|^4 / p(\omega)^3$ for a
positive density $p : \mathbb{Z}^2 \to \mathbb{R}$. -/
noncomputable def fourthRatioSum (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (p : (Fin 2 → ℤ) → ℝ) : ℝ :=
  ∑' ω : Fin 2 → ℤ, ‖fHat ω‖ ^ 4 / (p ω) ^ 3

/-- Unfolding of `fourthRatioSum`. -/
lemma fourthRatioSum_def (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (p : (Fin 2 → ℤ) → ℝ) :
    fourthRatioSum fHat p = ∑' ω : Fin 2 → ℤ, ‖fHat ω‖ ^ 4 / (p ω) ^ 3 := by rfl

/-- Evaluation of `fourthRatioSum` at `optimalSamplingPMF`: equals $(\sum \|\hat{f}\|)^4$. -/
theorem fourthRatioSum_optimal (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (hf_ne : ∀ ω : Fin 2 → ℤ, fHat ω ≠ 0) (hf_sum : Summable (fun ω : Fin 2 → ℤ ↦ ‖fHat ω‖)) :
    fourthRatioSum fHat (fun ω ↦ (optimalSamplingPMF fHat hf_ne hf_sum ω).toReal) =
      (∑' ω : Fin 2 → ℤ, ‖fHat ω‖) ^ 4 := by
  set S := ∑' ω' : Fin 2 → ℤ, ‖fHat ω'‖
  have hS : 0 < S := tsum_norm_fHat_pos hf_ne hf_sum
  rw [fourthRatioSum_def]
  have heq : (fun ω : Z2 ↦ ‖fHat ω‖ ^ 4 /
      (optimalSamplingPMF fHat hf_ne hf_sum ω).toReal ^ 3) =
      fun ω : Z2 ↦ S ^ 3 * ‖fHat ω‖ := by
    ext ω
    have hn : ‖fHat ω‖ ≠ 0 := (norm_pos_iff.mpr (hf_ne ω)).ne'
    have hto : (optimalSamplingPMF fHat hf_ne hf_sum ω).toReal = ‖fHat ω‖ / S :=
      optimalSamplingPMF_toReal fHat hf_ne hf_sum ω
    rw [hto]
    field_simp [hn, hS.ne']
  rw [heq, tsum_mul_left]
  ring

/-- Bridge from `fourthRatioSum` to the $\rho$-expectation
$\mathbb{E}_\rho[\|\hat{f}\|^4/\rho^4]$. -/
lemma integral_fourthRatio_eq_fourthRatioSum {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)}
    {ρ : PMF (Fin 2 → ℤ)} (hρ_pos : ∀ ω, 0 < ρ ω)
    (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)) :
    ∫ ω : Fin 2 → ℤ, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure =
      fourthRatioSum fHat (fun ω ↦ (ρ ω).toReal) := by
  have hint : Integrable (fun ω : Z2 ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4) ρ.toMeasure :=
    int_pmf_real (hf4.congr fun ω ↦ by
      have hp := pmf_toReal_pos hρ_pos ω
      rw [Real.norm_of_nonneg (by positivity)]
      field_simp [hp.ne'])
  rw [PMF.integral_eq_tsum ρ _ hint, fourthRatioSum_def]
  refine tsum_congr fun ω ↦ ?_
  have hp := pmf_toReal_pos hρ_pos ω
  rw [smul_eq_mul]
  field_simp [hp.ne']

private lemma inv_cube_add_three_mul_ge_four {t : ℝ} (ht : 0 < t) :
    4 ≤ 1 / t ^ 3 + 3 * t := by
  have hdiff : 1 / t ^ 3 + 3 * t - 4 = (t - 1) ^ 2 * (3 * t ^ 2 + 2 * t + 1) / t ^ 3 := by
    field_simp [ht.ne']
    ring
  have hnn : 0 ≤ (t - 1) ^ 2 * (3 * t ^ 2 + 2 * t + 1) / t ^ 3 := by positivity
  linarith

private lemma inv_cube_add_three_mul_eq_four_iff {t : ℝ} (ht : 0 < t) :
    1 / t ^ 3 + 3 * t = 4 ↔ t = 1 := by
  constructor
  · intro heq
    have hdiff : (t - 1) ^ 2 * (3 * t ^ 2 + 2 * t + 1) / t ^ 3 = 0 := by
      have := congrArg (· - 4) heq
      have h1 : 1 / t ^ 3 + 3 * t - 4 = (t - 1) ^ 2 * (3 * t ^ 2 + 2 * t + 1) / t ^ 3 := by
        field_simp [ht.ne']; ring
      linarith
    have hnum : (t - 1) ^ 2 * (3 * t ^ 2 + 2 * t + 1) = 0 :=
      (div_eq_zero_iff.mp hdiff).resolve_right (pow_pos ht 3).ne'
    rcases mul_eq_zero.mp hnum with h1 | h2
    · linarith [sq_eq_zero_iff.mp h1]
    · nlinarith [sq_nonneg t]
  · intro h; subst h; norm_num

/-- **Appendix Proposition (b) (core variational inequality)**: for every strictly positive
probability distribution $\rho$ on $\mathbb{Z}^2$ with finite fourth-ratio sum, `fourthRatioSum`
at $\rho$ is at least its value at `optimalSamplingPMF`. -/
theorem fourthRatioSum_ge_optimal (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (hf_ne : ∀ ω : Fin 2 → ℤ, fHat ω ≠ 0) (hf_sum : Summable (fun ω : Fin 2 → ℤ ↦ ‖fHat ω‖))
    {ρ : PMF (Fin 2 → ℤ)} (hρ_pos : ∀ ω, 0 < ρ ω)
    (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)) :
    fourthRatioSum fHat (fun ω ↦ (optimalSamplingPMF fHat hf_ne hf_sum ω).toReal) ≤
      fourthRatioSum fHat (fun ω ↦ (ρ ω).toReal) := by
  let ρOpt := optimalSamplingPMF fHat hf_ne hf_sum
  have hOpt_pos := optimalSamplingPMF_pos fHat hf_ne hf_sum
  set S := ∑' ω : Fin 2 → ℤ, ‖fHat ω‖
  have hS : 0 < S := tsum_norm_fHat_pos hf_ne hf_sum
  have hOpt_sum : Summable (fun ω : Z2 ↦ (ρOpt ω).toReal) :=
    ENNReal.summable_toReal ρOpt.tsum_coe_ne_top
  have hρ_sum : Summable (fun ω : Z2 ↦ (ρ ω).toReal) :=
    ENNReal.summable_toReal ρ.tsum_coe_ne_top
  have hOpt_one : ∑' ω : Z2, (ρOpt ω).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun ω ↦ ρOpt.apply_ne_top ω), ρOpt.tsum_coe, ENNReal.toReal_one]
  have hρ_one : ∑' ω : Z2, (ρ ω).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun ω ↦ ρ.apply_ne_top ω), ρ.tsum_coe, ENNReal.toReal_one]
  have hpt (ω : Z2) : S ^ 4 * (4 * (ρOpt ω).toReal - 3 * (ρ ω).toReal) ≤
      ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3 := by
    have hpOpt : 0 < (ρOpt ω).toReal := pmf_toReal_pos hOpt_pos ω
    have hp : 0 < (ρ ω).toReal := pmf_toReal_pos hρ_pos ω
    have ht := inv_cube_add_three_mul_ge_four (div_pos hp hpOpt)
    have hnorm : ‖fHat ω‖ = S * (ρOpt ω).toReal := by
      have hto : (ρOpt ω).toReal = ‖fHat ω‖ / S := optimalSamplingPMF_toReal fHat hf_ne hf_sum ω
      rw [hto]
      field_simp [hS.ne']
    have hdiv : ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3 =
        S ^ 4 * (ρOpt ω).toReal * (1 / ((ρ ω).toReal / (ρOpt ω).toReal) ^ 3) := by
      rw [hnorm]; field_simp [hpOpt.ne', hp.ne']
    have hlin : S ^ 4 * (4 * (ρOpt ω).toReal - 3 * (ρ ω).toReal) =
        S ^ 4 * (ρOpt ω).toReal * (4 - 3 * ((ρ ω).toReal / (ρOpt ω).toReal)) := by
      rw [mul_assoc, show (ρOpt ω).toReal * (4 - 3 * ((ρ ω).toReal / (ρOpt ω).toReal)) =
          4 * (ρOpt ω).toReal - 3 * (ρ ω).toReal by
        rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hpOpt.ne']; ring]
    rw [hdiv, hlin]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum_lhs : Summable (fun ω : Z2 ↦ S ^ 4 * (4 * (ρOpt ω).toReal - 3 * (ρ ω).toReal)) :=
    ((hOpt_sum.mul_left 4).sub (hρ_sum.mul_left 3)).mul_left (S ^ 4)
  have hle := hsum_lhs.tsum_le_tsum hpt hf4
  rw [tsum_mul_left, Summable.tsum_sub (hOpt_sum.mul_left 4) (hρ_sum.mul_left 3),
    tsum_mul_left, tsum_mul_left, hOpt_one, hρ_one] at hle
  rw [fourthRatioSum_optimal, fourthRatioSum_def]
  linarith

/-- Equality in `fourthRatioSum_ge_optimal` holds if and only if `ρ = optimalSamplingPMF`. -/
theorem fourthRatioSum_eq_optimal_iff (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (hf_ne : ∀ ω : Fin 2 → ℤ, fHat ω ≠ 0) (hf_sum : Summable (fun ω : Fin 2 → ℤ ↦ ‖fHat ω‖))
    {ρ : PMF (Fin 2 → ℤ)} (hρ_pos : ∀ ω, 0 < ρ ω)
    (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)) :
    fourthRatioSum fHat (fun ω ↦ (ρ ω).toReal) =
        fourthRatioSum fHat (fun ω ↦ (optimalSamplingPMF fHat hf_ne hf_sum ω).toReal) ↔
      ρ = optimalSamplingPMF fHat hf_ne hf_sum := by
  let ρOpt := optimalSamplingPMF fHat hf_ne hf_sum
  have hOpt_pos := optimalSamplingPMF_pos fHat hf_ne hf_sum
  set S := ∑' ω : Fin 2 → ℤ, ‖fHat ω‖
  have hS : 0 < S := tsum_norm_fHat_pos hf_ne hf_sum
  constructor
  · intro heq
    have hOpt_sum : Summable (fun ω : Z2 ↦ (ρOpt ω).toReal) :=
      ENNReal.summable_toReal ρOpt.tsum_coe_ne_top
    have hρ_sum : Summable (fun ω : Z2 ↦ (ρ ω).toReal) :=
      ENNReal.summable_toReal ρ.tsum_coe_ne_top
    have hOpt_one : ∑' ω : Z2, (ρOpt ω).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun ω ↦ ρOpt.apply_ne_top ω), ρOpt.tsum_coe, ENNReal.toReal_one]
    have hρ_one : ∑' ω : Z2, (ρ ω).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun ω ↦ ρ.apply_ne_top ω), ρ.tsum_coe, ENNReal.toReal_one]
    let diff : Z2 → ℝ := fun ω ↦
      ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3 - S ^ 4 * (4 * (ρOpt ω).toReal - 3 * (ρ ω).toReal)
    have hdiff_nn (ω : Z2) : 0 ≤ diff ω := by
      have hpOpt : 0 < (ρOpt ω).toReal := pmf_toReal_pos hOpt_pos ω
      have hp : 0 < (ρ ω).toReal := pmf_toReal_pos hρ_pos ω
      have ht := inv_cube_add_three_mul_ge_four (div_pos hp hpOpt)
      have hnorm : ‖fHat ω‖ = S * (ρOpt ω).toReal := by
        have hto : (ρOpt ω).toReal = ‖fHat ω‖ / S := optimalSamplingPMF_toReal fHat hf_ne hf_sum ω
        rw [hto]
        field_simp [hS.ne']
      dsimp [diff]
      have hdiv : ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3 =
          S ^ 4 * (ρOpt ω).toReal * (1 / ((ρ ω).toReal / (ρOpt ω).toReal) ^ 3) := by
        rw [hnorm]; field_simp [hpOpt.ne', hp.ne']
      have hlin : S ^ 4 * (4 * (ρOpt ω).toReal - 3 * (ρ ω).toReal) =
          S ^ 4 * (ρOpt ω).toReal * (4 - 3 * ((ρ ω).toReal / (ρOpt ω).toReal)) := by
        rw [mul_assoc, show (ρOpt ω).toReal * (4 - 3 * ((ρ ω).toReal / (ρOpt ω).toReal)) =
            4 * (ρOpt ω).toReal - 3 * (ρ ω).toReal by
          rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hpOpt.ne']; ring]
      rw [hdiv, hlin]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hdiff_sum : Summable diff := hf4.sub
      (((hOpt_sum.mul_left 4).sub (hρ_sum.mul_left 3)).mul_left (S ^ 4))
    have hdiff_tsum : ∑' ω : Z2, diff ω = 0 := by
      rw [Summable.tsum_sub hf4 (((hOpt_sum.mul_left 4).sub (hρ_sum.mul_left 3)).mul_left _),
        tsum_mul_left, Summable.tsum_sub (hOpt_sum.mul_left 4) (hρ_sum.mul_left 3),
        tsum_mul_left, tsum_mul_left, hOpt_one, hρ_one]
      rw [fourthRatioSum_def, fourthRatioSum_optimal] at heq
      linarith [heq]
    have hdiff_zero : ∀ ω : Z2, diff ω = 0 := fun ω ↦
      le_antisymm ((hdiff_sum.le_tsum ω fun _ _ ↦ hdiff_nn _).trans_eq hdiff_tsum) (hdiff_nn ω)
    ext ω
    have hw0 := hdiff_zero ω
    have hpOpt : 0 < (ρOpt ω).toReal := pmf_toReal_pos hOpt_pos ω
    have hp : 0 < (ρ ω).toReal := pmf_toReal_pos hρ_pos ω
    have hnorm : ‖fHat ω‖ = S * (ρOpt ω).toReal := by
      have hto : (ρOpt ω).toReal = ‖fHat ω‖ / S := optimalSamplingPMF_toReal fHat hf_ne hf_sum ω
      rw [hto]
      field_simp [hS.ne']
    have ht_eq : 1 / ((ρ ω).toReal / (ρOpt ω).toReal) ^ 3 +
        3 * ((ρ ω).toReal / (ρOpt ω).toReal) = 4 := by
      have hc : S ^ 4 * (ρOpt ω).toReal ≠ 0 := (mul_pos (pow_pos hS 4) hpOpt).ne'
      have hmul : S ^ 4 * (ρOpt ω).toReal *
          (1 / ((ρ ω).toReal / (ρOpt ω).toReal) ^ 3 +
            3 * ((ρ ω).toReal / (ρOpt ω).toReal) - 4) = 0 := by
        calc S ^ 4 * (ρOpt ω).toReal *
              (1 / ((ρ ω).toReal / (ρOpt ω).toReal) ^ 3 +
                3 * ((ρ ω).toReal / (ρOpt ω).toReal) - 4)
            = ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3 -
                S ^ 4 * (4 * (ρOpt ω).toReal - 3 * (ρ ω).toReal) := by
              rw [hnorm]; field_simp [hpOpt.ne', hp.ne']; ring
          _ = diff ω := rfl
          _ = 0 := hw0
      linarith [(mul_eq_zero.mp hmul).resolve_left hc]
    have ht1 := (inv_cube_add_three_mul_eq_four_iff (div_pos hp hpOpt)).mp ht_eq
    have hr : (ρ ω).toReal = (ρOpt ω).toReal := (div_eq_one_iff_eq hpOpt.ne').mp ht1
    rw [← ENNReal.ofReal_toReal (ρ.apply_ne_top ω),
      ← ENNReal.ofReal_toReal (ρOpt.apply_ne_top ω), hr]
  · intro h; subst h; rfl

/-- Full upper bound expression from repaired Proposition (a) as a function of $\rho$. -/
noncomputable def rffGeneralizationUpperBound {d : ℕ} (K : ℕ) (C lam σ : ℝ)
    (L : ConstCoeffDiffOp d) (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (μX : Measure (EuclideanSpace ℝ (Fin 2))) (ρ : PMF (Fin 2 → ℤ)) : ℝ :=
  (1 + lam * diffOpBoundConst L C) / ((2 * Real.pi) ^ 2 * (K : ℝ)) *
      Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure) + σ ^ 2 -
    (K : ℝ)⁻¹ * ∫ x, ‖fourierSeriesTarget fHat x‖ ^ 2 ∂μX +
    lam * (1 - (K : ℝ)⁻¹) * targetDiffOpL2NormSq L fHat

/-- Unfolding of `rffGeneralizationUpperBound`. -/
lemma rffGeneralizationUpperBound_def {d : ℕ} (K : ℕ) (C lam σ : ℝ)
    (L : ConstCoeffDiffOp d) (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (μX : Measure (EuclideanSpace ℝ (Fin 2))) (ρ : PMF (Fin 2 → ℤ)) :
    rffGeneralizationUpperBound K C lam σ L fHat μX ρ =
      (1 + lam * diffOpBoundConst L C) / ((2 * Real.pi) ^ 2 * (K : ℝ)) *
          Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure) + σ ^ 2 -
        (K : ℝ)⁻¹ * ∫ x, ‖fourierSeriesTarget fHat x‖ ^ 2 ∂μX +
        lam * (1 - (K : ℝ)⁻¹) * targetDiffOpL2NormSq L fHat := by rfl

/-- **Appendix Proposition (b)**: the generalization upper bound is globally minimized at
`optimalSamplingPMF` over all strictly positive distributions with finite fourth-ratio moment. -/
theorem rff_upperBound_minimized_at_optimal {d K : ℕ} (hK : K ≠ 0) {C lam σ : ℝ}
    (hlam : 0 ≤ lam) (L : ConstCoeffDiffOp d) (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (hf_ne : ∀ ω : Fin 2 → ℤ, fHat ω ≠ 0) (hf_sum : Summable (fun ω : Fin 2 → ℤ ↦ ‖fHat ω‖))
    (μX : Measure (EuclideanSpace ℝ (Fin 2))) {ρ : PMF (Fin 2 → ℤ)} (hρ_pos : ∀ ω, 0 < ρ ω)
    (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)) :
    rffGeneralizationUpperBound K C lam σ L fHat μX (optimalSamplingPMF fHat hf_ne hf_sum) ≤
      rffGeneralizationUpperBound K C lam σ L fHat μX ρ := by
  simp only [rffGeneralizationUpperBound_def]
  have hc : 0 ≤ (1 + lam * diffOpBoundConst L C) / ((2 * Real.pi) ^ 2 * (K : ℝ)) :=
    div_nonneg (add_nonneg zero_le_one (mul_nonneg hlam (diffOpBoundConst_pos L C).le))
      (by positivity)
  have hle : ∫ ω, ‖fHat ω‖ ^ 4 /
      (optimalSamplingPMF fHat hf_ne hf_sum ω).toReal ^ 4
      ∂(optimalSamplingPMF fHat hf_ne hf_sum).toMeasure ≤
      ∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure := by
    rw [integral_fourthRatio_eq_fourthRatioSum (optimalSamplingPMF_pos fHat hf_ne hf_sum)
        (summable_fourthRatio_optimal fHat hf_ne hf_sum),
      integral_fourthRatio_eq_fourthRatioSum hρ_pos hf4]
    exact fourthRatioSum_ge_optimal fHat hf_ne hf_sum hρ_pos hf4
  have hsqrt := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hc
  linarith

/-- Uniqueness of `optimalSamplingPMF` as minimizer of `rffGeneralizationUpperBound`. -/
theorem rff_upperBound_eq_optimal_iff {d K : ℕ} (hK : K ≠ 0) {C lam σ : ℝ}
    (hlam : 0 ≤ lam) (L : ConstCoeffDiffOp d) (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (hf_ne : ∀ ω : Fin 2 → ℤ, fHat ω ≠ 0) (hf_sum : Summable (fun ω : Fin 2 → ℤ ↦ ‖fHat ω‖))
    (μX : Measure (EuclideanSpace ℝ (Fin 2))) {ρ : PMF (Fin 2 → ℤ)} (hρ_pos : ∀ ω, 0 < ρ ω)
    (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)) :
    rffGeneralizationUpperBound K C lam σ L fHat μX ρ =
        rffGeneralizationUpperBound K C lam σ L fHat μX
          (optimalSamplingPMF fHat hf_ne hf_sum) ↔
      ρ = optimalSamplingPMF fHat hf_ne hf_sum := by
  let ρOpt := optimalSamplingPMF fHat hf_ne hf_sum
  have hc : 0 < (1 + lam * diffOpBoundConst L C) / ((2 * Real.pi) ^ 2 * (K : ℝ)) :=
    div_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hlam (diffOpBoundConst_pos L C).le))
      (mul_pos (sq_pos_of_pos (by positivity)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)))
  constructor
  · intro heq
    simp only [rffGeneralizationUpperBound_def] at heq
    have hsqrt_eq : Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure) =
        Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρOpt ω).toReal ^ 4 ∂ρOpt.toMeasure) := by
      have hmul : (1 + lam * diffOpBoundConst L C) / ((2 * Real.pi) ^ 2 * (K : ℝ)) *
          Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure) =
          (1 + lam * diffOpBoundConst L C) / ((2 * Real.pi) ^ 2 * (K : ℝ)) *
          Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρOpt ω).toReal ^ 4 ∂ρOpt.toMeasure) := by
        linarith
      exact mul_left_cancel₀ hc.ne' hmul
    have hint_eq : ∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure =
        ∫ ω, ‖fHat ω‖ ^ 4 / (ρOpt ω).toReal ^ 4 ∂ρOpt.toMeasure := by
      have h1 : 0 ≤ ∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure :=
        integral_nonneg fun _ ↦ by positivity
      have h2 : 0 ≤ ∫ ω, ‖fHat ω‖ ^ 4 / (ρOpt ω).toReal ^ 4 ∂ρOpt.toMeasure :=
        integral_nonneg fun _ ↦ by positivity
      exact (Real.sqrt_inj h1 h2).mp hsqrt_eq
    rw [integral_fourthRatio_eq_fourthRatioSum hρ_pos hf4,
      integral_fourthRatio_eq_fourthRatioSum (optimalSamplingPMF_pos fHat hf_ne hf_sum)
        (summable_fourthRatio_optimal fHat hf_ne hf_sum)] at hint_eq
    exact (fourthRatioSum_eq_optimal_iff fHat hf_ne hf_sum hρ_pos hf4).mp hint_eq
  · intro h; subst h; rfl

end OptimalSamplingDensity

section ConvexityProperties

/-- Set of strictly positive probability density functions $p : \mathbb{Z}^2 \to \mathbb{R}$
belonging to the moment class $\mathcal{P}(C, d)$. -/
def boundedMomentDistDensitySet (C : ℝ) (d : ℕ) : Set ((Fin 2 → ℤ) → ℝ) :=
  {p | (∀ ω : Fin 2 → ℤ, 0 < p ω) ∧ Summable p ∧ ∑' ω : Fin 2 → ℤ, p ω = 1 ∧
    ∀ (i : Fin 2) (m : ℕ), m ≤ 4 * d →
      Summable (fun ω : Fin 2 → ℤ ↦ |(ω i : ℝ)| ^ m * p ω) ∧
        ∑' ω : Fin 2 → ℤ, |(ω i : ℝ)| ^ m * p ω < C}

/-- Characterization of membership in `boundedMomentDistDensitySet`. -/
@[simp, grind =]
lemma mem_boundedMomentDistDensitySet_iff (C : ℝ) (d : ℕ) (p : (Fin 2 → ℤ) → ℝ) :
    p ∈ boundedMomentDistDensitySet C d ↔
      (∀ ω : Fin 2 → ℤ, 0 < p ω) ∧ Summable p ∧ ∑' ω : Fin 2 → ℤ, p ω = 1 ∧
        ∀ (i : Fin 2) (m : ℕ), m ≤ 4 * d →
          Summable (fun ω : Fin 2 → ℤ ↦ |(ω i : ℝ)| ^ m * p ω) ∧
            ∑' ω : Fin 2 → ℤ, |(ω i : ℝ)| ^ m * p ω < C := Iff.rfl

/-- Equivalence between `IsBoundedMomentDist C d ρ` and membership of `fun ω ↦ (ρ ω).toReal`
in `boundedMomentDistDensitySet C d`. -/
lemma toReal_mem_boundedMomentDistDensitySet_iff (C : ℝ) (d : ℕ) (ρ : PMF (Fin 2 → ℤ)) :
    (fun ω ↦ (ρ ω).toReal) ∈ boundedMomentDistDensitySet C d ↔ IsBoundedMomentDist C d ρ := by
  rw [mem_boundedMomentDistDensitySet_iff, isBoundedMomentDist_iff]
  have hsum : Summable (fun ω : Z2 ↦ (ρ ω).toReal) := ENNReal.summable_toReal ρ.tsum_coe_ne_top
  have hone : ∑' ω : Z2, (ρ ω).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun ω ↦ ρ.apply_ne_top ω), ρ.tsum_coe, ENNReal.toReal_one]
  exact ⟨fun ⟨hp, _, _, hm⟩ ↦ ⟨fun ω ↦ ENNReal.ofReal_pos.mpr (hp ω) |>.trans_eq
      (ENNReal.ofReal_toReal (ρ.apply_ne_top ω)), hm⟩,
    fun ⟨hpos, hm⟩ ↦ ⟨fun ω ↦ pmf_toReal_pos hpos ω, hsum, hone, hm⟩⟩

/-- Convexity of the moment-bounded distribution family $\mathcal{P}(C, d)$. -/
theorem convex_boundedMomentDistDensitySet (C : ℝ) (d : ℕ) :
    Convex ℝ (boundedMomentDistDensitySet C d) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases hp₁ with ⟨hp₁_pos, hp₁_sum, hp₁_one, hp₁_mom⟩
  rcases hp₂ with ⟨hp₂_pos, hp₂_sum, hp₂_one, hp₂_mom⟩
  refine ⟨fun ω ↦ ?_, (hp₁_sum.mul_left a).add (hp₂_sum.mul_left b), ?_, fun i m hm ↦ ?_⟩
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simp [ha0, hb1, hp₂_pos ω]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hp₁_pos ω))
        (mul_nonneg hb (hp₂_pos ω).le)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Summable.tsum_add (hp₁_sum.mul_left a) (hp₂_sum.mul_left b), tsum_mul_left,
      tsum_mul_left, hp₁_one, hp₂_one]
    linarith
  · have hm₁ := hp₁_mom i m hm
    have hm₂ := hp₂_mom i m hm
    have hs1 : Summable (fun ω : Fin 2 → ℤ ↦ a * (|(ω i : ℝ)| ^ m * p₁ ω)) := hm₁.1.mul_left a
    have hs2 : Summable (fun ω : Fin 2 → ℤ ↦ b * (|(ω i : ℝ)| ^ m * p₂ ω)) := hm₂.1.mul_left b
    refine ⟨(hs1.add hs2).congr (fun ω ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring), ?_⟩
    have heq : (∑' ω : Fin 2 → ℤ, |(ω i : ℝ)| ^ m * (a • p₁ + b • p₂) ω) =
        a * (∑' ω : Fin 2 → ℤ, |(ω i : ℝ)| ^ m * p₁ ω) +
          b * (∑' ω : Fin 2 → ℤ, |(ω i : ℝ)| ^ m * p₂ ω) := by
      simp_rw [fun ω : Fin 2 → ℤ ↦ show |(ω i : ℝ)| ^ m * (a • p₁ + b • p₂) ω =
          a * (|(ω i : ℝ)| ^ m * p₁ ω) + b * (|(ω i : ℝ)| ^ m * p₂ ω) by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
      rw [Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_mul_left]
    rw [heq]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hm₂.2
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * (∑' ω : Fin 2 → ℤ, |(ω i : ℝ)| ^ m * p₁ ω) < a * C :=
        mul_lt_mul_of_pos_left hm₁.2 ha_pos
      have h2 : b * (∑' ω : Fin 2 → ℤ, |(ω i : ℝ)| ^ m * p₂ ω) ≤ b * C :=
        mul_le_mul_of_nonneg_left hm₂.2.le hb
      have hC : a * C + b * C = C := by rw [← add_mul, hab, one_mul]
      linarith

private lemma inv_cube_convex_ineq {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    1 / (a * x + b * y) ^ 3 ≤ a * (1 / x ^ 3) + b * (1 / y ^ 3) := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (-3 : ℤ)) :=
    convexOn_zpow (-3)
  have hmem := hconv.2 hx hy ha hb hab
  have hzpow (t : ℝ) : t ^ (-3 : ℤ) = 1 / t ^ 3 := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, one_div]
  simpa only [smul_eq_mul, hzpow] using hmem

/-- Convexity of the fourth-ratio objective `fourthRatioSum fHat` on any convex set of positive
densities `S` with finite `fourthRatioSum`. -/
theorem convexOn_fourthRatioSum (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (S : Set ((Fin 2 → ℤ) → ℝ)) (hSc : Convex ℝ S) (hS_pos : ∀ p ∈ S, ∀ ω : Fin 2 → ℤ, 0 < p ω)
    (hS_sum : ∀ p ∈ S, Summable (fun ω : Fin 2 → ℤ ↦ ‖fHat ω‖ ^ 4 / (p ω) ^ 3)) :
    ConvexOn ℝ S (fourthRatioSum fHat) := by
  refine ⟨hSc, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hpab : a • p₁ + b • p₂ ∈ S := hSc hp₁ hp₂ ha hb hab
  have hs1 : Summable (fun ω : Fin 2 → ℤ ↦ a * (‖fHat ω‖ ^ 4 / (p₁ ω) ^ 3)) :=
    (hS_sum p₁ hp₁).mul_left a
  have hs2 : Summable (fun ω : Fin 2 → ℤ ↦ b * (‖fHat ω‖ ^ 4 / (p₂ ω) ^ 3)) :=
    (hS_sum p₂ hp₂).mul_left b
  have hpt (ω : Fin 2 → ℤ) : ‖fHat ω‖ ^ 4 / ((a • p₁ + b • p₂) ω) ^ 3 ≤
      a * (‖fHat ω‖ ^ 4 / (p₁ ω) ^ 3) + b * (‖fHat ω‖ ^ 4 / (p₂ ω) ^ 3) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hinv := inv_cube_convex_ineq (hS_pos p₁ hp₁ ω) (hS_pos p₂ hp₂ ω) ha hb hab
    have hmul := mul_le_mul_of_nonneg_left hinv (pow_nonneg (norm_nonneg (fHat ω)) 4)
    convert hmul using 1 <;> ring
  have hle := (hS_sum _ hpab).tsum_le_tsum hpt (hs1.add hs2)
  rw [Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_mul_left] at hle
  simpa only [fourthRatioSum_def, smul_eq_mul] using hle

end ConvexityProperties

end Papers.arxiv_2102_02365
