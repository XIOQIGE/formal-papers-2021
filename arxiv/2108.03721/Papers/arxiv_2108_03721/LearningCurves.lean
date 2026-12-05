module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tareq Y. Al-Naffouri, Muhammad Moinuddin,
   Anum Ali, "Mean-square Analysis of the NLMS Algorithm", arXiv:2108.03721 (v1),
   https://arxiv.org/abs/2108.03721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03721.Performance
public import Papers.arxiv_2108_03721.IsotropicMoments
public import Papers.arxiv_2108_03721.ReciprocalMomentsR
public import Papers.arxiv_2108_03721.ReciprocalMomentsZ

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Integration

/-!
# Closed-Form Moment Matrix $C$, Transient Learning Curves, and Mean Stability

This module combines the closed-form second moments of $z_k$, $s_k$, and $r$ to evaluate
$\bar{C}$ and $C$, unrolls the weighted variance recursion to obtain the transient EMSE and MSD
learning curves (Table 1, Rows 1–2), and establishes the exact mean stability step-size
criterion $0 < \mu < 2 / \lambda_{\max}(\frac{1}{2} A)$ (Table 1, Row 3) in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2108_03721.whitenedC_diag_closed`,
  `Papers.arxiv_2108_03721.momentC_diag_closed`: closed-form diagonal entries of $\bar{C}$ and
  $C$ for $M \ge 3$ and pairwise distinct positive eigenvalues $\lambda_j > 0$.
* `Papers.arxiv_2108_03721.nlmsWeightError`,
  `Papers.arxiv_2108_03721.weighted_variance_transient`,
  `Papers.arxiv_2108_03721.emse_learning_curve`,
  `Papers.arxiv_2108_03721.emse_learning_curve_trace`,
  `Papers.arxiv_2108_03721.msd_learning_curve`,
  `Papers.arxiv_2108_03721.msd_learning_curve_trace`: multi-step weighted variance, EMSE, and
  MSD learning curves.
* `Papers.arxiv_2108_03721.maxRealEigenvalue`,
  `Papers.arxiv_2108_03721.star_dotProduct_mulVec_le_maxRealEigenvalue`,
  `Papers.arxiv_2108_03721.isSymm_momentA`,
  `Papers.arxiv_2108_03721.isSymm_momentF`,
  `Papers.arxiv_2108_03721.mean_weightError_step`,
  `Papers.arxiv_2108_03721.momentA_diag_pos`,
  `Papers.arxiv_2108_03721.mean_stability_iff`,
  `Papers.arxiv_2108_03721.tendsto_mean_weightError_zero`: mean recursion and exact mean
  stability step-size criterion.

## Source correspondence

* `Report_v2.tex` (`arXiv:2108.03721v1`, Sections II–IV):
  - Table 3, Eq. (10), Eq. (45): `whitenedC_diag_closed`,
    `momentC_diag_closed`.
  - Table 1 (Rows 1–3): `weighted_variance_transient`, `emse_learning_curve`,
    `emse_learning_curve_trace`, `msd_learning_curve`, `msd_learning_curve_trace`,
    `mean_weightError_step`, `mean_stability_iff`, `tendsto_mean_weightError_zero`.

## Formalization notes

* The closed-form evaluation of `momentC_diag_closed` uses the repaired formulas `expect_rvSk_sq`
  and `expect_rvR_sq` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2108_03721

/-! ### 1. Closed-Form Moment Matrices $\bar{C}$ and $C$ -/

/-- Closed-form diagonal entry $\bar{C}(k, k)$ of the whitened inverse-norm moment matrix for
$M \ge 3$ and pairwise distinct positive eigenvalues $\lambda_j > 0$. -/
theorem whitenedC_diag_closed {M : ℕ} (hM : 3 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ j, 0 < lam j) (k : Fin M) :
    whitenedC lam k k =
      (1 / 2) *
        ((∑ m ∈ Finset.univ.erase k, Real.log (lam m) / ((∏ j, lam j) *
            ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) +
          (∑ m ∈ Finset.univ.erase k, (lam m * (1 + eulerHypergeom 1 1 2 (1 - eigRatio lam m k) -
              eulerHypergeom 1 1 3 (1 - eigRatio lam m k))) / (lam k * (∏ j, lam j) *
              ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) +
          (∑ m ∈ Finset.univ.erase k, (lam m ^ 2 / (lam k ^ 2 * (∏ j, lam j) *
              ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) *
            ((1 / 3) * eulerHypergeom 1 2 4 (1 - eigRatio lam m k) -
              eulerHypergeom 1 2 3 (1 - eigRatio lam m k)))) -
      (1 / 2) *
        (lagrangeWeight lam k / lam k ^ 2 +
          (∑ i ∈ Finset.univ.erase k, 2 * lagrangeWeight lam i / (lam k * (lam i - lam k))) -
          ∑ i ∈ Finset.univ.erase k,
            2 * lagrangeWeight lam i * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2) -
      (1 / 2) * (-∑ m : Fin M, (lagrangeWeight lam m / lam m ^ 2) * Real.log (lam m)) := by
  rw [whitenedC_diag_eq_of_integrable hlam k (integrable_rvZk_sq hM hinj hlam k)
    (integrable_rvR_sq hM hinj hlam), expect_rvZk_sq hM hinj hlam k,
    expect_rvSk_sq hinj hlam k, expect_rvR_sq hM hinj hlam]

/-- Closed-form diagonal entry $C(k, k) = \lambda_k \bar{C}(k, k)$ of the input inverse-norm
moment matrix for $M \ge 3$ and pairwise distinct positive eigenvalues $\lambda_j > 0$. -/
theorem momentC_diag_closed {M : ℕ} (hM : 3 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ j, 0 < lam j) (k : Fin M) :
    momentC lam k k =
      lam k *
        ((1 / 2) *
          ((∑ m ∈ Finset.univ.erase k, Real.log (lam m) / ((∏ j, lam j) *
              ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) +
            (∑ m ∈ Finset.univ.erase k, (lam m * (1 + eulerHypergeom 1 1 2 (1 - eigRatio lam m k) -
                eulerHypergeom 1 1 3 (1 - eigRatio lam m k))) / (lam k * (∏ j, lam j) *
                ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) +
            (∑ m ∈ Finset.univ.erase k, (lam m ^ 2 / (lam k ^ 2 * (∏ j, lam j) *
                ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) *
              ((1 / 3) * eulerHypergeom 1 2 4 (1 - eigRatio lam m k) -
                eulerHypergeom 1 2 3 (1 - eigRatio lam m k)))) -
        (1 / 2) *
          (lagrangeWeight lam k / lam k ^ 2 +
            (∑ i ∈ Finset.univ.erase k, 2 * lagrangeWeight lam i / (lam k * (lam i - lam k))) -
            ∑ i ∈ Finset.univ.erase k,
              2 * lagrangeWeight lam i * Real.log (eigRatio lam i k) / (lam i - lam k) ^ 2) -
        (1 / 2) * (-∑ m : Fin M, (lagrangeWeight lam m / lam m ^ 2) * Real.log (lam m))) := by
  rw [momentC_eq_diagonal_mul_whitenedC (fun j ↦ (hlam j).le), Matrix.diagonal_mul,
    whitenedC_diag_closed hM hinj hlam k]

/-! ### 2. Transient Weighted Variance, EMSE, and MSD Learning Curves -/

/-- Sample-path NLMS weight error process $\tilde{w}_i(\omega)$ generated from random regressor
sequence $u_i$, initial plant weight $w^o$, drift increments $q_i$, and observation noise $v_i$. -/
def nlmsWeightError {M : ℕ} {Ω : Type*} (μ : ℝ) (u : ℕ → Ω → Fin M → ℂ)
    (wInit : Ω → Fin M → ℂ) (q : ℕ → Ω → Fin M → ℂ) (v : ℕ → Ω → ℂ)
    (i : ℕ) (ω : Ω) : Fin M → ℂ :=
  weightError μ (fun j ↦ u j ω) (wInit ω) (fun j ↦ q j ω) (fun j ↦ v j ω) i

@[simp] theorem nlmsWeightError_zero {M : ℕ} {Ω : Type*} (μ : ℝ) (u : ℕ → Ω → Fin M → ℂ)
    (wInit : Ω → Fin M → ℂ) (q : ℕ → Ω → Fin M → ℂ) (v : ℕ → Ω → ℂ) :
    nlmsWeightError μ u wInit q v 0 = wInit := by
  ext ω k; simp [nlmsWeightError]

theorem nlmsWeightError_succ_proj {M : ℕ} {Ω : Type*} (μ : ℝ) (u : ℕ → Ω → Fin M → ℂ)
    (wInit : Ω → Fin M → ℂ) (q : ℕ → Ω → Fin M → ℂ) (v : ℕ → Ω → ℂ) (i : ℕ) :
    nlmsWeightError μ u wInit q v (i + 1) = fun ω ↦
      (nlmsWeightError μ u wInit q v i ω + q i ω) -
        ((μ / vecNormSq (u i ω) : ℝ) : ℂ) •
          (((u i ω ⬝ᵥ (nlmsWeightError μ u wInit q v i ω + q i ω)) + v i ω) •
            star (u i ω)) := by
  ext ω k
  exact congrFun (weightError_succ_proj μ (fun j ↦ u j ω) (wInit ω)
    (fun j ↦ q j ω) (fun j ↦ v j ω) i) k

/-- Multi-step transient weighted variance expansion for the NLMS weight error vector
$\tilde{w}_i$ (`2 ≤ M`), unrolling Eq. (5) from $\tilde{w}_0 = w^o$. -/
theorem weighted_variance_transient {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u q : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ}
    {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hv_var : ∀ i, ∫ ω, ‖v i ω‖ ^ 2 ∂P = σv ^ 2)
    (hq : ∀ i, MemLp (q i) 2 P)
    (hq_mean : ∀ i k, ∫ ω, q i ω k ∂P = 0)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit q v i ω, v i ω, q i ω)) P)
    (hv_indep : ∀ i, IndepFun (v i) (fun ω ↦
      (nlmsWeightError μ u wInit q v i ω, q i ω)) P)
    (hwtq_indep : ∀ i, IndepFun (nlmsWeightError μ u wInit q v i) (q i) P)
    (i : ℕ) :
    MemLp (nlmsWeightError μ u wInit q v i) 2 P ∧
      ∀ σ : Fin M → ℝ,
        ∫ ω, diagQuadForm σ (nlmsWeightError μ u wInit q v i ω) ∂P =
          (∫ ω, diagQuadForm ((momentF lam μ ^ i) *ᵥ σ) (wInit ω) ∂P) +
            μ ^ 2 * σv ^ 2 *
              (∫ u₀, diagQuadForm ((∑ j ∈ Finset.range i, momentF lam μ ^ j) *ᵥ σ) u₀ /
                  (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam) +
            ∑ j ∈ Finset.range i,
              ∫ ω, diagQuadForm ((momentF lam μ ^ (j + 1)) *ᵥ σ) (q (i - 1 - j) ω) ∂P := by
  have hstep_mem : ∀ n, MemLp (nlmsWeightError μ u wInit q v n) 2 P := by
    intro n
    induction n with
    | zero => rwa [nlmsWeightError_zero]
    | succ n ih =>
        rw [nlmsWeightError_succ_proj]
        exact weighted_variance_step_memLp hM hlam μ ih (hu n) (hv n) (hq n) (hu_indep n)
  refine ⟨hstep_mem i, ?_⟩
  induction i with
  | zero =>
      intro σ
      simp
  | succ i ih =>
      intro σ
      have hstep := (weighted_variance_step hM hlam μ σv (hstep_mem i) (hu i) (hv i)
        (hv_mean i) (hv_var i) (hq i) (hq_mean i) (hu_indep i) (hv_indep i) (hwtq_indep i)).2 σ
      rw [nlmsWeightError_succ_proj, hstep, ih (momentF lam μ *ᵥ σ)]
      have hpow : (momentF lam μ ^ i) *ᵥ (momentF lam μ *ᵥ σ) =
          (momentF lam μ ^ (i + 1)) *ᵥ σ := by
        rw [Matrix.mulVec_mulVec, ← pow_succ]
      have hnoise_sum :
          (∫ u₀, diagQuadForm ((∑ j ∈ Finset.range i, momentF lam μ ^ j) *ᵥ
              (momentF lam μ *ᵥ σ)) u₀ / (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam) +
            (∫ u₀, diagQuadForm σ u₀ / (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam) =
          ∫ u₀, diagQuadForm ((∑ j ∈ Finset.range (i + 1), momentF lam μ ^ j) *ᵥ σ) u₀ /
              (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam := by
        rw [← integral_add (integrable_diagQuadForm_div_vecNormSq_sq hM hlam _)
          (integrable_diagQuadForm_div_vecNormSq_sq hM hlam _)]
        refine integral_congr_ae (ae_of_all _ fun u₀ ↦ ?_)
        dsimp only
        have hvec : (∑ j ∈ Finset.range (i + 1), momentF lam μ ^ j) *ᵥ σ =
            (∑ j ∈ Finset.range i, momentF lam μ ^ j) *ᵥ (momentF lam μ *ᵥ σ) + σ := by
          rw [Finset.sum_range_succ', Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec,
            pow_zero, Matrix.one_mulVec]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ, Matrix.mulVec_mulVec]
        rw [hvec, diagQuadForm_add, add_div]
      have hq_sum :
          (∑ j ∈ Finset.range i,
            ∫ ω, diagQuadForm ((momentF lam μ ^ (j + 1)) *ᵥ (momentF lam μ *ᵥ σ))
              (q (i - 1 - j) ω) ∂P) +
            (∫ ω, diagQuadForm (momentF lam μ *ᵥ σ) (q i ω) ∂P) =
          ∑ j ∈ Finset.range (i + 1),
            ∫ ω, diagQuadForm ((momentF lam μ ^ (j + 1)) *ᵥ σ) (q (i - j) ω) ∂P := by
        rw [Finset.sum_range_succ']
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mulVec_mulVec, ← pow_succ, show i - 1 - j = i - (j + 1) by omega]
        · simp
      have hnoise_mul :
          μ ^ 2 * σv ^ 2 *
              (∫ u₀, diagQuadForm ((∑ j ∈ Finset.range i, momentF lam μ ^ j) *ᵥ
                  (momentF lam μ *ᵥ σ)) u₀ / (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam) +
            μ ^ 2 * σv ^ 2 *
              (∫ u₀, diagQuadForm σ u₀ / (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam) =
          μ ^ 2 * σv ^ 2 *
            (∫ u₀, diagQuadForm ((∑ j ∈ Finset.range (i + 1), momentF lam μ ^ j) *ᵥ σ) u₀ /
                (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam) := by
        rw [← mul_add, hnoise_sum]
      rw [hpow, Nat.add_sub_cancel]
      linarith [hnoise_mul, hq_sum]

private lemma indepFun_zero_right {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] [Zero β] {P : Measure Ω} [IsProbabilityMeasure P] (f : Ω → α) :
    IndepFun f (fun _ : Ω ↦ (0 : β)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  by_cases h0 : (0 : β) ∈ t
  · simp [Set.preimage_const_of_mem h0]
  · simp [Set.preimage_const_of_notMem h0]

/-- Table 1 (Row 1): Transient EMSE learning curve ($\sigma = \lambda$) in the stationary case
($q_i = 0$). -/
theorem emse_learning_curve {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ}
    {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hv_var : ∀ i, ∫ ω, ‖v i ω‖ ^ 2 ∂P = σv ^ 2)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, v i ω, (0 : Fin M → ℂ))) P)
    (hv_indep : ∀ i, IndepFun (v i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, (0 : Fin M → ℂ))) P)
    (i : ℕ) :
    ∫ ω, diagQuadForm lam (nlmsWeightError μ u wInit 0 v i ω) ∂P =
      (∫ ω, diagQuadForm ((momentF lam μ ^ i) *ᵥ lam) (wInit ω) ∂P) +
        μ ^ 2 * σv ^ 2 *
          (∫ u₀, diagQuadForm ((∑ j ∈ Finset.range i, momentF lam μ ^ j) *ᵥ lam) u₀ /
              (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam) := by
  have h := (weighted_variance_transient hM hlam μ σv hwInit hu hv hv_mean hv_var
    (fun _ ↦ MemLp.zero) (fun _ _ ↦ integral_zero _ _)
    hu_indep hv_indep (fun _ ↦ indepFun_zero_right _) i).2 lam
  exact h.trans (by simp)

/-- Trace form of the transient EMSE learning curve (Table 1, Row 1 + Footnote 3). -/
theorem emse_learning_curve_trace {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ}
    {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hv_var : ∀ i, ∫ ω, ‖v i ω‖ ^ 2 ∂P = σv ^ 2)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, v i ω, (0 : Fin M → ℂ))) P)
    (hv_indep : ∀ i, IndepFun (v i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, (0 : Fin M → ℂ))) P)
    (i : ℕ) :
    ∫ ω, diagQuadForm lam (nlmsWeightError μ u wInit 0 v i ω) ∂P =
      (∫ ω, diagQuadForm ((momentF lam μ ^ i) *ᵥ lam) (wInit ω) ∂P) +
        μ ^ 2 * σv ^ 2 *
          (momentC lam *
            Matrix.diagonal ((∑ j ∈ Finset.range i, momentF lam μ ^ j) *ᵥ lam)).trace := by
  rw [emse_learning_curve hM hlam μ σv hwInit hu hv hv_mean hv_var hu_indep hv_indep i,
    integral_diagQuadForm_div_vecNormSq_sq_eq_trace hM hlam]

/-- Table 1 (Row 2): Transient MSD learning curve ($\sigma = \mathbf{1}$) in the stationary case
($q_i = 0$). -/
theorem msd_learning_curve {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ}
    {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hv_var : ∀ i, ∫ ω, ‖v i ω‖ ^ 2 ∂P = σv ^ 2)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, v i ω, (0 : Fin M → ℂ))) P)
    (hv_indep : ∀ i, IndepFun (v i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, (0 : Fin M → ℂ))) P)
    (i : ℕ) :
    ∫ ω, vecNormSq (nlmsWeightError μ u wInit 0 v i ω) ∂P =
      (∫ ω, diagQuadForm ((momentF lam μ ^ i) *ᵥ (fun _ ↦ 1)) (wInit ω) ∂P) +
        μ ^ 2 * σv ^ 2 *
          (∫ u₀, diagQuadForm ((∑ j ∈ Finset.range i, momentF lam μ ^ j) *ᵥ (fun _ ↦ 1)) u₀ /
              (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam) := by
  have h := (weighted_variance_transient hM hlam μ σv hwInit hu hv hv_mean hv_var
    (fun _ ↦ MemLp.zero) (fun _ _ ↦ integral_zero _ _)
    hu_indep hv_indep (fun _ ↦ indepFun_zero_right _) i).2 (fun _ ↦ 1)
  have hone : ∀ x : Fin M → ℂ, diagQuadForm (fun _ : Fin M ↦ (1 : ℝ)) x = vecNormSq x := fun x ↦ by
    simp [diagQuadForm_def, vecNormSq_def]
  simp_rw [hone] at h
  exact h.trans (by simp)

/-- Trace form of the transient MSD learning curve (Table 1, Row 2 + Footnote 3). -/
theorem msd_learning_curve_trace {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ}
    {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hv_var : ∀ i, ∫ ω, ‖v i ω‖ ^ 2 ∂P = σv ^ 2)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, v i ω, (0 : Fin M → ℂ))) P)
    (hv_indep : ∀ i, IndepFun (v i) (fun ω ↦
      (nlmsWeightError μ u wInit 0 v i ω, (0 : Fin M → ℂ))) P)
    (i : ℕ) :
    ∫ ω, vecNormSq (nlmsWeightError μ u wInit 0 v i ω) ∂P =
      (∫ ω, diagQuadForm ((momentF lam μ ^ i) *ᵥ (fun _ ↦ 1)) (wInit ω) ∂P) +
        μ ^ 2 * σv ^ 2 *
          (momentC lam *
            Matrix.diagonal ((∑ j ∈ Finset.range i, momentF lam μ ^ j) *ᵥ (fun _ ↦ 1))).trace := by
  rw [msd_learning_curve hM hlam μ σv hwInit hu hv hv_mean hv_var hu_indep hv_indep i,
    integral_diagQuadForm_div_vecNormSq_sq_eq_trace hM hlam]

/-! ### 3. Mean Stability Criterion (Table 1, Row 3) -/

/-- Maximum real eigenvalue $\lambda_{\max}(A)$ of a real symmetric (Hermitian) $M \times M$ matrix
for $M \ge 1$. -/
def maxRealEigenvalue {M : ℕ} (hM : 1 ≤ M) {A : Matrix (Fin M) (Fin M) ℝ}
    (hA : A.IsHermitian) : ℝ :=
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

private lemma toEuclideanLin_eigenvectorBasis_apply {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hA : A.IsHermitian) (i : Fin M) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i := by
  ext j
  simpa using congrFun (Matrix.IsHermitian.mulVec_eigenvectorBasis hA i) j

/-- Rayleigh upper bound $x^* \cdot (A x) \le \lambda_{\max}(A)\,(x^* \cdot x)$ for a real
Hermitian matrix `A`. -/
theorem star_dotProduct_mulVec_le_maxRealEigenvalue {M : ℕ} (hM : 1 ≤ M)
    {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.IsHermitian) (x : Fin M → ℝ) :
    star x ⬝ᵥ (A *ᵥ x) ≤ maxRealEigenvalue hM hA * (star x ⬝ᵥ x) := by
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let b := hA.eigenvectorBasis
  let v : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 x
  have hinner : star x ⬝ᵥ (A *ᵥ x) = inner ℝ v (A.toEuclideanLin v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, dotProduct, mul_comm]
  have hnorm : star x ⬝ᵥ x = ∑ i : Fin M, (b.repr v i) ^ 2 := by
    have h1 : star x ⬝ᵥ x = inner ℝ v v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [v, dotProduct]
    rw [h1, ← b.repr.inner_map_map v v, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  have hquad : inner ℝ v (A.toEuclideanLin v) =
      ∑ i : Fin M, hA.eigenvalues i * (b.repr v i) ^ 2 := by
    have hrepr : v = ∑ i : Fin M, b.repr v i • b i := (b.sum_repr v).symm
    have hlin : A.toEuclideanLin v =
        ∑ i : Fin M, (b.repr v i * hA.eigenvalues i) • b i := by
      conv_lhs => rw [hrepr, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, toEuclideanLin_eigenvectorBasis_apply hA i, smul_smul]
    rw [hlin, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm, b.repr_apply_apply v i]
    ring
  rw [hinner, hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

/-- Symmetry of the first-order moment matrix `momentA`. -/
theorem isSymm_momentA {M : ℕ} (lam : Fin M → ℝ) : (momentA lam).IsSymm := by
  ext k m
  by_cases hkm : k = m
  · subst hkm; rfl
  · simp [Matrix.transpose_apply, momentA_apply_of_ne lam hkm,
      momentA_apply_of_ne lam (Ne.symm hkm)]

/-- Symmetry of the transition matrix `momentF`. -/
theorem isSymm_momentF {M : ℕ} (lam : Fin M → ℝ) (μ : ℝ) : (momentF lam μ).IsSymm := by
  rw [momentF_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_smul, (isSymm_momentA lam).eq, (isSymm_momentB lam).eq]

private lemma integrable_nlmsProj_eval {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : Fin M → ℝ} {u w : Ω → Fin M → ℂ}
    (hu : HasLaw u (diagComplexGaussian lam) P) (hw : MemLp w 2 P)
    (huw : IndepFun u w P) (k : Fin M) :
    Integrable (fun ω ↦ ((u ω ⬝ᵥ w ω) / (vecNormSq (u ω) : ℂ)) * star (u ω k)) P ∧
      ∫ ω, ((u ω ⬝ᵥ w ω) / (vecNormSq (u ω) : ℂ)) * star (u ω k) ∂P =
        ((1 / 2 : ℝ) * momentA lam k k : ℂ) * ∫ ω, w ω k ∂P := by
  let term : Fin M → Ω → ℂ := fun m ω ↦
    ((star (u ω k) * u ω m) / (vecNormSq (u ω) : ℂ)) * w ω m
  have hu_int (m : Fin M) :
      Integrable (fun ω ↦ (star (u ω k) * u ω m) / (vecNormSq (u ω) : ℂ)) P := by
    have hmeas : Measurable fun z : Fin M → ℂ ↦ (star (z k) * z m) / (vecNormSq z : ℂ) := by
      fun_prop
    have hib : Integrable (fun z : Fin M → ℂ ↦ (star (z k) * z m) / (vecNormSq z : ℂ))
        (diagComplexGaussian lam) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
      rw [norm_div, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (vecNormSq_nonneg z)]
      by_cases hz : vecNormSq z = 0
      · simp [hz]
      · have hk : ‖z k‖ ^ 2 ≤ vecNormSq z := by
          rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (mem_univ k)
        have hm : ‖z m‖ ^ 2 ≤ vecNormSq z := by
          rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (mem_univ m)
        exact (div_le_one (lt_of_le_of_ne (vecNormSq_nonneg z) (Ne.symm hz))).mpr
          (by linarith [two_mul_le_add_sq ‖z k‖ ‖z m‖])
    rw [← hu.map_eq] at hib
    exact (integrable_map_measure hmeas.aestronglyMeasurable hu.aemeasurable).mp hib
  have hw_int (m : Fin M) : Integrable (fun ω ↦ w ω m) P :=
    (memLp_two_pi_iff.mp hw m).integrable one_le_two
  have hterm_int (m : Fin M) : Integrable (term m) P := by
    have hind : IndepFun ((fun z : Fin M → ℂ ↦ (star (z k) * z m) / (vecNormSq z : ℂ)) ∘ u)
        ((fun z : Fin M → ℂ ↦ z m) ∘ w) P := huw.comp (by fun_prop) (by fun_prop)
    exact hind.integrable_mul (hu_int m) (hw_int m)
  have hrew : (fun ω ↦ ((u ω ⬝ᵥ w ω) / (vecNormSq (u ω) : ℂ)) * star (u ω k)) =
      fun ω ↦ ∑ m : Fin M, term m ω := by
    ext ω
    simp only [dotProduct, sum_div, sum_mul, term]
    exact sum_congr rfl fun m _ ↦ by ring
  refine ⟨by rw [hrew]; exact integrable_finsetSum _ fun m _ ↦ hterm_int m, ?_⟩
  rw [hrew, integral_finsetSum _ fun m _ ↦ hterm_int m]
  have hterm_val (m : Fin M) : ∫ ω, term m ω ∂P =
      if m = k then ((1 / 2 : ℝ) * momentA lam k k : ℂ) * ∫ ω, w ω k ∂P else 0 := by
    have hind : IndepFun ((fun z : Fin M → ℂ ↦ (star (z k) * z m) / (vecNormSq z : ℂ)) ∘ u)
        ((fun z : Fin M → ℂ ↦ z m) ∘ w) P := huw.comp (by fun_prop) (by fun_prop)
    have hmul := hind.integral_fun_mul_eq_mul_integral
      (hu_int m).aestronglyMeasurable (hw_int m).aestronglyMeasurable
    change ∫ ω, term m ω ∂P =
        (∫ ω, (star (u ω k) * u ω m) / (vecNormSq (u ω) : ℂ) ∂P) * ∫ ω, w ω m ∂P at hmul
    have hu_val : ∫ ω, (star (u ω k) * u ω m) / (vecNormSq (u ω) : ℂ) ∂P =
        (((1 / 2 : ℝ) * momentA lam k m : ℝ) : ℂ) := by
      have hmap : ∫ ω, (star (u ω k) * u ω m) / (vecNormSq (u ω) : ℂ) ∂P =
          ∫ z : Fin M → ℂ, (star (z k) * z m) / (vecNormSq z : ℂ) ∂diagComplexGaussian lam := by
        rw [← hu.map_eq, integral_map hu.aemeasurable
          (by fun_prop : Measurable fun z : Fin M → ℂ ↦
            (star (z k) * z m) / (vecNormSq z : ℂ)).aestronglyMeasurable]
      rw [hmap]
      by_cases hkm : k = m
      · subst hkm
        have hA : momentAComplex lam k k = (momentA lam k k : ℂ) := by
          rw [momentAComplex_eq_map_ofReal, Matrix.map_apply]
        rw [momentAComplex_def, Matrix.of_apply] at hA
        calc ∫ z, (star (z k) * z k) / (vecNormSq z : ℂ) ∂diagComplexGaussian lam
            = (1 / 2 : ℂ) * (2 * ∫ z, (star (z k) * z k) / (vecNormSq z : ℂ)
                ∂diagComplexGaussian lam) := by ring
          _ = (((1 / 2 : ℝ) * momentA lam k k : ℝ) : ℂ) := by rw [hA]; push_cast; ring
      · have h0 : momentAComplex lam k m = 0 := momentAComplex_apply_of_ne lam hkm
        rw [momentAComplex_def, Matrix.of_apply, mul_eq_zero] at h0
        simpa [momentA_apply_of_ne lam hkm] using h0.resolve_left (by norm_num)
    rw [hmul, hu_val]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, momentA_apply_of_ne lam (Ne.symm hmk)]
  simp [hterm_val]

/-- One-step mean weight error recursion
$\mathbb{E}[\tilde{w}_{i+1}] = (I - \frac{1}{2}\mu A)\,\mathbb{E}[\tilde{w}_i]$. -/
theorem mean_weightError_step {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {wt u q : Ω → Fin M → ℂ} {v : Ω → ℂ}
    (hwt : MemLp wt 2 P) (hu : HasLaw u (diagComplexGaussian lam) P)
    (hv : MemLp v 2 P) (hv_mean : ∫ ω, v ω ∂P = 0)
    (hq : MemLp q 2 P) (hq_mean : ∀ k, ∫ ω, q ω k ∂P = 0)
    (hu_indep : IndepFun u (fun ω ↦ (wt ω, v ω, q ω)) P) (k : Fin M) :
    let wtNext : Ω → Fin M → ℂ := fun ω ↦
      wt ω + q ω - ((μ / vecNormSq (u ω) : ℝ) : ℂ) •
        (((u ω ⬝ᵥ (wt ω + q ω)) + v ω) • star (u ω))
    ∫ ω, wtNext ω k ∂P =
      ((1 - μ * ((1 / 2 : ℝ) * momentA lam k k) : ℝ) : ℂ) * ∫ ω, wt ω k ∂P := by
  intro wtNext
  let w : Ω → Fin M → ℂ := fun ω ↦ wt ω + q ω
  have hw : MemLp w 2 P := hwt.add hq
  have huw : IndepFun u w P :=
    hu_indep.comp measurable_id
      (by fun_prop : Measurable fun p : (Fin M → ℂ) × ℂ × (Fin M → ℂ) ↦ p.1 + p.2.2)
  have huv : IndepFun u v P := hu_indep.comp measurable_id (measurable_fst.comp measurable_snd)
  let T1 : Ω → ℂ := fun ω ↦ w ω k
  let T2 : Ω → ℂ := fun ω ↦
    (μ : ℂ) * (((u ω ⬝ᵥ w ω) / (vecNormSq (u ω) : ℂ)) * star (u ω k))
  let T3 : Ω → ℂ := fun ω ↦
    (((μ / vecNormSq (u ω) : ℝ) : ℂ) * star (u ω k)) * v ω
  have h1 : Integrable T1 P := (memLp_two_pi_iff.mp hw k).integrable one_le_two
  have hproj := integrable_nlmsProj_eval hu hw huw k
  have h2 : Integrable T2 P := hproj.1.const_mul (μ : ℂ)
  have hcoeff_int : Integrable (fun ω ↦ ((μ / vecNormSq (u ω) : ℝ) : ℂ) * star (u ω k)) P := by
    have hmeas_sq : Measurable fun z : Fin M → ℂ ↦ ‖z k‖ ^ 2 / vecNormSq z ^ 2 := by fun_prop
    have hu_sq : Integrable (fun ω ↦ ‖u ω k‖ ^ 2 / vecNormSq (u ω) ^ 2) P := by
      have hib := integrable_normSq_div_vecNormSq_sq hM hlam k
      rw [← hu.map_eq] at hib
      exact (integrable_map_measure hmeas_sq.aestronglyMeasurable hu.aemeasurable).mp hib
    have hmem : MemLp (fun ω ↦ ((μ / vecNormSq (u ω) : ℝ) : ℂ) * star (u ω k)) 2 P := by
      refine (memLp_two_iff_integrable_sq_norm
        ((by fun_prop : Measurable fun z : Fin M → ℂ ↦
          ((μ / vecNormSq z : ℝ) : ℂ) * star (z k)).comp_aemeasurable
          hu.aemeasurable).aestronglyMeasurable).mpr ?_
      dsimp only [Function.comp_apply]
      rw [show (fun ω ↦ ‖((μ / vecNormSq (u ω) : ℝ) : ℂ) * star (u ω k)‖ ^ 2) =
          fun ω ↦ μ ^ 2 * (‖u ω k‖ ^ 2 / vecNormSq (u ω) ^ 2) from funext fun ω ↦ by
        rw [norm_mul, Complex.norm_real, norm_star, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
        ring]
      exact hu_sq.const_mul (μ ^ 2)
    exact hmem.integrable one_le_two
  have h3 : Integrable T3 P := by
    have hind : IndepFun
        ((fun z : Fin M → ℂ ↦ ((μ / vecNormSq z : ℝ) : ℂ) * star (z k)) ∘ u) v P :=
      huv.comp (by fun_prop) measurable_id
    exact hind.integrable_mul hcoeff_int (hv.integrable one_le_two)
  have h12 : Integrable (fun ω ↦ T1 ω - T2 ω) P := h1.sub h2
  have hsplit : (fun ω ↦ wtNext ω k) = fun ω ↦ (T1 ω - T2 ω) - T3 ω := by
    ext ω
    simp only [wtNext, T1, T2, T3, w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, Complex.ofReal_div]
    ring
  rw [hsplit, integral_sub h12 h3, integral_sub h1 h2]
  have hT1 : ∫ ω, T1 ω ∂P = ∫ ω, wt ω k ∂P := by
    simp only [T1, w, Pi.add_apply]
    rw [integral_add ((memLp_two_pi_iff.mp hwt k).integrable one_le_two)
      ((memLp_two_pi_iff.mp hq k).integrable one_le_two), hq_mean k, add_zero]
  have hT2 : ∫ ω, T2 ω ∂P =
      ((μ * ((1 / 2 : ℝ) * momentA lam k k) : ℝ) : ℂ) * ∫ ω, wt ω k ∂P := by
    dsimp only [T2]
    rw [integral_const_mul, hproj.2, hT1]
    push_cast
    ring
  have hT3 : ∫ ω, T3 ω ∂P = 0 := by
    have hind : IndepFun
        ((fun z : Fin M → ℂ ↦ ((μ / vecNormSq z : ℝ) : ℂ) * star (z k)) ∘ u) v P :=
      huv.comp (by fun_prop) measurable_id
    have hmul := hind.integral_fun_mul_eq_mul_integral
      hcoeff_int.aestronglyMeasurable (hv.integrable one_le_two).aestronglyMeasurable
    change ∫ ω, T3 ω ∂P =
        (∫ ω, ((μ / vecNormSq (u ω) : ℝ) : ℂ) * star (u ω k) ∂P) * ∫ ω, v ω ∂P at hmul
    rw [hmul, hv_mean, mul_zero]
  rw [hT1, hT2, hT3, sub_zero]
  push_cast
  ring

/-- Strictly positive diagonal entries $A_{kk} > 0$ when $M \ge 1$ and $\lambda_j > 0$. -/
theorem momentA_diag_pos {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ j, 0 < lam j) (k : Fin M) : 0 < momentA lam k k := by
  rw [momentA_eq_diagonal_mul_whitenedA (fun j ↦ (hlam j).le), Matrix.diagonal_mul,
    whitenedA_diag_eq]
  refine mul_pos (hlam k) (mul_pos two_pos ?_)
  refine lt_of_le_of_ne (integral_nonneg (rvSk_nonneg (fun j ↦ (hlam j).le) k)) (Ne.symm ?_)
  intro hzero
  have hae : ∀ᵐ ubar ∂stdComplexGaussian M, rvSk lam k ubar = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ (rvSk_nonneg (fun j ↦ (hlam j).le) k)) (integrable_rvSk hlam k)).mp hzero
  have hae_pos : ∀ᵐ ubar ∂stdComplexGaussian M, 0 < ‖ubar k‖ ^ 2 := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    have hlaw : (stdComplexGaussian M).map (fun ubar : Fin M → ℂ ↦ ‖ubar k‖ ^ 2) =
        expMeasure 1 := by
      rw [show (fun ubar : Fin M → ℂ ↦ ‖ubar k‖ ^ 2) =
          (fun w : Fin M → ℝ ↦ w k) ∘ (fun ubar : Fin M → ℂ ↦ fun j ↦ ‖ubar j‖ ^ 2) by
            ext; rfl,
        ← Measure.map_map (measurable_pi_apply k) (by fun_prop),
        map_normSq_stdComplexGaussian M]
      exact (measurePreserving_eval (fun _ : Fin M ↦ expMeasure 1) k).map_eq
    rw [← ae_map_iff (by fun_prop : Measurable fun ubar : Fin M → ℂ ↦ ‖ubar k‖ ^ 2).aemeasurable
      (measurableSet_Ioi (a := (0 : ℝ))), hlaw]
    exact TauCeti.Probability.ae_pos_expMeasure 1
  have hae_quad : ∀ᵐ ubar ∂stdComplexGaussian M, 0 < diagQuadForm lam ubar :=
    ae_diagQuadForm_pos_stdComplexGaussian hM hlam
  obtain ⟨ubar, hub1, hub2, hub3⟩ := (hae.and (hae_pos.and hae_quad)).exists
  have hpos : 0 < rvSk lam k ubar := by
    rw [rvSk_def]
    exact div_pos hub2 hub3
  linarith

/-- Table 1 (Row 3): Necessary and sufficient step-size condition
$0 < \mu < 2 / \lambda_{\max}(\frac{1}{2} A)$ for mean stability of the NLMS algorithm. -/
theorem mean_stability_iff {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ j, 0 < lam j) (μ : ℝ) :
    (0 < μ ∧ μ < 2 / maxRealEigenvalue hM
        (show ((1 / 2 : ℝ) • momentA lam).IsHermitian by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
            Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_momentA lam).eq])) ↔
      ∀ k : Fin M, |1 - μ * ((1 / 2 : ℝ) * momentA lam k k)| < 1 := by
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let H : Matrix (Fin M) (Fin M) ℝ := (1 / 2 : ℝ) • momentA lam
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_momentA lam).eq]
  have hdiagH : H = Matrix.diagonal (fun k ↦ (1 / 2 : ℝ) * momentA lam k k) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [H]
    · simp [H, momentA_apply_of_ne lam hij, Matrix.diagonal_apply_ne _ hij]
  have hmax_pos : 0 < maxRealEigenvalue hM hH := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
    have hev_pos : 0 < hH.eigenvalues k₀ := by
      have hposH : H.PosDef := by
        rw [hdiagH, Matrix.posDef_diagonal_iff]
        intro k
        exact mul_pos (by norm_num) (momentA_diag_pos hM hlam k)
      exact hposH.eigenvalues_pos k₀
    exact lt_of_lt_of_le hev_pos (Finset.le_sup' hH.eigenvalues (Finset.mem_univ k₀))
  have heig_le (k : Fin M) : (1 / 2 : ℝ) * momentA lam k k ≤ maxRealEigenvalue hM hH := by
    have hquad : star (Pi.single k (1 : ℝ)) ⬝ᵥ (H *ᵥ Pi.single k 1) =
        (1 / 2 : ℝ) * momentA lam k k := by
      simp [H, Matrix.mulVec_single]
    have hle := star_dotProduct_mulVec_le_maxRealEigenvalue hM hH (Pi.single k (1 : ℝ))
    have hnorm : star (Pi.single k (1 : ℝ)) ⬝ᵥ Pi.single k 1 = (1 : ℝ) := by simp
    rw [hquad, hnorm, mul_one] at hle
    exact hle
  have hexists_max : ∃ k : Fin M, (1 / 2 : ℝ) * momentA lam k k = maxRealEigenvalue hM hH := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
    let v := hH.eigenvectorBasis i₀
    have hv_norm : ∑ k : Fin M, ‖v k‖ ^ 2 = 1 := by
      have hn := hH.eigenvectorBasis.orthonormal.1 i₀
      rw [EuclideanSpace.norm_eq] at hn
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hn
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
      exact hsq
    have hv_quad : ∑ k : Fin M, ((1 / 2 : ℝ) * momentA lam k k) * ‖v k‖ ^ 2 =
        maxRealEigenvalue hM hH := by
      have hev := toEuclideanLin_eigenvectorBasis_apply hH i₀
      have hdot : inner ℝ (v : EuclideanSpace ℝ (Fin M)) (H.toEuclideanLin v) =
          inner ℝ (v : EuclideanSpace ℝ (Fin M)) (hH.eigenvalues i₀ • v) := congrArg _ hev
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 i₀,
        one_pow, mul_one, ← hi₀] at hdot
      rw [maxRealEigenvalue, ← hdot, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [one_div, Real.norm_eq_abs, sq_abs, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        star_trivial, hdiagH, Matrix.mulVec_diagonal, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    by_contra hno
    push Not at hno
    have hlt : ∑ k : Fin M, ((1 / 2 : ℝ) * momentA lam k k) * ‖v k‖ ^ 2 <
        ∑ k : Fin M, maxRealEigenvalue hM hH * ‖v k‖ ^ 2 := by
      refine Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_right (heig_le k) (sq_nonneg _)) ?_
      have hex_ne : ∃ k : Fin M, v k ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at hv_norm
      obtain ⟨k₁, hk₁⟩ := hex_ne
      exact ⟨k₁, Finset.mem_univ k₁,
        mul_lt_mul_of_pos_right (lt_of_le_of_ne (heig_le k₁) (hno k₁))
          (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk₁))⟩
    rw [← Finset.mul_sum, hv_norm, mul_one] at hlt
    linarith
  constructor
  · rintro ⟨hμ0, hμ_lt⟩ k
    have ha_pos : 0 < (1 / 2 : ℝ) * momentA lam k k :=
      mul_pos (by norm_num) (momentA_diag_pos hM hlam k)
    have hprod_lt : μ * ((1 / 2 : ℝ) * momentA lam k k) < 2 := by
      calc μ * ((1 / 2 : ℝ) * momentA lam k k)
          ≤ μ * maxRealEigenvalue hM hH := mul_le_mul_of_nonneg_left (heig_le k) hμ0.le
        _ < (2 / maxRealEigenvalue hM hH) * maxRealEigenvalue hM hH :=
            mul_lt_mul_of_pos_right hμ_lt hmax_pos
        _ = 2 := div_mul_cancel₀ _ hmax_pos.ne'
    rw [abs_lt]
    constructor <;> nlinarith
  · intro hall
    obtain ⟨k₁, hk₁⟩ := hexists_max
    have h1 := abs_lt.mp (hall k₁)
    have ha_pos : 0 < (1 / 2 : ℝ) * momentA lam k₁ k₁ :=
      mul_pos (by norm_num) (momentA_diag_pos hM hlam k₁)
    refine ⟨?_, ?_⟩
    · nlinarith
    · rw [lt_div_iff₀ hmax_pos, ← hk₁]
      linarith

/-- Convergence of the mean weight error vector $\mathbb{E}[\tilde{w}_i] \to 0$ as
$i \to \infty$ under the mean stability condition $0 < \mu < 2 / \lambda_{\max}(\frac{1}{2} A)$. -/
theorem tendsto_mean_weightError_zero {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ : ℝ)
    (hstab : 0 < μ ∧ μ < 2 / maxRealEigenvalue (by omega : 1 ≤ M)
      (show ((1 / 2 : ℝ) • momentA lam).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
          Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_momentA lam).eq]))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u q : ℕ → Ω → Fin M → ℂ} {v : ℕ → Ω → ℂ} {wInit : Ω → Fin M → ℂ}
    (hwInit : MemLp wInit 2 P)
    (hu : ∀ i, HasLaw (u i) (diagComplexGaussian lam) P)
    (hv : ∀ i, MemLp (v i) 2 P)
    (hv_mean : ∀ i, ∫ ω, v i ω ∂P = 0)
    (hq : ∀ i, MemLp (q i) 2 P)
    (hq_mean : ∀ i k, ∫ ω, q i ω k ∂P = 0)
    (hu_indep : ∀ i, IndepFun (u i) (fun ω ↦
      (nlmsWeightError μ u wInit q v i ω, v i ω, q i ω)) P)
    (k : Fin M) :
    Tendsto (fun i ↦ ∫ ω, nlmsWeightError μ u wInit q v i ω k ∂P) atTop (nhds 0) := by
  have hmem : ∀ n, MemLp (nlmsWeightError μ u wInit q v n) 2 P := by
    intro n
    induction n with
    | zero => rwa [nlmsWeightError_zero]
    | succ n ih =>
        rw [nlmsWeightError_succ_proj]
        exact weighted_variance_step_memLp hM hlam μ ih (hu n) (hv n) (hq n) (hu_indep n)
  let r : ℝ := 1 - μ * ((1 / 2 : ℝ) * momentA lam k k)
  have hmean_pow : ∀ i : ℕ,
      ∫ ω, nlmsWeightError μ u wInit q v i ω k ∂P = ((r ^ i : ℝ) : ℂ) * ∫ ω, wInit ω k ∂P := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
        rw [nlmsWeightError_succ_proj, mean_weightError_step hM hlam μ (hmem i) (hu i) (hv i)
          (hv_mean i) (hq i) (hq_mean i) (hu_indep i) k, ih, pow_succ', Complex.ofReal_mul,
          mul_assoc]
  have hr_lt : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact (mean_stability_iff (by omega) hlam μ).mp hstab k
  have hlim : Tendsto (fun i : ℕ ↦ ((r ^ i : ℝ) : ℂ) * ∫ ω, wInit ω k ∂P) atTop (nhds 0) := by
    have h0 : Tendsto (fun i : ℕ ↦ r ^ i) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr_lt
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const
      (∫ ω, wInit ω k ∂P)
  simpa [hmean_pow] using hlim

end Papers.arxiv_2108_03721

end
