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

public import Papers.arxiv_2101_03314.AsymptoticMSE
public import Papers.arxiv_2101_03314.MSEComparison
public import Papers.arxiv_2101_03314.MatrixProbabilityLemmas
public import Papers.arxiv_2101_03314.PhaseIIMSE
public import Papers.arxiv_2101_03314.PhaseIIMSECaseB

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase II ($M < N$) Asymptotic Analysis: Exact $\mathbf{G}_\theta^\dagger$, Repaired `\eqref{E-8}`,
and Proposition 2

This module formalizes Section IV-B2 (Proposition `\label{Pro3}`, `\eqref{epsilon}`) and Appendix C
(`\eqref{1910}`, `\eqref{1926}`–`\eqref{E-8}`, lines 1270–1348 and 1902–1953) of Yi Wei,
Ming-Min Zhao, Min-Jian Zhao, and Yunlong Cai, *"Channel Estimation for IRS-aided Multiuser
Communications with Reduced Error Propagation"* (`arXiv:2101.03314v1`).

We compute the exact expected Gram matrix $\mathbb{E}[\hat{\mathbf{S}}_k^H \hat{\mathbf{S}}_k] =
2 M v \mathbf{I}_N$ (`expected_SMatCaseB_gram_eq`) and expected outer product $\mathbf{G}_\theta =
\mathbb{E}[\mathbf{S}_k \mathbf{S}_k^H] = v_H (C_\theta \otimes \mathbf{I}_M)$
(`expected_SMatCaseB_outer_eq`), establish the universal closed-form Moore–Penrose pseudoinverse
$(L D L^H)^\dagger = L (L^H L)^{-1} D^{-1} (L^H L)^{-1} L^H$
(`pinv_conjTranspose_mul_diag_mul_self`), deduce the exact Moore–Penrose pseudoinverse
`pinv_caseBPatternGram` and incidence-sandwiched identity
$\mathbf{U}_\theta^H C_\theta^\dagger \mathbf{U}_\theta = \mathrm{diag}(1/M, \dots, 1/M,
1/\delta)$, obtain the repaired Appendix C error-weight matrix `expected_error_pinv_S_gram_caseB`
(`\eqref{E-8}` repaired) and its concrete Rayleigh/AWGN integral corollary
`expected_error_pinv_S_gram_caseB_rayleigh`, and prove `proposition2_certainty_equivalence` and
`proposition2_certainty_equivalence_rayleigh` recovering `mseScaling_2P_caseB_repaired`
(Proposition `\label{Pro3}`).

## Main declarations

* `Papers.«arxiv-2101.03314».expected_SMatCaseB_gram_eq`,
  `Papers.«arxiv-2101.03314».expected_SMatCaseB_gram_eq_rayleigh`,
  `Papers.«arxiv-2101.03314».blockKronId`,
  `Papers.«arxiv-2101.03314».caseBIncidenceMat`,
  `Papers.«arxiv-2101.03314».caseBBlockWeights`,
  `Papers.«arxiv-2101.03314».caseBPatternGram`,
  `Papers.«arxiv-2101.03314».expected_SMatCaseB_outer_eq`: second-order matrix expectations of
  $\hat{\mathbf{S}}_k^H \hat{\mathbf{S}}_k$ and $\mathbf{G}_\theta =
  \mathbb{E}[\mathbf{S}_k \mathbf{S}_k^H]$.
* `Papers.«arxiv-2101.03314».pinv_conjTranspose_mul_diag_mul_self`,
  `Papers.«arxiv-2101.03314».pinv_caseBPatternGram`,
  `Papers.«arxiv-2101.03314».conjTranspose_caseBIncidenceMat_mul_pinv_mul_self`: closed-form
  Moore–Penrose pseudoinverse of $C_\theta = \mathbf{U}_\theta \mathrm{diag}(\mathbf{d}_\theta)
  \mathbf{U}_\theta^H$ and exact diagonal reduction.
* `Papers.«arxiv-2101.03314».expected_error_pinv_S_gram_caseB`,
  `Papers.«arxiv-2101.03314».expected_error_pinv_S_gram_caseB_rayleigh`, and
  `Papers.«arxiv-2101.03314».caseB_eqWeight_paper_ne_exact`: exact Appendix C error-weight matrix
  with repaired weights $1/M$ and $1/\delta$ (`\eqref{E-8}` repaired), concrete Rayleigh/AWGN
  evaluation, and counterexample to the published weight formula.
* `Papers.«arxiv-2101.03314».proposition2_certainty_equivalence` and
  `Papers.«arxiv-2101.03314».proposition2_certainty_equivalence_rayleigh`: Proposition
  `\label{Pro3}` certainty-equivalence derivation (`mseScaling_2P_caseB_repaired`) on both
  abstract expected matrices and concrete Rayleigh/AWGN product-measure integrals.

## Source correspondence

* Section IV-B2 & Appendix C (`IRS_chaEst9_2.tex`, Proposition `\label{Pro3}`, `\eqref{E-8}`,
  `\eqref{epsilon}`, lines 1270–1348 and 1902–1953, `arXiv:2101.03314v1`):
  `expected_SMatCaseB_gram_eq`, `expected_SMatCaseB_gram_eq_rayleigh`, `caseBIncidenceMat`,
  `caseBBlockWeights`, `caseBPatternGram`, `expected_SMatCaseB_outer_eq`,
  `pinv_caseBPatternGram`, `expected_error_pinv_S_gram_caseB`,
  `expected_error_pinv_S_gram_caseB_rayleigh`, `caseB_eqWeight_paper_ne_exact`,
  `proposition2_certainty_equivalence`, `proposition2_certainty_equivalence_rayleigh`.

## Formalization notes

1. **Block-pseudoinverse weights in $M < N$ scaling-factor MSE (`arXiv:2101.03314v1`,
   Section IV-B2 & Appendix C, `\eqref{E-8}` and `\eqref{epsilon}`, lines 1277–1278,
   1313–1327, 1933–1952)**: In Appendix C, the columns $\mathbf{e}_t - \mathbf{e}_{\gamma+1}$
   of the incidence matrix $\mathbf{U}_\theta$ (`caseBIncidenceMat`) have Gram matrix
   $\mathbf{U}_\theta^T \mathbf{U}_\theta = \mathbf{I}_\gamma + \mathbf{1}\mathbf{1}^T \ne
   \mathbf{I}_\gamma$. Evaluating $\mathbf{U}_\theta^T (\mathbf{U}_\theta \mathrm{diag}(M,
   \dots, M, \delta) \mathbf{U}_\theta^T)^\dagger \mathbf{U}_\theta = \mathrm{diag}(1/M, \dots,
   1/M, 1/\delta)$ (`conjTranspose_caseBIncidenceMat_mul_pinv_mul_self`) yields exact repaired
   weights $E_{Q,n} = 1/M$ ($n < \gamma$) and $E_{Q,\gamma} = 1/\delta$
   (`expected_error_pinv_S_gram_caseB`) and `mseScaling_2P_caseB_repaired`
   (`proposition2_certainty_equivalence`), whereas the published formula
   $E_{Q,n} = \frac{\gamma^2 + 2\gamma + 2}{M(\gamma+1)^2} - \frac{1}{\delta(\gamma+1)^2}$
   differs from $1/M$ already at $(M, N) = (2, 3)$ ($4/9 \ne 1/2$), becomes negative
   ($-1/12 < 0$) at $(M, N) = (40, 41)$ (`caseB_eqWeight_paper_ne_exact`), and divides by
   $\delta = 0$ when $M \mid N$ ($1 \le M < N$), whereas `expected_error_pinv_S_gram_caseB` and
   `proposition2_certainty_equivalence` hold across all $1 \le M < N$ (including $M \mid N$).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix ENNReal

namespace Papers.arxiv_2101_03314

/-! ### Phase II Case M < N: Expected Pattern Gram, Pseudoinverse, and Certainty Equivalence -/

section PhaseIICaseBAsymp

/-- Expected Gram matrix $\mathbb{E}[\hat{\mathbf{S}}_k^H \hat{\mathbf{S}}_k] =
2 M v \mathbf{I}_N$ under isotropic entrywise covariance `v`. -/
theorem expected_SMatCaseB_gram_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) {H1_hat : Ω → Matrix (Fin M) (Fin N) ℂ} {v : ℝ}
    (hH1 : HasIsoMatrixCov P H1_hat v) :
    Matrix.of (fun n₁ n₂ ↦
      ∫ ω, ((phaseIISMatCaseB (H1_hat ω))ᴴ * phaseIISMatCaseB (H1_hat ω)) n₁ n₂ ∂P) =
      ((2 * (M : ℝ) * v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext n₁ n₂
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    phaseIISMatCaseB_apply, star_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hint : ∀ t : Fin (gammaParam M N + 1), ∀ m : Fin M,
      Integrable (fun ω ↦
        (star (phaseIIOrthPattern M N t n₁) * phaseIIOrthPattern M N t n₂) *
          (H1_hat ω m n₂ * star (H1_hat ω m n₁))) P :=
    fun t m ↦ (hH1.2.1 m n₂ m n₁).const_mul _
  have hrew : ∀ ω,
      (∑ t : Fin (gammaParam M N + 1), ∑ m : Fin M,
        (star (phaseIIOrthPattern M N t n₁) * star (H1_hat ω m n₁)) *
          (H1_hat ω m n₂ * phaseIIOrthPattern M N t n₂)) =
      ∑ t : Fin (gammaParam M N + 1), ∑ m : Fin M,
        (star (phaseIIOrthPattern M N t n₁) * phaseIIOrthPattern M N t n₂) *
          (H1_hat ω m n₂ * star (H1_hat ω m n₁)) := by
    intro ω
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  simp_rw [hrew]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun t _ ↦ MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint t m)]
  have hterm : ∀ t : Fin (gammaParam M N + 1),
      (∫ ω, ∑ m : Fin M,
        (star (phaseIIOrthPattern M N t n₁) * phaseIIOrthPattern M N t n₂) *
          (H1_hat ω m n₂ * star (H1_hat ω m n₁)) ∂P) =
      (star (phaseIIOrthPattern M N t n₁) * phaseIIOrthPattern M N t n₂) *
        (if n₁ = n₂ then ((M : ℝ) * v : ℂ) else 0) := by
    intro t
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun m _ ↦ hint t m)]
    simp_rw [MeasureTheory.integral_const_mul, hH1.2.2]
    by_cases hn : n₁ = n₂
    · subst hn
      simp only [↓reduceIte, true_and, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring
    · simp [hn, Ne.symm hn]
  simp_rw [hterm]
  by_cases hn : n₁ = n₂
  · subst hn
    simp only [↓reduceIte, ← Finset.sum_mul, sum_phaseIIOrthPattern_mul_star_self hM n₁]
    push_cast
    ring
  · simp [hn]

private lemma hasIsoMatrixCov_sub_phaseIReflectedError {Ω_H Ω_N : Type*}
    [MeasurableSpace Ω_H] [MeasurableSpace Ω_N]
    {P_H : Measure Ω_H} {P_N : Measure Ω_N}
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_N]
    {M N : ℕ} {p σSq lUI1 lIB : ℝ} (hp : 0 < p)
    {H1 : Ω_H → Matrix (Fin M) (Fin N) ℂ}
    {N_mat : Ω_N → Matrix (Fin M) (Fin (N + 1)) ℂ}
    (hH1 : HasIsoMatrixCov P_H H1 (lUI1 * lIB))
    (hN : IsWhiteNoiseMatrix P_N N_mat σSq) :
    HasIsoMatrixCov (P_H.prod P_N)
      (fun ω : Ω_H × Ω_N ↦ H1 ω.1 - phaseIReflectedError p (N_mat ω.2))
      ((p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) / (p * ((N : ℝ) + 1))) := by
  let ΔH1 := fun ω₂ : Ω_N ↦ phaseIReflectedError p (N_mat ω₂)
  have herr := phaseIErrorMat_isWhiteNoiseMatrix hp hN
  have hΔ_int : ∀ m n, Integrable (fun ω₂ ↦ ΔH1 ω₂ m n) P_N :=
    fun m n ↦ herr.integrable m n.succ
  have hΔ_zero : ∀ m n, ∫ ω₂, ΔH1 ω₂ m n ∂P_N = 0 :=
    fun m n ↦ herr.integral_eq_zero m n.succ
  have hterm_eq : ∀ (m₁ : Fin M) (n₁ : Fin N) (m₂ : Fin M) (n₂ : Fin N) (ω : Ω_H × Ω_N),
      (H1 ω.1 m₁ n₁ - ΔH1 ω.2 m₁ n₁) * star (H1 ω.1 m₂ n₂ - ΔH1 ω.2 m₂ n₂) =
        (H1 ω.1 m₁ n₁ * star (H1 ω.1 m₂ n₂)) * (1 : ℂ) -
        H1 ω.1 m₁ n₁ * star (ΔH1 ω.2 m₂ n₂) -
        star (H1 ω.1 m₂ n₂) * ΔH1 ω.2 m₁ n₁ +
        (1 : ℂ) * (ΔH1 ω.2 m₁ n₁ * star (ΔH1 ω.2 m₂ n₂)) := by
    intro m₁ n₁ m₂ n₂ ω; rw [star_sub]; ring
  have hint_t1 : ∀ m₁ n₁ m₂ n₂, Integrable
      (fun ω : Ω_H × Ω_N ↦ (H1 ω.1 m₁ n₁ * star (H1 ω.1 m₂ n₂)) * (1 : ℂ)) (P_H.prod P_N) :=
    fun m₁ n₁ m₂ n₂ ↦ (hH1.2.1 m₁ n₁ m₂ n₂).mul_prod (integrable_const (1 : ℂ))
  have hint_t2 : ∀ m₁ n₁ m₂ n₂, Integrable
      (fun ω : Ω_H × Ω_N ↦ H1 ω.1 m₁ n₁ * star (ΔH1 ω.2 m₂ n₂)) (P_H.prod P_N) := by
    intro m₁ n₁ m₂ n₂
    refine (hH1.1 m₁ n₁).mul_prod ⟨continuous_star.comp_aestronglyMeasurable (hΔ_int m₂ n₂).1, ?_⟩
    simpa [HasFiniteIntegral] using (hΔ_int m₂ n₂).2
  have hint_t3 : ∀ m₁ n₁ m₂ n₂, Integrable
      (fun ω : Ω_H × Ω_N ↦ star (H1 ω.1 m₂ n₂) * ΔH1 ω.2 m₁ n₁) (P_H.prod P_N) := by
    intro m₁ n₁ m₂ n₂
    refine Integrable.mul_prod ⟨continuous_star.comp_aestronglyMeasurable (hH1.1 m₂ n₂).1, ?_⟩
      (hΔ_int m₁ n₁)
    simpa [HasFiniteIntegral] using (hH1.1 m₂ n₂).2
  have hint_t4 : ∀ m₁ n₁ m₂ n₂, Integrable
      (fun ω : Ω_H × Ω_N ↦ (1 : ℂ) * (ΔH1 ω.2 m₁ n₁ * star (ΔH1 ω.2 m₂ n₂))) (P_H.prod P_N) :=
    fun m₁ n₁ m₂ n₂ ↦
      (integrable_const (1 : ℂ)).mul_prod (herr.integrable_mul_star m₁ n₁.succ m₂ n₂.succ)
  refine ⟨?_, ?_, ?_⟩
  · intro m n
    have h1 : Integrable (fun ω : Ω_H × Ω_N ↦ H1 ω.1 m n * (1 : ℂ)) (P_H.prod P_N) :=
      (hH1.1 m n).mul_prod (integrable_const (1 : ℂ))
    have h2 : Integrable (fun ω : Ω_H × Ω_N ↦ (1 : ℂ) * ΔH1 ω.2 m n) (P_H.prod P_N) :=
      (integrable_const (1 : ℂ)).mul_prod (hΔ_int m n)
    refine (h1.sub h2).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    change H1 ω.1 m n * 1 - 1 * ΔH1 ω.2 m n = H1 ω.1 m n - ΔH1 ω.2 m n
    ring
  · intro m₁ n₁ m₂ n₂
    refine ((((hint_t1 m₁ n₁ m₂ n₂).sub (hint_t2 m₁ n₁ m₂ n₂)).sub
      (hint_t3 m₁ n₁ m₂ n₂)).add (hint_t4 m₁ n₁ m₂ n₂)).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (hterm_eq m₁ n₁ m₂ n₂ ω).symm
  · intro m₁ n₁ m₂ n₂
    have hintegrand :
        (fun ω : Ω_H × Ω_N ↦
          (H1 ω.1 - ΔH1 ω.2) m₁ n₁ * star ((H1 ω.1 - ΔH1 ω.2) m₂ n₂)) =
        fun ω : Ω_H × Ω_N ↦
          (H1 ω.1 m₁ n₁ * star (H1 ω.1 m₂ n₂)) * (1 : ℂ) -
            H1 ω.1 m₁ n₁ * star (ΔH1 ω.2 m₂ n₂) -
            star (H1 ω.1 m₂ n₂) * ΔH1 ω.2 m₁ n₁ +
            (1 : ℂ) * (ΔH1 ω.2 m₁ n₁ * star (ΔH1 ω.2 m₂ n₂)) :=
      funext fun ω ↦ hterm_eq m₁ n₁ m₂ n₂ ω
    rw [hintegrand]
    have hadd1 := MeasureTheory.integral_add
      (((hint_t1 m₁ n₁ m₂ n₂).sub (hint_t2 m₁ n₁ m₂ n₂)).sub (hint_t3 m₁ n₁ m₂ n₂))
      (hint_t4 m₁ n₁ m₂ n₂)
    have hsub1 := MeasureTheory.integral_sub
      ((hint_t1 m₁ n₁ m₂ n₂).sub (hint_t2 m₁ n₁ m₂ n₂)) (hint_t3 m₁ n₁ m₂ n₂)
    have hsub2 := MeasureTheory.integral_sub (hint_t1 m₁ n₁ m₂ n₂) (hint_t2 m₁ n₁ m₂ n₂)
    simp only [Pi.sub_apply] at hadd1 hsub1 hsub2
    rw [hadd1, hsub1, hsub2]
    have hi1 : ∫ ω : Ω_H × Ω_N,
        (H1 ω.1 m₁ n₁ * star (H1 ω.1 m₂ n₂)) * (1 : ℂ) ∂(P_H.prod P_N) =
        ∫ ω₁, H1 ω₁ m₁ n₁ * star (H1 ω₁ m₂ n₂) ∂P_H := by
      rw [MeasureTheory.integral_prod_mul (fun ω₁ ↦ H1 ω₁ m₁ n₁ * star (H1 ω₁ m₂ n₂))
        (fun _ : Ω_N ↦ (1 : ℂ))]
      simp
    have hi2 : ∫ ω : Ω_H × Ω_N, H1 ω.1 m₁ n₁ * star (ΔH1 ω.2 m₂ n₂) ∂(P_H.prod P_N) = 0 := by
      rw [MeasureTheory.integral_prod_mul (fun ω₁ ↦ H1 ω₁ m₁ n₁)
        (fun ω₂ ↦ star (ΔH1 ω₂ m₂ n₂))]
      have hconj : ∫ ω₂, star (ΔH1 ω₂ m₂ n₂) ∂P_N = 0 := by
        simpa only [RCLike.star_def, hΔ_zero m₂ n₂, map_zero] using
          (integral_conj (f := fun ω₂ ↦ ΔH1 ω₂ m₂ n₂) (μ := P_N))
      rw [hconj, mul_zero]
    have hi3 : ∫ ω : Ω_H × Ω_N, star (H1 ω.1 m₂ n₂) * ΔH1 ω.2 m₁ n₁ ∂(P_H.prod P_N) = 0 := by
      rw [MeasureTheory.integral_prod_mul (fun ω₁ ↦ star (H1 ω₁ m₂ n₂))
        (fun ω₂ ↦ ΔH1 ω₂ m₁ n₁), hΔ_zero m₁ n₁, mul_zero]
    have hi4 : ∫ ω : Ω_H × Ω_N,
        (1 : ℂ) * (ΔH1 ω.2 m₁ n₁ * star (ΔH1 ω.2 m₂ n₂)) ∂(P_H.prod P_N) =
        ∫ ω₂, ΔH1 ω₂ m₁ n₁ * star (ΔH1 ω₂ m₂ n₂) ∂P_N := by
      rw [MeasureTheory.integral_prod_mul (fun _ : Ω_H ↦ (1 : ℂ))
        (fun ω₂ ↦ ΔH1 ω₂ m₁ n₁ * star (ΔH1 ω₂ m₂ n₂))]
      simp
    rw [hi1, hi2, hi3, hi4, hH1.2.2 m₁ n₁ m₂ n₂]
    dsimp only [ΔH1]
    simp only [phaseIReflectedError_apply, herr.integral_mul_star]
    by_cases h : m₁ = m₂ ∧ n₁ = n₂
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, sub_zero]
      have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      have hN10 : ((N : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne'
      push_cast
      field_simp [hp0, hN10]
    · simp [h]

/-- Concrete Rayleigh/AWGN product-measure evaluation of the expected Gram matrix
$\mathbb{E}[\hat{\mathbf{S}}_k^H \hat{\mathbf{S}}_k]$ for `cascadedReflectedChannel` and
proper complex AWGN. -/
theorem expected_SMatCaseB_gram_eq_rayleigh {M N : ℕ} (hM : 1 ≤ M)
    {p σSq lUI1 lIB : ℝ} (hp : 0 < p) (hσ : 0 ≤ σSq) (hlUI1 : 0 ≤ lUI1) (hlIB : 0 ≤ lIB) :
    Matrix.of (fun n₁ n₂ ↦ ∫ ω,
      ((phaseIISMatCaseB
          (cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1.1 n m) ω.1.2 -
            phaseIReflectedError p (Matrix.of fun m j ↦ ω.2 j m)))ᴴ *
        phaseIISMatCaseB
          (cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1.1 n m) ω.1.2 -
            phaseIReflectedError p (Matrix.of fun m j ↦ ω.2 j m))) n₁ n₂
      ∂(((Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB).prod
          (rayleighVecMeasure N lUI1)).prod
        (Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq))) =
      (((2 * p * (M : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + 2 * (M : ℝ) * σSq) /
        (p * ((N : ℝ) + 1)) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hiso := hasIsoMatrixCov_sub_phaseIReflectedError
    (P_H := (Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB).prod
      (rayleighVecMeasure N lUI1))
    (P_N := Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq)
    (H1 := fun ω₁ ↦ cascadedReflectedChannel (Matrix.of fun m n ↦ ω₁.1 n m) ω₁.2)
    (N_mat := fun ω₂ ↦ Matrix.of fun m j ↦ ω₂ j m)
    hp (hasIsoMatrixCov_rayleighCascaded M N hlIB hlUI1)
    (isWhiteNoiseMatrix_pi_awgnMeasure M (N + 1) hσ)
  have hgram := expected_SMatCaseB_gram_eq
    (P := ((Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB).prod
      (rayleighVecMeasure N lUI1)).prod
      (Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq))
    (H1_hat := fun ω ↦ cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1.1 n m) ω.1.2 -
      phaseIReflectedError p (Matrix.of fun m j ↦ ω.2 j m))
    hM hiso
  rw [hgram]
  congr 1
  have hreal :
      2 * (M : ℝ) * ((p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) / (p * ((N : ℝ) + 1))) =
      (2 * p * (M : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + 2 * (M : ℝ) * σSq) /
        (p * ((N : ℝ) + 1)) := by
    ring
  rw [hreal]

/-- Block-Kronecker embedding `A ⊗_block I_M` on `(α × Fin M) × (β × Fin M)`. -/
def blockKronId {α β : Type*} (A : Matrix α β ℂ) (M : ℕ) :
    Matrix (α × Fin M) (β × Fin M) ℂ :=
  Matrix.of fun (am₁ : α × Fin M) (bm₂ : β × Fin M) ↦
    A am₁.1 bm₂.1 * (1 : Matrix (Fin M) (Fin M) ℂ) am₁.2 bm₂.2

private lemma blockKronId_mul {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) (M : ℕ) :
    blockKronId A M * blockKronId B M = blockKronId (A * B) M := by
  ext ⟨a, m₁⟩ ⟨c, m₃⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  dsimp only [blockKronId]
  simp only [Matrix.of_apply]
  calc (∑ b : β, ∑ m₂ : Fin M,
          (A a b * (1 : Matrix (Fin M) (Fin M) ℂ) m₁ m₂) *
            (B b c * (1 : Matrix (Fin M) (Fin M) ℂ) m₂ m₃))
      = ∑ b : β, (A a b * B b c) * (1 : Matrix (Fin M) (Fin M) ℂ) m₁ m₃ := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_eq_single m₁]
          · by_cases h : m₁ = m₃
            · subst h; simp
            · simp [h]
          · intro m₂ _ hm₂; simp [hm₂.symm]
          · intro hmem; exact absurd (Finset.mem_univ m₁) hmem
    _ = (A * B) a c * (1 : Matrix (Fin M) (Fin M) ℂ) m₁ m₃ := by
          rw [← Finset.sum_mul, Matrix.mul_apply]

private lemma blockKronId_conjTranspose {α β : Type*} (A : Matrix α β ℂ) (M : ℕ) :
    (blockKronId A M)ᴴ = blockKronId Aᴴ M := by
  ext ⟨b, m₂⟩ ⟨a, m₁⟩
  simp only [blockKronId, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul]
  by_cases hm : m₁ = m₂
  · subst hm; simp [mul_comm]
  · simp [hm, Ne.symm hm]

private lemma pinv_smul_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    (c : ℂ) (hc : c ≠ 0) (A : Matrix m n ℂ) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse]
  have hA := Matrix.isMoorePenroseInverse_pinv A
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hc, mul_one, hA.1]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, hA.2.1]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    exact hA.2.2.1
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact hA.2.2.2

private lemma pinv_blockKronId {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (M : ℕ) :
    (blockKronId A M).pinv = blockKronId A.pinv M := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse]
  have hA := Matrix.isMoorePenroseInverse_pinv A
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blockKronId_mul, blockKronId_mul, hA.1]
  · rw [blockKronId_mul, blockKronId_mul, hA.2.1]
  · rw [blockKronId_mul, Matrix.IsHermitian, blockKronId_conjTranspose, hA.2.2.1.eq]
  · rw [blockKronId_mul, Matrix.IsHermitian, blockKronId_conjTranspose, hA.2.2.2.eq]

/-- Incidence matrix $\mathbf{U}_\theta \in \mathbb{C}^{(\gamma+1) \times \gamma}$ with columns
$\mathbf{e}_s - \mathbf{e}_{\gamma+1}$ for $s \in \mathrm{Fin}\,\gamma$. -/
def caseBIncidenceMat (M N : ℕ) :
    Matrix (Fin (gammaParam M N + 1)) (Fin (gammaParam M N)) ℂ :=
  Matrix.of fun t s ↦
    if t.1 < gammaParam M N then
      if t.1 = s.1 then 1 else 0
    else -1

/-- Block-size weight vector $\mathbf{d}_\theta = (M, \dots, M, \delta) \in
\mathbb{C}^\gamma$. -/
def caseBBlockWeights (M N : ℕ) : Fin (gammaParam M N) → ℂ :=
  fun s ↦ if s.1 < gammaParam M N - 1 then (M : ℂ) else (deltaParam M N : ℂ)

/-- $(\gamma + 1) \times (\gamma + 1)$ pattern Gram matrix $C_\theta =
\mathbf{U}_\theta \mathrm{diag}(\mathbf{d}_\theta) \mathbf{U}_\theta^H$. -/
def caseBPatternGram (M N : ℕ) :
    Matrix (Fin (gammaParam M N + 1)) (Fin (gammaParam M N + 1)) ℂ :=
  caseBIncidenceMat M N * Matrix.diagonal (caseBBlockWeights M N) *
    (caseBIncidenceMat M N)ᴴ

private lemma phaseIIOrthPattern_eq_caseBIncidenceMat {M N : ℕ} (hM : 1 ≤ M)
    (t : Fin (gammaParam M N + 1)) (n : Fin N) :
    phaseIIOrthPattern M N t n =
      caseBIncidenceMat M N t ⟨n.1 / M, div_lt_gammaParam hM n⟩ := by
  rw [phaseIIOrthPattern_apply]
  dsimp only [caseBIncidenceMat]
  rw [Matrix.of_apply]
  split_ifs with ht h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl
  · rfl

/-- Expected outer product $\mathbf{G}_\theta = \mathbb{E}[\mathbf{S}_k \mathbf{S}_k^H] =
v_H (C_\theta \otimes \mathbf{I}_M)$ under isotropic entrywise covariance `v_H`. -/
theorem expected_SMatCaseB_outer_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) {H1 : Ω → Matrix (Fin M) (Fin N) ℂ} {v_H : ℝ}
    (hH1 : HasIsoMatrixCov P H1 v_H) :
    Matrix.of (fun tm₁ tm₂ ↦
      ∫ ω, (phaseIISMatCaseB (H1 ω) * (phaseIISMatCaseB (H1 ω))ᴴ) tm₁ tm₂ ∂P) =
      (v_H : ℂ) • blockKronId (caseBPatternGram M N) M := by
  ext ⟨t₁, m₁⟩ ⟨t₂, m₂⟩
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    phaseIISMatCaseB_apply, star_mul, Matrix.smul_apply, blockKronId, smul_eq_mul]
  have hint : ∀ n : Fin N,
      Integrable (fun ω ↦
        (phaseIIOrthPattern M N t₁ n * star (phaseIIOrthPattern M N t₂ n)) *
          (H1 ω m₁ n * star (H1 ω m₂ n))) P :=
    fun n ↦ (hH1.2.1 m₁ n m₂ n).const_mul _
  have hrew : ∀ ω,
      (∑ n : Fin N,
        (H1 ω m₁ n * phaseIIOrthPattern M N t₁ n) *
          (star (phaseIIOrthPattern M N t₂ n) * star (H1 ω m₂ n))) =
      ∑ n : Fin N,
        (phaseIIOrthPattern M N t₁ n * star (phaseIIOrthPattern M N t₂ n)) *
          (H1 ω m₁ n * star (H1 ω m₂ n)) := by
    intro ω
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  simp_rw [hrew]
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun n _ ↦ hint n)]
  simp_rw [MeasureTheory.integral_const_mul, hH1.2.2]
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [↓reduceIte, true_and, Matrix.one_apply_eq, mul_one, mul_comm _ (v_H : ℂ)]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [phaseIIOrthPattern_eq_caseBIncidenceMat hM]
    simp only [caseBPatternGram, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
    have hsum_s :
        (∑ s : Fin (gammaParam M N),
          caseBIncidenceMat M N t₁ s * caseBBlockWeights M N s *
            star (caseBIncidenceMat M N t₂ s)) =
        ∑ s : Fin (gammaParam M N),
          ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 / M = s.1),
            caseBIncidenceMat M N t₁ ⟨n.1 / M, div_lt_gammaParam hM n⟩ *
              star (caseBIncidenceMat M N t₂ ⟨n.1 / M, div_lt_gammaParam hM n⟩) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hconst :
          (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 / M = s.1),
            caseBIncidenceMat M N t₁ ⟨n.1 / M, div_lt_gammaParam hM n⟩ *
              star (caseBIncidenceMat M N t₂ ⟨n.1 / M, div_lt_gammaParam hM n⟩)) =
          ((Finset.univ.filter (fun n : Fin N ↦ n.1 / M = s.1)).card : ℂ) *
            (caseBIncidenceMat M N t₁ s * star (caseBIncidenceMat M N t₂ s)) := by
        have hterm :
            ∀ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 / M = s.1),
              caseBIncidenceMat M N t₁ ⟨n.1 / M, div_lt_gammaParam hM n⟩ *
                star (caseBIncidenceMat M N t₂ ⟨n.1 / M, div_lt_gammaParam hM n⟩) =
              caseBIncidenceMat M N t₁ s * star (caseBIncidenceMat M N t₂ s) := by
          intro n hn
          have hs : (⟨n.1 / M, div_lt_gammaParam hM n⟩ : Fin (gammaParam M N)) = s :=
            Fin.ext (Finset.mem_filter.mp hn).2
          rw [hs]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have hcard :
          ((Finset.univ.filter (fun n : Fin N ↦ n.1 / M = s.1)).card : ℂ) =
            caseBBlockWeights M N s := by
        dsimp only [caseBBlockWeights]
        have hg : 1 ≤ gammaParam M N := one_le_gammaParam hM N
        have hdiv_eq : (gammaParam M N - 1) * M + deltaParam M N = N :=
          gammaParam_mul_add_delta hM N
        split_ifs with hs_lt
        · have hbij : (Finset.univ.filter (fun n : Fin N ↦ n.1 / M = s.1)).card = M := by
            refine Finset.card_eq_of_bijective
              (fun i (hi : i < M) ↦ ⟨s.1 * M + i, by
                have hle : (s.1 + 1) * M ≤ (gammaParam M N - 1) * M :=
                  Nat.mul_le_mul_right M hs_lt
                have hmul : (s.1 + 1) * M = s.1 * M + M := by ring
                omega⟩) ?_ ?_ ?_
            · intro n hn
              have hdiv := (Finset.mem_filter.mp hn).2
              refine ⟨n.1 % M, Nat.mod_lt n.1 hM, Fin.ext ?_⟩
              dsimp only
              rw [← hdiv, Nat.div_add_mod' n.1 M]
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [Nat.add_comm, Nat.add_mul_div_right i s.1 hM, Nat.div_eq_of_lt hi, zero_add]
            · intro i j _ _ h
              have hval := congrArg Fin.val h
              dsimp only at hval
              omega
          rw [hbij]
        · have hs_eq : s.1 = gammaParam M N - 1 := by omega
          have hbij : (Finset.univ.filter (fun n : Fin N ↦ n.1 / M = s.1)).card =
              deltaParam M N := by
            refine Finset.card_eq_of_bijective
              (fun i (hi : i < deltaParam M N) ↦ ⟨s.1 * M + i, by
                rw [hs_eq]; omega⟩) ?_ ?_ ?_
            · intro n hn
              have hdiv := (Finset.mem_filter.mp hn).2
              have hdm := Nat.div_add_mod' n.1 M
              refine ⟨n.1 % M, ?_, Fin.ext ?_⟩
              · rw [hdiv, hs_eq] at hdm; omega
              · dsimp only
                rw [← hdiv, hdm]
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hiM : i < M := lt_of_lt_of_le hi (deltaParam_lt hM N).le
              rw [Nat.add_comm, Nat.add_mul_div_right i s.1 hM, Nat.div_eq_of_lt hiM, zero_add]
            · intro i j _ _ h
              have hval := congrArg Fin.val h
              dsimp only at hval
              omega
          rw [hbij]
      rw [hcard]
      ring
    have hpart :
        (∑ s : Fin (gammaParam M N),
          ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 / M = s.1),
            caseBIncidenceMat M N t₁ ⟨n.1 / M, div_lt_gammaParam hM n⟩ *
              star (caseBIncidenceMat M N t₂ ⟨n.1 / M, div_lt_gammaParam hM n⟩)) =
        ∑ n : Fin N,
          caseBIncidenceMat M N t₁ ⟨n.1 / M, div_lt_gammaParam hM n⟩ *
            star (caseBIncidenceMat M N t₂ ⟨n.1 / M, div_lt_gammaParam hM n⟩) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext n
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨n.1 / M, div_lt_gammaParam hM n⟩, rfl⟩⟩
      · intro s₁ _ s₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro n h1 h2
        exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    exact hpart.symm.trans hsum_s.symm
  · simp [hm]

private lemma isUnit_caseBIncidenceMat_conjTranspose_mul_self (M N : ℕ) :
    IsUnit ((caseBIncidenceMat M N)ᴴ * caseBIncidenceMat M N) := by
  let g := gammaParam M N
  let J : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun _ _ ↦ 1
  let W : Matrix (Fin g) (Fin g) ℂ :=
    (1 : Matrix (Fin g) (Fin g) ℂ) - (((g + 1 : ℕ) : ℂ)⁻¹) • J
  have hg_ne : (((g + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgram : (caseBIncidenceMat M N)ᴴ * caseBIncidenceMat M N = 1 + J := by
    ext s₁ s₂
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hcast :
        (∑ j : Fin g,
          (caseBIncidenceMat M N)ᴴ s₁ j.castSucc *
            caseBIncidenceMat M N j.castSucc s₂) =
        (1 : Matrix (Fin g) (Fin g) ℂ) s₁ s₂ := by
      rw [Finset.sum_eq_single s₁]
      · simp only [caseBIncidenceMat, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.val_castSucc, s₁.2, ↓reduceIte, star_one, one_mul, Matrix.one_apply]
        by_cases hs : s₁ = s₂
        · subst hs; simp
        · have hne : s₁.1 ≠ s₂.1 := fun h ↦ hs (Fin.ext h)
          simp [hs, hne]
      · intro j _ hj
        have hne : j.1 ≠ s₁.1 := fun h ↦ hj (Fin.ext h)
        simp [caseBIncidenceMat, Matrix.conjTranspose_apply, j.2, hne]
      · intro hmem; exact absurd (Finset.mem_univ s₁) hmem
    have hlast : (caseBIncidenceMat M N)ᴴ s₁ (Fin.last g) *
        caseBIncidenceMat M N (Fin.last g) s₂ = 1 := by
      simp [caseBIncidenceMat, Matrix.conjTranspose_apply, g]
    rw [hcast, hlast]
    simp [J]
  have hJJ : J * J = ((g : ℕ) : ℂ) • J := by
    ext s₁ s₂
    simp [J, Matrix.mul_apply, Finset.sum_const, nsmul_eq_mul]
  have hmul : ((caseBIncidenceMat M N)ᴴ * caseBIncidenceMat M N) * W = 1 := by
    rw [hgram]
    dsimp only [W]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, hJJ, smul_smul]
    ext s₁ s₂
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, J, Matrix.of_apply,
      smul_eq_mul, mul_one]
    have hg1 : (((g + 1 : ℕ) : ℂ)) = (g : ℂ) + 1 := by push_cast; rfl
    have hg1_ne : (g : ℂ) + 1 ≠ 0 := by rwa [← hg1]
    rw [hg1]
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [Matrix.one_apply_eq]
      field_simp [hg1_ne]
      ring
    · simp only [Matrix.one_apply_ne hs]
      field_simp [hg1_ne]
      ring
  have hmul' : W * ((caseBIncidenceMat M N)ᴴ * caseBIncidenceMat M N) = 1 :=
    mul_eq_one_comm.mp hmul
  exact ⟨⟨(caseBIncidenceMat M N)ᴴ * caseBIncidenceMat M N, W, hmul, hmul'⟩, rfl⟩

/-- Universal closed-form Moore–Penrose pseudoinverse for $C = L D L^H$ when $L^H L$ and $D$
are units: $C^\dagger = L (L^H L)^{-1} D^{-1} (L^H L)^{-1} L^H$. -/
theorem pinv_conjTranspose_mul_diag_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (L : Matrix m n ℂ) (d : n → ℂ)
    (hL : IsUnit (Lᴴ * L)) (hd : ∀ i, d i ≠ 0) :
    (L * Matrix.diagonal d * Lᴴ).pinv =
      L * (Lᴴ * L)⁻¹ * Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Lᴴ * L)⁻¹ * Lᴴ := by
  let W := (Lᴴ * L)⁻¹
  let D := Matrix.diagonal d
  let Dinv := Matrix.diagonal (fun i ↦ (d i)⁻¹)
  let C := L * D * Lᴴ
  let X := L * W * Dinv * W * Lᴴ
  have hdet : IsUnit (Lᴴ * L).det := (Matrix.isUnit_iff_isUnit_det _).mp hL
  have hLW : (Lᴴ * L) * W = 1 := Matrix.mul_nonsing_inv (Lᴴ * L) hdet
  have hWL : W * (Lᴴ * L) = 1 := Matrix.nonsing_inv_mul (Lᴴ * L) hdet
  have hWH : Wᴴ = W := by
    have hherm : (Lᴴ * L).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self L
    exact (Matrix.IsHermitian.inv hherm).eq
  have hDDinv : D * Dinv = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [mul_inv_cancel₀ (hd i)]
    · simp [h]
  have hDinvD : Dinv * D = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [inv_mul_cancel₀ (hd i)]
    · simp [h]
  have hCX : C * X = L * W * Lᴴ := by
    calc (L * D * Lᴴ) * (L * W * Dinv * W * Lᴴ)
        = L * D * ((Lᴴ * L) * W) * Dinv * W * Lᴴ := by
            simp only [Matrix.mul_assoc]
      _ = L * (D * Dinv) * W * Lᴴ := by
            rw [hLW, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = L * W * Lᴴ := by rw [hDDinv, Matrix.mul_one]
  have hXC : X * C = L * W * Lᴴ := by
    calc (L * W * Dinv * W * Lᴴ) * (L * D * Lᴴ)
        = L * W * Dinv * (W * (Lᴴ * L)) * D * Lᴴ := by
            simp only [Matrix.mul_assoc]
      _ = L * W * (Dinv * D) * Lᴴ := by
            rw [hWL, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = L * W * Lᴴ := by rw [hDinvD, Matrix.mul_one]
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc C * X * C = (L * W * Lᴴ) * (L * D * Lᴴ) := by rw [hCX]
      _ = L * (W * (Lᴴ * L)) * D * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = C := by rw [hWL, Matrix.mul_one]
  · calc X * C * X = (X * C) * X := by rfl
      _ = (L * W * Lᴴ) * (L * W * Dinv * W * Lᴴ) := by rw [hXC]
      _ = L * (W * (Lᴴ * L)) * W * Dinv * W * Lᴴ := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hWL, Matrix.mul_one]
  · rw [hCX, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hWH, Matrix.mul_assoc]
  · rw [hXC, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hWH, Matrix.mul_assoc]

/-- Exact Moore–Penrose pseudoinverse of `caseBPatternGram M N` for $1 \le M$ ($M \nmid N$). -/
theorem pinv_caseBPatternGram {M N : ℕ} (hM : 1 ≤ M) (hndvd : ¬ M ∣ N) :
    (caseBPatternGram M N).pinv =
      caseBIncidenceMat M N * ((caseBIncidenceMat M N)ᴴ * caseBIncidenceMat M N)⁻¹ *
        Matrix.diagonal (fun s ↦ (caseBBlockWeights M N s)⁻¹) *
        ((caseBIncidenceMat M N)ᴴ * caseBIncidenceMat M N)⁻¹ *
        (caseBIncidenceMat M N)ᴴ := by
  have hd : ∀ s : Fin (gammaParam M N), caseBBlockWeights M N s ≠ 0 := by
    intro s
    dsimp only [caseBBlockWeights]
    split_ifs
    · exact Nat.cast_ne_zero.mpr (by omega)
    · have hδ : 1 ≤ deltaParam M N := one_le_deltaParam hM hndvd
      exact Nat.cast_ne_zero.mpr (by omega)
  exact pinv_conjTranspose_mul_diag_mul_self (caseBIncidenceMat M N) (caseBBlockWeights M N)
    (isUnit_caseBIncidenceMat_conjTranspose_mul_self M N) hd

/-- Exact incidence-sandwiched pseudoinverse identity:
$\mathbf{U}_\theta^H C_\theta^\dagger \mathbf{U}_\theta =
\mathrm{diag}(1/M, \dots, 1/M, 1/\delta)$. -/
theorem conjTranspose_caseBIncidenceMat_mul_pinv_mul_self {M N : ℕ}
    (hM : 1 ≤ M) (hndvd : ¬ M ∣ N) :
    (caseBIncidenceMat M N)ᴴ * (caseBPatternGram M N).pinv * caseBIncidenceMat M N =
      Matrix.diagonal (fun s ↦ (caseBBlockWeights M N s)⁻¹) := by
  let L := caseBIncidenceMat M N
  have hunit := isUnit_caseBIncidenceMat_conjTranspose_mul_self M N
  have hdet : IsUnit (Lᴴ * L).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hLW : (Lᴴ * L) * (Lᴴ * L)⁻¹ = 1 := Matrix.mul_nonsing_inv (Lᴴ * L) hdet
  have hWL : (Lᴴ * L)⁻¹ * (Lᴴ * L) = 1 := Matrix.nonsing_inv_mul (Lᴴ * L) hdet
  rw [pinv_caseBPatternGram hM hndvd]
  change Lᴴ * (L * (Lᴴ * L)⁻¹ * Matrix.diagonal (fun s ↦ (caseBBlockWeights M N s)⁻¹) *
    (Lᴴ * L)⁻¹ * Lᴴ) * L = _
  calc Lᴴ * (L * (Lᴴ * L)⁻¹ * Matrix.diagonal (fun s ↦ (caseBBlockWeights M N s)⁻¹) *
        (Lᴴ * L)⁻¹ * Lᴴ) * L
      = ((Lᴴ * L) * (Lᴴ * L)⁻¹) * Matrix.diagonal (fun s ↦ (caseBBlockWeights M N s)⁻¹) *
          ((Lᴴ * L)⁻¹ * (Lᴴ * L)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun s ↦ (caseBBlockWeights M N s)⁻¹) := by
          rw [hLW, hWL, Matrix.one_mul, Matrix.mul_one]

private lemma conjTranspose_caseBIncidenceMat_mul_pinv_mul_self_of_lt {M N : ℕ}
    (hM : 1 ≤ M) {s₁ s₂ : Fin (gammaParam M N)}
    (hs₁ : s₁.1 < gammaParam M N - 1) (hs₂ : s₂.1 < gammaParam M N - 1) :
    ((caseBIncidenceMat M N)ᴴ * (caseBPatternGram M N).pinv * caseBIncidenceMat M N) s₁ s₂ =
      if s₁ = s₂ then (caseBBlockWeights M N s₁)⁻¹ else 0 := by
  by_cases hndvd : M ∣ N
  · have hd0 : deltaParam M N = 0 := by
      rw [deltaParam_eq_mod hM N]
      exact Nat.mod_eq_zero_of_dvd hndvd
    let g1 := gammaParam M N - 1
    let emb : Fin g1 → Fin (gammaParam M N) := fun i ↦ ⟨i.1, by omega⟩
    let L0 : Matrix (Fin (gammaParam M N + 1)) (Fin g1) ℂ :=
      Matrix.of fun t i ↦ caseBIncidenceMat M N t (emb i)
    let d0 : Fin g1 → ℂ := fun _ ↦ (M : ℂ)
    have hgram_eq : caseBPatternGram M N = L0 * Matrix.diagonal d0 * L0ᴴ := by
      ext t₁ t₂
      simp only [caseBPatternGram, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, L0,
        Matrix.of_apply, d0]
      have hsplit :
          (∑ s : Fin (gammaParam M N),
            caseBIncidenceMat M N t₁ s * caseBBlockWeights M N s *
              star (caseBIncidenceMat M N t₂ s)) =
          ∑ i : Fin g1,
            caseBIncidenceMat M N t₁ (emb i) * (M : ℂ) *
              star (caseBIncidenceMat M N t₂ (emb i)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun s : Fin (gammaParam M N) ↦ s.1 < g1)]
        have hzero :
            (∑ s ∈ Finset.univ.filter (fun s : Fin (gammaParam M N) ↦ ¬ s.1 < g1),
              caseBIncidenceMat M N t₁ s * caseBBlockWeights M N s *
                star (caseBIncidenceMat M N t₂ s)) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hnot : ¬ s.1 < gammaParam M N - 1 := (Finset.mem_filter.mp hs).2
          simp [caseBBlockWeights, hnot, hd0]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun s hs ↦ (⟨s.1, (Finset.mem_filter.mp hs).2⟩ : Fin g1))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin g1 → ℕ) h))
          (fun i _ ↦ ⟨emb i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
          (fun s hs ↦ ?_)
        have hlt : s.1 < gammaParam M N - 1 := (Finset.mem_filter.mp hs).2
        simp [emb, caseBBlockWeights, hlt]
      exact hsplit
    have hL0_unit : IsUnit (L0ᴴ * L0) := by
      let J0 : Matrix (Fin g1) (Fin g1) ℂ := Matrix.of fun _ _ ↦ 1
      let W0 : Matrix (Fin g1) (Fin g1) ℂ :=
        (1 : Matrix (Fin g1) (Fin g1) ℂ) - (((g1 + 1 : ℕ) : ℂ)⁻¹) • J0
      have hgram0 : L0ᴴ * L0 = 1 + J0 := by
        ext i₁ i₂
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        have hcast :
            (∑ j : Fin (gammaParam M N),
              L0ᴴ i₁ j.castSucc * L0 j.castSucc i₂) =
            (1 : Matrix (Fin g1) (Fin g1) ℂ) i₁ i₂ := by
          rw [Finset.sum_eq_single (emb i₁)]
          · simp only [L0, emb, caseBIncidenceMat, Matrix.conjTranspose_apply, Matrix.of_apply,
              Fin.val_castSucc, (emb i₁).2, ↓reduceIte, star_one, one_mul, Matrix.one_apply]
            by_cases hi : i₁ = i₂
            · subst hi; simp
            · have hne : i₁.1 ≠ i₂.1 := fun h ↦ hi (Fin.ext h)
              simp [hi, hne]
          · intro j _ hj
            have hne : j.1 ≠ i₁.1 := fun h ↦ hj (Fin.ext h)
            simp [L0, emb, caseBIncidenceMat, Matrix.conjTranspose_apply, j.2, hne]
          · intro hmem; exact absurd (Finset.mem_univ (emb i₁)) hmem
        have hlast : L0ᴴ i₁ (Fin.last (gammaParam M N)) *
            L0 (Fin.last (gammaParam M N)) i₂ = 1 := by
          simp [L0, emb, caseBIncidenceMat, Matrix.conjTranspose_apply]
        rw [hcast, hlast]
        simp [J0]
      have hJJ0 : J0 * J0 = ((g1 : ℕ) : ℂ) • J0 := by
        ext i₁ i₂
        simp [J0, Matrix.mul_apply, Finset.sum_const, nsmul_eq_mul]
      have hmul0 : (L0ᴴ * L0) * W0 = 1 := by
        rw [hgram0]
        dsimp only [W0]
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_smul, hJJ0, smul_smul]
        ext i₁ i₂
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, J0, Matrix.of_apply,
          smul_eq_mul, mul_one]
        have hg1 : (((g1 + 1 : ℕ) : ℂ)) = (g1 : ℂ) + 1 := by push_cast; rfl
        have hg1_ne : (g1 : ℂ) + 1 ≠ 0 := by
          rw [← hg1]; exact Nat.cast_ne_zero.mpr (by omega)
        rw [hg1]
        by_cases hi : i₁ = i₂
        · subst hi; simp only [Matrix.one_apply_eq]; field_simp [hg1_ne]; ring
        · simp only [Matrix.one_apply_ne hi]; field_simp [hg1_ne]; ring
      exact ⟨⟨L0ᴴ * L0, W0, hmul0, mul_eq_one_comm.mp hmul0⟩, rfl⟩
    have hd0_ne : ∀ i : Fin g1, d0 i ≠ 0 := fun _ ↦ Nat.cast_ne_zero.mpr (by omega)
    have hpinv0 := pinv_conjTranspose_mul_diag_mul_self L0 d0 hL0_unit hd0_ne
    have hdet0 : IsUnit (L0ᴴ * L0).det := (Matrix.isUnit_iff_isUnit_det _).mp hL0_unit
    have hLW0 : (L0ᴴ * L0) * (L0ᴴ * L0)⁻¹ = 1 := Matrix.mul_nonsing_inv (L0ᴴ * L0) hdet0
    have hWL0 : (L0ᴴ * L0)⁻¹ * (L0ᴴ * L0) = 1 := Matrix.nonsing_inv_mul (L0ᴴ * L0) hdet0
    have hsand0 :
        L0ᴴ * (caseBPatternGram M N).pinv * L0 =
          Matrix.diagonal (fun i : Fin g1 ↦ (d0 i)⁻¹) := by
      rw [hgram_eq, hpinv0]
      calc L0ᴴ * (L0 * (L0ᴴ * L0)⁻¹ * Matrix.diagonal (fun i ↦ (d0 i)⁻¹) *
            (L0ᴴ * L0)⁻¹ * L0ᴴ) * L0
          = ((L0ᴴ * L0) * (L0ᴴ * L0)⁻¹) * Matrix.diagonal (fun i ↦ (d0 i)⁻¹) *
              ((L0ᴴ * L0)⁻¹ * (L0ᴴ * L0)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ (d0 i)⁻¹) := by rw [hLW0, hWL0, Matrix.one_mul, Matrix.mul_one]
    let i₁ : Fin g1 := ⟨s₁.1, hs₁⟩
    let i₂ : Fin g1 := ⟨s₂.1, hs₂⟩
    have hent0 := congrFun (congrFun hsand0 i₁) i₂
    have hlhs :
        ((caseBIncidenceMat M N)ᴴ * (caseBPatternGram M N).pinv * caseBIncidenceMat M N) s₁ s₂ =
        (L0ᴴ * (caseBPatternGram M N).pinv * L0) i₁ i₂ := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, L0, Matrix.of_apply, emb, i₁, i₂]
    rw [hlhs, hent0, Matrix.diagonal_apply]
    have hieq : (i₁ = i₂) ↔ (s₁ = s₂) :=
      ⟨fun h ↦ Fin.ext (congrArg (Fin.val : Fin g1 → ℕ) h),
       fun h ↦ Fin.ext (congrArg (Fin.val : Fin (gammaParam M N) → ℕ) h)⟩
    simp [hieq, d0, caseBBlockWeights, hs₁]
  · have hent := congrFun (congrFun
      (conjTranspose_caseBIncidenceMat_mul_pinv_mul_self hM hndvd) s₁) s₂
    simpa [Matrix.diagonal_apply] using hent

/-- Exact $M < N$ error-weight matrix across all $1 \le M$ (both $M \nmid N$ and $M \mid N$):
$\mathbb{E}\big[\Delta\mathbf{S}_k^H \big(\mathbb{E}[\mathbf{S}_k \mathbf{S}_k^H]\big)^\dagger
\Delta\mathbf{S}_k\big] = \frac{M \sigma^2}{p(N+1)l_1^{\mathrm{UI}}l^{\mathrm{IB}}}
\mathrm{diag}\!\Big(\underbrace{\frac{1}{M}, \dots, \frac{1}{M}}_{(\gamma-1)M},
\underbrace{\frac{1}{\delta}, \dots, \frac{1}{\delta}}_{\delta}\Big)$. -/
theorem expected_error_pinv_S_gram_caseB {Ω_H Ω_N : Type*}
    [MeasurableSpace Ω_H] [MeasurableSpace Ω_N]
    {P_H : Measure Ω_H} {P_N : Measure Ω_N}
    {M N : ℕ} (hM : 1 ≤ M)
    {p σSq lUI1 lIB : ℝ} (hp : 0 < p) (hlUI1 : 0 < lUI1) (hlIB : 0 < lIB)
    {H1 : Ω_H → Matrix (Fin M) (Fin N) ℂ}
    {N_mat : Ω_N → Matrix (Fin M) (Fin (N + 1)) ℂ}
    (hH1 : HasIsoMatrixCov P_H H1 (lUI1 * lIB))
    (hN : IsWhiteNoiseMatrix P_N N_mat σSq) :
    let G_theta : Matrix (Fin (gammaParam M N + 1) × Fin M)
        (Fin (gammaParam M N + 1) × Fin M) ℂ :=
      Matrix.of fun tm₁ tm₂ ↦
        ∫ ω₁, (phaseIISMatCaseB (H1 ω₁) * (phaseIISMatCaseB (H1 ω₁))ᴴ) tm₁ tm₂ ∂P_H
    let ΔS : Ω_N → Matrix (Fin (gammaParam M N + 1) × Fin M) (Fin N) ℂ :=
      fun ω₂ ↦ phaseIISMatCaseB (phaseIReflectedError p (N_mat ω₂))
    Matrix.of (fun n₁ n₂ ↦ ∫ ω₂, ((ΔS ω₂)ᴴ * G_theta.pinv * ΔS ω₂) n₁ n₂ ∂P_N) =
      Matrix.diagonal fun n : Fin N ↦
        (((M : ℝ) * σSq / (p * ((N : ℝ) + 1) * lUI1 * lIB) *
          (if n.1 < (gammaParam M N - 1) * M then (1 / (M : ℝ))
           else (1 / (deltaParam M N : ℝ))) : ℝ) : ℂ) := by
  dsimp only
  have hvH_pos : 0 < lUI1 * lIB := mul_pos hlUI1 hlIB
  have hvH_c : ((lUI1 * lIB : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvH_pos.ne'
  have hG_eq :
      (Matrix.of fun tm₁ tm₂ ↦
        ∫ ω₁, (phaseIISMatCaseB (H1 ω₁) * (phaseIISMatCaseB (H1 ω₁))ᴴ) tm₁ tm₂ ∂P_H) =
      ((lUI1 * lIB : ℝ) : ℂ) • blockKronId (caseBPatternGram M N) M :=
    expected_SMatCaseB_outer_eq hM hH1
  have hG_pinv :
      (Matrix.of fun tm₁ tm₂ ↦
        ∫ ω₁, (phaseIISMatCaseB (H1 ω₁) * (phaseIISMatCaseB (H1 ω₁))ᴴ) tm₁ tm₂ ∂P_H).pinv =
      (((lUI1 * lIB : ℝ) : ℂ)⁻¹) • blockKronId (caseBPatternGram M N).pinv M := by
    rw [hG_eq, pinv_smul_of_ne_zero _ hvH_c, pinv_blockKronId]
  let sOf : Fin N → Fin (gammaParam M N) := fun n ↦ ⟨n.1 / M, div_lt_gammaParam hM n⟩
  have hdet_quad : ∀ (ΔH1 : Matrix (Fin M) (Fin N) ℂ) (n₁ n₂ : Fin N),
      ((phaseIISMatCaseB ΔH1)ᴴ * blockKronId (caseBPatternGram M N).pinv M *
        phaseIISMatCaseB ΔH1) n₁ n₂ =
        (if sOf n₁ = sOf n₂ then (caseBBlockWeights M N (sOf n₁))⁻¹ else 0) *
          ∑ m : Fin M, ΔH1 m n₂ * star (ΔH1 m n₁) := by
    intro ΔH1 n₁ n₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ t₂ m₂,
        ((phaseIISMatCaseB ΔH1)ᴴ * blockKronId (caseBPatternGram M N).pinv M) n₁ (t₂, m₂) =
        ∑ t₁ : Fin (gammaParam M N + 1),
          star (ΔH1 m₂ n₁) * star (phaseIIOrthPattern M N t₁ n₁) *
            (caseBPatternGram M N).pinv t₁ t₂ := by
      intro t₂ m₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      rw [Finset.sum_eq_single m₂]
      · simp only [Matrix.conjTranspose_apply, phaseIISMatCaseB_apply, blockKronId,
          Matrix.of_apply, Matrix.one_apply_eq, mul_one, star_mul]
        ring
      · intro m₁ _ hm₁
        simp [blockKronId, hm₁]
      · intro hmem; exact absurd (Finset.mem_univ m₂) hmem
    simp_rw [hinner]
    have hfactor :
        (∑ t₂ : Fin (gammaParam M N + 1), ∑ m₂ : Fin M,
          (∑ t₁ : Fin (gammaParam M N + 1),
            star (ΔH1 m₂ n₁) * star (phaseIIOrthPattern M N t₁ n₁) *
              (caseBPatternGram M N).pinv t₁ t₂) *
            phaseIISMatCaseB ΔH1 (t₂, m₂) n₂) =
        ((caseBIncidenceMat M N)ᴴ * (caseBPatternGram M N).pinv *
          caseBIncidenceMat M N) (sOf n₁) (sOf n₂) *
          ∑ m₂ : Fin M, ΔH1 m₂ n₂ * star (ΔH1 m₂ n₁) := by
      calc (∑ t₂ : Fin (gammaParam M N + 1), ∑ m₂ : Fin M,
              (∑ t₁ : Fin (gammaParam M N + 1),
                star (ΔH1 m₂ n₁) * star (phaseIIOrthPattern M N t₁ n₁) *
                  (caseBPatternGram M N).pinv t₁ t₂) *
                phaseIISMatCaseB ΔH1 (t₂, m₂) n₂)
          = ∑ t₂ : Fin (gammaParam M N + 1),
              ((∑ t₁ : Fin (gammaParam M N + 1),
                star (caseBIncidenceMat M N t₁ (sOf n₁)) *
                  (caseBPatternGram M N).pinv t₁ t₂) *
                caseBIncidenceMat M N t₂ (sOf n₂)) *
                ∑ m₂ : Fin M, ΔH1 m₂ n₂ * star (ΔH1 m₂ n₁) := by
              refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
              calc (∑ m₂ : Fin M,
                      (∑ t₁ : Fin (gammaParam M N + 1),
                        star (ΔH1 m₂ n₁) * star (phaseIIOrthPattern M N t₁ n₁) *
                          (caseBPatternGram M N).pinv t₁ t₂) *
                        phaseIISMatCaseB ΔH1 (t₂, m₂) n₂)
                  = ∑ t₁ : Fin (gammaParam M N + 1), ∑ m₂ : Fin M,
                      (star (caseBIncidenceMat M N t₁ (sOf n₁)) *
                        (caseBPatternGram M N).pinv t₁ t₂ *
                        caseBIncidenceMat M N t₂ (sOf n₂)) *
                      (ΔH1 m₂ n₂ * star (ΔH1 m₂ n₁)) := by
                      have hm : ∀ m₂ : Fin M,
                          (∑ t₁ : Fin (gammaParam M N + 1),
                            star (ΔH1 m₂ n₁) * star (phaseIIOrthPattern M N t₁ n₁) *
                              (caseBPatternGram M N).pinv t₁ t₂) *
                            phaseIISMatCaseB ΔH1 (t₂, m₂) n₂ =
                          ∑ t₁ : Fin (gammaParam M N + 1),
                            (star (caseBIncidenceMat M N t₁ (sOf n₁)) *
                              (caseBPatternGram M N).pinv t₁ t₂ *
                              caseBIncidenceMat M N t₂ (sOf n₂)) *
                            (ΔH1 m₂ n₂ * star (ΔH1 m₂ n₁)) := by
                        intro m₂
                        rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
                        rw [phaseIISMatCaseB_apply, phaseIIOrthPattern_eq_caseBIncidenceMat hM,
                          phaseIIOrthPattern_eq_caseBIncidenceMat hM]
                        dsimp only [sOf]
                        ring
                      rw [Finset.sum_congr rfl fun m₂ _ ↦ hm m₂, Finset.sum_comm]
                _ = ((∑ t₁ : Fin (gammaParam M N + 1),
                      star (caseBIncidenceMat M N t₁ (sOf n₁)) *
                        (caseBPatternGram M N).pinv t₁ t₂) *
                      caseBIncidenceMat M N t₂ (sOf n₂)) *
                      ∑ m₂ : Fin M, ΔH1 m₂ n₂ * star (ΔH1 m₂ n₁) := by
                      have ht : ∀ t₁ : Fin (gammaParam M N + 1),
                          (∑ m₂ : Fin M,
                            (star (caseBIncidenceMat M N t₁ (sOf n₁)) *
                              (caseBPatternGram M N).pinv t₁ t₂ *
                              caseBIncidenceMat M N t₂ (sOf n₂)) *
                            (ΔH1 m₂ n₂ * star (ΔH1 m₂ n₁))) =
                          (star (caseBIncidenceMat M N t₁ (sOf n₁)) *
                            (caseBPatternGram M N).pinv t₁ t₂ *
                            caseBIncidenceMat M N t₂ (sOf n₂)) *
                          ∑ m₂ : Fin M, ΔH1 m₂ n₂ * star (ΔH1 m₂ n₁) :=
                        fun t₁ ↦ (Finset.mul_sum _ _ _).symm
                      rw [Finset.sum_congr rfl fun t₁ _ ↦ ht t₁, ← Finset.sum_mul,
                        ← Finset.sum_mul]
        _ = (∑ t₂ : Fin (gammaParam M N + 1),
              ((∑ t₁ : Fin (gammaParam M N + 1),
                star (caseBIncidenceMat M N t₁ (sOf n₁)) *
                  (caseBPatternGram M N).pinv t₁ t₂) *
                caseBIncidenceMat M N t₂ (sOf n₂))) *
              ∑ m₂ : Fin M, ΔH1 m₂ n₂ * star (ΔH1 m₂ n₁) := by
              rw [← Finset.sum_mul]
        _ = ((caseBIncidenceMat M N)ᴴ * (caseBPatternGram M N).pinv *
              caseBIncidenceMat M N) (sOf n₁) (sOf n₂) *
              ∑ m₂ : Fin M, ΔH1 m₂ n₂ * star (ΔH1 m₂ n₁) := by
              refine congrArg (· * ∑ m₂ : Fin M, ΔH1 m₂ n₂ * star (ΔH1 m₂ n₁)) ?_
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
              refine congrArg (· * caseBIncidenceMat M N t₂ (sOf n₂)) ?_
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
              rw [Matrix.conjTranspose_apply]
    rw [hfactor]
    by_cases hndvd : M ∣ N
    · have hd0 : deltaParam M N = 0 := by
        rw [deltaParam_eq_mod hM N]; exact Nat.mod_eq_zero_of_dvd hndvd
      have hgm : (gammaParam M N - 1) * M = N := by
        have := gammaParam_mul_add_delta hM N; omega
      have hs₁ : (sOf n₁).1 < gammaParam M N - 1 :=
        (Nat.div_lt_iff_lt_mul hM).mpr (by rw [hgm]; exact n₁.2)
      have hs₂ : (sOf n₂).1 < gammaParam M N - 1 :=
        (Nat.div_lt_iff_lt_mul hM).mpr (by rw [hgm]; exact n₂.2)
      rw [conjTranspose_caseBIncidenceMat_mul_pinv_mul_self_of_lt hM hs₁ hs₂]
    · have hdiag := conjTranspose_caseBIncidenceMat_mul_pinv_mul_self hM hndvd
      have hent := congrFun (congrFun hdiag (sOf n₁)) (sOf n₂)
      rw [hent, Matrix.diagonal_apply]
  have herr := phaseIErrorMat_isWhiteNoiseMatrix hp hN
  ext n₁ n₂
  rw [Matrix.of_apply]
  have hintegrand :
      (fun ω₂ ↦
        ((phaseIISMatCaseB (phaseIReflectedError p (N_mat ω₂)))ᴴ *
          (Matrix.of fun tm₁ tm₂ ↦
            ∫ ω₁, (phaseIISMatCaseB (H1 ω₁) * (phaseIISMatCaseB (H1 ω₁))ᴴ) tm₁ tm₂ ∂P_H).pinv *
          phaseIISMatCaseB (phaseIReflectedError p (N_mat ω₂))) n₁ n₂) =
      fun ω₂ ↦
        (((lUI1 * lIB : ℝ) : ℂ)⁻¹) *
          ((if sOf n₁ = sOf n₂ then (caseBBlockWeights M N (sOf n₁))⁻¹ else 0) *
            ∑ m : Fin M,
              phaseIErrorMat p (N_mat ω₂) m n₂.succ *
                star (phaseIErrorMat p (N_mat ω₂) m n₁.succ)) := by
    ext ω₂
    rw [hG_pinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      hdet_quad _ n₁ n₂]
    rfl
  rw [hintegrand, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ
      (fun m _ ↦ herr.integrable_mul_star m n₂.succ m n₁.succ)]
  simp_rw [herr.integral_mul_star]
  by_cases hn : n₁ = n₂
  · subst hn
    simp only [↓reduceIte, true_and, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Matrix.diagonal_apply_eq]
    have hdiv_lt : (sOf n₁).1 < gammaParam M N - 1 ↔ n₁.1 < (gammaParam M N - 1) * M :=
      Nat.div_lt_iff_lt_mul hM
    dsimp only [caseBBlockWeights]
    simp only [hdiv_lt]
    have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hlUI0 : (lUI1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlUI1.ne'
    have hlIB0 : (lIB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlIB.ne'
    have hN10 : ((N : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (N : ℝ) + 1).ne'
    split_ifs with hlt
    · have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hp0, hlUI0, hlIB0, hN10, hM0]
    · have hndvd : ¬ M ∣ N := by
        intro hdvd
        have hd0 : deltaParam M N = 0 := by
          rw [deltaParam_eq_mod hM N]; exact Nat.mod_eq_zero_of_dvd hdvd
        have hgm := gammaParam_mul_add_delta hM N
        have := n₁.2
        omega
      have hδ : 1 ≤ deltaParam M N := one_le_deltaParam hM hndvd
      have hδ0 : (deltaParam M N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hp0, hlUI0, hlIB0, hN10, hδ0]
  · have hsucc : n₂.succ ≠ n₁.succ := (Fin.succ_injective N).ne (Ne.symm hn)
    simp [hn, hsucc]

/-- Concrete Rayleigh/AWGN product-measure evaluation of `expected_error_pinv_S_gram_caseB`. -/
theorem expected_error_pinv_S_gram_caseB_rayleigh {M N : ℕ} (hM : 1 ≤ M)
    {p σSq lUI1 lIB : ℝ} (hp : 0 < p) (hσ : 0 ≤ σSq) (hlUI1 : 0 < lUI1) (hlIB : 0 < lIB) :
    Matrix.of (fun n₁ n₂ ↦ ∫ ω₂,
      ((phaseIISMatCaseB (phaseIReflectedError p (Matrix.of fun m j ↦ ω₂ j m)))ᴴ *
        (Matrix.of fun tm₁ tm₂ ↦ ∫ ω₁,
          (phaseIISMatCaseB
              (cascadedReflectedChannel (Matrix.of fun m n ↦ ω₁.1 n m) ω₁.2) *
            (phaseIISMatCaseB
              (cascadedReflectedChannel (Matrix.of fun m n ↦ ω₁.1 n m) ω₁.2))ᴴ) tm₁ tm₂
          ∂((Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB).prod
            (rayleighVecMeasure N lUI1))).pinv *
        phaseIISMatCaseB (phaseIReflectedError p (Matrix.of fun m j ↦ ω₂ j m))) n₁ n₂
      ∂(Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq)) =
      Matrix.diagonal fun n : Fin N ↦
        (((M : ℝ) * σSq / (p * ((N : ℝ) + 1) * lUI1 * lIB) *
          (if n.1 < (gammaParam M N - 1) * M then (1 / (M : ℝ))
           else (1 / (deltaParam M N : ℝ))) : ℝ) : ℂ) :=
  expected_error_pinv_S_gram_caseB
    (P_H := (Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB).prod
      (rayleighVecMeasure N lUI1))
    (P_N := Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq)
    (H1 := fun ω₁ ↦ cascadedReflectedChannel (Matrix.of fun m n ↦ ω₁.1 n m) ω₁.2)
    (N_mat := fun ω₂ ↦ Matrix.of fun m j ↦ ω₂ j m)
    hM hp hlUI1 hlIB
    (hasIsoMatrixCov_rayleighCascaded M N hlIB.le hlUI1.le)
    (isWhiteNoiseMatrix_pi_awgnMeasure M (N + 1) hσ)

/-- Counterexample to the un-repaired $M < N$ weight formula
$E_{Q,1} = \frac{\gamma^2 + 2\gamma + 2}{M(\gamma+1)^2} - \frac{1}{\delta(\gamma+1)^2}$:
it differs from the exact weight $1/M$ already at $(M, N) = (2, 3)$
($4/9 \ne 1/2$) and becomes negative ($-1/12 < 0$) at $(M, N) = (40, 41)$. -/
theorem caseB_eqWeight_paper_ne_exact :
    let γ23 : ℝ := gammaParam 2 3
    let δ23 : ℝ := deltaParam 2 3
    let eqPaper23 : ℝ := (γ23 ^ 2 + 2 * γ23 + 2) / (2 * (γ23 + 1) ^ 2) -
      1 / (δ23 * (γ23 + 1) ^ 2)
    let γ40 : ℝ := gammaParam 40 41
    let δ40 : ℝ := deltaParam 40 41
    let eqPaper40 : ℝ := (γ40 ^ 2 + 2 * γ40 + 2) / (40 * (γ40 + 1) ^ 2) -
      1 / (δ40 * (γ40 + 1) ^ 2)
    eqPaper23 ≠ (1 / 2 : ℝ) ∧ eqPaper40 < 0 := by
  dsimp only
  have hg23 : gammaParam 2 3 = 2 := by decide
  have hd23 : deltaParam 2 3 = 1 := by decide
  have hg40 : gammaParam 40 41 = 2 := by decide
  have hd40 : deltaParam 40 41 = 1 := by decide
  rw [hg23, hd23, hg40, hd40]
  constructor <;> norm_num

/-- Certainty-equivalence substitution for the Phase II ($M < N$) scaling-vector MSE across all
$1 \le M < N$ (including $M \mid N$): substituting
$\bar{\mathbf{G}} = \mathbb{E}[\hat{\mathbf{S}}_k^H \hat{\mathbf{S}}_k] =
\frac{2pM(N+1)l_1^{\mathrm{UI}}l^{\mathrm{IB}} + 2M\sigma^2}{p(N+1)} \mathbf{I}_N$ and
$\tilde{\mathbf{S}}_k^{\mathrm{CE}} = \big(\mathbb{E}[\Delta\mathbf{S}_k^H
(\mathbb{E}[\mathbf{S}_k \mathbf{S}_k^H])^\dagger \Delta\mathbf{S}_k]\big)^{-1} + \mathbf{I}_N$
into the finite-$M$ trace decomposition yields `mseScaling_2P_caseB_repaired`. -/
theorem proposition2_certainty_equivalence {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    {p σSq lUI1 lIB : ℝ} (hp : 0 < p) (hσ : 0 < σSq)
    (hlUI1 : 0 < lUI1) (hlIB : 0 < lIB) (sMu : Fin N → ℝ) :
    let zeroN : Fin N := ⟨0, lt_trans hM hMN⟩
    let G_bar : Matrix (Fin N) (Fin N) ℂ :=
      (((2 * p * (M : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + 2 * (M : ℝ) * σSq) /
        (p * ((N : ℝ) + 1)) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    let E_Q_diag : Matrix (Fin N) (Fin N) ℂ :=
      Matrix.diagonal fun n : Fin N ↦
        (((M : ℝ) * σSq / (p * ((N : ℝ) + 1) * lUI1 * lIB) *
          (if n.1 < (gammaParam M N - 1) * M then (1 / (M : ℝ))
           else (1 / (deltaParam M N : ℝ))) : ℝ) : ℂ)
    let S_tilde_CE : Matrix (Fin N) (Fin N) ℂ :=
      E_Q_diag⁻¹ + (1 : Matrix (Fin N) (Fin N) ℂ)
    let R_mu : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun n : Fin N ↦ (sMu n : ℂ)
    let sMuMid : ℝ :=
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 < (gammaParam M N - 1) * M),
        sMu n
    let sMuTail : ℝ :=
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ (gammaParam M N - 1) * M ≤ n.1), sMu n
    (σSq / p) * (G_bar⁻¹).trace.re + (R_mu * S_tilde_CE⁻¹).trace.re =
      mseScaling_2P_caseB_repaired M N p σSq lUI1 lIB (sMu zeroN) sMuMid sMuTail := by
  dsimp only
  let zeroN : Fin N := ⟨0, lt_trans hM hMN⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_trans hM hMN
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hden1_pos : 0 < 2 * p * (M : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + 2 * (M : ℝ) * σSq := by
    positivity
  have hden2_pos : 0 < p * ((N : ℝ) + 1) * lUI1 * lIB + σSq := by positivity
  let g_s : ℝ := (2 * p * (M : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + 2 * (M : ℝ) * σSq) /
    (p * ((N : ℝ) + 1))
  have hg_pos : 0 < g_s := by positivity
  have hg_c : (g_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
  have hG_inv : (((g_s : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ =
      ((g_s⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [inv_smul_matrix hg_c, inv_one]
    push_cast
    rfl
  have htrace_one : (1 : Matrix (Fin N) (Fin N) ℂ).trace = (N : ℂ) := by simp [Matrix.trace]
  have hterm1 : (σSq / p) * ((((g_s : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace.re =
      σSq * (N : ℝ) * ((N : ℝ) + 1) /
        (2 * p * (M : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + 2 * (M : ℝ) * σSq) := by
    rw [hG_inv, Matrix.trace_smul, htrace_one, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]
    simp only [mul_zero, sub_zero]
    dsimp only [g_s]
    have hp0 : p ≠ 0 := hp.ne'
    have hN10 : (N : ℝ) + 1 ≠ 0 := hN1_pos.ne'
    have hd1 : 2 * p * (M : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + 2 * (M : ℝ) * σSq ≠ 0 :=
      hden1_pos.ne'
    field_simp [hp0, hN10, hd1]
  let eq_r : Fin N → ℝ := fun n ↦
    (M : ℝ) * σSq / (p * ((N : ℝ) + 1) * lUI1 * lIB) *
      (if n.1 < (gammaParam M N - 1) * M then (1 / (M : ℝ)) else (1 / (deltaParam M N : ℝ)))
  have heq_pos : ∀ n : Fin N, 0 < eq_r n := by
    intro n
    dsimp only [eq_r]
    split_ifs with hlt
    · positivity
    · have hndvd : ¬ M ∣ N := by
        intro hdvd
        have hd0 : deltaParam M N = 0 := by
          rw [deltaParam_eq_mod hM N]; exact Nat.mod_eq_zero_of_dvd hdvd
        have hgm := gammaParam_mul_add_delta hM N
        have := n.2
        omega
      have hδ_pos : (0 : ℝ) < (deltaParam M N : ℝ) := by exact_mod_cast one_le_deltaParam hM hndvd
      positivity
  let s_r : Fin N → ℝ := fun n ↦ (eq_r n)⁻¹ + 1
  have hs_pos : ∀ n : Fin N, 0 < s_r n := fun n ↦ by dsimp only [s_r]; positivity
  have hS_diag :
      (Matrix.diagonal fun n : Fin N ↦ ((eq_r n : ℝ) : ℂ))⁻¹ +
        (1 : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal fun n : Fin N ↦ ((s_r n : ℝ) : ℂ) := by
    have hinv_diag :
        (Matrix.diagonal fun n : Fin N ↦ ((eq_r n : ℝ) : ℂ))⁻¹ =
          Matrix.diagonal fun n : Fin N ↦ (((eq_r n)⁻¹ : ℝ) : ℂ) := by
      apply Matrix.inv_eq_right_inv
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · by_cases h : i = j
        · subst h
          simp only [↓reduceIte]
          have h0 : (eq_r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (heq_pos i).ne'
          push_cast
          exact mul_inv_cancel₀ h0
        · simp [h]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [hinv_diag]
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, s_r]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hS_inv :
      (Matrix.diagonal fun n : Fin N ↦ ((s_r n : ℝ) : ℂ))⁻¹ =
        Matrix.diagonal fun n : Fin N ↦ (((s_r n)⁻¹ : ℝ) : ℂ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h
        simp only [↓reduceIte]
        have h0 : (s_r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs_pos i).ne'
        push_cast
        exact mul_inv_cancel₀ h0
      · simp [h]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hterm2 :
      ((Matrix.diagonal fun n : Fin N ↦ (sMu n : ℂ)) *
        ((Matrix.diagonal fun n : Fin N ↦ ((eq_r n : ℝ) : ℂ))⁻¹ +
          (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace.re =
      σSq * (sMu zeroN +
          ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 < (gammaParam M N - 1) * M),
            sMu n) / (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) +
        (M : ℝ) * σSq *
          (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ (gammaParam M N - 1) * M ≤ n.1), sMu n) /
          (p * (deltaParam M N : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + (M : ℝ) * σSq) := by
    rw [hS_diag, hS_inv]
    have hprod :
        ((Matrix.diagonal fun n : Fin N ↦ (sMu n : ℂ)) *
           Matrix.diagonal fun n : Fin N ↦ (((s_r n)⁻¹ : ℝ) : ℂ)).trace.re =
        ∑ n : Fin N, sMu n * (s_r n)⁻¹ := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single n]
      · simp [Complex.mul_re]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ n) hmem
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun n : Fin N ↦ n.1 < (gammaParam M N - 1) * M)]
    have hfirst_term :
        (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 < (gammaParam M N - 1) * M),
          sMu n * (s_r n)⁻¹) =
        σSq * (sMu zeroN +
          ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 < (gammaParam M N - 1) * M),
            sMu n) / (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) := by
      have hval_lt : ∀ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 < (gammaParam M N - 1) * M),
          sMu n * (s_r n)⁻¹ =
            sMu n * (σSq / (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq)) := by
        intro n hn
        have hn_lt : n.1 < (gammaParam M N - 1) * M := (Finset.mem_filter.mp hn).2
        congr 1
        dsimp only [s_r, eq_r]
        simp only [hn_lt, ↓reduceIte]
        have hp0 : p ≠ 0 := hp.ne'
        have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
        have hσ0 : σSq ≠ 0 := hσ.ne'
        have hl1 : lUI1 ≠ 0 := hlUI1.ne'
        have hl2 : lIB ≠ 0 := hlIB.ne'
        have hN10 : (N : ℝ) + 1 ≠ 0 := hN1_pos.ne'
        have hd2 : p * ((N : ℝ) + 1) * lUI1 * lIB + σSq ≠ 0 := hden2_pos.ne'
        field_simp [hp0, hM0, hσ0, hl1, hl2, hN10, hd2]
      rw [Finset.sum_congr rfl hval_lt, ← Finset.sum_mul]
      have hg2 : 2 ≤ gammaParam M N := two_le_gammaParam hM hMN
      have h0_lt : zeroN.1 < (gammaParam M N - 1) * M := by
        have h1 : 1 ≤ (gammaParam M N - 1) * M := Nat.mul_pos (by omega) hM
        exact h1
      have h0_mem : zeroN ∈
          Finset.univ.filter (fun n : Fin N ↦ n.1 < (gammaParam M N - 1) * M) := by
        simp [h0_lt]
      have hsplit0 :
          (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.1 < (gammaParam M N - 1) * M), sMu n) =
          sMu zeroN +
            ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 < (gammaParam M N - 1) * M),
              sMu n := by
        rw [← Finset.add_sum_erase _ _ h0_mem]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext n
        simp only [Finset.mem_erase, ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hlt⟩
          have hpos : 0 < n.1 := Nat.pos_of_ne_zero (fun h0 ↦ hne (Fin.ext h0))
          exact ⟨hpos, hlt⟩
        · rintro ⟨hpos, hlt⟩
          exact ⟨fun h0 ↦ by
            have hv : n.1 = 0 := congrArg Fin.val h0
            omega, hlt⟩
      rw [hsplit0]
      ring
    have hsecond_term :
        (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.1 < (gammaParam M N - 1) * M),
          sMu n * (s_r n)⁻¹) =
        (M : ℝ) * σSq *
          (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ (gammaParam M N - 1) * M ≤ n.1), sMu n) /
          (p * (deltaParam M N : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + (M : ℝ) * σSq) := by
      have hfilt_eq :
          Finset.univ.filter (fun n : Fin N ↦ ¬ n.1 < (gammaParam M N - 1) * M) =
            Finset.univ.filter (fun n : Fin N ↦ (gammaParam M N - 1) * M ≤ n.1) := by
        ext n; simp
      rw [hfilt_eq]
      have hval_ge : ∀ n ∈ Finset.univ.filter (fun n : Fin N ↦ (gammaParam M N - 1) * M ≤ n.1),
          sMu n * (s_r n)⁻¹ =
            sMu n * ((M : ℝ) * σSq /
              (p * (deltaParam M N : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + (M : ℝ) * σSq)) := by
        intro n hn
        have hn_ge : ¬ n.1 < (gammaParam M N - 1) * M :=
          not_lt.mpr (Finset.mem_filter.mp hn).2
        have hndvd : ¬ M ∣ N := by
          intro hdvd
          have hd0 : deltaParam M N = 0 := by
            rw [deltaParam_eq_mod hM N]; exact Nat.mod_eq_zero_of_dvd hdvd
          have hgm := gammaParam_mul_add_delta hM N
          have := n.2
          omega
        have hδ_pos : (0 : ℝ) < (deltaParam M N : ℝ) := by
          exact_mod_cast one_le_deltaParam hM hndvd
        have hden3_pos :
            0 < p * (deltaParam M N : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + (M : ℝ) * σSq := by
          positivity
        congr 1
        dsimp only [s_r, eq_r]
        simp only [hn_ge, ↓reduceIte]
        have hp0 : p ≠ 0 := hp.ne'
        have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
        have hδ0 : (deltaParam M N : ℝ) ≠ 0 := hδ_pos.ne'
        have hσ0 : σSq ≠ 0 := hσ.ne'
        have hl1 : lUI1 ≠ 0 := hlUI1.ne'
        have hl2 : lIB ≠ 0 := hlIB.ne'
        have hN10 : (N : ℝ) + 1 ≠ 0 := hN1_pos.ne'
        have hd3 : p * (deltaParam M N : ℝ) * ((N : ℝ) + 1) * lUI1 * lIB + (M : ℝ) * σSq ≠ 0 :=
          hden3_pos.ne'
        field_simp [hp0, hM0, hδ0, hσ0, hl1, hl2, hN10, hd3]
      rw [Finset.sum_congr rfl hval_ge, ← Finset.sum_mul]
      ring
    rw [hfirst_term, hsecond_term]
  rw [hterm1, hterm2, mseScaling_2P_caseB_repaired_def]
  ring

/-- Concrete Rayleigh/AWGN integral version of `proposition2_certainty_equivalence`: substituting
the genuine expected Gram matrix $\mathbb{E}[\hat{\mathbf{S}}_k^H \hat{\mathbf{S}}_k]$ and
error-weight matrix $\mathbb{E}[\Delta\mathbf{S}_k^H (\mathbb{E}[\mathbf{S}_k
\mathbf{S}_k^H])^\dagger \Delta\mathbf{S}_k]$ under `rayleighVecMeasure` and `awgnMeasure` yields
`mseScaling_2P_caseB_repaired` across all $1 \le M < N$ (including $M \mid N$). -/
theorem proposition2_certainty_equivalence_rayleigh {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    {p σSq lUI1 lIB : ℝ} (hp : 0 < p) (hσ : 0 < σSq)
    (hlUI1 : 0 < lUI1) (hlIB : 0 < lIB) (sMu : Fin N → ℝ) :
    let zeroN : Fin N := ⟨0, lt_trans hM hMN⟩
    let sMuMid : ℝ :=
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ 0 < n.1 ∧ n.1 < (gammaParam M N - 1) * M),
        sMu n
    let sMuTail : ℝ :=
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ (gammaParam M N - 1) * M ≤ n.1), sMu n
    (σSq / p) *
        ((Matrix.of fun n₁ n₂ ↦ ∫ ω,
          ((phaseIISMatCaseB
              (cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1.1 n m) ω.1.2 -
                phaseIReflectedError p (Matrix.of fun m j ↦ ω.2 j m)))ᴴ *
            phaseIISMatCaseB
              (cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1.1 n m) ω.1.2 -
                phaseIReflectedError p (Matrix.of fun m j ↦ ω.2 j m))) n₁ n₂
          ∂(((Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB).prod
              (rayleighVecMeasure N lUI1)).prod
            (Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq)))⁻¹).trace.re +
      ((Matrix.diagonal fun n : Fin N ↦ (sMu n : ℂ)) *
        ((Matrix.of fun n₁ n₂ ↦ ∫ ω₂,
          ((phaseIISMatCaseB (phaseIReflectedError p (Matrix.of fun m j ↦ ω₂ j m)))ᴴ *
            (Matrix.of fun tm₁ tm₂ ↦ ∫ ω₁,
              (phaseIISMatCaseB
                  (cascadedReflectedChannel (Matrix.of fun m n ↦ ω₁.1 n m) ω₁.2) *
                 (phaseIISMatCaseB
                  (cascadedReflectedChannel (Matrix.of fun m n ↦ ω₁.1 n m) ω₁.2))ᴴ) tm₁ tm₂
              ∂((Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB).prod
                (rayleighVecMeasure N lUI1))).pinv *
            phaseIISMatCaseB (phaseIReflectedError p (Matrix.of fun m j ↦ ω₂ j m))) n₁ n₂
          ∂(Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq))⁻¹ +
          (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace.re =
      mseScaling_2P_caseB_repaired M N p σSq lUI1 lIB (sMu zeroN) sMuMid sMuTail := by
  dsimp only
  rw [expected_SMatCaseB_gram_eq_rayleigh hM hp hσ.le hlUI1.le hlIB.le,
    expected_error_pinv_S_gram_caseB_rayleigh hM hp hσ.le hlUI1 hlIB]
  exact proposition2_certainty_equivalence hM hMN hp hσ hlUI1 hlIB sMu

end PhaseIICaseBAsymp

end Papers.arxiv_2101_03314
