module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, "A Practical Consideration on Convex
Mutual Information", arXiv:2105.11272 (v1), https://arxiv.org/abs/2105.11272. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_11272.LowLevelChannel

/-!
# SNR-Parameterized Low-Level QPSK AWGN Mutual Information

This module formalizes the repaired squared-modulus AWGN kernel $\exp(-\|W - a\|^2)$, the
SNR-parameterized low-level QPSK mutual information $\mathcal{I}^L(\gamma)$, its exact equivalence
with the bit-valued low-level channel mutual information $I(V^L; Y)$ at $\gamma = A^2 / \sigma^2$,
its symmetry reduction to a single bivariate real Gaussian expectation, vanishing at $\gamma = 0$,
range bounds $0 \le \mathcal{I}^L(\gamma) \le 1$, and counterexamples to the un-normed
complex-square kernel formula in the source paper.

## Main declarations

- `Papers.arxiv_2105_11272.awgnKernel`, `Papers.arxiv_2105_11272.awgnKernel_def`,
  `Papers.arxiv_2105_11272.awgnKernel_pos`,
  `Papers.arxiv_2105_11272.measurable_awgnKernel`: repaired squared-modulus AWGN kernel
  $\exp(-\|W - a\|^2)$.
- `Papers.arxiv_2105_11272.qpskLowMutualInfo`,
  `Papers.arxiv_2105_11272.qpskLowMutualInfo_def`,
  `Papers.arxiv_2105_11272.qpskLowChannelMutualInfo_eq`: SNR-parameterized low-level mutual
  information $\mathcal{I}^L(\gamma)$ in bits and exact equivalence
  $I(V^L; Y) = \mathcal{I}^L(A^2 / \sigma^2)$ for $A, \sigma > 0$.
- `Papers.arxiv_2105_11272.norm_sq_sub_qpskPoint_sub_le`,
  `Papers.arxiv_2105_11272.qpskLowLogRatio`, `Papers.arxiv_2105_11272.qpskLowLogRatio_def`,
  `Papers.arxiv_2105_11272.measurable_qpskLowLogRatio`,
  `Papers.arxiv_2105_11272.qpskLowLogRatio_false_eq`,
  `Papers.arxiv_2105_11272.qpskLowLogRatio_true_eq`,
  `Papers.arxiv_2105_11272.logb_one_add_exp_ratio_le`,
  `Papers.arxiv_2105_11272.integrable_complexGaussian1DPDFReal_mul_qpskLowLogRatio`,
  `Papers.arxiv_2105_11272.integrable_qpskLowCondPDFReal_mul_logRatio`: low-level log-density
  ratio API, exponential-ratio bounds, and planar Gaussian integrability lemmas.
- `Papers.arxiv_2105_11272.qpskLowMutualInfo_eq_realGaussian`,
  `Papers.arxiv_2105_11272.qpskLowMutualInfo_zero`,
  `Papers.arxiv_2105_11272.qpskLowMutualInfo_nonneg`,
  `Papers.arxiv_2105_11272.qpskLowMutualInfo_le_one`: real-Gaussian coordinate reduction,
  vanishing at $\gamma = 0$, and $[0, 1]$ range bounds for $\gamma \ge 0$.
- `Papers.arxiv_2105_11272.complexSquareKernel`,
  `Papers.arxiv_2105_11272.complexSquareKernel_def`,
  `Papers.arxiv_2105_11272.complexSquareKernel_denom_eq_zero`,
  `Papers.arxiv_2105_11272.complexSquareKernel_norm_gt_one`,
  `Papers.arxiv_2105_11272.not_integrable_complexSquareKernel`: compiled counterexamples for the
  literal un-normed complex-square kernel $\exp(-(W - a)^2)$.

## Source correspondence

Formalizes Section I (lines 108–120) of `arXiv:2105.11272v1`
(`convex-09.tex`):

- Section I, Eqs. `` and ``: `awgnKernel`, `qpskLowMutualInfo`,
  `qpskLowChannelMutualInfo_eq`, `qpskLowMutualInfo_eq_realGaussian`, `qpskLowMutualInfo_zero`,
  `qpskLowMutualInfo_nonneg`, `qpskLowMutualInfo_le_one`, and counterexamples
  `complexSquareKernel_denom_eq_zero`, `complexSquareKernel_norm_gt_one`,
  `not_integrable_complexSquareKernel`.

## Formalization notes

In Section I (`convex-09.tex`, lines 108–120, Eqs. `` and ``), the
source paper writes $f(W, a) = e^{-(W - a)^2}$ without taking the squared Euclidean modulus
$\|W - a\|^2$ and writes $\log$ without subscript $2$:
1. Without the squared modulus, $f(W, a)$ is complex-valued, attains modulus $|f(j, 0)| = e > 1$
   (`complexSquareKernel_norm_gt_one`), is not integrable against $\mathcal{CN}(0, 1)$
   (`not_integrable_complexSquareKernel`), and produces zero denominators in Eq. ``,
   such as $f(W, 0) + f(W, -2) = 0$ at $W = -1 + j \pi / 4$ for $\gamma = 1$
   (`complexSquareKernel_denom_eq_zero`). Repairing Eq. `` to
   `awgnKernel W a = Real.exp (-‖W - a‖ ^ 2)` restores exact equality with Eq. ``
   (`qpskLowChannelMutualInfo_eq`).
2. To match Eq. `` (which expresses $I(V^L; Y)$ in bits via $\log_2$),
   `qpskLowMutualInfo` uses `Real.logb 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder ENNReal NNReal

/-! ### SNR-Parameterized Low-Level Mutual Information -/

section SNRParameterization

/-- Repaired squared-modulus AWGN kernel $\exp(-\|W - a\|^2)$. -/
@[expose] def awgnKernel (W a : ℂ) : ℝ := Real.exp (-‖W - a‖ ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.awgnKernel`. -/
theorem awgnKernel_def (W a : ℂ) : awgnKernel W a = Real.exp (-‖W - a‖ ^ 2) := rfl

/-- Strict positivity of `Papers.arxiv_2105_11272.awgnKernel W a`. -/
theorem awgnKernel_pos (W a : ℂ) : 0 < awgnKernel W a := Real.exp_pos _

/-- Measurability of `fun W : ℂ ↦ Papers.arxiv_2105_11272.awgnKernel W a`. -/
@[fun_prop]
theorem measurable_awgnKernel (a : ℂ) : Measurable (fun W : ℂ ↦ awgnKernel W a) := by
  rw [show (fun W : ℂ ↦ awgnKernel W a) = fun W : ℂ ↦ Real.exp (-‖W - a‖ ^ 2) from
    funext fun W ↦ awgnKernel_def W a]
  fun_prop

/-- SNR-parameterized low-level QPSK mutual information $\mathcal{I}^L(\gamma)$ in bits. -/
@[expose] def qpskLowMutualInfo (γ : ℝ) : ℝ :=
  1 - (1 / 4 : ℝ) * (∫ W : ℂ, Real.logb 2 (1 +
      (awgnKernel W (-Real.sqrt γ + Complex.I * Real.sqrt γ) +
        awgnKernel W (-Real.sqrt γ - Complex.I * Real.sqrt γ)) /
      (awgnKernel W 0 + awgnKernel W (-2 * Real.sqrt γ))) ∂InformationTheory.complexGaussian1D 0 1)
    - (1 / 4 : ℝ) * (∫ W : ℂ, Real.logb 2 (1 +
      (awgnKernel W (Real.sqrt γ + Complex.I * Real.sqrt γ) +
        awgnKernel W (Real.sqrt γ - Complex.I * Real.sqrt γ)) /
      (awgnKernel W (2 * Real.sqrt γ) + awgnKernel W 0)) ∂InformationTheory.complexGaussian1D 0 1)
    - (1 / 4 : ℝ) * (∫ W : ℂ, Real.logb 2 (1 +
      (awgnKernel W (Real.sqrt γ - Complex.I * Real.sqrt γ) +
        awgnKernel W (-Real.sqrt γ - Complex.I * Real.sqrt γ)) /
      (awgnKernel W 0 + awgnKernel W (-Complex.I * 2 * Real.sqrt γ)))
        ∂InformationTheory.complexGaussian1D 0 1)
    - (1 / 4 : ℝ) * (∫ W : ℂ, Real.logb 2 (1 +
      (awgnKernel W (Real.sqrt γ + Complex.I * Real.sqrt γ) +
        awgnKernel W (-Real.sqrt γ + Complex.I * Real.sqrt γ)) /
      (awgnKernel W (Complex.I * 2 * Real.sqrt γ) + awgnKernel W 0))
        ∂InformationTheory.complexGaussian1D 0 1)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskLowMutualInfo`. -/
theorem qpskLowMutualInfo_def (γ : ℝ) :
    qpskLowMutualInfo γ =
      1 - (1 / 4 : ℝ) * (∫ W : ℂ, Real.logb 2 (1 +
          (awgnKernel W (-Real.sqrt γ + Complex.I * Real.sqrt γ) +
            awgnKernel W (-Real.sqrt γ - Complex.I * Real.sqrt γ)) /
          (awgnKernel W 0 + awgnKernel W (-2 * Real.sqrt γ)))
            ∂InformationTheory.complexGaussian1D 0 1)
        - (1 / 4 : ℝ) * (∫ W : ℂ, Real.logb 2 (1 +
          (awgnKernel W (Real.sqrt γ + Complex.I * Real.sqrt γ) +
            awgnKernel W (Real.sqrt γ - Complex.I * Real.sqrt γ)) /
          (awgnKernel W (2 * Real.sqrt γ) + awgnKernel W 0))
            ∂InformationTheory.complexGaussian1D 0 1)
        - (1 / 4 : ℝ) * (∫ W : ℂ, Real.logb 2 (1 +
          (awgnKernel W (Real.sqrt γ - Complex.I * Real.sqrt γ) +
            awgnKernel W (-Real.sqrt γ - Complex.I * Real.sqrt γ)) /
          (awgnKernel W 0 + awgnKernel W (-Complex.I * 2 * Real.sqrt γ)))
            ∂InformationTheory.complexGaussian1D 0 1)
        - (1 / 4 : ℝ) * (∫ W : ℂ, Real.logb 2 (1 +
          (awgnKernel W (Real.sqrt γ + Complex.I * Real.sqrt γ) +
            awgnKernel W (-Real.sqrt γ + Complex.I * Real.sqrt γ)) /
          (awgnKernel W (Complex.I * 2 * Real.sqrt γ) + awgnKernel W 0))
            ∂InformationTheory.complexGaussian1D 0 1) := rfl

/-- Linear growth bound on the squared-distance difference between two QPSK constellation points
`qpskPoint A k` and `qpskPoint A m`. -/
theorem norm_sq_sub_qpskPoint_sub_le (A : ℝ) (k m : Fin 4) (y : ℂ) :
    ‖y - qpskPoint A k‖ ^ 2 - ‖y - qpskPoint A m‖ ^ 2 ≤ 4 * |A| * ‖y‖ + 4 * A ^ 2 := by
  have h1 : ‖y - qpskPoint A k‖ ≤ ‖y - qpskPoint A m‖ + ‖qpskPoint A m - qpskPoint A k‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (y - qpskPoint A m) (qpskPoint A m - qpskPoint A k)
  have h2 : ‖qpskPoint A m - qpskPoint A k‖ ≤ 2 * |A| :=
    (norm_sub_le _ _).trans_eq (by rw [norm_qpskPoint, norm_qpskPoint]; ring)
  have h3 : ‖y - qpskPoint A k‖ + ‖y - qpskPoint A m‖ ≤ 2 * ‖y‖ + 2 * |A| := by
    have hk := norm_sub_le y (qpskPoint A k); have hm := norm_sub_le y (qpskPoint A m)
    rw [norm_qpskPoint] at hk hm; linarith
  rw [show ‖y - qpskPoint A k‖ ^ 2 - ‖y - qpskPoint A m‖ ^ 2 =
      (‖y - qpskPoint A k‖ - ‖y - qpskPoint A m‖) *
        (‖y - qpskPoint A k‖ + ‖y - qpskPoint A m‖) by ring]
  calc (‖y - qpskPoint A k‖ - ‖y - qpskPoint A m‖) * (‖y - qpskPoint A k‖ + ‖y - qpskPoint A m‖)
      ≤ (2 * |A|) * (2 * ‖y‖ + 2 * |A|) :=
        mul_le_mul (by linarith) h3 (by positivity) (by positivity)
    _ = 4 * |A| * ‖y‖ + 4 * A ^ 2 := by rw [← sq_abs A]; ring

/-- Base-2 logarithmic conditional density ratio
$\log_2 ((P_{Y \mid V^L}(y \mid 0) + P_{Y \mid V^L}(y \mid 1)) / P_{Y \mid V^L}(y \mid d))$
appearing in the low-level QPSK mutual information integrand. -/
def qpskLowLogRatio (A σ : ℝ) (d : Bool) (y : ℂ) : ℝ :=
  Real.logb 2 ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
    qpskLowCondPDFReal A σ d y)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskLowLogRatio`. -/
theorem qpskLowLogRatio_def (A σ : ℝ) (d : Bool) (y : ℂ) :
    qpskLowLogRatio A σ d y =
      Real.logb 2 ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
        qpskLowCondPDFReal A σ d y) := by rfl

/-- Measurability of `Papers.arxiv_2105_11272.qpskLowLogRatio A σ d`. -/
@[fun_prop]
theorem measurable_qpskLowLogRatio (A σ : ℝ) (d : Bool) :
    Measurable (qpskLowLogRatio A σ d) := by
  exact (Measurable.log ((measurable_qpskLowCondPDFReal A σ false).add
    (measurable_qpskLowCondPDFReal A σ true) |>.div
    (measurable_qpskLowCondPDFReal A σ d))).div_const (Real.log 2)

/-- Explicit exponential-ratio form of `Papers.arxiv_2105_11272.qpskLowLogRatio A σ false y` for
$\sigma \ne 0$. -/
theorem qpskLowLogRatio_false_eq (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (y : ℂ) :
    qpskLowLogRatio A σ false y = Real.logb 2 (1 +
      (Real.exp (-‖y - qpskPoint A 1‖ ^ 2 / σ ^ 2) +
        Real.exp (-‖y - qpskPoint A 3‖ ^ 2 / σ ^ 2)) /
      (Real.exp (-‖y - qpskPoint A 0‖ ^ 2 / σ ^ 2) +
        Real.exp (-‖y - qpskPoint A 2‖ ^ 2 / σ ^ 2))) := by
  rw [qpskLowLogRatio_def, qpskLowCondPDFReal_false, qpskLowCondPDFReal_true]
  simp only [qpskPoint_zero, qpskPoint_one, qpskPoint_two, qpskPoint_three]
  congr 1; rw [← mul_add, mul_div_mul_left _ _ (by positivity), add_div, div_self (by positivity)]

/-- Explicit exponential-ratio form of `Papers.arxiv_2105_11272.qpskLowLogRatio A σ true y` for
$\sigma \ne 0$. -/
theorem qpskLowLogRatio_true_eq (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (y : ℂ) :
    qpskLowLogRatio A σ true y = Real.logb 2 (1 +
      (Real.exp (-‖y - qpskPoint A 0‖ ^ 2 / σ ^ 2) +
        Real.exp (-‖y - qpskPoint A 2‖ ^ 2 / σ ^ 2)) /
      (Real.exp (-‖y - qpskPoint A 1‖ ^ 2 / σ ^ 2) +
        Real.exp (-‖y - qpskPoint A 3‖ ^ 2 / σ ^ 2))) := by
  rw [qpskLowLogRatio_def, qpskLowCondPDFReal_false, qpskLowCondPDFReal_true]
  simp only [qpskPoint_zero, qpskPoint_one, qpskPoint_two, qpskPoint_three]
  congr 1; rw [← mul_add, mul_div_mul_left _ _ (by positivity),
    add_comm (Real.exp (-‖y - (A : ℂ)‖ ^ 2 / σ ^ 2) + Real.exp (-‖y - (-A : ℂ)‖ ^ 2 / σ ^ 2)),
    add_div, div_self (by positivity)]

/-- Linear-in-`‖y‖` pointwise upper bound on the base-2 log ratio of paired QPSK Gaussian
exponential kernels for $\sigma > 0$. -/
theorem logb_one_add_exp_ratio_le (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℂ)
    (k₁ k₂ m₁ m₂ : Fin 4) :
    Real.logb 2 (1 +
      (Real.exp (-‖y - qpskPoint A m₁‖ ^ 2 / σ ^ 2) +
        Real.exp (-‖y - qpskPoint A m₂‖ ^ 2 / σ ^ 2)) /
      (Real.exp (-‖y - qpskPoint A k₁‖ ^ 2 / σ ^ 2) +
        Real.exp (-‖y - qpskPoint A k₂‖ ^ 2 / σ ^ 2))) ≤
      (Real.log 3 + (4 * |A| * ‖y‖ + 4 * A ^ 2) / σ ^ 2) / Real.log 2 := by
  let M : ℝ := (4 * |A| * ‖y‖ + 4 * A ^ 2) / σ ^ 2
  have hexp_le : ∀ m : Fin 4, Real.exp (-‖y - qpskPoint A m‖ ^ 2 / σ ^ 2) ≤
      Real.exp (-‖y - qpskPoint A k₁‖ ^ 2 / σ ^ 2) * Real.exp M := fun m ↦ by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hdiv := div_le_div_of_nonneg_right (norm_sq_sub_qpskPoint_sub_le A k₁ m y) (sq_nonneg σ)
    linarith [show (-‖y - qpskPoint A m‖ ^ 2 / σ ^ 2) - (-‖y - qpskPoint A k₁‖ ^ 2 / σ ^ 2) =
      (‖y - qpskPoint A k₁‖ ^ 2 - ‖y - qpskPoint A m‖ ^ 2) / σ ^ 2 by ring]
  rw [Real.logb]; refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have hratio : (Real.exp (-‖y - qpskPoint A m₁‖ ^ 2 / σ ^ 2) +
      Real.exp (-‖y - qpskPoint A m₂‖ ^ 2 / σ ^ 2)) /
      (Real.exp (-‖y - qpskPoint A k₁‖ ^ 2 / σ ^ 2) +
        Real.exp (-‖y - qpskPoint A k₂‖ ^ 2 / σ ^ 2)) ≤ 2 * Real.exp M := by
    rw [div_le_iff₀ (by positivity)]
    calc Real.exp (-‖y - qpskPoint A m₁‖ ^ 2 / σ ^ 2) +
          Real.exp (-‖y - qpskPoint A m₂‖ ^ 2 / σ ^ 2)
        ≤ 2 * Real.exp M * Real.exp (-‖y - qpskPoint A k₁‖ ^ 2 / σ ^ 2) := by
          linarith [hexp_le m₁, hexp_le m₂]
      _ ≤ 2 * Real.exp M * (Real.exp (-‖y - qpskPoint A k₁‖ ^ 2 / σ ^ 2) +
          Real.exp (-‖y - qpskPoint A k₂‖ ^ 2 / σ ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity)
  have hlog := Real.log_le_log (by positivity)
    (by linarith [Real.one_le_exp (by positivity : 0 ≤ M)] :
      1 + (Real.exp (-‖y - qpskPoint A m₁‖ ^ 2 / σ ^ 2) +
        Real.exp (-‖y - qpskPoint A m₂‖ ^ 2 / σ ^ 2)) /
      (Real.exp (-‖y - qpskPoint A k₁‖ ^ 2 / σ ^ 2) +
        Real.exp (-‖y - qpskPoint A k₂‖ ^ 2 / σ ^ 2)) ≤ 3 * Real.exp M)
  rwa [Real.log_mul (by norm_num) (Real.exp_ne_zero M), Real.log_exp] at hlog

/-- Integrability of `complexGaussian1DPDFReal q σ y * qpskLowLogRatio A σ d y` over `ℂ` for
$\sigma > 0$. -/
theorem integrable_complexGaussian1DPDFReal_mul_qpskLowLogRatio
    (q : ℂ) (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (d : Bool) :
    Integrable (fun y : ℂ ↦ complexGaussian1DPDFReal q σ y * qpskLowLogRatio A σ d y) := by
  have hbound : Integrable (fun y : ℂ ↦
      (Real.log 3 + (4 * |A| * ‖y‖ + 4 * A ^ 2) / σ ^ 2) / Real.log 2)
      (InformationTheory.complexGaussian1D q (σ ^ 2)) :=
    ((integrable_const (Real.log 3)).add
      ((((integrable_norm_complexGaussian1D_sq q hσ).const_mul (4 * |A|)).add
        (integrable_const _)).div_const (σ ^ 2))).div_const (Real.log 2)
  have hint_cg : Integrable (qpskLowLogRatio A σ d)
      (InformationTheory.complexGaussian1D q (σ ^ 2)) := by
    refine hbound.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    have hnonneg : 0 ≤ qpskLowLogRatio A σ d y := by
      have hpd := qpskLowCondPDFReal_pos A hσ.ne' d y
      rw [qpskLowLogRatio_def]
      refine Real.logb_nonneg one_lt_two ?_; rw [le_div_iff₀ hpd, one_mul]
      cases d <;> linarith [qpskLowCondPDFReal_pos A hσ.ne' false y,
        qpskLowCondPDFReal_pos A hσ.ne' true y]
    rw [Real.norm_of_nonneg hnonneg]
    cases d
    · rw [qpskLowLogRatio_false_eq A hσ.ne' y]; exact logb_one_add_exp_ratio_le A hσ y 0 2 1 3
    · rw [qpskLowLogRatio_true_eq A hσ.ne' y]; exact logb_one_add_exp_ratio_le A hσ y 1 3 0 2
  rw [complexGaussian1D_sq_eq_withDensity q hσ,
    integrable_withDensity_iff (measurable_complexGaussian1DPDF q σ)
      (ae_of_all _ fun _ ↦ by
        rw [complexGaussian1DPDF_def]
        exact ENNReal.ofReal_lt_top)] at hint_cg
  refine hint_cg.congr (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [complexGaussian1DPDF_def, ENNReal.toReal_ofReal (complexGaussian1DPDFReal_nonneg q σ y),
    mul_comm]

/-- Integrability of `qpskLowCondPDFReal A σ vL y * qpskLowLogRatio A σ d y` over `ℂ` for
$\sigma > 0$. -/
theorem integrable_qpskLowCondPDFReal_mul_logRatio
    (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vL d : Bool) :
    Integrable (fun y : ℂ ↦ qpskLowCondPDFReal A σ vL y * qpskLowLogRatio A σ d y) := by
  rw [show (fun y : ℂ ↦ qpskLowCondPDFReal A σ vL y * qpskLowLogRatio A σ d y) =
      fun y : ℂ ↦
        (1 / 2 : ℝ) * (complexGaussian1DPDFReal (qpskMap A vL false) σ y *
          qpskLowLogRatio A σ d y) +
        (1 / 2 : ℝ) * (complexGaussian1DPDFReal (qpskMap A vL true) σ y *
          qpskLowLogRatio A σ d y) by
    ext y; rw [qpskLowCondPDFReal_def]; ring]
  exact ((integrable_complexGaussian1DPDFReal_mul_qpskLowLogRatio _ A hσ d).const_mul _).add
    ((integrable_complexGaussian1DPDFReal_mul_qpskLowLogRatio _ A hσ d).const_mul _)

private lemma exp_neg_norm_sq_affine (W q q' : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Real.exp (-‖(σ : ℂ) * W + q - q'‖ ^ 2 / σ ^ 2) = awgnKernel W ((q' - q) / (σ : ℂ)) := by
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  rw [show (σ : ℂ) * W + q - q' = (σ : ℂ) * (W - (q' - q) / (σ : ℂ)) by field_simp [hσc]; ring,
    norm_mul, Complex.norm_of_nonneg hσ.le, mul_pow,
    show -(σ ^ 2 * ‖W - (q' - q) / (σ : ℂ)‖ ^ 2) / σ ^ 2 = -‖W - (q' - q) / (σ : ℂ)‖ ^ 2 by
      field_simp [hσ.ne'], awgnKernel_def]

/-- Exact equivalence between the planar low-level mutual information
`Papers.arxiv_2105_11272.qpskLowChannelMutualInfo A σ` and the SNR-parameterized formula
`Papers.arxiv_2105_11272.qpskLowMutualInfo (A ^ 2 / σ ^ 2)` for $A > 0$ and $\sigma > 0$. -/
theorem qpskLowChannelMutualInfo_eq {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    qpskLowChannelMutualInfo A σ = qpskLowMutualInfo (A ^ 2 / σ ^ 2) := by
  rw [qpskLowChannelMutualInfo_def,
    show (fun y : ℂ ↦ ∑ d : Bool, qpskLowCondPDFReal A σ d y *
        Real.logb 2 ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
          qpskLowCondPDFReal A σ d y)) =
      fun y : ℂ ↦ qpskLowCondPDFReal A σ false y * qpskLowLogRatio A σ false y +
        qpskLowCondPDFReal A σ true y * qpskLowLogRatio A σ true y by
      ext y; rw [Fintype.sum_bool, add_comm]; rfl,
    integral_add (integrable_qpskLowCondPDFReal_mul_logRatio A hσ false false)
      (integrable_qpskLowCondPDFReal_mul_logRatio A hσ true true),
    show (fun y : ℂ ↦ qpskLowCondPDFReal A σ false y * qpskLowLogRatio A σ false y) = fun y : ℂ ↦
        (1 / 2 : ℝ) * (complexGaussian1DPDFReal (qpskMap A false false) σ y *
          qpskLowLogRatio A σ false y) + (1 / 2 : ℝ) * (complexGaussian1DPDFReal
          (qpskMap A false true) σ y * qpskLowLogRatio A σ false y) by
      ext y; rw [qpskLowCondPDFReal_def]; ring,
    show (fun y : ℂ ↦ qpskLowCondPDFReal A σ true y * qpskLowLogRatio A σ true y) = fun y : ℂ ↦
        (1 / 2 : ℝ) * (complexGaussian1DPDFReal (qpskMap A true false) σ y *
          qpskLowLogRatio A σ true y) + (1 / 2 : ℝ) * (complexGaussian1DPDFReal
          (qpskMap A true true) σ y * qpskLowLogRatio A σ true y) by
      ext y; rw [qpskLowCondPDFReal_def]; ring]
  simp only [qpskMap_def]
  rw [integral_add
      ((integrable_complexGaussian1DPDFReal_mul_qpskLowLogRatio _ A hσ false).const_mul _)
      ((integrable_complexGaussian1DPDFReal_mul_qpskLowLogRatio _ A hσ false).const_mul _),
    integral_add
      ((integrable_complexGaussian1DPDFReal_mul_qpskLowLogRatio _ A hσ true).const_mul _)
      ((integrable_complexGaussian1DPDFReal_mul_qpskLowLogRatio _ A hσ true).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_complexGaussian1DPDFReal_mul_shift _ hσ (measurable_qpskLowLogRatio A σ false),
    integral_complexGaussian1DPDFReal_mul_shift _ hσ (measurable_qpskLowLogRatio A σ false),
    integral_complexGaussian1DPDFReal_mul_shift _ hσ (measurable_qpskLowLogRatio A σ true),
    integral_complexGaussian1DPDFReal_mul_shift _ hσ (measurable_qpskLowLogRatio A σ true)]
  simp_rw [qpskLowLogRatio_false_eq A hσ.ne', qpskLowLogRatio_true_eq A hσ.ne',
    exp_neg_norm_sq_affine _ _ _ hσ, sub_self, zero_div]
  let s : ℝ := Real.sqrt (A ^ 2 / σ ^ 2)
  have hs : s = A / σ := by
    rw [show s = Real.sqrt (A ^ 2 / σ ^ 2) from rfl, Real.sqrt_div (sq_nonneg A),
      Real.sqrt_sq hA.le, Real.sqrt_sq hσ.le]
  have hsub_div : ∀ z₁ z₂ w : ℂ,
      (z₁.re - z₂.re) / σ = w.re → (z₁.im - z₂.im) / σ = w.im → (z₁ - z₂) / (σ : ℂ) = w :=
    fun _ _ _ hre him ↦ by apply Complex.ext <;> simp [div_eq_mul_inv, ← hre, ← him, hσ.ne']
  rw [hsub_div _ _ (-s + Complex.I * s) (by simp [hs]; ring) (by simp [hs]),
    hsub_div _ _ (-s - Complex.I * s) (by simp [hs]; ring) (by simp [hs]; ring),
    hsub_div _ _ (-2 * s) (by simp [hs]; ring) (by simp),
    hsub_div _ _ (s + Complex.I * s) (by simp [hs]) (by simp [hs]),
    hsub_div _ _ (s - Complex.I * s) (by simp [hs]) (by simp [hs]; ring),
    hsub_div _ _ (2 * s) (by simp [hs]; ring) (by simp),
    hsub_div _ _ (s - Complex.I * s) (by simp [hs]) (by simp [hs]; ring),
    hsub_div _ _ (-s - Complex.I * s) (by simp [hs]; ring) (by simp [hs]; ring),
    hsub_div _ _ (-Complex.I * 2 * s) (by simp) (by simp [hs]; ring),
    hsub_div _ _ (s + Complex.I * s) (by simp [hs]) (by simp [hs]),
    hsub_div _ _ (-s + Complex.I * s) (by simp [hs]; ring) (by simp [hs]),
    hsub_div _ _ (Complex.I * 2 * s) (by simp) (by simp [hs]; ring),
    qpskLowMutualInfo_def]; ring

end SNRParameterization

/-! ### Real-Gaussian Reduction and Range Bounds -/

section RealGaussianReduction

private lemma exp_add_exp_neg_div_exp_add_exp_neg (c x y : ℝ) :
    (Real.exp (c + x) + Real.exp (c + -x)) / (Real.exp (c + y) + Real.exp (c + -y)) =
      Real.cosh x / Real.cosh y := by
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, ← mul_add, ← mul_add,
    mul_div_mul_left _ _ (Real.exp_ne_zero c),
    show Real.exp x + Real.exp (-x) = 2 * Real.cosh x by rw [Real.cosh_eq]; ring,
    show Real.exp y + Real.exp (-y) = 2 * Real.cosh y by rw [Real.cosh_eq]; ring,
    mul_div_mul_left _ _ (by norm_num)]

private lemma map_re_im_stdComplexGaussian1D :
    (InformationTheory.complexGaussian1D 0 1).map (fun W : ℂ ↦ (W.re, W.im)) =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  have h := map_re_im_complexGaussian1D_sq 0 zero_le_one
  have hv : (2⁻¹ : ℝ).toNNReal = (1 / 2 : ℝ≥0) := by ext; norm_num
  simpa [hv] using h

private lemma neg_norm_sq_sub_eq (W z : ℂ) (a b k x : ℝ)
    (hre : z.re = a) (him : z.im = b) (h : -((W.re - a) ^ 2 + (W.im - b) ^ 2) = k + x) :
    -‖W - z‖ ^ 2 = k + x := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him]; linarith

private lemma awgnKernel_ratio_eq_cosh (W z₁ z₂ w₁ w₂ : ℂ) (k x y : ℝ)
    (h1 : -‖W - z₁‖ ^ 2 = k + x) (h2 : -‖W - z₂‖ ^ 2 = k + -x)
    (h3 : -‖W - w₁‖ ^ 2 = k + y) (h4 : -‖W - w₂‖ ^ 2 = k + -y) :
    (awgnKernel W z₁ + awgnKernel W z₂) / (awgnKernel W w₁ + awgnKernel W w₂) =
      Real.cosh x / Real.cosh y := by
  simp only [awgnKernel_def, h1, h2, h3, h4]
  exact exp_add_exp_neg_div_exp_add_exp_neg k x y

private lemma map_neg_fst_prod_gaussianReal :
    ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map
        (fun p : ℝ × ℝ ↦ (-p.1, p.2)) =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hneg : μ₀.map Neg.neg = μ₀ := by
    simpa [μ₀] using gaussianReal_map_neg (μ := 0) (v := (1 / 2 : ℝ≥0))
  rw [show (fun p : ℝ × ℝ ↦ (-p.1, p.2)) ⁻¹' (s ×ˢ t) = ((- ·) ⁻¹' s) ×ˢ t from rfl,
    Measure.prod_prod, ← Measure.map_apply measurable_neg hs, hneg]

private lemma map_neg_re_stdComplexGaussian1D :
    (InformationTheory.complexGaussian1D 0 1).map (fun W : ℂ ↦ (-W.re, W.im)) =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  rw [show (fun W : ℂ ↦ (-W.re, W.im)) =
      (fun p : ℝ × ℝ ↦ (-p.1, p.2)) ∘ (fun W : ℂ ↦ (W.re, W.im)) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_re_im_stdComplexGaussian1D,
    map_neg_fst_prod_gaussianReal]

private lemma map_swap_stdComplexGaussian1D :
    (InformationTheory.complexGaussian1D 0 1).map (fun W : ℂ ↦ (W.im, W.re)) =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  rw [show (fun W : ℂ ↦ (W.im, W.re)) = Prod.swap ∘ (fun W : ℂ ↦ (W.re, W.im)) from rfl,
    ← Measure.map_map measurable_swap (by fun_prop), map_re_im_stdComplexGaussian1D,
    Measure.prod_swap]

private lemma map_neg_im_swap_stdComplexGaussian1D :
    (InformationTheory.complexGaussian1D 0 1).map (fun W : ℂ ↦ (-W.im, W.re)) =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  rw [show (fun W : ℂ ↦ (-W.im, W.re)) =
      (fun p : ℝ × ℝ ↦ (-p.1, p.2)) ∘ (fun W : ℂ ↦ (W.im, W.re)) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_swap_stdComplexGaussian1D,
    map_neg_fst_prod_gaussianReal]

private lemma integral_awgnKernel_eq_realGaussian (s γ : ℝ) (f : ℂ → ℝ × ℝ) (hf : Measurable f)
    (hmap : (InformationTheory.complexGaussian1D 0 1).map f =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)))
    (z₁ z₂ w₁ w₂ : ℂ)
    (hratio : ∀ W : ℂ, (awgnKernel W z₁ + awgnKernel W z₂) /
        (awgnKernel W w₁ + awgnKernel W w₂) =
        Real.cosh (2 * s * (f W).2) / Real.cosh (2 * s * (f W).1 + 2 * γ)) :
    (∫ W : ℂ, Real.logb 2 (1 + (awgnKernel W z₁ + awgnKernel W z₂) /
        (awgnKernel W w₁ + awgnKernel W w₂)) ∂InformationTheory.complexGaussian1D 0 1) =
      ∫ p : ℝ × ℝ, Real.logb 2 (1 + Real.cosh (2 * s * p.2) /
          Real.cosh (2 * s * p.1 + 2 * γ))
        ∂((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) := by
  simp_rw [hratio]; rw [← hmap]
  have hm : Measurable (fun p : ℝ × ℝ ↦
      Real.logb 2 (1 + Real.cosh (2 * s * p.2) / Real.cosh (2 * s * p.1 + 2 * γ))) :=
    (Measurable.log (measurable_const.add ((Real.continuous_cosh.comp (by fun_prop)).measurable.div
      (Real.continuous_cosh.comp (by fun_prop)).measurable))).div_const _
  exact (integral_map hf.aemeasurable hm.aestronglyMeasurable).symm

/-- Real-Gaussian product reduction of `Papers.arxiv_2105_11272.qpskLowMutualInfo γ` for
$\gamma \ge 0$: each of the four complex Gaussian expectations reduces by reflection and coordinate
swap to the same real bivariate Gaussian expectation over
$(U, V) \sim \mathcal{N}(0, 1/2) \otimes \mathcal{N}(0, 1/2)$. -/
theorem qpskLowMutualInfo_eq_realGaussian {γ : ℝ} (hγ : 0 ≤ γ) :
    qpskLowMutualInfo γ =
      1 - ∫ p : ℝ × ℝ,
        Real.logb 2
          (1 + Real.cosh (2 * Real.sqrt γ * p.2) / Real.cosh (2 * Real.sqrt γ * p.1 + 2 * γ))
        ∂((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) := by
  let s : ℝ := Real.sqrt γ
  have hs2 : s ^ 2 = γ := Real.sq_sqrt hγ
  have hI1 := integral_awgnKernel_eq_realGaussian s γ (fun W : ℂ ↦ (W.re, W.im)) (by fun_prop)
    map_re_im_stdComplexGaussian1D (-s + Complex.I * s) (-s - Complex.I * s) 0 (-2 * s)
    fun W ↦ awgnKernel_ratio_eq_cosh W _ _ _ _
      (-(W.re ^ 2 + W.im ^ 2 + 2 * s ^ 2) - 2 * s * W.re) (2 * s * W.im) (2 * s * W.re + 2 * γ)
      (neg_norm_sq_sub_eq W _ (-s) s _ _ (by simp) (by simp) (by ring))
      (neg_norm_sq_sub_eq W _ (-s) (-s) _ _ (by simp) (by simp) (by ring))
      (neg_norm_sq_sub_eq W _ 0 0 _ _ (by simp) (by simp) (by rw [← hs2]; ring))
      (neg_norm_sq_sub_eq W _ (-2 * s) 0 _ _ (by simp) (by simp) (by rw [← hs2]; ring))
  have hI2 := integral_awgnKernel_eq_realGaussian s γ (fun W : ℂ ↦ (-W.re, W.im)) (by fun_prop)
    map_neg_re_stdComplexGaussian1D (s + Complex.I * s) (s - Complex.I * s) (2 * s) 0
    fun W ↦ (Real.cosh_neg (2 * s * (-W.re) + 2 * γ) ▸
      awgnKernel_ratio_eq_cosh W _ _ _ _
        (-(W.re ^ 2 + W.im ^ 2 + 2 * s ^ 2) + 2 * s * W.re) (2 * s * W.im)
        (-(2 * s * (-W.re) + 2 * γ))
        (neg_norm_sq_sub_eq W _ s s _ _ (by simp) (by simp) (by ring))
        (neg_norm_sq_sub_eq W _ s (-s) _ _ (by simp) (by simp) (by ring))
        (neg_norm_sq_sub_eq W _ (2 * s) 0 _ _ (by simp) (by simp) (by rw [← hs2]; ring))
        (neg_norm_sq_sub_eq W _ 0 0 _ _ (by simp) (by simp) (by rw [← hs2]; ring)))
  have hI3 := integral_awgnKernel_eq_realGaussian s γ (fun W : ℂ ↦ (W.im, W.re)) (by fun_prop)
    map_swap_stdComplexGaussian1D (s - Complex.I * s) (-s - Complex.I * s) 0 (-Complex.I * 2 * s)
    fun W ↦ awgnKernel_ratio_eq_cosh W _ _ _ _
      (-(W.re ^ 2 + W.im ^ 2 + 2 * s ^ 2) - 2 * s * W.im) (2 * s * W.re) (2 * s * W.im + 2 * γ)
      (neg_norm_sq_sub_eq W _ s (-s) _ _ (by simp) (by simp) (by ring))
      (neg_norm_sq_sub_eq W _ (-s) (-s) _ _ (by simp) (by simp) (by ring))
      (neg_norm_sq_sub_eq W _ 0 0 _ _ (by simp) (by simp) (by rw [← hs2]; ring))
      (neg_norm_sq_sub_eq W _ 0 (-2 * s) _ _ (by simp) (by simp) (by rw [← hs2]; ring))
  have hI4 := integral_awgnKernel_eq_realGaussian s γ (fun W : ℂ ↦ (-W.im, W.re)) (by fun_prop)
    map_neg_im_swap_stdComplexGaussian1D (s + Complex.I * s) (-s + Complex.I * s)
    (Complex.I * 2 * s) 0 fun W ↦ (Real.cosh_neg (2 * s * (-W.im) + 2 * γ) ▸
      awgnKernel_ratio_eq_cosh W _ _ _ _
        (-(W.re ^ 2 + W.im ^ 2 + 2 * s ^ 2) + 2 * s * W.im) (2 * s * W.re)
        (-(2 * s * (-W.im) + 2 * γ))
        (neg_norm_sq_sub_eq W _ s s _ _ (by simp) (by simp) (by ring))
        (neg_norm_sq_sub_eq W _ (-s) s _ _ (by simp) (by simp) (by ring))
        (neg_norm_sq_sub_eq W _ 0 (2 * s) _ _ (by simp) (by simp) (by rw [← hs2]; ring))
        (neg_norm_sq_sub_eq W _ 0 0 _ _ (by simp) (by simp) (by rw [← hs2]; ring)))
  rw [qpskLowMutualInfo_def]
  change 1 - (1 / 4 : ℝ) * _ - (1 / 4 : ℝ) * _ - (1 / 4 : ℝ) * _ - (1 / 4 : ℝ) * _ = _
  rw [hI1, hI2, hI3, hI4]; ring

/-- At zero SNR ($\gamma = 0$), the low-level QPSK mutual information vanishes:
$\mathcal{I}^L(0) = 0$. -/
@[simp]
theorem qpskLowMutualInfo_zero : qpskLowMutualInfo 0 = 0 := by
  rw [qpskLowMutualInfo_eq_realGaussian le_rfl]
  simp only [Real.sqrt_zero, mul_zero, zero_mul, add_zero, Real.cosh_zero, div_self one_ne_zero]
  norm_num

/-- Nonnegativity of `Papers.arxiv_2105_11272.qpskLowMutualInfo γ` for all $\gamma \ge 0$. -/
theorem qpskLowMutualInfo_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ qpskLowMutualInfo γ := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp
  · have hγ_eq : (Real.sqrt γ) ^ 2 / (1 : ℝ) ^ 2 = γ := by
      rw [Real.sq_sqrt hγ_pos.le, one_pow, div_one]
    rw [← hγ_eq, ← qpskLowChannelMutualInfo_eq (Real.sqrt_pos.mpr hγ_pos) zero_lt_one,
      qpskLowChannelMutualInfo_eq_channelMutualInfo (Real.sqrt γ) zero_lt_one]
    exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le

/-- Upper bound `Papers.arxiv_2105_11272.qpskLowMutualInfo γ ≤ 1` (1 bit per binary channel use)
for all $\gamma \ge 0$. -/
theorem qpskLowMutualInfo_le_one {γ : ℝ} (hγ : 0 ≤ γ) : qpskLowMutualInfo γ ≤ 1 := by
  rw [qpskLowMutualInfo_eq_realGaussian hγ]
  have hint : 0 ≤ ∫ p : ℝ × ℝ, Real.logb 2
      (1 + Real.cosh (2 * Real.sqrt γ * p.2) / Real.cosh (2 * Real.sqrt γ * p.1 + 2 * γ))
      ∂((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) := by
    refine integral_nonneg fun p ↦ Real.logb_nonneg one_lt_two ?_
    have hpos : 0 < Real.cosh (2 * Real.sqrt γ * p.2) /
        Real.cosh (2 * Real.sqrt γ * p.1 + 2 * γ) :=
      div_pos (Real.cosh_pos _) (Real.cosh_pos _)
    linarith
  linarith

end RealGaussianReduction

/-! ### Compiled Counterexamples for Complex-Square Kernel -/

section ComplexSquareCounterexamples

/-- Literal un-normed complex-square kernel $f(W, a) = \exp(-(W - a)^2)$. -/
@[expose] def complexSquareKernel (W a : ℂ) : ℂ := Complex.exp (-(W - a) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.complexSquareKernel`. -/
theorem complexSquareKernel_def (W a : ℂ) :
    complexSquareKernel W a = Complex.exp (-(W - a) ^ 2) := rfl

/-- Witness showing that the un-normed complex-square kernel produces a vanishing denominator
$f(W, 0) + f(W, -2) = 0$ at $W = -1 + j \pi / 4$. -/
theorem complexSquareKernel_denom_eq_zero :
    let W : ℂ := -1 + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I
    complexSquareKernel W 0 + complexSquareKernel W (-2) = 0 := by
  intro W; rw [complexSquareKernel_def, complexSquareKernel_def]
  have hexp : -(W - 0) ^ 2 = -(W - (-2)) ^ 2 + Real.pi * Complex.I := by
    dsimp [W]; push_cast; ring_nf
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- Witness showing that the un-normed complex-square kernel attains modulus strictly greater than
$1$, namely $\|f(j, 0)\| = e > 1$, unlike a squared-modulus Gaussian kernel. -/
theorem complexSquareKernel_norm_gt_one : 1 < ‖complexSquareKernel Complex.I 0‖ := by
  rw [complexSquareKernel_def]
  have hexp : -(Complex.I - 0) ^ 2 = ((1 : ℝ) : ℂ) := by simp
  rw [hexp, ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos 1).le]
  exact Real.one_lt_exp_iff.mpr zero_lt_one

/-- Non-integrability of the un-normed complex-square kernel $W \mapsto \exp(-W^2)$ under the
standard circularly symmetric complex Gaussian measure `InformationTheory.complexGaussian1D 0 1`. -/
theorem not_integrable_complexSquareKernel :
    ¬ Integrable (fun W : ℂ ↦ complexSquareKernel W 0)
      (InformationTheory.complexGaussian1D 0 1) := by
  intro hint
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-p.1 ^ 2) * Real.exp (p.2 ^ 2)
  have hnorm : (fun W : ℂ ↦ ‖complexSquareKernel W 0‖) = g ∘ (fun W : ℂ ↦ (W.re, W.im)) := by
    funext W
    rw [Function.comp_apply, complexSquareKernel_def, sub_zero, Complex.norm_exp]
    have hre : (-W ^ 2).re = -W.re ^ 2 + W.im ^ 2 := by
      simp [sq]
      ring
    rw [hre, Real.exp_add]
  have hmeas_g : Measurable g := by fun_prop
  have hprod : Integrable g (μ₀.prod μ₀) := by
    rw [← map_re_im_stdComplexGaussian1D,
      integrable_map_measure hmeas_g.aestronglyMeasurable (by fun_prop)]
    simpa only [hnorm] using hint.norm
  have hfin : ∫⁻ p : ℝ × ℝ, ‖g p‖ₑ ∂(μ₀.prod μ₀) < ⊤ := hprod.hasFiniteIntegral
  have h_enorm : ∀ p : ℝ × ℝ,
      ‖g p‖ₑ = ENNReal.ofReal (Real.exp (-p.1 ^ 2)) * ENNReal.ofReal (Real.exp (p.2 ^ 2)) := by
    intro p
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [h_enorm] at hfin
  have h_meas_prod :
      Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.exp (-p.1 ^ 2)) * ENNReal.ofReal (Real.exp (p.2 ^ 2))) := by
    fun_prop
  rw [lintegral_prod _ h_meas_prod.aemeasurable] at hfin
  have h_inner : ∀ u : ℝ,
      ∫⁻ v : ℝ, ENNReal.ofReal (Real.exp (-u ^ 2)) * ENNReal.ofReal (Real.exp (v ^ 2)) ∂μ₀ =
        ENNReal.ofReal (Real.exp (-u ^ 2)) *
          ∫⁻ v : ℝ, ENNReal.ofReal (Real.exp (v ^ 2)) ∂μ₀ :=
    fun u ↦ lintegral_const_mul _ (by fun_prop)
  simp_rw [h_inner] at hfin
  rw [lintegral_mul_const _ (by fun_prop)] at hfin
  have hv_top : ∫⁻ v : ℝ, ENNReal.ofReal (Real.exp (v ^ 2)) ∂μ₀ = ⊤ := by
    have hv_ne : (1 / 2 : ℝ≥0) ≠ 0 := by positivity
    rw [show μ₀ = volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0)) from
        gaussianReal_of_var_ne_zero 0 hv_ne,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _) (by fun_prop)]
    have hconst : ∀ v : ℝ,
        (gaussianPDF 0 (1 / 2 : ℝ≥0) * fun v : ℝ ↦ ENNReal.ofReal (Real.exp (v ^ 2))) v =
          ENNReal.ofReal (Real.sqrt Real.pi)⁻¹ := by
      intro v
      simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def, sub_zero]
      have h2v : (2 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) = 1 := by norm_num
      have h2piv : (2 : ℝ) * Real.pi * ((1 / 2 : ℝ≥0) : ℝ) = Real.pi := by push_cast; ring
      rw [h2v, h2piv, div_one, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, mul_one]
    simp_rw [hconst]
    rw [lintegral_const, Real.volume_univ,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
  have hu_ne : (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-u ^ 2)) ∂μ₀) ≠ 0 := by
    intro h0
    have hae : ∀ᵐ u ∂μ₀, ENNReal.ofReal (Real.exp (-u ^ 2)) = 0 :=
      (lintegral_eq_zero_iff (by fun_prop)).mp h0
    obtain ⟨u, hu⟩ := hae.exists
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hu
  rw [hv_top, ENNReal.mul_top hu_ne] at hfin
  exact lt_irrefl ⊤ hfin

end ComplexSquareCounterexamples

end Papers.arxiv_2105_11272
