module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xinyue Pei, Yingyang Chen, Miaowen Wen, Hua Yu, Erdal Panayirci, H. Vincent Poor,
"Next-Generation Multiple Access Based on NOMA with Power Level Modulation",
arXiv:2107.12668 (v1), https://arxiv.org/abs/2107.12668.
Original paper copyright (c) 2021 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12668.ConditionalEntropy

/-!
# Achievable Rate and Mutual Information Analysis for PS-NOMA

This module formalizes the finite-alphabet achievable rate and mutual information (MI) analysis
for downlink power-selection non-orthogonal multiple access (PS-NOMA) from X. Pei, Y. Chen,
M. Wen, H. Yu, E. Panayirci, and H. V. Poor, *"Next-Generation Multiple Access Based on NOMA with
Power Level Modulation"*, `arXiv:2107.12668v1`, Section III-A (Equations (13)–(14) and (20)–(25)),
under standard Lean axioms. (See `Papers.arxiv_2107_12668.RateBounds` for Gibbs nonnegativity,
`TauCeti.boltzmannEntropy` bridges, saturation bounds, high-SNR limits, and zero-channel
baselines.)

Building on the conditional complex AWGN and Gaussian-mixture output densities and Lebesgue
differential entropies in `Papers.arxiv_2107_12668.ConditionalEntropy`, we define the mutual
information functionals $\mathrm{I}(s_B; y \mid \mathrm{PL})$, $\mathrm{I}(\mathrm{PL}; y)$, and
$\mathrm{I}(s_B, \mathrm{PL}; y)$ genuinely as differences of Lebesgue differential entropies,
prove the mutual information chain rule
$\mathrm{I}(s_B, \mathrm{PL}; y) = \mathrm{I}(s_B; y \mid \mathrm{PL}) + \mathrm{I}(\mathrm{PL}; y)$
(Equations (13) and (22)), and derive the closed-form complex Gaussian expectation expressions of
Equations (20)–(24) under `InformationTheory.complexGaussian1D 0 N0` at both $U_B$ ($h = h_B$) and
$U_A$ ($h = h_A$). For the near user $U_A$ after successive interference cancellation (SIC) of $s_B$
and power-level detection, we construct the post-SIC conditional AWGN and uniform mixture densities
on the normalized $M_A$-PAM constellation (`InformationTheory.pamPoint`), prove their unit Lebesgue
normalization, define $\mathrm{I}(s_A; y_A \mid \mathrm{PL})$ as the post-SIC conditional
differential entropy difference, derive the corrected closed-form expectation of Equation (25), and
formalize and disprove the literal un-negated numerator exponent printed in Equation (25).

## Main declarations

* `Papers.arxiv_2107_12668.miSymbolBGivenPL`,
  `Papers.arxiv_2107_12668.miPL`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_eq_add`:
  the mutual information functionals $\mathrm{I}(s_B; y \mid \mathrm{PL}) =
  \mathrm{H}(y \mid \mathrm{PL}) - \mathrm{H}(y \mid s_B, \mathrm{PL})$,
  $\mathrm{I}(\mathrm{PL}; y) = \mathrm{H}(y) - \mathrm{H}(y \mid \mathrm{PL})$, and
  $\mathrm{I}(s_B, \mathrm{PL}; y) = \mathrm{H}(y) - \mathrm{H}(y \mid s_B, \mathrm{PL})$, together
  with the chain rule $\mathrm{I}(s_B, \mathrm{PL}; y) = \mathrm{I}(s_B; y \mid \mathrm{PL}) +
  \mathrm{I}(\mathrm{PL}; y)$.
* `Papers.arxiv_2107_12668.integrable_logb_one_le_div_exp`,
  `Papers.arxiv_2107_12668.integrable_logb_expKernelSumAB_div_expKernelSumA`,
  `Papers.arxiv_2107_12668.integrable_logb_expKernelSumAB_div_expKernelSumABL`,
  `Papers.arxiv_2107_12668.integrable_logb_expKernelSumABL_div_expKernelSumA`,
  `Papers.arxiv_2107_12668.miSymbolBGivenPL_eq`,
  `Papers.arxiv_2107_12668.miPL_eq`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_pointwise_eq`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_eq`,
  `Papers.arxiv_2107_12668.integral_sampleCondDiffEntropyLiteral_eq_neg_miSymbolBGivenPL`:
  Bochner integrability of all log-kernel-ratio integrands over
  `InformationTheory.complexGaussian1D 0 N0` and closed-form Gaussian expectation theorems for
  $\mathrm{I}(s_B; y \mid \mathrm{PL})$, $\mathrm{I}(\mathrm{PL}; y)$, and
  $\mathrm{I}(s_B, \mathrm{PL}; y)$.
* `Papers.arxiv_2107_12668.sicAwgnConditionalPDF`,
  `Papers.arxiv_2107_12668.sicCondLevelPDF`,
  `Papers.arxiv_2107_12668.sicCondDiffEntropyGivenLevel`,
  `Papers.arxiv_2107_12668.sicCondDiffEntropyLevel`,
  `Papers.arxiv_2107_12668.sicCondDiffEntropyGivenSymbolLevel`,
  `Papers.arxiv_2107_12668.sicCondDiffEntropySymbolLevel`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPL`,
  `Papers.arxiv_2107_12668.expKernelSumSicA`,
  `Papers.arxiv_2107_12668.integrable_logb_sicAwgnConditionalPDF_shifted`,
  `Papers.arxiv_2107_12668.integrable_logb_sicCondLevelPDF_shifted`,
  `Papers.arxiv_2107_12668.integrable_logb_expKernelSumSicA_div`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPL_eq`:
  post-SIC complex AWGN and mixture densities on `InformationTheory.pamPoint` (with unit Lebesgue
  integrals `integral_sicAwgnConditionalPDF` and `integral_sicCondLevelPDF`), post-SIC conditional
  differential entropies, the genuine differential-entropy definition of
  $\mathrm{I}(s_A; y_A \mid \mathrm{PL})$, and its closed-form Gaussian expectation identity.
* `Papers.arxiv_2107_12668.expKernelSumSicALiteral`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPLLiteral`,
  `Papers.arxiv_2107_12668.cast_le_expKernelSumSicALiteral_div`,
  `Papers.arxiv_2107_12668.cast_lt_expKernelSumSicALiteral_div`,
  `Papers.arxiv_2107_12668.pointwiseRateSicALiteral_nonpos`,
  `Papers.arxiv_2107_12668.pointwiseRateSicALiteral_neg`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPLLiteral_neg`:
  formalization and disproof of the un-negated numerator exponent printed in Equation (25).

## Source correspondence

* Section III-A, Equations (13)–(14) (`xypei_noma_sm_jsac.tex`, lines 315–323):
  `Papers.arxiv_2107_12668.miSymbolBGivenPL`,
  `Papers.arxiv_2107_12668.miSymbolBGivenPL_def`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_def`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_eq_add`.
* Section III-A, Equations (17)–(18) sign-reversal expectation (`xypei_noma_sm_jsac.tex`,
  lines 333–340):
  `Papers.arxiv_2107_12668.integral_sampleCondDiffEntropyLiteral_eq_neg_miSymbolBGivenPL`.
* Section III-A, Equations (20)–(24) (`xypei_noma_sm_jsac.tex`, lines 344–371):
  `Papers.arxiv_2107_12668.miPL`,
  `Papers.arxiv_2107_12668.miPL_def`,
  `Papers.arxiv_2107_12668.integrable_logb_expKernelSumAB_div_expKernelSumA`,
  `Papers.arxiv_2107_12668.integrable_logb_expKernelSumAB_div_expKernelSumABL`,
  `Papers.arxiv_2107_12668.integrable_logb_expKernelSumABL_div_expKernelSumA`,
  `Papers.arxiv_2107_12668.miSymbolBGivenPL_eq`,
  `Papers.arxiv_2107_12668.miPL_eq`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_pointwise_eq`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_eq`.
* Section III-A, Equation (25) (`\label{ISA_YA_PL}`, `xypei_noma_sm_jsac.tex`, lines 371–375):
  `Papers.arxiv_2107_12668.sicAwgnConditionalPDF`,
  `Papers.arxiv_2107_12668.sicCondLevelPDF`,
  `Papers.arxiv_2107_12668.sicCondDiffEntropyGivenLevel`,
  `Papers.arxiv_2107_12668.sicCondDiffEntropyLevel`,
  `Papers.arxiv_2107_12668.sicCondDiffEntropyGivenSymbolLevel`,
  `Papers.arxiv_2107_12668.sicCondDiffEntropySymbolLevel`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPL`,
  `Papers.arxiv_2107_12668.expKernelSumSicA`,
  `Papers.arxiv_2107_12668.integrable_logb_expKernelSumSicA_div`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPL_eq`,
  `Papers.arxiv_2107_12668.expKernelSumSicALiteral`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPLLiteral`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPLLiteral_neg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_12668

open MeasureTheory ProbabilityTheory Complex Filter Topology TauCeti InformationTheory
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal

/-! ### Mutual Information Definitions and Chain Rule -/

/-- The conditional mutual information
$\mathrm{I}(s_B; y \mid \mathrm{PL}) = \mathrm{H}(y \mid \mathrm{PL}) -
\mathrm{H}(y \mid s_B, \mathrm{PL})$ between the far-user PAM symbol $s_B$ and received baseband
signal $y = h s_C + n$ given the active power level $\mathrm{PL}$. -/
def miSymbolBGivenPL {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) : ℝ :=
  condDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0 -
    condDiffEntropySymbolLevel (M_A := M_A) (M_B := M_B) pA h N0

/-- Evaluation formula for `miSymbolBGivenPL` as a conditional differential entropy difference. -/
theorem miSymbolBGivenPL_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) :
    miSymbolBGivenPL (M_A := M_A) (M_B := M_B) pA h N0 =
      condDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0 -
        condDiffEntropySymbolLevel (M_A := M_A) (M_B := M_B) pA h N0 := (rfl)

/-- The mutual information $\mathrm{I}(\mathrm{PL}; y) = \mathrm{H}(y) -
\mathrm{H}(y \mid \mathrm{PL})$ between the active power level $\mathrm{PL}$ and received baseband
signal $y = h s_C + n$. -/
def miPL {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) : ℝ :=
  marginalDiffEntropy (M_A := M_A) (M_B := M_B) pA h N0 -
    condDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0

/-- Evaluation formula for `miPL` as the difference between marginal and level-conditioned
differential entropies. -/
theorem miPL_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) :
    miPL (M_A := M_A) (M_B := M_B) pA h N0 =
      marginalDiffEntropy (M_A := M_A) (M_B := M_B) pA h N0 -
        condDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0 := (rfl)

/-- The joint mutual information $\mathrm{I}(s_B, \mathrm{PL}; y) = \mathrm{H}(y) -
\mathrm{H}(y \mid s_B, \mathrm{PL})$ between the pair $(s_B, \mathrm{PL})$ and received baseband
signal $y = h s_C + n$. -/
def miJointSymbolBPL {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) : ℝ :=
  marginalDiffEntropy (M_A := M_A) (M_B := M_B) pA h N0 -
    condDiffEntropySymbolLevel (M_A := M_A) (M_B := M_B) pA h N0

/-- Evaluation formula for `miJointSymbolBPL` as the difference between marginal and
jointly conditioned differential entropies. -/
theorem miJointSymbolBPL_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) :
    miJointSymbolBPL (M_A := M_A) (M_B := M_B) pA h N0 =
      marginalDiffEntropy (M_A := M_A) (M_B := M_B) pA h N0 -
        condDiffEntropySymbolLevel (M_A := M_A) (M_B := M_B) pA h N0 := (rfl)

/-- Mutual information chain rule $\mathrm{I}(s_B, \mathrm{PL}; y) =
\mathrm{I}(s_B; y \mid \mathrm{PL}) + \mathrm{I}(\mathrm{PL}; y)$ proved by cancellation of the
intermediate conditional differential entropy $\mathrm{H}(y \mid \mathrm{PL})$. -/
theorem miJointSymbolBPL_eq_add {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) :
    miJointSymbolBPL (M_A := M_A) (M_B := M_B) pA h N0 =
      miSymbolBGivenPL (M_A := M_A) (M_B := M_B) pA h N0 +
        miPL (M_A := M_A) (M_B := M_B) pA h N0 := by
  rw [miJointSymbolBPL_def, miSymbolBGivenPL_def, miPL_def]
  ring

/-! ### Closed-Form Gaussian Expectation Theorems for Pre-SIC Mutual Informations -/

private lemma integrable_logb_div_of_bounds {f g : ℂ → ℝ} (N0 : ℝ)
    (hf : Continuous f) (hg : Continuous g) (hpos : ∀ n, 0 < f n / g n) (hg0 : ∀ n, g n ≠ 0)
    (C₁ C₂ : ℝ) (hbound : ∀ n, |Real.logb 2 (f n / g n)| ≤ C₁ + C₂ * ‖n‖ ^ 2) :
    Integrable (fun n ↦ Real.logb 2 (f n / g n)) (complexGaussian1D 0 N0) := by
  have hcont : Continuous (fun n ↦ Real.logb 2 (f n / g n)) := by
    simp only [Real.logb]
    exact (Real.continuousOn_log.comp_continuous (hf.div hg hg0)
      (fun n ↦ (hpos n).ne')).div_const _
  have hint : Integrable (fun n : ℂ ↦ C₁ + C₂ * ‖n‖ ^ 2) (complexGaussian1D 0 N0) :=
    (integrable_const C₁).add ((integrable_norm_sq_complexGaussian1D 0 N0).const_mul C₂)
  exact hint.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun n ↦ by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg ((abs_nonneg _).trans (hbound n))]
    exact hbound n)

/-- Bochner integrability under $\mathcal{N}_c(0, N_0)$ of $\log_2(f / g)$ whenever $f, g$ are
continuous, $f \le M$, $g(n) \ge \exp(-|n|^2 / N_0)$, and $f / g \ge 1$. -/
theorem integrable_logb_one_le_div_exp {f g : ℂ → ℝ} {N0 M : ℝ}
    (hM : 0 < M) (hf : Continuous f) (hg : Continuous g)
    (hf_le : ∀ n, f n ≤ M) (hg_lb : ∀ n, Real.exp (-‖n‖ ^ 2 / N0) ≤ g n)
    (hr_lb : ∀ n, 1 ≤ f n / g n) :
    Integrable (fun n ↦ Real.logb 2 (f n / g n)) (complexGaussian1D 0 N0) := by
  have hg_pos (n : ℂ) : 0 < g n := lt_of_lt_of_le (Real.exp_pos _) (hg_lb n)
  refine integrable_logb_div_of_bounds N0 hf hg (fun n ↦ lt_of_lt_of_le zero_lt_one (hr_lb n))
    (fun n ↦ (hg_pos n).ne') (Real.logb 2 M) ((N0 * Real.log 2)⁻¹) (fun n ↦ ?_)
  rw [abs_of_nonneg (Real.logb_nonneg one_lt_two (hr_lb n))]
  have hdiv := div_le_div₀ hM.le (hf_le n) (Real.exp_pos _) (hg_lb n)
  have hr_le : f n / g n ≤ M * Real.exp (‖n‖ ^ 2 / N0) := by
    simpa [div_eq_mul_inv, ← Real.exp_neg, neg_div] using hdiv
  have h1 := Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le zero_lt_one (hr_lb n)) hr_le
  have hexp : Real.logb 2 (Real.exp (‖n‖ ^ 2 / N0)) = (‖n‖ ^ 2 / N0) / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  rw [Real.logb_mul hM.ne' (Real.exp_ne_zero _), hexp] at h1
  linarith [show (‖n‖ ^ 2 / N0) / Real.log 2 = (N0 * Real.log 2)⁻¹ * ‖n‖ ^ 2 by ring]

/-- For $N_0 > 0$, the log-kernel-ratio integrand
$n \mapsto \log_2(\mathrm{expKernelSumAB}(n) / \mathrm{expKernelSumA}(n))$ is Bochner integrable
under $\mathcal{N}_c(0, N_0)$ for any channel gain $h$. -/
theorem integrable_logb_expKernelSumAB_div_expKernelSumA {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Integrable
      (fun n ↦ Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n))
      (complexGaussian1D 0 N0) :=
  integrable_logb_one_le_div_exp
    (mul_pos (Nat.cast_pos.mpr kA.pos) (Nat.cast_pos.mpr kB.pos))
    (continuous_expKernelSumAB pA h N0 kA kB l) (continuous_expKernelSumA pA h N0 kA kB l)
    (expKernelSumAB_le_cast pA h hN0.le kA kB l)
    (exp_neg_norm_sq_le_expKernelSumA pA h N0 kA kB l)
    (one_le_expKernelSumAB_div_expKernelSumA pA h N0 kA kB l)

/-- For $N_0 > 0$, the log-kernel-ratio integrand
$n \mapsto \log_2(\mathrm{expKernelSumAB}(n) / \mathrm{expKernelSumABL}(n))$ is Bochner integrable
under $\mathcal{N}_c(0, N_0)$ for any channel gain $h$. -/
theorem integrable_logb_expKernelSumAB_div_expKernelSumABL {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Integrable
      (fun n ↦ Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n))
      (complexGaussian1D 0 N0) := by
  refine integrable_logb_div_of_bounds N0
    (continuous_expKernelSumAB pA h N0 kA kB l) (continuous_expKernelSumABL pA h N0 kA kB l)
    (expKernelSumAB_div_expKernelSumABL_pos pA h N0 kA kB l)
    (fun n ↦ (expKernelSumABL_pos pA h N0 kA kB l n).ne')
    (Real.logb 2 ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))) ((N0 * Real.log 2)⁻¹) (fun n ↦ ?_)
  have hr_pos := expKernelSumAB_div_expKernelSumABL_pos pA h N0 kA kB l n
  rw [abs_of_nonpos (Real.logb_nonpos one_lt_two hr_pos.le
    (expKernelSumAB_div_expKernelSumABL_le_one pA h N0 kA kB l n))]
  have hABL_le := expKernelSumABL_le_cast pA h hN0.le kA kB l n
  have hAB_lb : Real.exp (-‖n‖ ^ 2 / N0) ≤ expKernelSumAB pA h N0 kA kB l n :=
    (exp_neg_norm_sq_le_expKernelSumA pA h N0 kA kB l n).trans
      (expKernelSumA_le_expKernelSumAB pA h N0 kA kB l n)
  have hr_lb := div_le_div₀ (expKernelSumAB_pos pA h N0 kA kB l n).le hAB_lb
    (expKernelSumABL_pos pA h N0 kA kB l n) hABL_le
  have hMABN : (M_A : ℝ) * (M_B : ℝ) * (N : ℝ) ≠ 0 :=
    (lt_of_lt_of_le (expKernelSumABL_pos pA h N0 kA kB l n) hABL_le).ne'
  have h1 := Real.logb_le_logb_of_le one_lt_two
    (div_pos (Real.exp_pos _) (lt_of_lt_of_le (expKernelSumABL_pos pA h N0 kA kB l n) hABL_le))
    hr_lb
  have hexp : Real.logb 2 (Real.exp (-‖n‖ ^ 2 / N0)) = (-‖n‖ ^ 2 / N0) / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  rw [Real.logb_div (Real.exp_ne_zero _) hMABN, hexp] at h1
  linarith [show (-‖n‖ ^ 2 / N0) / Real.log 2 = -((N0 * Real.log 2)⁻¹ * ‖n‖ ^ 2) by ring]

/-- For $N_0 > 0$, the joint log-kernel-ratio integrand
$n \mapsto \log_2(\mathrm{expKernelSumABL}(n) / \mathrm{expKernelSumA}(n))$ is Bochner integrable
under $\mathcal{N}_c(0, N_0)$. -/
theorem integrable_logb_expKernelSumABL_div_expKernelSumA {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Integrable
      (fun n ↦ Real.logb 2 (expKernelSumABL pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n))
      (complexGaussian1D 0 N0) := by
  have hpt :
      (fun n ↦ Real.logb 2 (expKernelSumABL pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n)) =
        fun n ↦ Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n) -
          Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n) := by
    funext n
    rw [Real.logb_div (expKernelSumABL_pos pA h N0 kA kB l n).ne'
        (expKernelSumA_pos pA h N0 kA kB l n).ne',
      Real.logb_div (expKernelSumAB_pos pA h N0 kA kB l n).ne'
        (expKernelSumA_pos pA h N0 kA kB l n).ne',
      Real.logb_div (expKernelSumAB_pos pA h N0 kA kB l n).ne'
        (expKernelSumABL_pos pA h N0 kA kB l n).ne']
    ring
  rw [hpt]
  exact (integrable_logb_expKernelSumAB_div_expKernelSumA pA h hN0 kA kB l).sub
    (integrable_logb_expKernelSumAB_div_expKernelSumABL pA h hN0 kA kB l)

/-- Closed-form complex Gaussian expectation formula for the conditional mutual information
$\mathrm{I}(s_B; y \mid \mathrm{PL})$ when $M_A > 0$, $M_B > 0$, $N > 0$, and $N_0 > 0$. -/
theorem miSymbolBGivenPL_eq {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) :
    miSymbolBGivenPL (M_A := M_A) (M_B := M_B) pA h N0 =
      Real.logb 2 (M_B : ℝ) -
        ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
          ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
            ∫ n, Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n)
              ∂complexGaussian1D 0 N0 := by
  rw [miSymbolBGivenPL_def, condDiffEntropyLevel_eq_integral_sample pA h hN0,
    condDiffEntropySymbolLevel_eq_integral_sample pA h hN0,
    ← integral_sub (integrable_sampleCondDiffEntropyLevel pA h hN0)
      (integrable_sampleCondDiffEntropySymbolLevel pA h hN0)]
  simp_rw [sampleCondDiffEntropyLevel_sub_symbolLevel pA h hMA hMB hN hN0]
  have hint (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :=
    integrable_logb_expKernelSumAB_div_expKernelSumA pA h hN0 kA kB l
  have hsum :
      Integrable (fun n ↦ ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
        ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
          Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n))
        (complexGaussian1D 0 N0) :=
    (integrable_finsetSum Finset.univ fun kA _ ↦ integrable_finsetSum Finset.univ fun kB _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint kA kB l).const_mul _
  rw [integral_sub (integrable_const _) hsum, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_finsetSum Finset.univ fun kA _ ↦
      integrable_finsetSum Finset.univ fun kB _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hint kA kB l]
  simp_rw [integral_finsetSum Finset.univ fun kB _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint _ kB l,
    integral_finsetSum Finset.univ fun l _ ↦ hint _ _ l]

/-- Closed-form complex Gaussian expectation formula for the power-level mutual information
$\mathrm{I}(\mathrm{PL}; y)$ when $M_A > 0$, $M_B > 0$, $N > 0$, and $N_0 > 0$. -/
theorem miPL_eq {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) :
    miPL (M_A := M_A) (M_B := M_B) pA h N0 =
      Real.logb 2 (N : ℝ) +
        ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
          ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
            ∫ n, Real.logb 2
              (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n)
              ∂complexGaussian1D 0 N0 := by
  rw [miPL_def, marginalDiffEntropy_eq_integral_sample pA h hN0,
    condDiffEntropyLevel_eq_integral_sample pA h hN0,
    ← integral_sub (integrable_sampleMarginalDiffEntropy pA h hN0)
      (integrable_sampleCondDiffEntropyLevel pA h hN0)]
  simp_rw [sampleMarginalDiffEntropy_sub_level pA h hMA hMB hN hN0]
  have hint (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :=
    integrable_logb_expKernelSumAB_div_expKernelSumABL pA h hN0 kA kB l
  have hsum :
      Integrable (fun a ↦ ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
        ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
          Real.logb 2 (expKernelSumAB pA h N0 kA kB l a / expKernelSumABL pA h N0 kA kB l a))
        (complexGaussian1D 0 N0) :=
    (integrable_finsetSum Finset.univ fun kA _ ↦ integrable_finsetSum Finset.univ fun kB _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint kA kB l).const_mul _
  rw [integral_add (integrable_const _) hsum, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_finsetSum Finset.univ fun kA _ ↦
      integrable_finsetSum Finset.univ fun kB _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hint kA kB l]
  simp_rw [integral_finsetSum Finset.univ fun kB _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint _ kB l,
    integral_finsetSum Finset.univ fun l _ ↦ hint _ _ l]

/-- Pointwise chain-rule log-cancellation identity: for every $(k_A, k_B, l)$ and noise sample $n$,
the intermediate double sum `expKernelSumAB` cancels between the pointwise integrands of
$\mathrm{I}(s_B; y \mid \mathrm{PL})$ and $\mathrm{I}(\mathrm{PL}; y)$, leaving
$\log_2(N M_B) - \log_2(\mathrm{expKernelSumABL} / \mathrm{expKernelSumA})$. -/
theorem miJointSymbolBPL_pointwise_eq {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    (Real.logb 2 (M_B : ℝ) -
        Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n)) +
      (Real.logb 2 (N : ℝ) +
        Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n)) =
      Real.logb 2 ((N : ℝ) * (M_B : ℝ)) -
        Real.logb 2 (expKernelSumABL pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n) := by
  have hMB0 : (M_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr kB.pos.ne'
  have hN0' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.pos.ne'
  rw [Real.logb_mul hN0' hMB0,
    Real.logb_div (expKernelSumAB_pos pA h N0 kA kB l n).ne'
      (expKernelSumA_pos pA h N0 kA kB l n).ne',
    Real.logb_div (expKernelSumAB_pos pA h N0 kA kB l n).ne'
      (expKernelSumABL_pos pA h N0 kA kB l n).ne',
    Real.logb_div (expKernelSumABL_pos pA h N0 kA kB l n).ne'
      (expKernelSumA_pos pA h N0 kA kB l n).ne']
  ring

/-- Closed-form complex Gaussian expectation formula for the joint mutual information
$\mathrm{I}(s_B, \mathrm{PL}; y)$ when $M_A > 0$, $M_B > 0$, $N > 0$, and $N_0 > 0$, cancelling
`expKernelSumAB` between $\mathrm{I}(s_B; y \mid \mathrm{PL})$ and $\mathrm{I}(\mathrm{PL}; y)$. -/
theorem miJointSymbolBPL_eq {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) :
    miJointSymbolBPL (M_A := M_A) (M_B := M_B) pA h N0 =
      Real.logb 2 ((N : ℝ) * (M_B : ℝ)) -
        ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
          ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
            ∫ n, Real.logb 2 (expKernelSumABL pA h N0 kA kB l n /
              expKernelSumA pA h N0 kA kB l n) ∂complexGaussian1D 0 N0 := by
  have hint (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
      (∫ n, Real.logb 2 (expKernelSumABL pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n)
          ∂complexGaussian1D 0 N0) =
        (∫ n, Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n)
            ∂complexGaussian1D 0 N0) -
          (∫ n, Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n)
            ∂complexGaussian1D 0 N0) := by
    have hpt (n : ℂ) :
        Real.logb 2 (expKernelSumABL pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n) =
          Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n) -
            Real.logb 2
              (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n) := by
      have hsub := miJointSymbolBPL_pointwise_eq pA h N0 kA kB l n
      rw [Real.logb_mul (Nat.cast_ne_zero.mpr hN.ne') (Nat.cast_ne_zero.mpr hMB.ne')] at hsub
      linarith
    simp_rw [hpt]
    exact integral_sub (integrable_logb_expKernelSumAB_div_expKernelSumA pA h hN0 kA kB l)
      (integrable_logb_expKernelSumAB_div_expKernelSumABL pA h hN0 kA kB l)
  rw [miJointSymbolBPL_eq_add, miSymbolBGivenPL_eq pA h hMA hMB hN hN0,
    miPL_eq pA h hMA hMB hN hN0,
    Real.logb_mul (Nat.cast_ne_zero.mpr hN.ne') (Nat.cast_ne_zero.mpr hMB.ne')]
  simp_rw [hint, Finset.sum_sub_distrib]
  ring

/-- For $N_0 > 0$, integrating the un-negated sample conditional entropy difference
`sampleCondDiffEntropyLevelLiteral - sampleCondDiffEntropySymbolLevelLiteral` against
$\mathcal{N}_c(0, N_0)$ produces $-\mathrm{I}(s_B; y \mid \mathrm{PL})$. -/
theorem integral_sampleCondDiffEntropyLiteral_eq_neg_miSymbolBGivenPL {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) :
    (∫ n, (sampleCondDiffEntropyLevelLiteral (M_A := M_A) (M_B := M_B) pA h N0 n -
        sampleCondDiffEntropySymbolLevelLiteral (M_A := M_A) (M_B := M_B) pA h N0 n)
        ∂complexGaussian1D 0 N0) =
      -miSymbolBGivenPL (M_A := M_A) (M_B := M_B) pA h N0 := by
  simp_rw [sampleCondDiffEntropyLevelLiteral_sub_symbolLevelLiteral pA h N0]
  rw [integral_neg, integral_sub (integrable_sampleCondDiffEntropyLevel pA h hN0)
    (integrable_sampleCondDiffEntropySymbolLevel pA h hN0),
    ← condDiffEntropyLevel_eq_integral_sample pA h hN0,
    ← condDiffEntropySymbolLevel_eq_integral_sample pA h hN0, miSymbolBGivenPL_def]

/-! ### Post-SIC Densities, Differential Entropies, and Near-User Achievable Rate -/

/-- The post-SIC conditional complex AWGN probability density function
$p_{\mathrm{SIC}}(y \mid s_A = \mathcal{S}_A(i_A), \mathrm{PL} = l) =
(\pi N_0)^{-1} \exp(-|y - h_A \alpha_A(l) \mathcal{S}_A(i_A)|^2 / N_0)$ at near user $U_A$ after
subtracting the far-user signal component. -/
def sicAwgnConditionalPDF {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (iA : Fin M_A) (l : Fin N) (y : ℂ) : ℝ :=
  (Real.pi * N0)⁻¹ * Real.exp (-‖y - hA * alphaA pA l * (pamPoint M_A iA : ℂ)‖ ^ 2 / N0)

/-- Evaluation formula for `sicAwgnConditionalPDF`. -/
theorem sicAwgnConditionalPDF_def {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (iA : Fin M_A) (l : Fin N) (y : ℂ) :
    sicAwgnConditionalPDF pA hA N0 iA l y =
      (Real.pi * N0)⁻¹ *
        Real.exp (-‖y - hA * alphaA pA l * (pamPoint M_A iA : ℂ)‖ ^ 2 / N0) := (rfl)

/-- Continuity of `sicAwgnConditionalPDF` on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_sicAwgnConditionalPDF {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (iA : Fin M_A) (l : Fin N) :
    Continuous (sicAwgnConditionalPDF pA hA N0 iA l) := by
  unfold sicAwgnConditionalPDF; fun_prop

/-- For $N_0 > 0$, `sicAwgnConditionalPDF` is strictly positive everywhere on $\mathbb{C}$. -/
theorem sicAwgnConditionalPDF_pos {N M_A : ℕ} {pA : Fin N → ℝ} {hA : ℂ} {N0 : ℝ}
    (hN0 : 0 < N0) (iA : Fin M_A) (l : Fin N) (y : ℂ) :
    0 < sicAwgnConditionalPDF pA hA N0 iA l y := by
  rw [sicAwgnConditionalPDF_def]; have := Real.pi_pos; positivity

/-- For $N_0 > 0$, `sicAwgnConditionalPDF` is Lebesgue integrable over $\mathbb{C}$. -/
theorem integrable_sicAwgnConditionalPDF {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (iA : Fin M_A) (l : Fin N) :
    Integrable (sicAwgnConditionalPDF pA hA N0 iA l) (volume : Measure ℂ) := by
  change Integrable (fun y ↦ sicAwgnConditionalPDF pA hA N0 iA l y) (volume : Measure ℂ)
  simp_rw [sicAwgnConditionalPDF_def]
  have hint := (integrable_complexGaussianDensity_mul_iff
    (hA * alphaA pA l * (pamPoint M_A iA : ℂ)) hN0 (fun _ ↦ (1 : ℝ))).mpr (integrable_const 1)
  simpa only [mul_one] using hint

/-- For $N_0 > 0$, `sicAwgnConditionalPDF` integrates to $1$ over $\mathbb{C}$. -/
@[simp]
theorem integral_sicAwgnConditionalPDF {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (iA : Fin M_A) (l : Fin N) :
    (∫ y : ℂ, sicAwgnConditionalPDF pA hA N0 iA l y) = 1 := by
  have h1 := integral_complexGaussianDensity_mul
    (hA * alphaA pA l * (pamPoint M_A iA : ℂ)) hN0 (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
  simpa only [sicAwgnConditionalPDF_def] using h1

/-- The uniform post-SIC Gaussian-mixture density $p_{\mathrm{SIC}}(y \mid \mathrm{PL} = l) =
\frac{1}{M_A} \sum_{i_A=0}^{M_A-1} p_{\mathrm{SIC}}(y \mid s_A = \mathcal{S}_A(i_A),
\mathrm{PL} = l)$ conditioned on power level $l$. -/
def sicCondLevelPDF {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (l : Fin N) (y : ℂ) : ℝ :=
  (M_A : ℝ)⁻¹ * ∑ iA : Fin M_A, sicAwgnConditionalPDF pA hA N0 iA l y

/-- Evaluation formula for `sicCondLevelPDF`. -/
theorem sicCondLevelPDF_def {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (l : Fin N) (y : ℂ) :
    sicCondLevelPDF (M_A := M_A) pA hA N0 l y =
      (M_A : ℝ)⁻¹ * ∑ iA : Fin M_A, sicAwgnConditionalPDF pA hA N0 iA l y := (rfl)

/-- Continuity of `sicCondLevelPDF` on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_sicCondLevelPDF {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ) (l : Fin N) :
    Continuous (sicCondLevelPDF (M_A := M_A) pA hA N0 l) := by
  unfold sicCondLevelPDF; fun_prop

/-- For $M_A > 0$ and $N_0 > 0$, `sicCondLevelPDF` is strictly positive everywhere on
$\mathbb{C}$. -/
theorem sicCondLevelPDF_pos {N M_A : ℕ} {pA : Fin N → ℝ} {hA : ℂ} {N0 : ℝ}
    (hMA : 0 < M_A) (hN0 : 0 < N0) (l : Fin N) (y : ℂ) :
    0 < sicCondLevelPDF (M_A := M_A) pA hA N0 l y := by
  rw [sicCondLevelPDF_def]
  have : Nonempty (Fin M_A) := Fin.pos_iff_nonempty.mp hMA
  have hsum : 0 < ∑ iA : Fin M_A, sicAwgnConditionalPDF pA hA N0 iA l y :=
    Finset.sum_pos (fun iA _ ↦ sicAwgnConditionalPDF_pos hN0 iA l y) Finset.univ_nonempty
  have hMA' : (0 : ℝ) < (M_A : ℝ) := Nat.cast_pos.mpr hMA
  positivity

/-- For $N_0 > 0$, `sicCondLevelPDF` is Lebesgue integrable over $\mathbb{C}$. -/
theorem integrable_sicCondLevelPDF {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (l : Fin N) :
    Integrable (sicCondLevelPDF (M_A := M_A) pA hA N0 l) (volume : Measure ℂ) := by
  change Integrable (fun y ↦ (M_A : ℝ)⁻¹ * ∑ iA : Fin M_A, sicAwgnConditionalPDF pA hA N0 iA l y) _
  exact (integrable_finsetSum Finset.univ fun iA _ ↦
    integrable_sicAwgnConditionalPDF pA hA hN0 iA l).const_mul _

/-- For $M_A > 0$ and $N_0 > 0$, `sicCondLevelPDF` integrates to $1$ over $\mathbb{C}$. -/
theorem integral_sicCondLevelPDF {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hN0 : 0 < N0) (l : Fin N) :
    (∫ y : ℂ, sicCondLevelPDF (M_A := M_A) pA hA N0 l y) = 1 := by
  simp_rw [sicCondLevelPDF_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun iA _ ↦
    integrable_sicAwgnConditionalPDF pA hA hN0 iA l]
  simp only [integral_sicAwgnConditionalPDF pA hA hN0, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hMA.ne')

/-- The post-SIC conditional differential entropy
$\mathrm{H}_{\mathrm{SIC}}(y_A \mid \mathrm{PL} = l) = -\int_{\mathbb{C}}
p_{\mathrm{SIC}}(y \mid \mathrm{PL} = l) \log_2 p_{\mathrm{SIC}}(y \mid \mathrm{PL} = l)\,dy$
for a fixed power level $l \in \mathrm{Fin}\,N$. -/
def sicCondDiffEntropyGivenLevel {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (l : Fin N) : ℝ :=
  -∫ y : ℂ, sicCondLevelPDF (M_A := M_A) pA hA N0 l y *
    Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y)

/-- Evaluation formula for `sicCondDiffEntropyGivenLevel`. -/
theorem sicCondDiffEntropyGivenLevel_def {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (l : Fin N) :
    sicCondDiffEntropyGivenLevel (M_A := M_A) pA hA N0 l =
      -∫ y : ℂ, sicCondLevelPDF (M_A := M_A) pA hA N0 l y *
        Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y) := (rfl)

/-- The post-SIC conditional differential entropy
$\mathrm{H}_{\mathrm{SIC}}(y_A \mid \mathrm{PL}) = \frac{1}{N} \sum_{l=0}^{N-1}
\mathrm{H}_{\mathrm{SIC}}(y_A \mid \mathrm{PL} = l)$ averaged uniformly over all power levels. -/
def sicCondDiffEntropyLevel {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ l : Fin N, sicCondDiffEntropyGivenLevel (M_A := M_A) pA hA N0 l

/-- Evaluation formula for `sicCondDiffEntropyLevel`. -/
theorem sicCondDiffEntropyLevel_def {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ) :
    sicCondDiffEntropyLevel (M_A := M_A) pA hA N0 =
      (N : ℝ)⁻¹ * ∑ l : Fin N, sicCondDiffEntropyGivenLevel (M_A := M_A) pA hA N0 l := (rfl)

/-- The post-SIC conditional differential entropy
$\mathrm{H}_{\mathrm{SIC}}(y_A \mid s_A = \mathcal{S}_A(k_A), \mathrm{PL} = l)$ of the complex
AWGN channel output given both the near-user PAM symbol and the active power level. -/
def sicCondDiffEntropyGivenSymbolLevel {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) : ℝ :=
  -∫ y : ℂ, sicAwgnConditionalPDF pA hA N0 kA l y *
    Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l y)

/-- Evaluation formula for `sicCondDiffEntropyGivenSymbolLevel`. -/
theorem sicCondDiffEntropyGivenSymbolLevel_def {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) :
    sicCondDiffEntropyGivenSymbolLevel pA hA N0 kA l =
      -∫ y : ℂ, sicAwgnConditionalPDF pA hA N0 kA l y *
        Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l y) := (rfl)

/-- The post-SIC conditional differential entropy
$\mathrm{H}_{\mathrm{SIC}}(y_A \mid s_A, \mathrm{PL}) = \frac{1}{N M_A} \sum_{k_A=0}^{M_A-1}
\sum_{l=0}^{N-1} \mathrm{H}_{\mathrm{SIC}}(y_A \mid s_A = \mathcal{S}_A(k_A), \mathrm{PL} = l)$
averaged uniformly over the near-user PAM constellation and power levels. -/
def sicCondDiffEntropySymbolLevel {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ) : ℝ :=
  ((N : ℝ) * (M_A : ℝ))⁻¹ *
    ∑ kA : Fin M_A, ∑ l : Fin N, sicCondDiffEntropyGivenSymbolLevel pA hA N0 kA l

/-- Evaluation formula for `sicCondDiffEntropySymbolLevel`. -/
theorem sicCondDiffEntropySymbolLevel_def {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ) :
    sicCondDiffEntropySymbolLevel (M_A := M_A) pA hA N0 =
      ((N : ℝ) * (M_A : ℝ))⁻¹ *
        ∑ kA : Fin M_A, ∑ l : Fin N, sicCondDiffEntropyGivenSymbolLevel pA hA N0 kA l := (rfl)

/-- The near-user post-SIC achievable rate
$\mathrm{I}(s_A; y_A \mid \mathrm{PL}) = \mathrm{H}_{\mathrm{SIC}}(y_A \mid \mathrm{PL}) -
\mathrm{H}_{\mathrm{SIC}}(y_A \mid s_A, \mathrm{PL})$ defined as the difference of post-SIC
Lebesgue conditional differential entropies. -/
def miSymbolAGivenPL {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ) : ℝ :=
  sicCondDiffEntropyLevel (M_A := M_A) pA hA N0 -
    sicCondDiffEntropySymbolLevel (M_A := M_A) pA hA N0

/-- Evaluation formula for `miSymbolAGivenPL` as a post-SIC differential entropy difference. -/
theorem miSymbolAGivenPL_def {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ) :
    miSymbolAGivenPL (M_A := M_A) pA hA N0 =
      sicCondDiffEntropyLevel (M_A := M_A) pA hA N0 -
        sicCondDiffEntropySymbolLevel (M_A := M_A) pA hA N0 := (rfl)

/-- The post-SIC unnormalized Gaussian-mixture kernel
$\sum_{i_A=0}^{M_A-1}
\exp(-|h_A \alpha_A(l)(\mathcal{S}_A(k_A) - \mathcal{S}_A(i_A)) + n_A|^2 / N_0)$
for near user $U_A$ decoding $s_A$ after removing $s_B$ and conditioning on $\mathrm{PL} = l$. -/
def expKernelSumSicA {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) (nA : ℂ) : ℝ :=
  ∑ iA : Fin M_A,
    Real.exp (-‖hA * alphaA pA l * ((pamPoint M_A kA : ℂ) - (pamPoint M_A iA : ℂ)) +
      nA‖ ^ 2 / N0)

/-- Evaluation formula for `expKernelSumSicA`. -/
theorem expKernelSumSicA_def {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    expKernelSumSicA pA hA N0 kA l nA =
      ∑ iA : Fin M_A,
        Real.exp (-‖hA * alphaA pA l * ((pamPoint M_A kA : ℂ) - (pamPoint M_A iA : ℂ)) +
          nA‖ ^ 2 / N0) := (rfl)

/-- The self-term $i_A = k_A$ bounds `expKernelSumSicA` below by $\exp(-|n_A|^2 / N_0)$. -/
theorem exp_neg_norm_sq_le_expKernelSumSicA {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    Real.exp (-‖nA‖ ^ 2 / N0) ≤ expKernelSumSicA pA hA N0 kA l nA := by
  rw [expKernelSumSicA_def]
  simpa using Finset.single_le_sum
    (f := fun iA : Fin M_A ↦ Real.exp
      (-‖hA * alphaA pA l * ((pamPoint M_A kA : ℂ) - (pamPoint M_A iA : ℂ)) + nA‖ ^ 2 / N0))
    (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ kA)

/-- The post-SIC kernel `expKernelSumSicA` is strictly positive for all parameters. -/
theorem expKernelSumSicA_pos {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    0 < expKernelSumSicA pA hA N0 kA l nA :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_norm_sq_le_expKernelSumSicA pA hA N0 kA l nA)

/-- The post-SIC kernel ratio `expKernelSumSicA / exp(-‖nA‖^2 / N0)` is at least $1$. -/
theorem one_le_expKernelSumSicA_div {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    1 ≤ expKernelSumSicA pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0) :=
  (one_le_div (Real.exp_pos _)).mpr (exp_neg_norm_sq_le_expKernelSumSicA pA hA N0 kA l nA)

private lemma expKernelSumSicA_le_cast {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hN0 : 0 ≤ N0) (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    expKernelSumSicA pA hA N0 kA l nA ≤ (M_A : ℝ) := by
  rw [expKernelSumSicA_def]
  exact (Finset.sum_le_sum fun _ _ ↦ Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hN0)).trans_eq (by simp)

/-- For $N_0 > 0$, the post-SIC log-kernel-ratio integrand
$n_A \mapsto \log_2(\mathrm{expKernelSumSicA}(n_A) / \exp(-|n_A|^2 / N_0))$ is Bochner integrable
under $\mathcal{N}_c(0, N_0)$ for any channel gain $h_A$. -/
theorem integrable_logb_expKernelSumSicA_div {N M_A : ℕ}
    (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (kA : Fin M_A) (l : Fin N) :
    Integrable
      (fun nA ↦ Real.logb 2 (expKernelSumSicA pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0)))
      (complexGaussian1D 0 N0) :=
  integrable_logb_one_le_div_exp (Nat.cast_pos.mpr kA.pos)
    (by unfold expKernelSumSicA; fun_prop) (by fun_prop)
    (expKernelSumSicA_le_cast pA hA hN0.le kA l)
    (fun _ ↦ le_rfl) (one_le_expKernelSumSicA_div pA hA N0 kA l)

private lemma sicCondLevelPDF_shifted_eq {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    sicCondLevelPDF (M_A := M_A) pA hA N0 l
        (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA) =
      (M_A : ℝ)⁻¹ * (Real.pi * N0)⁻¹ * expKernelSumSicA pA hA N0 kA l nA := by
  rw [sicCondLevelPDF_def, expKernelSumSicA_def]
  have hsub (iA : Fin M_A) :
      (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA) -
          hA * alphaA pA l * (pamPoint M_A iA : ℂ) =
        hA * alphaA pA l * ((pamPoint M_A kA : ℂ) - (pamPoint M_A iA : ℂ)) + nA := by ring
  simp only [sicAwgnConditionalPDF_def, hsub, ← Finset.mul_sum]
  ring

private lemma sicAwgnConditionalPDF_shifted_eq {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    sicAwgnConditionalPDF pA hA N0 kA l
        (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA) =
      (Real.pi * N0)⁻¹ * Real.exp (-‖nA‖ ^ 2 / N0) := by
  rw [sicAwgnConditionalPDF_def, add_sub_cancel_left]

/-- For $N_0 > 0$, the shifted post-SIC AWGN log-density is Bochner integrable under
$\mathcal{N}_c(0, N_0)$. -/
theorem integrable_logb_sicAwgnConditionalPDF_shifted {N M_A : ℕ}
    (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (kA : Fin M_A) (l : Fin N) :
    Integrable (fun nA : ℂ ↦ Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l
      (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA)))
      (complexGaussian1D 0 N0) := by
  have hpi := Real.pi_pos
  have heq : (fun nA : ℂ ↦ Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l
        (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA))) =
      fun nA : ℂ ↦ Real.logb 2 (Real.pi * N0)⁻¹ - (N0 * Real.log 2)⁻¹ * ‖nA‖ ^ 2 := by
    funext nA
    rw [sicAwgnConditionalPDF_shifted_eq,
      Real.logb_mul (inv_ne_zero (mul_ne_zero Real.pi_ne_zero hN0.ne')) (Real.exp_ne_zero _),
      Real.logb, Real.logb, Real.log_exp]
    ring
  rw [heq]
  exact (integrable_const _).sub ((integrable_norm_sq_complexGaussian1D 0 N0).const_mul _)

/-- For $N_0 > 0$, the shifted post-SIC conditional mixture log-density is Bochner integrable under
$\mathcal{N}_c(0, N_0)$. -/
theorem integrable_logb_sicCondLevelPDF_shifted {N M_A : ℕ}
    (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (kA : Fin M_A) (l : Fin N) :
    Integrable (fun nA : ℂ ↦ Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l
      (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA)))
      (complexGaussian1D 0 N0) := by
  have hMA0 : (M_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr kA.pos.ne'
  have hpiN0 : (Real.pi * N0)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero Real.pi_ne_zero hN0.ne')
  have heq : (fun nA : ℂ ↦ Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l
        (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA))) =
      fun nA : ℂ ↦
        (Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l
            (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA)) -
          Real.logb 2 (M_A : ℝ)) +
          Real.logb 2 (expKernelSumSicA pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0)) := by
    funext nA
    rw [sicCondLevelPDF_shifted_eq, sicAwgnConditionalPDF_shifted_eq,
      Real.logb_mul (mul_ne_zero (inv_ne_zero hMA0) hpiN0)
        (expKernelSumSicA_pos pA hA N0 kA l nA).ne',
      Real.logb_mul (inv_ne_zero hMA0) hpiN0, Real.logb_inv,
      Real.logb_mul hpiN0 (Real.exp_ne_zero _),
      Real.logb_div (expKernelSumSicA_pos pA hA N0 kA l nA).ne' (Real.exp_ne_zero _)]
    ring
  rw [heq]
  exact ((integrable_logb_sicAwgnConditionalPDF_shifted pA hA hN0 kA l).sub
    (integrable_const _)).add (integrable_logb_expKernelSumSicA_div pA hA hN0 kA l)

private lemma integral_sicCondLevelPDF_mul_logb {N M_A : ℕ}
    (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (l : Fin N) :
    (∫ y : ℂ, sicCondLevelPDF (M_A := M_A) pA hA N0 l y *
        Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y)) =
      (M_A : ℝ)⁻¹ * ∑ kA : Fin M_A,
        ∫ nA, Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l
            (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA))
          ∂complexGaussian1D 0 N0 := by
  have heq (y : ℂ) : sicCondLevelPDF (M_A := M_A) pA hA N0 l y *
        Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y) =
      (M_A : ℝ)⁻¹ * ∑ kA : Fin M_A, sicAwgnConditionalPDF pA hA N0 kA l y *
        Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y) := by
    rw [sicCondLevelPDF_def, mul_assoc, Finset.sum_mul]
  have hint (kA : Fin M_A) :
      Integrable (fun y : ℂ ↦ sicAwgnConditionalPDF pA hA N0 kA l y *
        Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y)) (volume : Measure ℂ) := by
    simp_rw [sicAwgnConditionalPDF_def]
    exact (integrable_complexGaussianDensity_mul_iff
      (hA * alphaA pA l * (pamPoint M_A kA : ℂ)) hN0 _).mpr
      (integrable_logb_sicCondLevelPDF_shifted pA hA hN0 kA l)
  simp_rw [heq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun kA _ ↦ hint kA]
  simp_rw [sicAwgnConditionalPDF_def, integral_complexGaussianDensity_mul _ hN0]

/-- Closed-form complex Gaussian expectation formula for the near-user post-SIC achievable rate
$\mathrm{I}(s_A; y_A \mid \mathrm{PL})$ when $M_A > 0$, $N > 0$, and $N_0 > 0$, derived from the
Lebesgue conditional differential entropy difference `sicCondDiffEntropyLevel -
sicCondDiffEntropySymbolLevel`. -/
theorem miSymbolAGivenPL_eq {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hN : 0 < N) (hN0 : 0 < N0) :
    miSymbolAGivenPL (M_A := M_A) pA hA N0 =
      Real.logb 2 (M_A : ℝ) -
        ((M_A : ℝ) * (N : ℝ))⁻¹ *
          ∑ kA : Fin M_A, ∑ l : Fin N,
            ∫ nA, Real.logb 2 (expKernelSumSicA pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0))
              ∂complexGaussian1D 0 N0 := by
  have hsym (kA : Fin M_A) (l : Fin N) :
      sicCondDiffEntropyGivenSymbolLevel pA hA N0 kA l =
        -∫ nA, Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l
            (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA))
          ∂complexGaussian1D 0 N0 := by
    rw [sicCondDiffEntropyGivenSymbolLevel_def]
    simp_rw [sicAwgnConditionalPDF_def]
    rw [integral_complexGaussianDensity_mul (hA * alphaA pA l * (pamPoint M_A kA : ℂ)) hN0
      (fun y ↦ Real.logb 2 ((Real.pi * N0)⁻¹ *
        Real.exp (-‖y - hA * alphaA pA l * (pamPoint M_A kA : ℂ)‖ ^ 2 / N0)))]
  have hlev (l : Fin N) :
      sicCondDiffEntropyGivenLevel (M_A := M_A) pA hA N0 l =
        -(M_A : ℝ)⁻¹ * ∑ kA : Fin M_A,
          ∫ nA, Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l
              (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA))
            ∂complexGaussian1D 0 N0 := by
    rw [sicCondDiffEntropyGivenLevel_def, integral_sicCondLevelPDF_mul_logb pA hA hN0 l, neg_mul]
  have hdiff_int (kA : Fin M_A) (l : Fin N) :
      (∫ nA, Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l
          (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA))
          ∂complexGaussian1D 0 N0) -
        (∫ nA, Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l
          (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA))
          ∂complexGaussian1D 0 N0) =
        Real.logb 2 (M_A : ℝ) -
          ∫ nA, Real.logb 2 (expKernelSumSicA pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0))
            ∂complexGaussian1D 0 N0 := by
    rw [← integral_sub (integrable_logb_sicAwgnConditionalPDF_shifted pA hA hN0 kA l)
      (integrable_logb_sicCondLevelPDF_shifted pA hA hN0 kA l)]
    have hMA0 : (M_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr kA.pos.ne'
    have hpiN0 : (Real.pi * N0)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero Real.pi_ne_zero hN0.ne')
    have hpt (nA : ℂ) :
        Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l
            (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA)) -
          Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l
            (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA)) =
          Real.logb 2 (M_A : ℝ) -
            Real.logb 2 (expKernelSumSicA pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0)) := by
      rw [sicCondLevelPDF_shifted_eq, sicAwgnConditionalPDF_shifted_eq,
        Real.logb_mul (mul_ne_zero (inv_ne_zero hMA0) hpiN0)
          (expKernelSumSicA_pos pA hA N0 kA l nA).ne',
        Real.logb_mul (inv_ne_zero hMA0) hpiN0, Real.logb_inv,
        Real.logb_mul hpiN0 (Real.exp_ne_zero _),
        Real.logb_div (expKernelSumSicA_pos pA hA N0 kA l nA).ne' (Real.exp_ne_zero _)]
      ring
    simp_rw [hpt]
    rw [integral_sub (integrable_const _) (integrable_logb_expKernelSumSicA_div pA hA hN0 kA l),
      integral_const, probReal_univ, one_smul]
  rw [miSymbolAGivenPL_def, sicCondDiffEntropyLevel_def, sicCondDiffEntropySymbolLevel_def]
  simp_rw [hlev, hsym, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hcomb :
      (N : ℝ)⁻¹ * (-(M_A : ℝ)⁻¹ * ∑ kA : Fin M_A, ∑ l : Fin N,
          ∫ nA, Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l
              (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA))
            ∂complexGaussian1D 0 N0) -
        ((N : ℝ) * (M_A : ℝ))⁻¹ * ∑ kA : Fin M_A, ∑ l : Fin N,
          -∫ nA, Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l
              (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA))
            ∂complexGaussian1D 0 N0 =
      ((M_A : ℝ) * (N : ℝ))⁻¹ * ∑ kA : Fin M_A, ∑ l : Fin N,
        ((∫ nA, Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l
            (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA))
            ∂complexGaussian1D 0 N0) -
          (∫ nA, Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l
            (hA * alphaA pA l * (pamPoint M_A kA : ℂ) + nA))
            ∂complexGaussian1D 0 N0)) := by
    simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_inv_rev]
    ring
  rw [hcomb]
  simp_rw [hdiff_int, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hMA0 : (M_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMA.ne'
  have hN0' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hMA0, hN0']

/-! ### Un-Negated Post-SIC Exponent Formalization and Disproof -/

/-- The un-negated numerator sum
$\sum_{i_A=0}^{M_A-1}
\exp(+|h_A \alpha_A(l)(\mathcal{S}_A(k_A) - \mathcal{S}_A(i_A)) + n_A|^2 / N_0)$
with positive sign inside the exponential argument. -/
def expKernelSumSicALiteral {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) (nA : ℂ) : ℝ :=
  ∑ iA : Fin M_A,
    Real.exp (‖hA * alphaA pA l * ((pamPoint M_A kA : ℂ) - (pamPoint M_A iA : ℂ)) +
      nA‖ ^ 2 / N0)

/-- Evaluation formula for `expKernelSumSicALiteral`. -/
theorem expKernelSumSicALiteral_def {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    expKernelSumSicALiteral pA hA N0 kA l nA =
      ∑ iA : Fin M_A,
        Real.exp (‖hA * alphaA pA l * ((pamPoint M_A kA : ℂ) - (pamPoint M_A iA : ℂ)) +
          nA‖ ^ 2 / N0) := (rfl)

/-- The post-SIC expectation functional formed with the un-negated numerator sum
`expKernelSumSicALiteral`. -/
def miSymbolAGivenPLLiteral {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ) : ℝ :=
  Real.logb 2 (M_A : ℝ) -
    ((M_A : ℝ) * (N : ℝ))⁻¹ *
      ∑ kA : Fin M_A, ∑ l : Fin N,
        ∫ nA, Real.logb 2 (expKernelSumSicALiteral pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0))
          ∂complexGaussian1D 0 N0

/-- Evaluation formula for `miSymbolAGivenPLLiteral`. -/
theorem miSymbolAGivenPLLiteral_def {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) (N0 : ℝ) :
    miSymbolAGivenPLLiteral (M_A := M_A) pA hA N0 =
      Real.logb 2 (M_A : ℝ) -
        ((M_A : ℝ) * (N : ℝ))⁻¹ *
          ∑ kA : Fin M_A, ∑ l : Fin N,
            ∫ nA, Real.logb 2
              (expKernelSumSicALiteral pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0))
              ∂complexGaussian1D 0 N0 := (rfl)

/-- For $N_0 > 0$, each summand of `expKernelSumSicALiteral` has nonnegative exponent and is at
least $1$, so `expKernelSumSicALiteral` is at least $M_A$. -/
theorem cast_le_expKernelSumSicALiteral {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    (M_A : ℝ) ≤ expKernelSumSicALiteral pA hA N0 kA l nA := by
  rw [expKernelSumSicALiteral_def, show (M_A : ℝ) = ∑ _iA : Fin M_A, (1 : ℝ) by simp]
  exact Finset.sum_le_sum fun _ _ ↦ Real.one_le_exp_iff.mpr (by positivity)

/-- For $N_0 > 0$, because `expKernelSumSicALiteral` is at least $M_A$ while the denominator
$\exp(-|n_A|^2 / N_0)$ lies in $(0, 1]$, their ratio is always at least $M_A$. -/
theorem cast_le_expKernelSumSicALiteral_div {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    (M_A : ℝ) ≤ expKernelSumSicALiteral pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0) := by
  have hexp_le : Real.exp (-‖nA‖ ^ 2 / N0) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hN0.le)
  rw [le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg M_A) hexp_le).trans
    (cast_le_expKernelSumSicALiteral pA hA hN0 kA l nA)

/-- For $N_0 > 0$, the log-ratio integrand with un-negated numerator exponentials is Bochner
integrable under $\mathcal{N}_c(0, N_0)$. -/
theorem integrable_logb_expKernelSumSicALiteral_div {N M_A : ℕ}
    (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (kA : Fin M_A) (l : Fin N) :
    Integrable
      (fun nA ↦ Real.logb 2
        (expKernelSumSicALiteral pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0)))
      (complexGaussian1D 0 N0) := by
  let c : Fin M_A → ℂ := fun iA ↦ hA * alphaA pA l *
    ((pamPoint M_A kA : ℂ) - (pamPoint M_A iA : ℂ))
  let M : ℝ := ∑ iA : Fin M_A, ‖c iA‖ ^ 2
  refine integrable_logb_div_of_bounds N0
    (by unfold expKernelSumSicALiteral; fun_prop) (by fun_prop)
    (fun nA ↦ lt_of_lt_of_le (Nat.cast_pos.mpr kA.pos)
      (cast_le_expKernelSumSicALiteral_div pA hA hN0 kA l nA))
    (fun _ ↦ Real.exp_ne_zero _)
    (Real.logb 2 (M_A : ℝ) + (2 * M) / (N0 * Real.log 2)) (3 / (N0 * Real.log 2)) (fun nA ↦ ?_)
  have hr_lb : (1 : ℝ) ≤
      expKernelSumSicALiteral pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0) :=
    (show (1 : ℝ) ≤ (M_A : ℝ) by exact_mod_cast kA.pos).trans
      (cast_le_expKernelSumSicALiteral_div pA hA hN0 kA l nA)
  rw [abs_of_nonneg (Real.logb_nonneg one_lt_two hr_lb)]
  have hc_le (iA : Fin M_A) : ‖c iA + nA‖ ^ 2 ≤ 2 * M + 2 * ‖nA‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (c iA) nA) 2
    have h2 : (‖c iA‖ + ‖nA‖) ^ 2 ≤ 2 * ‖c iA‖ ^ 2 + 2 * ‖nA‖ ^ 2 := by
      linarith [sq_nonneg (‖c iA‖ - ‖nA‖)]
    have hiM : ‖c iA‖ ^ 2 ≤ M :=
      Finset.single_le_sum (f := fun j : Fin M_A ↦ ‖c j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ iA)
    linarith
  have hnum_le : expKernelSumSicALiteral pA hA N0 kA l nA ≤
      (M_A : ℝ) * Real.exp ((2 * M + 2 * ‖nA‖ ^ 2) / N0) := by
    rw [expKernelSumSicALiteral_def]
    calc
      ∑ iA : Fin M_A, Real.exp (‖hA * alphaA pA l * ((pamPoint M_A kA : ℂ) -
          (pamPoint M_A iA : ℂ)) + nA‖ ^ 2 / N0)
        ≤ ∑ _iA : Fin M_A, Real.exp ((2 * M + 2 * ‖nA‖ ^ 2) / N0) :=
          Finset.sum_le_sum fun iA _ ↦ Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (hc_le iA) hN0.le)
      _ = (M_A : ℝ) * Real.exp ((2 * M + 2 * ‖nA‖ ^ 2) / N0) := by simp
  have hr_le : expKernelSumSicALiteral pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0) ≤
      (M_A : ℝ) * Real.exp ((2 * M + 3 * ‖nA‖ ^ 2) / N0) := by
    refine (div_le_div_of_nonneg_right hnum_le (Real.exp_pos _).le).trans_eq ?_
    rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  have h1 := Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le zero_lt_one hr_lb) hr_le
  have hexp : Real.logb 2 (Real.exp ((2 * M + 3 * ‖nA‖ ^ 2) / N0)) =
      ((2 * M + 3 * ‖nA‖ ^ 2) / N0) / Real.log 2 := by rw [Real.logb, Real.log_exp]
  rw [Real.logb_mul (Nat.cast_ne_zero.mpr kA.pos.ne') (Real.exp_ne_zero _), hexp] at h1
  linarith [show ((2 * M + 3 * ‖nA‖ ^ 2) / N0) / Real.log 2 =
    2 * M / (N0 * Real.log 2) + 3 / (N0 * Real.log 2) * ‖nA‖ ^ 2 by ring]

/-- Whenever $n_A \ne 0$ or $(h_A \ne 0 \land p_A(l) > 0 \land M_A \ge 2)$, the un-negated ratio
`expKernelSumSicALiteral / exp(-‖nA‖^2 / N0)` is strictly greater than $M_A$. -/
theorem cast_lt_expKernelSumSicALiteral_div {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (kA : Fin M_A) (l : Fin N) (nA : ℂ)
    (hstrict : nA ≠ 0 ∨ (hA ≠ 0 ∧ 0 < pA l ∧ 2 ≤ M_A)) :
    (M_A : ℝ) < expKernelSumSicALiteral pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0) := by
  rw [lt_div_iff₀ (Real.exp_pos _)]
  by_cases hnA : nA ≠ 0
  · have hexp_lt : Real.exp (-‖nA‖ ^ 2 / N0) < 1 := Real.exp_lt_one_iff.mpr (by
      rw [neg_div]; exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hnA)) hN0))
    exact (mul_lt_of_lt_one_right (Nat.cast_pos.mpr kA.pos) hexp_lt).trans_le
      (cast_le_expKernelSumSicALiteral pA hA hN0 kA l nA)
  · rw [not_ne_iff] at hnA
    rcases hstrict with hne | ⟨hhA, hp, hMA⟩
    · exact False.elim (hne hnA)
    · subst hnA
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
        zero_div, Real.exp_zero, mul_one, expKernelSumSicALiteral_def]
      rw [show (M_A : ℝ) = ∑ _iA : Fin M_A, (1 : ℝ) by simp]
      have : Nontrivial (Fin M_A) := Fin.nontrivial_iff_two_le.mpr hMA
      obtain ⟨iA, hiA⟩ := exists_ne kA
      refine Finset.sum_lt_sum (fun _ _ ↦ Real.one_le_exp_iff.mpr (by positivity))
        ⟨iA, Finset.mem_univ iA, ?_⟩
      rw [Real.one_lt_exp_iff, add_zero]
      have halpha : alphaA pA l ≠ 0 := fun hzero ↦
        (Real.sqrt_pos.mpr hp).ne' ((norm_alphaA pA l).symm.trans (by simp [hzero]))
      have hpam : (pamPoint M_A kA : ℂ) - (pamPoint M_A iA : ℂ) ≠ 0 := by
        rw [sub_ne_zero, Ne, Complex.ofReal_inj]
        exact fun heq ↦ hiA ((strictMono_pamPoint hMA).injective heq).symm
      have hnorm :
          0 < ‖hA * alphaA pA l * ((pamPoint M_A kA : ℂ) - (pamPoint M_A iA : ℂ))‖ :=
        norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hhA halpha) hpam)
      positivity

/-- With the un-negated numerator exponent, the pointwise rate term
$\log_2(M_A) - \log_2(\mathrm{expKernelSumSicALiteral} / \exp(-|n_A|^2 / N_0))$ is nonpositive
for every noise sample $n_A$. -/
theorem pointwiseRateSicALiteral_nonpos {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    Real.logb 2 (M_A : ℝ) -
      Real.logb 2 (expKernelSumSicALiteral pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0)) ≤ 0 :=
  sub_nonpos.mpr (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr kA.pos)
    (cast_le_expKernelSumSicALiteral_div pA hA hN0 kA l nA))

/-- Whenever $n_A \ne 0$ or $(h_A \ne 0 \land p_A(l) > 0 \land M_A \ge 2)$, the pointwise rate
term formed with `expKernelSumSicALiteral` is strictly negative. -/
theorem pointwiseRateSicALiteral_neg {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (kA : Fin M_A) (l : Fin N) (nA : ℂ)
    (hstrict : nA ≠ 0 ∨ (hA ≠ 0 ∧ 0 < pA l ∧ 2 ≤ M_A)) :
    Real.logb 2 (M_A : ℝ) -
      Real.logb 2 (expKernelSumSicALiteral pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0)) < 0 := by
  rw [sub_neg]
  have hMA_pos : (0 : ℝ) < (M_A : ℝ) := Nat.cast_pos.mpr kA.pos
  have hlt := cast_lt_expKernelSumSicALiteral_div pA hA hN0 kA l nA hstrict
  exact (Real.strictMonoOn_logb one_lt_two) hMA_pos (lt_trans hMA_pos hlt) hlt

/-- For every $N_0 > 0$, $M_A \ge 1$, $N > 0$, power profile $p_A$, and channel $h_A$, the
integrated expectation `miSymbolAGivenPLLiteral pA hA N0` formed with un-negated numerator
exponents is strictly negative. -/
theorem miSymbolAGivenPLLiteral_neg {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ)
    {N0 : ℝ} (hN0 : 0 < N0) (hMA : 1 ≤ M_A) (hN : 0 < N) :
    miSymbolAGivenPLLiteral (M_A := M_A) pA hA N0 < 0 := by
  have hzero_set : (complexGaussian1D 0 N0) ({0} : Set ℂ) = 0 := by
    have hpre : ({0} : Set ℂ) = (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' {0} := by ext z; simp
    rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
      map_norm_sq_complexGaussian1D_zero hN0.le,
      Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
      show (fun x : ℝ ↦ N0 * x) ⁻¹' {0} = {0} by ext x; simp [hN0.ne']]
    exact measure_singleton 0
  have hterm (kA : Fin M_A) (l : Fin N) :
      Real.logb 2 (M_A : ℝ) <
        ∫ nA, Real.logb 2 (expKernelSumSicALiteral pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0))
          ∂complexGaussian1D 0 N0 := by
    have hint := integrable_logb_expKernelSumSicALiteral_div pA hA hN0 kA l
    let g : ℂ → ℝ := fun nA ↦ Real.logb 2 (expKernelSumSicALiteral pA hA N0 kA l nA /
        Real.exp (-‖nA‖ ^ 2 / N0)) - Real.logb 2 (M_A : ℝ)
    have hg_int : Integrable g (complexGaussian1D 0 N0) :=
      hint.sub (integrable_const (Real.logb 2 (M_A : ℝ)))
    have hpos_iff : 0 < ∫ nA in Set.univ, g nA ∂complexGaussian1D 0 N0 :=
      (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun nA ↦ by
          have := pointwiseRateSicALiteral_nonpos pA hA hN0 kA l nA; dsimp [g]; linarith)
        (integrableOn_univ.mpr hg_int)).mpr ?_
    · have hsub_pos : 0 < ∫ nA, g nA ∂complexGaussian1D 0 N0 := by
        simpa only [MeasureTheory.setIntegral_univ] using hpos_iff
      dsimp only [g] at hsub_pos
      rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
        at hsub_pos
      linarith
    · have hsupp : ({0} : Set ℂ)ᶜ ⊆ Function.support g ∩ Set.univ := fun nA hnA ↦
        ⟨Function.mem_support.mpr (ne_of_gt (by
          have := pointwiseRateSicALiteral_neg pA hA hN0 kA l nA (Or.inl hnA)
          dsimp [g]; linarith)), Set.mem_univ _⟩
      have hmeas : (complexGaussian1D 0 N0) ({0} : Set ℂ)ᶜ = 1 := by
        rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), hzero_set,
          measure_univ]; norm_num
      exact lt_of_lt_of_le zero_lt_one (hmeas ▸ measure_mono hsupp)
  rw [miSymbolAGivenPLLiteral_def, sub_lt_zero]
  have hsum : (M_A : ℝ) * (N : ℝ) * Real.logb 2 (M_A : ℝ) <
      ∑ kA : Fin M_A, ∑ l : Fin N,
        ∫ nA, Real.logb 2 (expKernelSumSicALiteral pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0))
          ∂complexGaussian1D 0 N0 := by
    rw [show (M_A : ℝ) * (N : ℝ) * Real.logb 2 (M_A : ℝ) =
        ∑ _kA : Fin M_A, ∑ _l : Fin N, Real.logb 2 (M_A : ℝ) by simp [mul_assoc]]
    exact Finset.sum_lt_sum (fun kA _ ↦ Finset.sum_le_sum fun l _ ↦ (hterm kA l).le)
      ⟨⟨0, hMA⟩, Finset.mem_univ _, Finset.sum_lt_sum (fun l _ ↦ (hterm ⟨0, hMA⟩ l).le)
        ⟨⟨0, hN⟩, Finset.mem_univ _, hterm ⟨0, hMA⟩ ⟨0, hN⟩⟩⟩
  have hMA0 : (M_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  calc
    Real.logb 2 (M_A : ℝ)
      = ((M_A : ℝ) * (N : ℝ))⁻¹ * ((M_A : ℝ) * (N : ℝ) * Real.logb 2 (M_A : ℝ)) := by
          field_simp [hMA0, hN0']
    _ < ((M_A : ℝ) * (N : ℝ))⁻¹ * _ := mul_lt_mul_of_pos_left hsum (by positivity)

end Papers.arxiv_2107_12668
