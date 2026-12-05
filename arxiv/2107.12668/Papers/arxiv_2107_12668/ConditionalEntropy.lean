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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2107_12668.SystemModel
import Mathlib.MeasureTheory.Group.Integral

/-!
# Conditional Densities and Differential Entropies for PS-NOMA

This module formalizes the conditional complex AWGN and Gaussian-mixture output densities,
differential entropies, sample-averaged log-likelihood expressions, and Lebesgue-to-Gaussian
expectation bridges for downlink power-selection non-orthogonal multiple access (PS-NOMA) from
X. Pei, Y. Chen, M. Wen, H. Yu, E. Panayirci, and H. V. Poor, *"Next-Generation Multiple Access
Based on NOMA with Power Level Modulation"*, `arXiv:2107.12668v1`, Section III-A
(Equations (14)–(19)), under standard Lean axioms.

Under uniform activation of the $N$ power levels and uniform selection of the $M_A$-PAM and
$M_B$-PAM symbols $s_A \in \mathcal{S}_A$ and $s_B \in \mathcal{S}_B$
(`InformationTheory.pamPoint`), the received baseband signal $y = h s_C + n$ with
$n \sim \mathcal{N}_c(0, N_0)$ (`InformationTheory.complexGaussian1D 0 N0`) has circularly
symmetric complex Gaussian conditional density (Equation (19)) and uniform Gaussian-mixture
$p(y \mid s_B, \mathrm{PL})$, $p(y \mid \mathrm{PL})$, and $p(y)$. Combining
`complexGaussian1D_eq_withDensity` with translation invariance of Lebesgue measure on
$\mathbb{C}$ establishes unit normalization of all four densities, Bochner integrability of every
entropy integrand $p \log_2 p$, and exact identities connecting the Lebesgue differential
entropies $\mathrm{H}(y \mid \mathrm{PL})$, $\mathrm{H}(y \mid s_B, \mathrm{PL})$, and
$\mathrm{H}(y)$ in Equations (15)–(18) and (21) to expectations of their sample-averaged
log-likelihood forms under $n \sim \mathcal{N}_c(0, N_0)$.

## Main declarations

* `Papers.arxiv_2107_12668.integral_complexGaussianDensity_mul`,
  `Papers.arxiv_2107_12668.integrable_complexGaussianDensity_mul_iff`:
  Lebesgue-to-Gaussian expectation and integrability bridges identifying integrals against
  $(\pi N_0)^{-1}\exp(-|y - \mu|^2 / N_0)$ over $\mathbb{C}$ with expectations of
  $n \mapsto g(\mu + n)$ under `InformationTheory.complexGaussian1D 0 N0`.
* `Papers.arxiv_2107_12668.awgnConditionalPDF`,
  `Papers.arxiv_2107_12668.condLevelSymbolPDF`,
  `Papers.arxiv_2107_12668.condLevelPDF`,
  `Papers.arxiv_2107_12668.marginalOutputPDF`:
  the conditional complex AWGN density $p(y \mid s_A, s_B, \mathrm{PL})$ and its uniform
  Gaussian-mixture conditional and marginal densities, together with positivity, continuity,
  tower-averaging, Lebesgue integrability, and unit-integral normalization theorems
  (`integral_awgnConditionalPDF`, `integral_condLevelSymbolPDF`, `integral_condLevelPDF`,
  `integral_marginalOutputPDF`).
* `Papers.arxiv_2107_12668.expKernelSumA`,
  `Papers.arxiv_2107_12668.expKernelSumAB`,
  `Papers.arxiv_2107_12668.expKernelSumABL`:
  the unnormalized single-, double-, and triple-sum Gaussian-mixture exponential kernels, their
  monotonicity chain and cardinality upper bounds, and the prefactor cancellations in
  $\log_2 p(y \mid s_B, \mathrm{PL}) - \log_2 p(y \mid \mathrm{PL})$ and
  $\log_2 p(y \mid \mathrm{PL}) - \log_2 p(y)$ at $y = h s_C + n$.
* `Papers.arxiv_2107_12668.condDiffEntropyGivenLevel`,
  `Papers.arxiv_2107_12668.condDiffEntropyLevel`,
  `Papers.arxiv_2107_12668.condDiffEntropyGivenSymbolLevel`,
  `Papers.arxiv_2107_12668.condDiffEntropySymbolLevel`,
  `Papers.arxiv_2107_12668.marginalDiffEntropy`,
  `Papers.arxiv_2107_12668.sampleCondDiffEntropyLevel`,
  `Papers.arxiv_2107_12668.sampleCondDiffEntropySymbolLevel`,
  `Papers.arxiv_2107_12668.sampleMarginalDiffEntropy`:
  the conditional and marginal differential entropies and their sample-averaged log-likelihood
  forms, together with Lebesgue integrability of $p \log_2 p$ and the exact expectation bridges
  `condDiffEntropyLevel_eq_integral_sample`,
  `condDiffEntropySymbolLevel_eq_integral_sample`, and
  `marginalDiffEntropy_eq_integral_sample`.
* `Papers.arxiv_2107_12668.sampleCondDiffEntropyLevel_sub_symbolLevel`,
  `Papers.arxiv_2107_12668.sampleMarginalDiffEntropy_sub_level`,
  `Papers.arxiv_2107_12668.sampleCondDiffEntropyLevelLiteral`,
  `Papers.arxiv_2107_12668.sampleCondDiffEntropySymbolLevelLiteral`,
  `Papers.arxiv_2107_12668.sampleCondDiffEntropyLevelLiteral_sub_symbolLevelLiteral`,
  `Papers.arxiv_2107_12668.sampleCondDiffEntropyLevelLiteral_sub_symbolLevelLiteral_neg`:
  pointwise sample-entropy differences and formalization and disproof of the un-negated first
  lines printed in Equations (17)–(18).

## Source correspondence

* Section III-A, Equation (14) (`xypei_noma_sm_jsac.tex`, lines 320–322):
  `Papers.arxiv_2107_12668.sampleCondDiffEntropyLevel_sub_symbolLevel`.
* Section III-A, Equations (15)–(19) and first line of Equation (21) (`xypei_noma_sm_jsac.tex`,
  lines 324–354):
  `Papers.arxiv_2107_12668.awgnConditionalPDF`,
  `Papers.arxiv_2107_12668.condLevelSymbolPDF`,
  `Papers.arxiv_2107_12668.condLevelPDF`,
  `Papers.arxiv_2107_12668.marginalOutputPDF`,
  `Papers.arxiv_2107_12668.expKernelSumA`,
  `Papers.arxiv_2107_12668.expKernelSumAB`,
  `Papers.arxiv_2107_12668.expKernelSumABL`,
  `Papers.arxiv_2107_12668.condDiffEntropyGivenLevel`,
  `Papers.arxiv_2107_12668.condDiffEntropyLevel`,
  `Papers.arxiv_2107_12668.condDiffEntropyGivenSymbolLevel`,
  `Papers.arxiv_2107_12668.condDiffEntropySymbolLevel`,
  `Papers.arxiv_2107_12668.marginalDiffEntropy`,
  `Papers.arxiv_2107_12668.sampleCondDiffEntropyLevel`,
  `Papers.arxiv_2107_12668.sampleCondDiffEntropySymbolLevel`,
  `Papers.arxiv_2107_12668.sampleMarginalDiffEntropy`,
  `Papers.arxiv_2107_12668.condDiffEntropyLevel_eq_integral_sample`,
  `Papers.arxiv_2107_12668.condDiffEntropySymbolLevel_eq_integral_sample`,
  `Papers.arxiv_2107_12668.marginalDiffEntropy_eq_integral_sample`,
  `Papers.arxiv_2107_12668.sampleMarginalDiffEntropy_sub_level`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_12668

open MeasureTheory ProbabilityTheory Complex TauCeti InformationTheory
open scoped BigOperators ENNReal

/-! ### Complex Gaussian Lebesgue Density Shift Bridges -/

/-- For $N_0 > 0$ and any mean $\mu \in \mathbb{C}$, integrating a real-valued function $g$
against the circularly symmetric complex Gaussian Lebesgue density
$(\pi N_0)^{-1}\exp(-|y - \mu|^2 / N_0)$ over $\mathbb{C}$ equals the expectation of
$n \mapsto g(\mu + n)$ under the centered complex Gaussian law `complexGaussian1D 0 N0`. -/
theorem integral_complexGaussianDensity_mul (μ : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (g : ℂ → ℝ) :
    (∫ y : ℂ, ((Real.pi * N0)⁻¹ * Real.exp (-‖y - μ‖ ^ 2 / N0)) * g y) =
      ∫ n : ℂ, g (μ + n) ∂complexGaussian1D 0 N0 := by
  have hmeas : Measurable (fun n : ℂ ↦
      ENNReal.ofReal ((Real.pi * N0)⁻¹ * Real.exp (-‖n - 0‖ ^ 2 / N0))) := by fun_prop
  have hlt : ∀ᵐ n : ℂ ∂(volume : Measure ℂ),
      ENNReal.ofReal ((Real.pi * N0)⁻¹ * Real.exp (-‖n - 0‖ ^ 2 / N0)) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [complexGaussian1D_eq_withDensity 0 hN0,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hshift := MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure ℂ))
    (fun y : ℂ ↦ ((Real.pi * N0)⁻¹ * Real.exp (-‖y - μ‖ ^ 2 / N0)) * g y) μ
  rw [← hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have hnn : 0 ≤ (Real.pi * N0)⁻¹ * Real.exp (-‖n - 0‖ ^ 2 / N0) := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity
  rw [smul_eq_mul, ENNReal.toReal_ofReal hnn, sub_zero, add_sub_cancel_left]

/-- For $N_0 > 0$ and any mean $\mu \in \mathbb{C}$, a real-valued function $g$ is Lebesgue
integrable against $(\pi N_0)^{-1}\exp(-|y - \mu|^2 / N_0)$ over $\mathbb{C}$ if and only if
$n \mapsto g(\mu + n)$ is Bochner integrable under `complexGaussian1D 0 N0`. -/
theorem integrable_complexGaussianDensity_mul_iff (μ : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (g : ℂ → ℝ) :
    Integrable (fun y : ℂ ↦ ((Real.pi * N0)⁻¹ * Real.exp (-‖y - μ‖ ^ 2 / N0)) * g y)
        (volume : Measure ℂ) ↔
      Integrable (fun n : ℂ ↦ g (μ + n)) (complexGaussian1D 0 N0) := by
  have hmeas : Measurable (fun n : ℂ ↦
      ENNReal.ofReal ((Real.pi * N0)⁻¹ * Real.exp (-‖n - 0‖ ^ 2 / N0))) := by fun_prop
  have hlt : ∀ᵐ n : ℂ ∂(volume : Measure ℂ),
      ENNReal.ofReal ((Real.pi * N0)⁻¹ * Real.exp (-‖n - 0‖ ^ 2 / N0)) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [complexGaussian1D_eq_withDensity 0 hN0,
    integrable_withDensity_iff_integrable_smul' hmeas hlt]
  have hcongr :
      (fun n : ℂ ↦
        (ENNReal.ofReal ((Real.pi * N0)⁻¹ * Real.exp (-‖n - 0‖ ^ 2 / N0))).toReal • g (μ + n)) =
      (fun n : ℂ ↦ ((Real.pi * N0)⁻¹ * Real.exp (-‖(μ + n) - μ‖ ^ 2 / N0)) * g (μ + n)) := by
    funext n
    have hnn : 0 ≤ (Real.pi * N0)⁻¹ * Real.exp (-‖n - 0‖ ^ 2 / N0) := by
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      positivity
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnn, sub_zero, add_sub_cancel_left]
  rw [hcongr]
  refine ⟨fun hint ↦ hint.comp_add_left μ, fun hint ↦ ?_⟩
  simpa only [add_neg_cancel_left] using hint.comp_add_left (-μ)

/-! ### AWGN Conditional Density and Uniform Gaussian-Mixture Densities -/

/-- The conditional circularly symmetric complex AWGN probability density function
$p(y \mid s_A = \mathcal{S}_A(i_A), s_B = \mathcal{S}_B(i_B), \mathrm{PL} = l) =
(\pi N_0)^{-1} \exp(-|y - h s_C|^2 / N_0)$ for received signal $y \in \mathbb{C}$. -/
def awgnConditionalPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (iA : Fin M_A) (iB : Fin M_B) (l : Fin N) (y : ℂ) : ℝ :=
  (Real.pi * N0)⁻¹ * Real.exp (-‖y - h * superimposedSymbol pA iA iB l‖ ^ 2 / N0)

/-- Evaluation formula for `awgnConditionalPDF`. -/
theorem awgnConditionalPDF_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (iA : Fin M_A) (iB : Fin M_B) (l : Fin N) (y : ℂ) :
    awgnConditionalPDF pA h N0 iA iB l y =
      (Real.pi * N0)⁻¹ * Real.exp (-‖y - h * superimposedSymbol pA iA iB l‖ ^ 2 / N0) := (rfl)

/-- Continuity of `awgnConditionalPDF` on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_awgnConditionalPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (iA : Fin M_A) (iB : Fin M_B) (l : Fin N) :
    Continuous (awgnConditionalPDF pA h N0 iA iB l) := by
  unfold awgnConditionalPDF; fun_prop

/-- For $N_0 > 0$, `awgnConditionalPDF` is strictly positive everywhere. -/
theorem awgnConditionalPDF_pos {N M_A M_B : ℕ} {pA : Fin N → ℝ} {h : ℂ} {N0 : ℝ}
    (hN0 : 0 < N0) (iA : Fin M_A) (iB : Fin M_B) (l : Fin N) (y : ℂ) :
    0 < awgnConditionalPDF pA h N0 iA iB l y := by
  rw [awgnConditionalPDF_def]; have := Real.pi_pos; positivity

/-- For $N_0 \ge 0$, `awgnConditionalPDF` is nonnegative everywhere. -/
theorem awgnConditionalPDF_nonneg {N M_A M_B : ℕ} {pA : Fin N → ℝ} {h : ℂ} {N0 : ℝ}
    (hN0 : 0 ≤ N0) (iA : Fin M_A) (iB : Fin M_B) (l : Fin N) (y : ℂ) :
    0 ≤ awgnConditionalPDF pA h N0 iA iB l y := by
  rw [awgnConditionalPDF_def]; have := Real.pi_pos.le; positivity

/-- For $N_0 > 0$, `awgnConditionalPDF` is Lebesgue integrable over $\mathbb{C}$. -/
theorem integrable_awgnConditionalPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (iA : Fin M_A) (iB : Fin M_B) (l : Fin N) :
    Integrable (awgnConditionalPDF pA h N0 iA iB l) (volume : Measure ℂ) := by
  change Integrable (fun y ↦ awgnConditionalPDF pA h N0 iA iB l y) (volume : Measure ℂ)
  simp_rw [awgnConditionalPDF_def]
  have hint := (integrable_complexGaussianDensity_mul_iff (h * superimposedSymbol pA iA iB l) hN0
    (fun _ ↦ (1 : ℝ))).mpr (integrable_const 1)
  simpa only [mul_one] using hint

/-- For $N_0 > 0$, `awgnConditionalPDF` integrates to $1$ over $\mathbb{C}$. -/
@[simp]
theorem integral_awgnConditionalPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (iA : Fin M_A) (iB : Fin M_B) (l : Fin N) :
    (∫ y : ℂ, awgnConditionalPDF pA h N0 iA iB l y) = 1 := by
  have h1 := integral_complexGaussianDensity_mul (h * superimposedSymbol pA iA iB l) hN0
    (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
  simpa only [awgnConditionalPDF_def] using h1

/-- Evaluation of `awgnConditionalPDF` at $y = h s_C(k_A, k_B, l) + n$. -/
theorem awgnConditionalPDF_receivedSignal {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA iA : Fin M_A) (kB iB : Fin M_B) (l l' : Fin N) (n : ℂ) :
    awgnConditionalPDF pA h N0 iA iB l' (receivedSignal h (superimposedSymbol pA kA kB l) n) =
      (Real.pi * N0)⁻¹ * Real.exp (-‖h * superimposedSymbol pA kA kB l -
        h * superimposedSymbol pA iA iB l' + n‖ ^ 2 / N0) := by
  rw [awgnConditionalPDF_def, receivedSignal_apply, add_sub_right_comm]

/-- The conditional Gaussian-mixture density
$p(y \mid s_B = \mathcal{S}_B(k_B), \mathrm{PL} = l) =
\frac{1}{M_A} \sum_{i_A=0}^{M_A-1} p(y \mid s_A = \mathcal{S}_A(i_A), s_B = \mathcal{S}_B(k_B),
\mathrm{PL} = l)$ obtained by averaging uniformly over the near-user PAM symbol. -/
def condLevelSymbolPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kB : Fin M_B) (l : Fin N) (y : ℂ) : ℝ :=
  (M_A : ℝ)⁻¹ * ∑ iA : Fin M_A, awgnConditionalPDF pA h N0 iA kB l y

/-- Evaluation formula for `condLevelSymbolPDF`. -/
theorem condLevelSymbolPDF_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kB : Fin M_B) (l : Fin N) (y : ℂ) :
    condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y =
      (M_A : ℝ)⁻¹ * ∑ iA : Fin M_A, awgnConditionalPDF pA h N0 iA kB l y := (rfl)

/-- Continuity of `condLevelSymbolPDF` on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_condLevelSymbolPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kB : Fin M_B) (l : Fin N) :
    Continuous (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l) := by
  unfold condLevelSymbolPDF; fun_prop

/-- For $M_A > 0$ and $N_0 > 0$, `condLevelSymbolPDF` is strictly positive everywhere. -/
theorem condLevelSymbolPDF_pos {N M_A M_B : ℕ} {pA : Fin N → ℝ} {h : ℂ} {N0 : ℝ}
    (hMA : 0 < M_A) (hN0 : 0 < N0) (kB : Fin M_B) (l : Fin N) (y : ℂ) :
    0 < condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y := by
  rw [condLevelSymbolPDF_def]
  have : Nonempty (Fin M_A) := Fin.pos_iff_nonempty.mp hMA
  have hsum : 0 < ∑ iA : Fin M_A, awgnConditionalPDF pA h N0 iA kB l y :=
    Finset.sum_pos (fun iA _ ↦ awgnConditionalPDF_pos hN0 iA kB l y) Finset.univ_nonempty
  have hMA' : (0 : ℝ) < (M_A : ℝ) := Nat.cast_pos.mpr hMA
  positivity

/-- For $N_0 \ge 0$, `condLevelSymbolPDF` is nonnegative everywhere. -/
theorem condLevelSymbolPDF_nonneg {N M_A M_B : ℕ} {pA : Fin N → ℝ} {h : ℂ} {N0 : ℝ}
    (hN0 : 0 ≤ N0) (kB : Fin M_B) (l : Fin N) (y : ℂ) :
    0 ≤ condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y := by
  rw [condLevelSymbolPDF_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M_A))
    (Finset.sum_nonneg fun iA _ ↦ awgnConditionalPDF_nonneg hN0 iA kB l y)

/-- For $N_0 > 0$, `condLevelSymbolPDF` is Lebesgue integrable over $\mathbb{C}$. -/
theorem integrable_condLevelSymbolPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (kB : Fin M_B) (l : Fin N) :
    Integrable (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l) (volume : Measure ℂ) := by
  change Integrable (fun y ↦ (M_A : ℝ)⁻¹ * ∑ iA : Fin M_A, awgnConditionalPDF pA h N0 iA kB l y) _
  exact (integrable_finsetSum Finset.univ fun iA _ ↦
    integrable_awgnConditionalPDF pA h hN0 iA kB l).const_mul _

/-- For $M_A > 0$ and $N_0 > 0$, `condLevelSymbolPDF` integrates to $1$ over $\mathbb{C}$. -/
theorem integral_condLevelSymbolPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hN0 : 0 < N0) (kB : Fin M_B) (l : Fin N) :
    (∫ y : ℂ, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y) = 1 := by
  simp_rw [condLevelSymbolPDF_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun iA _ ↦
    integrable_awgnConditionalPDF pA h hN0 iA kB l]
  simp only [integral_awgnConditionalPDF pA h hN0, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hMA.ne')

/-- The conditional Gaussian-mixture density
$p(y \mid \mathrm{PL} = l) = \frac{1}{M_A M_B} \sum_{i_A=0}^{M_A-1} \sum_{i_B=0}^{M_B-1}
p(y \mid s_A = \mathcal{S}_A(i_A), s_B = \mathcal{S}_B(i_B), \mathrm{PL} = l)$
conditioned only on the active power level $l$. -/
def condLevelPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) (l : Fin N) (y : ℂ) : ℝ :=
  ((M_A : ℝ) * (M_B : ℝ))⁻¹ *
    ∑ iA : Fin M_A, ∑ iB : Fin M_B, awgnConditionalPDF pA h N0 iA iB l y

/-- Evaluation formula for `condLevelPDF`. -/
theorem condLevelPDF_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (l : Fin N) (y : ℂ) :
    condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y =
      ((M_A : ℝ) * (M_B : ℝ))⁻¹ *
        ∑ iA : Fin M_A, ∑ iB : Fin M_B, awgnConditionalPDF pA h N0 iA iB l y := (rfl)

/-- Continuity of `condLevelPDF` on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_condLevelPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) (l : Fin N) :
    Continuous (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l) := by
  unfold condLevelPDF; fun_prop

/-- Tower-property identity expressing $p(y \mid \mathrm{PL} = l)$ as the uniform average of
$p(y \mid s_B = \mathcal{S}_B(k_B), \mathrm{PL} = l)$ over $k_B \in \mathrm{Fin}\,M_B$. -/
theorem condLevelPDF_eq_avg_condLevelSymbolPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (l : Fin N) (y : ℂ) :
    condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y =
      (M_B : ℝ)⁻¹ * ∑ kB : Fin M_B, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y := by
  simp only [condLevelPDF_def, condLevelSymbolPDF_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]; ring

/-- For $M_A > 0$, $M_B > 0$, and $N_0 > 0$, `condLevelPDF` is strictly positive everywhere. -/
theorem condLevelPDF_pos {N M_A M_B : ℕ} {pA : Fin N → ℝ} {h : ℂ} {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN0 : 0 < N0) (l : Fin N) (y : ℂ) :
    0 < condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y := by
  rw [condLevelPDF_eq_avg_condLevelSymbolPDF]
  have : Nonempty (Fin M_B) := Fin.pos_iff_nonempty.mp hMB
  have hsum : 0 < ∑ kB : Fin M_B, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y :=
    Finset.sum_pos (fun kB _ ↦ condLevelSymbolPDF_pos hMA hN0 kB l y) Finset.univ_nonempty
  have hMB' : (0 : ℝ) < (M_B : ℝ) := Nat.cast_pos.mpr hMB
  positivity

/-- For $N_0 \ge 0$, `condLevelPDF` is nonnegative everywhere. -/
theorem condLevelPDF_nonneg {N M_A M_B : ℕ} {pA : Fin N → ℝ} {h : ℂ} {N0 : ℝ}
    (hN0 : 0 ≤ N0) (l : Fin N) (y : ℂ) :
    0 ≤ condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y := by
  rw [condLevelPDF_eq_avg_condLevelSymbolPDF]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M_B))
    (Finset.sum_nonneg fun kB _ ↦ condLevelSymbolPDF_nonneg hN0 kB l y)

/-- For $N_0 > 0$, `condLevelPDF` is Lebesgue integrable over $\mathbb{C}$. -/
theorem integrable_condLevelPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) (l : Fin N) :
    Integrable (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l) (volume : Measure ℂ) := by
  rw [funext (condLevelPDF_eq_avg_condLevelSymbolPDF pA h N0 l)]
  exact (integrable_finsetSum Finset.univ fun kB _ ↦
    integrable_condLevelSymbolPDF pA h hN0 kB l).const_mul _

/-- For $M_A > 0$, $M_B > 0$, and $N_0 > 0$, `condLevelPDF` integrates to $1$ over
$\mathbb{C}$. -/
theorem integral_condLevelPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN0 : 0 < N0) (l : Fin N) :
    (∫ y : ℂ, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y) = 1 := by
  simp_rw [condLevelPDF_eq_avg_condLevelSymbolPDF]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun kB _ ↦
    integrable_condLevelSymbolPDF pA h hN0 kB l]
  simp only [integral_condLevelSymbolPDF pA h hMA hN0, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hMB.ne')

/-- The marginal output Gaussian-mixture density
$p(y) = \frac{1}{M_A M_B N} \sum_{i_A=0}^{M_A-1} \sum_{i_B=0}^{M_B-1} \sum_{l=0}^{N-1}
p(y \mid s_A = \mathcal{S}_A(i_A), s_B = \mathcal{S}_B(i_B), \mathrm{PL} = l)$
under uniform selection of both users' PAM symbols and the active power level. -/
def marginalOutputPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) (y : ℂ) : ℝ :=
  ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
    ∑ iA : Fin M_A, ∑ iB : Fin M_B, ∑ l : Fin N, awgnConditionalPDF pA h N0 iA iB l y

/-- Evaluation formula for `marginalOutputPDF`. -/
theorem marginalOutputPDF_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) (y : ℂ) :
    marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y =
      ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
        ∑ iA : Fin M_A, ∑ iB : Fin M_B, ∑ l : Fin N, awgnConditionalPDF pA h N0 iA iB l y := (rfl)

/-- Continuity of `marginalOutputPDF` on $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_marginalOutputPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) :
    Continuous (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0) := by
  unfold marginalOutputPDF; fun_prop

/-- Tower-property identity expressing the marginal density $p(y)$ as the uniform average of
$p(y \mid \mathrm{PL} = l)$ over all power levels $l \in \mathrm{Fin}\,N$. -/
theorem marginalOutputPDF_eq_avg_condLevelPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ)
    (N0 : ℝ) (y : ℂ) :
    marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y =
      (N : ℝ)⁻¹ * ∑ l : Fin N, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y := by
  simp only [marginalOutputPDF_def, condLevelPDF_def, ← Finset.mul_sum]
  have hcomm :
      (∑ iA : Fin M_A, ∑ iB : Fin M_B, ∑ l : Fin N, awgnConditionalPDF pA h N0 iA iB l y) =
        ∑ l : Fin N, ∑ iA : Fin M_A, ∑ iB : Fin M_B, awgnConditionalPDF pA h N0 iA iB l y := by
    calc
      (∑ iA : Fin M_A, ∑ iB : Fin M_B, ∑ l : Fin N, awgnConditionalPDF pA h N0 iA iB l y)
        = ∑ iA : Fin M_A, ∑ l : Fin N, ∑ iB : Fin M_B, awgnConditionalPDF pA h N0 iA iB l y :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : Fin N, ∑ iA : Fin M_A, ∑ iB : Fin M_B, awgnConditionalPDF pA h N0 iA iB l y :=
          Finset.sum_comm
  rw [hcomm]; ring

/-- For $M_A > 0$, $M_B > 0$, $N > 0$, and $N_0 > 0$, `marginalOutputPDF` is strictly positive. -/
theorem marginalOutputPDF_pos {N M_A M_B : ℕ} {pA : Fin N → ℝ} {h : ℂ} {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) (y : ℂ) :
    0 < marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y := by
  rw [marginalOutputPDF_eq_avg_condLevelPDF]
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hsum : 0 < ∑ l : Fin N, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y :=
    Finset.sum_pos (fun l _ ↦ condLevelPDF_pos hMA hMB hN0 l y) Finset.univ_nonempty
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  positivity

/-- For $N_0 \ge 0$, `marginalOutputPDF` is nonnegative everywhere. -/
theorem marginalOutputPDF_nonneg {N M_A M_B : ℕ} {pA : Fin N → ℝ} {h : ℂ} {N0 : ℝ}
    (hN0 : 0 ≤ N0) (y : ℂ) :
    0 ≤ marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y := by
  rw [marginalOutputPDF_eq_avg_condLevelPDF]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun l _ ↦ condLevelPDF_nonneg hN0 l y)

/-- For $N_0 > 0$, `marginalOutputPDF` is Lebesgue integrable over $\mathbb{C}$. -/
theorem integrable_marginalOutputPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) :
    Integrable (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0) (volume : Measure ℂ) := by
  rw [funext (marginalOutputPDF_eq_avg_condLevelPDF pA h N0)]
  exact (integrable_finsetSum Finset.univ fun l _ ↦
    integrable_condLevelPDF pA h hN0 l).const_mul _

/-- For $M_A > 0$, $M_B > 0$, $N > 0$, and $N_0 > 0$, `marginalOutputPDF` integrates to $1$ over
$\mathbb{C}$. -/
theorem integral_marginalOutputPDF {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) :
    (∫ y : ℂ, marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y) = 1 := by
  simp_rw [marginalOutputPDF_eq_avg_condLevelPDF]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦
    integrable_condLevelPDF pA h hN0 l]
  simp only [integral_condLevelPDF pA h hMA hMB hN0, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-! ### Unnormalized Exponential Kernel Sums and Log-Likelihood Ratio Cancellation -/

/-- The single-sum unnormalized Gaussian-mixture kernel
$\sum_{i_A=0}^{M_A-1} \exp(-|h s_C(k_A, k_B, l) - h s_C(i_A, k_B, l) + n|^2 / N_0)$
over the near-user PAM symbol index. -/
def expKernelSumA {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) : ℝ :=
  ∑ iA : Fin M_A,
    Real.exp
      (-‖h * superimposedSymbol pA kA kB l - h * superimposedSymbol pA iA kB l + n‖ ^ 2 / N0)

/-- Evaluation formula for `expKernelSumA`. -/
theorem expKernelSumA_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumA pA h N0 kA kB l n =
      ∑ iA : Fin M_A, Real.exp (-‖h * superimposedSymbol pA kA kB l -
        h * superimposedSymbol pA iA kB l + n‖ ^ 2 / N0) := (rfl)

/-- Continuity of `expKernelSumA` in the noise realization $n \in \mathbb{C}$. -/
@[fun_prop]
theorem continuous_expKernelSumA {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Continuous (expKernelSumA pA h N0 kA kB l) := by
  unfold expKernelSumA; fun_prop

/-- The double-sum unnormalized Gaussian-mixture kernel
$\sum_{i_A=0}^{M_A-1} \sum_{i_B=0}^{M_B-1}
\exp(-|h s_C(k_A, k_B, l) - h s_C(i_A, i_B, l) + n|^2 / N_0)$
over both users' PAM symbol indices at fixed power level $l$. -/
def expKernelSumAB {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) : ℝ :=
  ∑ iA : Fin M_A, ∑ iB : Fin M_B,
    Real.exp
      (-‖h * superimposedSymbol pA kA kB l - h * superimposedSymbol pA iA iB l + n‖ ^ 2 / N0)

/-- Evaluation formula for `expKernelSumAB`. -/
theorem expKernelSumAB_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumAB pA h N0 kA kB l n =
      ∑ iA : Fin M_A, ∑ iB : Fin M_B, Real.exp (-‖h * superimposedSymbol pA kA kB l -
        h * superimposedSymbol pA iA iB l + n‖ ^ 2 / N0) := (rfl)

/-- Continuity of `expKernelSumAB` in the noise realization $n \in \mathbb{C}$. -/
@[fun_prop]
theorem continuous_expKernelSumAB {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Continuous (expKernelSumAB pA h N0 kA kB l) := by
  unfold expKernelSumAB; fun_prop

/-- The triple-sum unnormalized Gaussian-mixture kernel
$\sum_{i_A=0}^{M_A-1} \sum_{i_B=0}^{M_B-1} \sum_{l'=0}^{N-1}
\exp(-|h s_C(k_A, k_B, l) - h s_C(i_A, i_B, l') + n|^2 / N_0)$
over all superimposed constellation indices. -/
def expKernelSumABL {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) : ℝ :=
  ∑ iA : Fin M_A, ∑ iB : Fin M_B, ∑ ll : Fin N,
    Real.exp (-‖h * superimposedSymbol pA kA kB l -
      h * superimposedSymbol pA iA iB ll + n‖ ^ 2 / N0)

/-- Evaluation formula for `expKernelSumABL`. -/
theorem expKernelSumABL_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumABL pA h N0 kA kB l n =
      ∑ iA : Fin M_A, ∑ iB : Fin M_B, ∑ ll : Fin N,
        Real.exp (-‖h * superimposedSymbol pA kA kB l -
          h * superimposedSymbol pA iA iB ll + n‖ ^ 2 / N0) := (rfl)

/-- Continuity of `expKernelSumABL` in the noise realization $n \in \mathbb{C}$. -/
@[fun_prop]
theorem continuous_expKernelSumABL {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Continuous (expKernelSumABL pA h N0 kA kB l) := by
  unfold expKernelSumABL; fun_prop

/-- The self-term $i_A = k_A$ bounds `expKernelSumA` below by $\exp(-|n|^2 / N_0)$. -/
theorem exp_neg_norm_sq_le_expKernelSumA {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    Real.exp (-‖n‖ ^ 2 / N0) ≤ expKernelSumA pA h N0 kA kB l n := by
  rw [expKernelSumA_def]
  simpa using Finset.single_le_sum
    (f := fun iA : Fin M_A ↦ Real.exp (-‖h * superimposedSymbol pA kA kB l -
      h * superimposedSymbol pA iA kB l + n‖ ^ 2 / N0))
    (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ kA)

/-- The single-sum kernel `expKernelSumA` is strictly positive for all parameters. -/
theorem expKernelSumA_pos {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    0 < expKernelSumA pA h N0 kA kB l n :=
  lt_of_lt_of_le (Real.exp_pos _) (exp_neg_norm_sq_le_expKernelSumA pA h N0 kA kB l n)

/-- For $N_0 \ge 0$, `expKernelSumA` is bounded above by the constellation size $M_A$. -/
theorem expKernelSumA_le_cast {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 ≤ N0)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumA pA h N0 kA kB l n ≤ (M_A : ℝ) := by
  rw [expKernelSumA_def]
  exact (Finset.sum_le_sum fun _ _ ↦ Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hN0)).trans_eq (by simp)

/-- Because $i_B = k_B$ is one term of the sum over $\mathrm{Fin}\,M_B$ with positive summands,
`expKernelSumA` is at most `expKernelSumAB`. -/
theorem expKernelSumA_le_expKernelSumAB {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumA pA h N0 kA kB l n ≤ expKernelSumAB pA h N0 kA kB l n := by
  rw [expKernelSumA_def, expKernelSumAB_def]
  exact Finset.sum_le_sum fun iA _ ↦ Finset.single_le_sum
    (f := fun iB : Fin M_B ↦ Real.exp (-‖h * superimposedSymbol pA kA kB l -
      h * superimposedSymbol pA iA iB l + n‖ ^ 2 / N0))
    (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ kB)

/-- The double-sum kernel `expKernelSumAB` is strictly positive for all parameters. -/
theorem expKernelSumAB_pos {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    0 < expKernelSumAB pA h N0 kA kB l n :=
  lt_of_lt_of_le (expKernelSumA_pos pA h N0 kA kB l n)
    (expKernelSumA_le_expKernelSumAB pA h N0 kA kB l n)

/-- For $N_0 \ge 0$, `expKernelSumAB` is bounded above by $M_A M_B$. -/
theorem expKernelSumAB_le_cast {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 ≤ N0)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumAB pA h N0 kA kB l n ≤ (M_A : ℝ) * (M_B : ℝ) := by
  rw [expKernelSumAB_def]
  exact (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hN0)).trans_eq (by simp)

/-- Because $l' = l$ is one term of the sum over $\mathrm{Fin}\,N$ with positive summands,
`expKernelSumAB` is at most `expKernelSumABL`. -/
theorem expKernelSumAB_le_expKernelSumABL {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumAB pA h N0 kA kB l n ≤ expKernelSumABL pA h N0 kA kB l n := by
  rw [expKernelSumAB_def, expKernelSumABL_def]
  exact Finset.sum_le_sum fun iA _ ↦ Finset.sum_le_sum fun iB _ ↦ Finset.single_le_sum
    (f := fun ll : Fin N ↦ Real.exp (-‖h * superimposedSymbol pA kA kB l -
      h * superimposedSymbol pA iA iB ll + n‖ ^ 2 / N0))
    (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ l)

/-- The triple-sum kernel `expKernelSumABL` is strictly positive for all parameters. -/
theorem expKernelSumABL_pos {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    0 < expKernelSumABL pA h N0 kA kB l n :=
  lt_of_lt_of_le (expKernelSumAB_pos pA h N0 kA kB l n)
    (expKernelSumAB_le_expKernelSumABL pA h N0 kA kB l n)

/-- For $N_0 \ge 0$, `expKernelSumABL` is bounded above by $M_A M_B N$. -/
theorem expKernelSumABL_le_cast {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hN0 : 0 ≤ N0) (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumABL pA h N0 kA kB l n ≤ (M_A : ℝ) * (M_B : ℝ) * (N : ℝ) := by
  rw [expKernelSumABL_def]
  exact (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
    Finset.sum_le_sum fun _ _ ↦ Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hN0)).trans_eq
        (by simp [mul_assoc])

/-- The kernel ratio `expKernelSumAB / expKernelSumA` is at least $1$. -/
theorem one_le_expKernelSumAB_div_expKernelSumA {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    1 ≤ expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n :=
  (one_le_div (expKernelSumA_pos pA h N0 kA kB l n)).mpr
    (expKernelSumA_le_expKernelSumAB pA h N0 kA kB l n)

/-- The kernel ratio `expKernelSumAB / expKernelSumABL` is strictly positive. -/
theorem expKernelSumAB_div_expKernelSumABL_pos {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    0 < expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n :=
  div_pos (expKernelSumAB_pos pA h N0 kA kB l n) (expKernelSumABL_pos pA h N0 kA kB l n)

/-- The kernel ratio `expKernelSumAB / expKernelSumABL` is at most $1$. -/
theorem expKernelSumAB_div_expKernelSumABL_le_one {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ)
    (N0 : ℝ) (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n ≤ 1 :=
  (div_le_one (expKernelSumABL_pos pA h N0 kA kB l n)).mpr
    (expKernelSumAB_le_expKernelSumABL pA h N0 kA kB l n)

/-- Factoring $(\pi N_0)^{-1}$ out of `condLevelSymbolPDF` evaluated at
$y = h s_C(k_A, k_B, l) + n$ yields $M_A^{-1}(\pi N_0)^{-1}\mathrm{expKernelSumA}$. -/
theorem condLevelSymbolPDF_receivedSignal {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
        (receivedSignal h (superimposedSymbol pA kA kB l) n) =
      (M_A : ℝ)⁻¹ * (Real.pi * N0)⁻¹ * expKernelSumA pA h N0 kA kB l n := by
  rw [condLevelSymbolPDF_def, expKernelSumA_def]
  simp only [awgnConditionalPDF_receivedSignal, ← Finset.mul_sum]; ring

/-- Factoring $(\pi N_0)^{-1}$ out of `condLevelPDF` evaluated at $y = h s_C(k_A, k_B, l) + n$
yields $(M_A M_B)^{-1}(\pi N_0)^{-1}\mathrm{expKernelSumAB}$. -/
theorem condLevelPDF_receivedSignal {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
        (receivedSignal h (superimposedSymbol pA kA kB l) n) =
      ((M_A : ℝ) * (M_B : ℝ))⁻¹ * (Real.pi * N0)⁻¹ * expKernelSumAB pA h N0 kA kB l n := by
  rw [condLevelPDF_def, expKernelSumAB_def]
  simp only [awgnConditionalPDF_receivedSignal, ← Finset.mul_sum]; ring

/-- Factoring $(\pi N_0)^{-1}$ out of `marginalOutputPDF` evaluated at
$y = h s_C(k_A, k_B, l) + n$ yields $(M_A M_B N)^{-1}(\pi N_0)^{-1}\mathrm{expKernelSumABL}$. -/
theorem marginalOutputPDF_receivedSignal {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0
        (receivedSignal h (superimposedSymbol pA kA kB l) n) =
      ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ * (Real.pi * N0)⁻¹ *
        expKernelSumABL pA h N0 kA kB l n := by
  rw [marginalOutputPDF_def, expKernelSumABL_def]
  simp only [awgnConditionalPDF_receivedSignal, ← Finset.mul_sum]; ring

/-- Cancellation of $(\pi N_0)^{-1}$ and $M_A^{-1}$ in the ratio
`condLevelPDF / condLevelSymbolPDF` at $y = h s_C(k_A, k_B, l) + n$. -/
theorem condLevelPDF_div_condLevelSymbolPDF_receivedSignal {N M_A M_B : ℕ} (pA : Fin N → ℝ)
    (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
        (receivedSignal h (superimposedSymbol pA kA kB l) n) /
      condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
        (receivedSignal h (superimposedSymbol pA kA kB l) n) =
      (M_B : ℝ)⁻¹ * (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n) := by
  rw [condLevelPDF_receivedSignal, condLevelSymbolPDF_receivedSignal]
  have hMA0 : (M_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr kA.pos.ne'
  have hpiN0 : (Real.pi * N0)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero Real.pi_ne_zero hN0.ne')
  have hA0 : expKernelSumA pA h N0 kA kB l n ≠ 0 := (expKernelSumA_pos pA h N0 kA kB l n).ne'
  field_simp [hMA0, hpiN0, hA0]

/-- Cancellation of $(\pi N_0)^{-1}$ and $(M_A M_B)^{-1}$ in the ratio
`condLevelPDF / marginalOutputPDF` at $y = h s_C(k_A, k_B, l) + n$. -/
theorem condLevelPDF_div_marginalOutputPDF_receivedSignal {N M_A M_B : ℕ} (pA : Fin N → ℝ)
    (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
        (receivedSignal h (superimposedSymbol pA kA kB l) n) /
      marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0
        (receivedSignal h (superimposedSymbol pA kA kB l) n) =
      (N : ℝ) * (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n) := by
  rw [condLevelPDF_receivedSignal, marginalOutputPDF_receivedSignal]
  have hMA0 : (M_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr kA.pos.ne'
  have hMB0 : (M_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr kB.pos.ne'
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.pos.ne'
  have hpiN0 : (Real.pi * N0)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero Real.pi_ne_zero hN0.ne')
  have hABL0 : expKernelSumABL pA h N0 kA kB l n ≠ 0 :=
    (expKernelSumABL_pos pA h N0 kA kB l n).ne'
  field_simp [hMA0, hMB0, hN, hpiN0, hABL0]

/-- Log-likelihood ratio identity for
$\log_2 p(y \mid s_B, \mathrm{PL}) - \log_2 p(y \mid \mathrm{PL})$ at
$y = h s_C(k_A, k_B, l) + n$, cancelling $(\pi N_0)^{-1}$ and $M_A^{-1}$ to leave
$\log_2(M_B) - \log_2(\mathrm{expKernelSumAB} / \mathrm{expKernelSumA})$. -/
theorem logb_condLevelSymbolPDF_sub_logb_condLevelPDF_receivedSignal {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
        (receivedSignal h (superimposedSymbol pA kA kB l) n)) -
      Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
        (receivedSignal h (superimposedSymbol pA kA kB l) n)) =
      Real.logb 2 (M_B : ℝ) -
        Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n) := by
  have hSymPos := condLevelSymbolPDF_pos (pA := pA) (h := h) kA.pos hN0 kB l
    (receivedSignal h (superimposedSymbol pA kA kB l) n)
  have hLevPos := condLevelPDF_pos (pA := pA) (h := h) kA.pos kB.pos hN0 l
    (receivedSignal h (superimposedSymbol pA kA kB l) n)
  have hMB0 : (M_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr kB.pos.ne'
  have hRatioPos := div_pos (expKernelSumAB_pos pA h N0 kA kB l n)
    (expKernelSumA_pos pA h N0 kA kB l n)
  have hlog :
      Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
          (receivedSignal h (superimposedSymbol pA kA kB l) n)) -
        Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
          (receivedSignal h (superimposedSymbol pA kA kB l) n)) =
        -Real.logb 2 (M_B : ℝ) +
          Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n) := by
    rw [← Real.logb_div hLevPos.ne' hSymPos.ne',
      condLevelPDF_div_condLevelSymbolPDF_receivedSignal pA h hN0 kA kB l n,
      Real.logb_mul (inv_ne_zero hMB0) hRatioPos.ne', Real.logb_inv]
  linarith

/-- Log-likelihood ratio identity for $\log_2 p(y \mid \mathrm{PL}) - \log_2 p(y)$ at
$y = h s_C(k_A, k_B, l) + n$, cancelling $(\pi N_0)^{-1}$ and $(M_A M_B)^{-1}$ to leave
$\log_2(N) + \log_2(\mathrm{expKernelSumAB} / \mathrm{expKernelSumABL})$. -/
theorem logb_condLevelPDF_sub_logb_marginalOutputPDF_receivedSignal {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
        (receivedSignal h (superimposedSymbol pA kA kB l) n)) -
      Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0
        (receivedSignal h (superimposedSymbol pA kA kB l) n)) =
      Real.logb 2 (N : ℝ) +
        Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n) := by
  have hLevPos := condLevelPDF_pos (pA := pA) (h := h) kA.pos kB.pos hN0 l
    (receivedSignal h (superimposedSymbol pA kA kB l) n)
  have hMargPos := marginalOutputPDF_pos (pA := pA) (h := h) kA.pos kB.pos l.pos hN0
    (receivedSignal h (superimposedSymbol pA kA kB l) n)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.pos.ne'
  have hRatioPos := expKernelSumAB_div_expKernelSumABL_pos pA h N0 kA kB l n
  rw [← Real.logb_div hLevPos.ne' hMargPos.ne',
    condLevelPDF_div_marginalOutputPDF_receivedSignal pA h hN0 kA kB l n,
    Real.logb_mul hN hRatioPos.ne']

/-! ### Differential Entropies, Sample-Averaged Forms, and Gaussian Expectation Bridges -/

/-- The conditional differential entropy
$\mathrm{H}(y \mid \mathrm{PL} = l) =
-\int_{\mathbb{C}} p(y \mid \mathrm{PL} = l)\log_2 p(y \mid \mathrm{PL} = l)\,dy$
for a fixed power level $l \in \mathrm{Fin}\,N$. -/
def condDiffEntropyGivenLevel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) (l : Fin N) : ℝ :=
  -∫ y : ℂ, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
    Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y)

/-- Evaluation formula for `condDiffEntropyGivenLevel`. -/
theorem condDiffEntropyGivenLevel_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (l : Fin N) :
    condDiffEntropyGivenLevel (M_A := M_A) (M_B := M_B) pA h N0 l =
      -∫ y : ℂ, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
        Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y) := (rfl)

/-- The conditional differential entropy
$\mathrm{H}(y \mid \mathrm{PL}) = \frac{1}{N} \sum_{l=0}^{N-1} \mathrm{H}(y \mid \mathrm{PL} = l)$
averaged uniformly over all power levels. -/
def condDiffEntropyLevel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ l : Fin N, condDiffEntropyGivenLevel (M_A := M_A) (M_B := M_B) pA h N0 l

/-- Evaluation formula for `condDiffEntropyLevel`. -/
theorem condDiffEntropyLevel_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) :
    condDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0 =
      (N : ℝ)⁻¹ * ∑ l : Fin N, condDiffEntropyGivenLevel (M_A := M_A) (M_B := M_B) pA h N0 l :=
  (rfl)

/-- The conditional differential entropy
$\mathrm{H}(y \mid s_B = \mathcal{S}_B(k_B), \mathrm{PL} = l) =
-\int_{\mathbb{C}} p(y \mid s_B = \mathcal{S}_B(k_B), \mathrm{PL} = l)
\log_2 p(y \mid s_B = \mathcal{S}_B(k_B), \mathrm{PL} = l)\,dy$
for fixed far-user symbol index $k_B$ and power level $l$. -/
def condDiffEntropyGivenSymbolLevel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kB : Fin M_B) (l : Fin N) : ℝ :=
  -∫ y : ℂ, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
    Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y)

/-- Evaluation formula for `condDiffEntropyGivenSymbolLevel`. -/
theorem condDiffEntropyGivenSymbolLevel_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (kB : Fin M_B) (l : Fin N) :
    condDiffEntropyGivenSymbolLevel (M_A := M_A) pA h N0 kB l =
      -∫ y : ℂ, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
        Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y) := (rfl)

/-- The conditional differential entropy
$\mathrm{H}(y \mid s_B, \mathrm{PL}) =
\frac{1}{N M_B} \sum_{k_B=0}^{M_B-1} \sum_{l=0}^{N-1}
\mathrm{H}(y \mid s_B = \mathcal{S}_B(k_B), \mathrm{PL} = l)$
averaged uniformly over the far-user PAM constellation and power levels. -/
def condDiffEntropySymbolLevel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) : ℝ :=
  ((N : ℝ) * (M_B : ℝ))⁻¹ *
    ∑ kB : Fin M_B, ∑ l : Fin N, condDiffEntropyGivenSymbolLevel (M_A := M_A) pA h N0 kB l

/-- Evaluation formula for `condDiffEntropySymbolLevel`. -/
theorem condDiffEntropySymbolLevel_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) :
    condDiffEntropySymbolLevel (M_A := M_A) (M_B := M_B) pA h N0 =
      ((N : ℝ) * (M_B : ℝ))⁻¹ *
        ∑ kB : Fin M_B, ∑ l : Fin N, condDiffEntropyGivenSymbolLevel (M_A := M_A) pA h N0 kB l :=
  (rfl)

/-- The marginal output differential entropy
$\mathrm{H}(y) = -\int_{\mathbb{C}} p(y)\log_2 p(y)\,dy$. -/
def marginalDiffEntropy {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) : ℝ :=
  -∫ y : ℂ, marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y *
    Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y)

/-- Evaluation formula for `marginalDiffEntropy`. -/
theorem marginalDiffEntropy_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) :
    marginalDiffEntropy (M_A := M_A) (M_B := M_B) pA h N0 =
      -∫ y : ℂ, marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y *
        Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y) := (rfl)

/-- The sample-averaged conditional log-likelihood
$-\frac{1}{M_A M_B N} \sum_{k_A=0}^{M_A-1} \sum_{k_B=0}^{M_B-1} \sum_{l=0}^{N-1}
\log_2 p(h s_C(k_A, k_B, l) + n \mid \mathrm{PL} = l)$ evaluated at noise sample $n$. -/
def sampleCondDiffEntropyLevel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) (n : ℂ) : ℝ :=
  -((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
    ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
      Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
        (receivedSignal h (superimposedSymbol pA kA kB l) n))

/-- Evaluation formula for `sampleCondDiffEntropyLevel`. -/
theorem sampleCondDiffEntropyLevel_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (n : ℂ) :
    sampleCondDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0 n =
      -((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
        ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
          Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
            (receivedSignal h (superimposedSymbol pA kA kB l) n)) := (rfl)

/-- The sample-averaged conditional log-likelihood
$-\frac{1}{M_A M_B N} \sum_{k_A=0}^{M_A-1} \sum_{k_B=0}^{M_B-1} \sum_{l=0}^{N-1}
\log_2 p(h s_C(k_A, k_B, l) + n \mid s_B = \mathcal{S}_B(k_B), \mathrm{PL} = l)$
evaluated at noise sample $n$. -/
def sampleCondDiffEntropySymbolLevel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (n : ℂ) : ℝ :=
  -((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
    ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
      Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
        (receivedSignal h (superimposedSymbol pA kA kB l) n))

/-- Evaluation formula for `sampleCondDiffEntropySymbolLevel`. -/
theorem sampleCondDiffEntropySymbolLevel_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (n : ℂ) :
    sampleCondDiffEntropySymbolLevel (M_A := M_A) (M_B := M_B) pA h N0 n =
      -((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
        ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
          Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
            (receivedSignal h (superimposedSymbol pA kA kB l) n)) := (rfl)

/-- The sample-averaged marginal log-likelihood
$-\frac{1}{M_A M_B N} \sum_{k_A=0}^{M_A-1} \sum_{k_B=0}^{M_B-1} \sum_{l=0}^{N-1}
\log_2 p(h s_C(k_A, k_B, l) + n)$ evaluated at noise sample $n$. -/
def sampleMarginalDiffEntropy {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) (n : ℂ) : ℝ :=
  -((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
    ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
      Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0
        (receivedSignal h (superimposedSymbol pA kA kB l) n))

/-- Evaluation formula for `sampleMarginalDiffEntropy`. -/
theorem sampleMarginalDiffEntropy_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) (n : ℂ) :
    sampleMarginalDiffEntropy (M_A := M_A) (M_B := M_B) pA h N0 n =
      -((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
        ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
          Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0
            (receivedSignal h (superimposedSymbol pA kA kB l) n)) := (rfl)

private lemma integrable_logb_of_exp_bounds {f : ℂ → ℝ} {N0 c M : ℝ}
    (hN0 : 0 < N0) (hc : 0 < c) (hf : Continuous f)
    (hlb : ∀ n, c * Real.exp (-‖n‖ ^ 2 / N0) ≤ f n) (hub : ∀ n, f n ≤ M) :
    Integrable (fun n ↦ Real.logb 2 (f n)) (complexGaussian1D 0 N0) := by
  have hf_pos (n : ℂ) : 0 < f n := lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) (hlb n)
  have hcont : Continuous (fun n ↦ Real.logb 2 (f n)) := by
    simp only [Real.logb]
    exact (Real.continuousOn_log.comp_continuous hf fun n ↦ (hf_pos n).ne').div_const _
  let C₁ : ℝ := |Real.logb 2 c| + |Real.logb 2 M|
  let C₂ : ℝ := (N0 * Real.log 2)⁻¹
  have hint : Integrable (fun n : ℂ ↦ C₁ + C₂ * ‖n‖ ^ 2) (complexGaussian1D 0 N0) :=
    (integrable_const C₁).add ((integrable_norm_sq_complexGaussian1D 0 N0).const_mul C₂)
  refine hint.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun n ↦ ?_)
  have hbound : |Real.logb 2 (f n)| ≤ C₁ + C₂ * ‖n‖ ^ 2 := by
    have hlow := Real.logb_le_logb_of_le one_lt_two (mul_pos hc (Real.exp_pos _)) (hlb n)
    have hhigh := Real.logb_le_logb_of_le one_lt_two (hf_pos n) (hub n)
    have hexp : Real.logb 2 (Real.exp (-‖n‖ ^ 2 / N0)) = -C₂ * ‖n‖ ^ 2 := by
      simp only [C₂, Real.logb, Real.log_exp]; ring
    rw [Real.logb_mul hc.ne' (Real.exp_ne_zero _), hexp] at hlow
    have hB_nn : 0 ≤ C₂ * ‖n‖ ^ 2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le (Real.logb 2 c), abs_nonneg (Real.logb 2 M)],
       by linarith [abs_nonneg (Real.logb 2 c), le_abs_self (Real.logb 2 M)]⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_trans (abs_nonneg _) hbound)]
  exact hbound

/-- For $N_0 > 0$, $n \mapsto \log_2 p(h s_C(k_A, k_B, l) + n \mid s_B = \mathcal{S}_B(k_B),
\mathrm{PL} = l)$ is Bochner integrable under $\mathcal{N}_c(0, N_0)$. -/
theorem integrable_logb_condLevelSymbolPDF_receivedSignal {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Integrable (fun n ↦ Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
      (receivedSignal h (superimposedSymbol pA kA kB l) n)))
      (complexGaussian1D 0 N0) := by
  have hpi := Real.pi_pos
  have hMA : 0 < (M_A : ℝ) := Nat.cast_pos.mpr kA.pos
  refine integrable_logb_of_exp_bounds hN0 (c := (M_A : ℝ)⁻¹ * (Real.pi * N0)⁻¹)
    (M := (Real.pi * N0)⁻¹) (by positivity)
    (by
      simp_rw [receivedSignal_apply]
      exact (continuous_condLevelSymbolPDF pA h N0 kB l).comp (by fun_prop))
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [condLevelSymbolPDF_receivedSignal]
    exact mul_le_mul_of_nonneg_left (exp_neg_norm_sq_le_expKernelSumA pA h N0 kA kB l n)
      (by positivity)
  · rw [condLevelSymbolPDF_receivedSignal]
    exact (mul_le_mul_of_nonneg_left (expKernelSumA_le_cast pA h hN0.le kA kB l n)
      (by positivity)).trans_eq (by field_simp [hMA.ne'])

/-- For $N_0 > 0$, $n \mapsto \log_2 p(h s_C(k_A, k_B, l) + n \mid \mathrm{PL} = l)$ is Bochner
integrable under $\mathcal{N}_c(0, N_0)$. -/
theorem integrable_logb_condLevelPDF_receivedSignal {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Integrable (fun n ↦ Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
      (receivedSignal h (superimposedSymbol pA kA kB l) n)))
      (complexGaussian1D 0 N0) := by
  have hpi := Real.pi_pos
  have hMA : 0 < (M_A : ℝ) := Nat.cast_pos.mpr kA.pos
  have hMB : 0 < (M_B : ℝ) := Nat.cast_pos.mpr kB.pos
  refine integrable_logb_of_exp_bounds hN0 (c := ((M_A : ℝ) * (M_B : ℝ))⁻¹ * (Real.pi * N0)⁻¹)
    (M := (Real.pi * N0)⁻¹) (by positivity)
    (by
      simp_rw [receivedSignal_apply]
      exact (continuous_condLevelPDF pA h N0 l).comp (by fun_prop))
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [condLevelPDF_receivedSignal]
    exact mul_le_mul_of_nonneg_left
      ((exp_neg_norm_sq_le_expKernelSumA pA h N0 kA kB l n).trans
        (expKernelSumA_le_expKernelSumAB pA h N0 kA kB l n)) (by positivity)
  · rw [condLevelPDF_receivedSignal]
    exact (mul_le_mul_of_nonneg_left (expKernelSumAB_le_cast pA h hN0.le kA kB l n)
      (by positivity)).trans_eq (by field_simp [hMA.ne', hMB.ne'])

/-- For $N_0 > 0$, $n \mapsto \log_2 p(h s_C(k_A, k_B, l) + n)$ is Bochner integrable under
$\mathcal{N}_c(0, N_0)$. -/
theorem integrable_logb_marginalOutputPDF_receivedSignal {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Integrable (fun n ↦ Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0
      (receivedSignal h (superimposedSymbol pA kA kB l) n)))
      (complexGaussian1D 0 N0) := by
  have hpi := Real.pi_pos
  have hMA : 0 < (M_A : ℝ) := Nat.cast_pos.mpr kA.pos
  have hMB : 0 < (M_B : ℝ) := Nat.cast_pos.mpr kB.pos
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr l.pos
  refine integrable_logb_of_exp_bounds hN0
    (c := ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ * (Real.pi * N0)⁻¹) (M := (Real.pi * N0)⁻¹)
    (by positivity)
    (by
      simp_rw [receivedSignal_apply]
      exact (continuous_marginalOutputPDF pA h N0).comp (by fun_prop))
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [marginalOutputPDF_receivedSignal]
    exact mul_le_mul_of_nonneg_left
      (((exp_neg_norm_sq_le_expKernelSumA pA h N0 kA kB l n).trans
        (expKernelSumA_le_expKernelSumAB pA h N0 kA kB l n)).trans
        (expKernelSumAB_le_expKernelSumABL pA h N0 kA kB l n)) (by positivity)
  · rw [marginalOutputPDF_receivedSignal]
    exact (mul_le_mul_of_nonneg_left (expKernelSumABL_le_cast pA h hN0.le kA kB l n)
      (by positivity)).trans_eq (by field_simp [hMA.ne', hMB.ne', hN.ne'])

/-- For $N_0 > 0$, `sampleCondDiffEntropyLevel` is integrable under $\mathcal{N}_c(0, N_0)$. -/
theorem integrable_sampleCondDiffEntropyLevel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ)
    {N0 : ℝ} (hN0 : 0 < N0) :
    Integrable (sampleCondDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0)
      (complexGaussian1D 0 N0) := by
  rw [funext (sampleCondDiffEntropyLevel_def pA h N0)]
  exact (integrable_finsetSum Finset.univ fun kA _ ↦ integrable_finsetSum Finset.univ fun kB _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦
      integrable_logb_condLevelPDF_receivedSignal pA h hN0 kA kB l).const_mul _

/-- For $N_0 > 0$, `sampleCondDiffEntropySymbolLevel` is integrable under
$\mathcal{N}_c(0, N_0)$. -/
theorem integrable_sampleCondDiffEntropySymbolLevel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ)
    {N0 : ℝ} (hN0 : 0 < N0) :
    Integrable (sampleCondDiffEntropySymbolLevel (M_A := M_A) (M_B := M_B) pA h N0)
      (complexGaussian1D 0 N0) := by
  rw [funext (sampleCondDiffEntropySymbolLevel_def pA h N0)]
  exact (integrable_finsetSum Finset.univ fun kA _ ↦ integrable_finsetSum Finset.univ fun kB _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦
      integrable_logb_condLevelSymbolPDF_receivedSignal pA h hN0 kA kB l).const_mul _

/-- For $N_0 > 0$, `sampleMarginalDiffEntropy` is integrable under $\mathcal{N}_c(0, N_0)$. -/
theorem integrable_sampleMarginalDiffEntropy {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ)
    {N0 : ℝ} (hN0 : 0 < N0) :
    Integrable (sampleMarginalDiffEntropy (M_A := M_A) (M_B := M_B) pA h N0)
      (complexGaussian1D 0 N0) := by
  rw [funext (sampleMarginalDiffEntropy_def pA h N0)]
  exact (integrable_finsetSum Finset.univ fun kA _ ↦ integrable_finsetSum Finset.univ fun kB _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦
      integrable_logb_marginalOutputPDF_receivedSignal pA h hN0 kA kB l).const_mul _

/-- For $N_0 > 0$, $y \mapsto p(y \mid s_B = \mathcal{S}_B(k_B), \mathrm{PL} = l) g(y)$ is
Lebesgue integrable whenever every shifted $n \mapsto g(h s_C(k_A, k_B, l) + n)$ is integrable
under $\mathcal{N}_c(0, N_0)$. -/
theorem integrable_condLevelSymbolPDF_mul_of_shifted {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (kB : Fin M_B) (l : Fin N) (g : ℂ → ℝ)
    (hg : ∀ kA : Fin M_A,
      Integrable (fun n ↦ g (receivedSignal h (superimposedSymbol pA kA kB l) n))
        (complexGaussian1D 0 N0)) :
    Integrable (fun y : ℂ ↦ condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y * g y)
      (volume : Measure ℂ) := by
  have heq : (fun y : ℂ ↦ condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y * g y) =
      fun y ↦ (M_A : ℝ)⁻¹ * ∑ kA : Fin M_A, awgnConditionalPDF pA h N0 kA kB l y * g y := by
    funext y; rw [condLevelSymbolPDF_def, mul_assoc, Finset.sum_mul]
  rw [heq]
  refine (integrable_finsetSum Finset.univ fun kA _ ↦ ?_).const_mul _
  simp_rw [awgnConditionalPDF_def]
  exact (integrable_complexGaussianDensity_mul_iff (h * superimposedSymbol pA kA kB l) hN0 g).mpr
    (by simpa only [receivedSignal_apply] using hg kA)

/-- Expectation transfer for `condLevelSymbolPDF`: integrating against
$p(y \mid s_B = \mathcal{S}_B(k_B), \mathrm{PL} = l)$ over $\mathbb{C}$ equals the uniform average
over $k_A$ of expectations of $n \mapsto g(h s_C(k_A, k_B, l) + n)$ under
$\mathcal{N}_c(0, N_0)$. -/
theorem integral_condLevelSymbolPDF_mul {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (kB : Fin M_B) (l : Fin N) (g : ℂ → ℝ)
    (hg : ∀ kA : Fin M_A,
      Integrable (fun n ↦ g (receivedSignal h (superimposedSymbol pA kA kB l) n))
        (complexGaussian1D 0 N0)) :
    (∫ y : ℂ, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y * g y) =
      (M_A : ℝ)⁻¹ * ∑ kA : Fin M_A,
        ∫ n, g (receivedSignal h (superimposedSymbol pA kA kB l) n)
          ∂complexGaussian1D 0 N0 := by
  have heq (y : ℂ) : condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y * g y =
      (M_A : ℝ)⁻¹ * ∑ kA : Fin M_A, awgnConditionalPDF pA h N0 kA kB l y * g y := by
    rw [condLevelSymbolPDF_def, mul_assoc, Finset.sum_mul]
  have hint (kA : Fin M_A) :
      Integrable (fun y : ℂ ↦ awgnConditionalPDF pA h N0 kA kB l y * g y)
        (volume : Measure ℂ) := by
    simp_rw [awgnConditionalPDF_def]
    exact (integrable_complexGaussianDensity_mul_iff (h * superimposedSymbol pA kA kB l) hN0 g).mpr
      (by simpa only [receivedSignal_apply] using hg kA)
  simp_rw [heq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun kA _ ↦ hint kA]
  simp_rw [awgnConditionalPDF_def, integral_complexGaussianDensity_mul _ hN0,
    ← receivedSignal_apply]

/-- For $N_0 > 0$, $y \mapsto p(y \mid \mathrm{PL} = l) g(y)$ is Lebesgue integrable whenever
every shifted $n \mapsto g(h s_C(k_A, k_B, l) + n)$ is integrable under $\mathcal{N}_c(0, N_0)$. -/
theorem integrable_condLevelPDF_mul_of_shifted {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (l : Fin N) (g : ℂ → ℝ)
    (hg : ∀ (kA : Fin M_A) (kB : Fin M_B),
      Integrable (fun n ↦ g (receivedSignal h (superimposedSymbol pA kA kB l) n))
        (complexGaussian1D 0 N0)) :
    Integrable (fun y : ℂ ↦ condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y * g y)
      (volume : Measure ℂ) := by
  have heq : (fun y : ℂ ↦ condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y * g y) =
      fun y ↦ (M_B : ℝ)⁻¹ *
        ∑ kB : Fin M_B, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y * g y := by
    funext y; rw [condLevelPDF_eq_avg_condLevelSymbolPDF, mul_assoc, Finset.sum_mul]
  rw [heq]
  exact (integrable_finsetSum Finset.univ fun kB _ ↦
    integrable_condLevelSymbolPDF_mul_of_shifted pA h hN0 kB l g fun kA ↦ hg kA kB).const_mul _

/-- Expectation transfer for `condLevelPDF`: integrating against $p(y \mid \mathrm{PL} = l)$ over
$\mathbb{C}$ equals the uniform average over $(k_A, k_B)$ of expectations of
$n \mapsto g(h s_C(k_A, k_B, l) + n)$ under $\mathcal{N}_c(0, N_0)$. -/
theorem integral_condLevelPDF_mul {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (l : Fin N) (g : ℂ → ℝ)
    (hg : ∀ (kA : Fin M_A) (kB : Fin M_B),
      Integrable (fun n ↦ g (receivedSignal h (superimposedSymbol pA kA kB l) n))
        (complexGaussian1D 0 N0)) :
    (∫ y : ℂ, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y * g y) =
      ((M_A : ℝ) * (M_B : ℝ))⁻¹ * ∑ kA : Fin M_A, ∑ kB : Fin M_B,
        ∫ n, g (receivedSignal h (superimposedSymbol pA kA kB l) n)
          ∂complexGaussian1D 0 N0 := by
  have heq (y : ℂ) : condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y * g y =
      (M_B : ℝ)⁻¹ * ∑ kB : Fin M_B, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y * g y := by
    rw [condLevelPDF_eq_avg_condLevelSymbolPDF, mul_assoc, Finset.sum_mul]
  simp_rw [heq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun kB _ ↦
    integrable_condLevelSymbolPDF_mul_of_shifted pA h hN0 kB l g fun kA ↦ hg kA kB]
  simp_rw [integral_condLevelSymbolPDF_mul pA h hN0 _ l g (fun kA ↦ hg kA _), ← Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [mul_inv_rev]; ring

/-- For $N_0 > 0$, $y \mapsto p(y \mid s_B, \mathrm{PL})\log_2 p(y \mid s_B, \mathrm{PL})$ is
Lebesgue integrable over $\mathbb{C}$. -/
theorem integrable_condLevelSymbolPDF_mul_logb {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (kB : Fin M_B) (l : Fin N) :
    Integrable (fun y : ℂ ↦ condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
      Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y)) (volume : Measure ℂ) :=
  integrable_condLevelSymbolPDF_mul_of_shifted pA h hN0 kB l _ fun kA ↦
    integrable_logb_condLevelSymbolPDF_receivedSignal pA h hN0 kA kB l

/-- For $N_0 > 0$, $y \mapsto p(y \mid \mathrm{PL})\log_2 p(y \mid \mathrm{PL})$ is Lebesgue
integrable over $\mathbb{C}$. -/
theorem integrable_condLevelPDF_mul_logb {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) (l : Fin N) :
    Integrable (fun y : ℂ ↦ condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
      Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y)) (volume : Measure ℂ) :=
  integrable_condLevelPDF_mul_of_shifted pA h hN0 l _ fun kA kB ↦
    integrable_logb_condLevelPDF_receivedSignal pA h hN0 kA kB l

/-- For $N_0 > 0$, $y \mapsto p(y)\log_2 p(y)$ is Lebesgue integrable over $\mathbb{C}$. -/
theorem integrable_marginalOutputPDF_mul_logb {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) :
    Integrable (fun y : ℂ ↦ marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y *
      Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y))
      (volume : Measure ℂ) := by
  have heq : (fun y : ℂ ↦ marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y *
        Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y)) =
      fun y ↦ (N : ℝ)⁻¹ * ∑ l : Fin N, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
        Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y) := by
    funext y; rw [marginalOutputPDF_eq_avg_condLevelPDF, mul_assoc, Finset.sum_mul]
  rw [heq]
  exact (integrable_finsetSum Finset.univ fun l _ ↦
    integrable_condLevelPDF_mul_of_shifted pA h hN0 l _ fun kA kB ↦
      integrable_logb_marginalOutputPDF_receivedSignal pA h hN0 kA kB l).const_mul _

private lemma integral_tripleSum_centeredGaussian {N M_A M_B : ℕ} {N0 : ℝ}
    (f : Fin M_A → Fin M_B → Fin N → ℂ → ℝ)
    (hf : ∀ kA kB l, Integrable (f kA kB l) (complexGaussian1D 0 N0)) :
    (∫ n, (∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N, f kA kB l n)
        ∂complexGaussian1D 0 N0) =
      ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
        ∫ n, f kA kB l n ∂complexGaussian1D 0 N0 := by
  rw [integral_finsetSum Finset.univ fun kA _ ↦
    integrable_finsetSum Finset.univ fun kB _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      hf kA kB l]
  simp_rw [integral_finsetSum Finset.univ fun kB _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hf _ kB l,
    integral_finsetSum Finset.univ fun l _ ↦ hf _ _ l]

/-- Exact Lebesgue-to-Gaussian expectation bridge for $\mathrm{H}(y \mid \mathrm{PL})$: for
$N_0 > 0$, the Lebesgue conditional differential entropy `condDiffEntropyLevel` equals the
expectation of `sampleCondDiffEntropyLevel` under $\mathcal{N}_c(0, N_0)$. -/
theorem condDiffEntropyLevel_eq_integral_sample {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) :
    condDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0 =
      ∫ n, sampleCondDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0 n
        ∂complexGaussian1D 0 N0 := by
  have hgiven (l : Fin N) :
      condDiffEntropyGivenLevel (M_A := M_A) (M_B := M_B) pA h N0 l =
        -((M_A : ℝ) * (M_B : ℝ))⁻¹ * ∑ kA : Fin M_A, ∑ kB : Fin M_B,
          ∫ n, Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
              (receivedSignal h (superimposedSymbol pA kA kB l) n))
            ∂complexGaussian1D 0 N0 := by
    rw [condDiffEntropyGivenLevel_def,
      integral_condLevelPDF_mul pA h hN0 l
        (fun y ↦ Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y))
        (fun kA kB ↦ integrable_logb_condLevelPDF_receivedSignal pA h hN0 kA kB l),
      neg_mul]
  rw [condDiffEntropyLevel_def]
  simp_rw [hgiven, sampleCondDiffEntropyLevel_def, ← Finset.mul_sum]
  rw [integral_const_mul, integral_tripleSum_centeredGaussian _ fun kA kB l ↦
    integrable_logb_condLevelPDF_receivedSignal pA h hN0 kA kB l]
  have hcomm :
      (∑ l : Fin N, ∑ kA : Fin M_A, ∑ kB : Fin M_B,
        ∫ n, Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
            (receivedSignal h (superimposedSymbol pA kA kB l) n))
          ∂complexGaussian1D 0 N0) =
      ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
        ∫ n, Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
            (receivedSignal h (superimposedSymbol pA kA kB l) n))
          ∂complexGaussian1D 0 N0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm]; simp only [mul_inv_rev]; ring

/-- Exact Lebesgue-to-Gaussian expectation bridge for $\mathrm{H}(y \mid s_B, \mathrm{PL})$: for
$N_0 > 0$, the Lebesgue conditional differential entropy `condDiffEntropySymbolLevel` equals the
expectation of `sampleCondDiffEntropySymbolLevel` under $\mathcal{N}_c(0, N_0)$. -/
theorem condDiffEntropySymbolLevel_eq_integral_sample {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) :
    condDiffEntropySymbolLevel (M_A := M_A) (M_B := M_B) pA h N0 =
      ∫ n, sampleCondDiffEntropySymbolLevel (M_A := M_A) (M_B := M_B) pA h N0 n
        ∂complexGaussian1D 0 N0 := by
  have hgiven (kB : Fin M_B) (l : Fin N) :
      condDiffEntropyGivenSymbolLevel (M_A := M_A) pA h N0 kB l =
        -(M_A : ℝ)⁻¹ * ∑ kA : Fin M_A,
          ∫ n, Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
              (receivedSignal h (superimposedSymbol pA kA kB l) n))
            ∂complexGaussian1D 0 N0 := by
    rw [condDiffEntropyGivenSymbolLevel_def,
      integral_condLevelSymbolPDF_mul pA h hN0 kB l
        (fun y ↦ Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y))
        (fun kA ↦ integrable_logb_condLevelSymbolPDF_receivedSignal pA h hN0 kA kB l),
      neg_mul]
  rw [condDiffEntropySymbolLevel_def]
  simp_rw [hgiven, sampleCondDiffEntropySymbolLevel_def, ← Finset.mul_sum]
  rw [integral_const_mul, integral_tripleSum_centeredGaussian _ fun kA kB l ↦
    integrable_logb_condLevelSymbolPDF_receivedSignal pA h hN0 kA kB l]
  have hcomm :
      (∑ kB : Fin M_B, ∑ l : Fin N, ∑ kA : Fin M_A,
        ∫ n, Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
            (receivedSignal h (superimposedSymbol pA kA kB l) n))
          ∂complexGaussian1D 0 N0) =
      ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
        ∫ n, Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
            (receivedSignal h (superimposedSymbol pA kA kB l) n))
          ∂complexGaussian1D 0 N0 := by
    calc
      (∑ kB : Fin M_B, ∑ l : Fin N, ∑ kA : Fin M_A, _)
        = ∑ kB : Fin M_B, ∑ kA : Fin M_A, ∑ l : Fin N, _ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N, _ := Finset.sum_comm
  rw [hcomm]; simp only [mul_inv_rev]; ring

/-- Exact Lebesgue-to-Gaussian expectation bridge for $\mathrm{H}(y)$: for $N_0 > 0$, the
Lebesgue marginal differential entropy `marginalDiffEntropy` equals the expectation of
`sampleMarginalDiffEntropy` under $\mathcal{N}_c(0, N_0)$. -/
theorem marginalDiffEntropy_eq_integral_sample {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ} (hN0 : 0 < N0) :
    marginalDiffEntropy (M_A := M_A) (M_B := M_B) pA h N0 =
      ∫ n, sampleMarginalDiffEntropy (M_A := M_A) (M_B := M_B) pA h N0 n
        ∂complexGaussian1D 0 N0 := by
  have hlevel (l : Fin N) :
      (∫ y : ℂ, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
          Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y)) =
        ((M_A : ℝ) * (M_B : ℝ))⁻¹ * ∑ kA : Fin M_A, ∑ kB : Fin M_B,
          ∫ n, Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0
              (receivedSignal h (superimposedSymbol pA kA kB l) n))
            ∂complexGaussian1D 0 N0 :=
    integral_condLevelPDF_mul pA h hN0 l
      (fun y ↦ Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y))
      (fun kA kB ↦ integrable_logb_marginalOutputPDF_receivedSignal pA h hN0 kA kB l)
  rw [marginalDiffEntropy_def]
  have heq (y : ℂ) : marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y *
        Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y) =
      (N : ℝ)⁻¹ * ∑ l : Fin N, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
        Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y) := by
    rw [marginalOutputPDF_eq_avg_condLevelPDF, mul_assoc, Finset.sum_mul]
  simp_rw [heq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦
    integrable_condLevelPDF_mul_of_shifted pA h hN0 l _ fun kA kB ↦
      integrable_logb_marginalOutputPDF_receivedSignal pA h hN0 kA kB l]
  simp_rw [hlevel, sampleMarginalDiffEntropy_def, ← Finset.mul_sum]
  rw [integral_const_mul, integral_tripleSum_centeredGaussian _ fun kA kB l ↦
    integrable_logb_marginalOutputPDF_receivedSignal pA h hN0 kA kB l]
  have hcomm :
      (∑ l : Fin N, ∑ kA : Fin M_A, ∑ kB : Fin M_B,
        ∫ n, Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0
            (receivedSignal h (superimposedSymbol pA kA kB l) n))
          ∂complexGaussian1D 0 N0) =
      ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
        ∫ n, Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0
            (receivedSignal h (superimposedSymbol pA kA kB l) n))
          ∂complexGaussian1D 0 N0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm]; simp only [mul_inv_rev]; ring

/-! ### Pointwise Sample-Entropy Differences and Un-Negated Sign Disproof -/

/-- Subtracting `sampleCondDiffEntropySymbolLevel` from `sampleCondDiffEntropyLevel` at any noise
realization $n$ yields $\log_2(M_B)$ minus the uniform average of
$\log_2(\mathrm{expKernelSumAB} / \mathrm{expKernelSumA})$. -/
theorem sampleCondDiffEntropyLevel_sub_symbolLevel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ)
    {N0 : ℝ} (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) (n : ℂ) :
    sampleCondDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0 n -
      sampleCondDiffEntropySymbolLevel (M_A := M_A) (M_B := M_B) pA h N0 n =
      Real.logb 2 (M_B : ℝ) -
        ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
          ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
            Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n) := by
  rw [sampleCondDiffEntropyLevel_def, sampleCondDiffEntropySymbolLevel_def,
    neg_mul, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,
    logb_condLevelSymbolPDF_sub_logb_condLevelPDF_receivedSignal pA h hN0]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hMA0 : (M_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMA.ne'
  have hMB0 : (M_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMB.ne'
  have hN0' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hMA0, hMB0, hN0']

/-- Subtracting `sampleCondDiffEntropyLevel` from `sampleMarginalDiffEntropy` at any noise
realization $n$ yields $\log_2(N)$ plus the uniform average of
$\log_2(\mathrm{expKernelSumAB} / \mathrm{expKernelSumABL})$. -/
theorem sampleMarginalDiffEntropy_sub_level {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ)
    {N0 : ℝ} (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) (n : ℂ) :
    sampleMarginalDiffEntropy (M_A := M_A) (M_B := M_B) pA h N0 n -
      sampleCondDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0 n =
      Real.logb 2 (N : ℝ) +
        ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
          ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
            Real.logb 2
              (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n) := by
  rw [sampleMarginalDiffEntropy_def, sampleCondDiffEntropyLevel_def,
    neg_mul, neg_mul, sub_neg_eq_add, neg_add_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,
    logb_condLevelPDF_sub_logb_marginalOutputPDF_receivedSignal pA h hN0]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hMA0 : (M_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMA.ne'
  have hMB0 : (M_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMB.ne'
  have hN0' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hMA0, hMB0, hN0']

/-- The un-negated sample-averaged log-likelihood expression
$\frac{1}{M_A M_B N} \sum_{k_A, k_B, l} \log_2 p(h s_C(k_A, k_B, l) + n \mid \mathrm{PL} = l)$
without the leading minus sign at noise sample $n$. -/
def sampleCondDiffEntropyLevelLiteral {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (n : ℂ) : ℝ :=
  ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
    ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
      Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
        (receivedSignal h (superimposedSymbol pA kA kB l) n))

/-- Evaluation formula for `sampleCondDiffEntropyLevelLiteral`. -/
theorem sampleCondDiffEntropyLevelLiteral_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (n : ℂ) :
    sampleCondDiffEntropyLevelLiteral (M_A := M_A) (M_B := M_B) pA h N0 n =
      ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
        ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
          Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l
            (receivedSignal h (superimposedSymbol pA kA kB l) n)) := (rfl)

/-- The un-negated sample-averaged log-likelihood expression
$\frac{1}{M_A M_B N} \sum_{k_A, k_B, l}
\log_2 p(h s_C(k_A, k_B, l) + n \mid s_B = \mathcal{S}_B(k_B), \mathrm{PL} = l)$
without the leading minus sign at noise sample $n$. -/
def sampleCondDiffEntropySymbolLevelLiteral {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ)
    (n : ℂ) : ℝ :=
  ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
    ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
      Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
        (receivedSignal h (superimposedSymbol pA kA kB l) n))

/-- Evaluation formula for `sampleCondDiffEntropySymbolLevelLiteral`. -/
theorem sampleCondDiffEntropySymbolLevelLiteral_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ)
    (N0 : ℝ) (n : ℂ) :
    sampleCondDiffEntropySymbolLevelLiteral (M_A := M_A) (M_B := M_B) pA h N0 n =
      ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
        ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
          Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l
            (receivedSignal h (superimposedSymbol pA kA kB l) n)) := (rfl)

/-- Omitting the leading minus sign reverses the sign of the sample-averaged conditional
differential entropy difference at every noise realization $n$. -/
theorem sampleCondDiffEntropyLevelLiteral_sub_symbolLevelLiteral {N M_A M_B : ℕ}
    (pA : Fin N → ℝ) (h : ℂ) (N0 : ℝ) (n : ℂ) :
    sampleCondDiffEntropyLevelLiteral (M_A := M_A) (M_B := M_B) pA h N0 n -
      sampleCondDiffEntropySymbolLevelLiteral (M_A := M_A) (M_B := M_B) pA h N0 n =
      -(sampleCondDiffEntropyLevel (M_A := M_A) (M_B := M_B) pA h N0 n -
        sampleCondDiffEntropySymbolLevel (M_A := M_A) (M_B := M_B) pA h N0 n) := by
  rw [sampleCondDiffEntropyLevelLiteral_def, sampleCondDiffEntropySymbolLevelLiteral_def,
    sampleCondDiffEntropyLevel_def, sampleCondDiffEntropySymbolLevel_def]
  ring

private lemma exp_norm_sq_diff_lt_of_tenth {N : ℕ} {pA : Fin N → ℝ} {h : ℂ} {N0 : ℝ}
    (hh : h ≠ 0) (hN0 : 0 < N0) {l : Fin N} (hp : pA l = 1 / 10)
    (kA iA kB iB : Fin 2) (hdiff : iB ≠ kB) :
    Real.exp (-‖h * superimposedSymbol pA kA kB l - h * superimposedSymbol pA iA iB l‖ ^ 2 / N0) <
      Real.exp (-‖h * superimposedSymbol pA kA kB l -
        h * superimposedSymbol pA iA kB l‖ ^ 2 / N0) := by
  have hnorm_fac (a b c d : Fin 2) :
      ‖h * superimposedSymbol pA a b l - h * superimposedSymbol pA c d l‖ ^ 2 =
        ‖h‖ ^ 2 * (Real.sqrt (pA l) * (pamPoint 2 a - pamPoint 2 c) +
          Real.sqrt (1 - pA l) * (pamPoint 2 b - pamPoint 2 d)) ^ 2 := by
    have hfac : h * superimposedSymbol pA a b l - h * superimposedSymbol pA c d l =
        h * phaseRotationFactor N l * ((Real.sqrt (pA l) * (pamPoint 2 a - pamPoint 2 c) +
          Real.sqrt (1 - pA l) * (pamPoint 2 b - pamPoint 2 d) : ℝ) : ℂ) := by
      simp only [superimposedSymbol_def, alphaA_eq, alphaB_eq]; push_cast; ring
    rw [hfac, norm_mul, norm_mul, norm_phaseRotationFactor, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm_fac, hnorm_fac, sub_self, mul_zero, add_zero, hp]
  have hs9 : Real.sqrt (1 - 1 / 10) = 3 * Real.sqrt (1 / 10) := by
    rw [show (1 - 1 / 10 : ℝ) = (3 : ℝ) ^ 2 * (1 / 10) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlt :
      (Real.sqrt (1 / 10) * (pamPoint 2 kA - pamPoint 2 iA)) ^ 2 <
        (Real.sqrt (1 / 10) * (pamPoint 2 kA - pamPoint 2 iA) +
          Real.sqrt (1 - 1 / 10) * (pamPoint 2 kB - pamPoint 2 iB)) ^ 2 := by
    rw [hs9]
    fin_cases kA <;> fin_cases iA <;> fin_cases kB <;> fin_cases iB <;>
      simp_all [pamPoint_two_zero, pamPoint_two_one] <;> ring_nf <;> norm_num
  have hh2 : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hh2) hN0

/-- On the two-level $2$-PAM profile `![1 / 10, 1 / 10]` with any nonzero channel $h \ne 0$ and
$N_0 > 0$, at $n = 0$ the negated sample-entropy difference is strictly positive whereas the
un-negated difference is strictly negative. -/
theorem sampleCondDiffEntropyLevelLiteral_sub_symbolLevelLiteral_neg {h : ℂ} {N0 : ℝ}
    (hh : h ≠ 0) (hN0 : 0 < N0) :
    sampleCondDiffEntropyLevelLiteral (M_A := 2) (M_B := 2) ![(1 / 10 : ℝ), 1 / 10] h N0 0 -
        sampleCondDiffEntropySymbolLevelLiteral
          (M_A := 2) (M_B := 2) ![(1 / 10 : ℝ), 1 / 10] h N0 0 < 0 ∧
      0 < sampleCondDiffEntropyLevel (M_A := 2) (M_B := 2) ![(1 / 10 : ℝ), 1 / 10] h N0 0 -
        sampleCondDiffEntropySymbolLevel (M_A := 2) (M_B := 2) ![(1 / 10 : ℝ), 1 / 10] h N0 0 := by
  let pA : Fin 2 → ℝ := ![(1 / 10 : ℝ), 1 / 10]
  have hp (l : Fin 2) : pA l = 1 / 10 := by fin_cases l <;> rfl
  have hlog_lt (kA kB l : Fin 2) :
      Real.logb 2 (expKernelSumAB pA h N0 kA kB l 0 / expKernelSumA pA h N0 kA kB l 0) < 1 := by
    have hAB_lt : expKernelSumAB pA h N0 kA kB l 0 < 2 * expKernelSumA pA h N0 kA kB l 0 := by
      fin_cases kB <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, expKernelSumAB_def, expKernelSumA_def,
          Fin.sum_univ_two, add_zero]
      · linarith [exp_norm_sq_diff_lt_of_tenth hh hN0 (hp l) kA 0 0 1 (by decide),
          exp_norm_sq_diff_lt_of_tenth hh hN0 (hp l) kA 1 0 1 (by decide)]
      · linarith [exp_norm_sq_diff_lt_of_tenth hh hN0 (hp l) kA 0 1 0 (by decide),
          exp_norm_sq_diff_lt_of_tenth hh hN0 (hp l) kA 1 1 0 (by decide)]
    rw [← Real.logb_self_eq_one (b := 2) one_lt_two]
    exact (Real.strictMonoOn_logb one_lt_two)
      (div_pos (expKernelSumAB_pos pA h N0 kA kB l 0) (expKernelSumA_pos pA h N0 kA kB l 0))
      (by norm_num) ((div_lt_iff₀ (expKernelSumA_pos pA h N0 kA kB l 0)).mpr hAB_lt)
  have hrep_pos :
      0 < sampleCondDiffEntropyLevel (M_A := 2) (M_B := 2) pA h N0 0 -
        sampleCondDiffEntropySymbolLevel (M_A := 2) (M_B := 2) pA h N0 0 := by
    rw [sampleCondDiffEntropyLevel_sub_symbolLevel pA h (by decide) (by decide) (by decide) hN0 0]
    simp only [Fin.sum_univ_two, Fin.isValue, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    norm_num
    linarith [hlog_lt 0 0 0, hlog_lt 0 0 1, hlog_lt 0 1 0, hlog_lt 0 1 1,
      hlog_lt 1 0 0, hlog_lt 1 0 1, hlog_lt 1 1 0, hlog_lt 1 1 1]
  have hlit :=
    sampleCondDiffEntropyLevelLiteral_sub_symbolLevelLiteral (M_A := 2) (M_B := 2) pA h N0 0
  exact ⟨by linarith, hrep_pos⟩

end Papers.arxiv_2107_12668
