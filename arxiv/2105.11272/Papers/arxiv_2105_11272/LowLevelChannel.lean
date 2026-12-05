module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, "A Practical Consideration on Convex
Mutual Information", arXiv:2105.11272 (v1), https://arxiv.org/abs/2105.11272. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Papers.arxiv_2105_11272.Constellation
public import Papers.arxiv_2105_11272.GaussianChannel

/-!
# Low-Level Equivalent QPSK AWGN Channel, Markov Kernels, and LLR/PDF Bridge

This module formalizes the full QPSK AWGN channel kernel, the high-level conditional QPSK channel
kernel, the low-level equivalent QPSK channel kernel `Bool ↝ ℂ`, its conditional planar densities
$P_{Y \mid V^L}(y \mid v^L)$, marginalization from the conditional high-level QPSK channel over a
uniform high-level bit $v^H$, the link between the low-level soft-decision LLR and the conditional
densities, and the exact equivalence between bit-valued low-level mutual information $I(V^L; Y)$
and `InformationTheory.channelMutualInfo`.

## Main declarations

- `Papers.arxiv_2105_11272.qpskLowCondPDFReal`,
  `Papers.arxiv_2105_11272.qpskLowCondPDFReal_def`,
  `Papers.arxiv_2105_11272.qpskLowCondPDFReal_eq_constellationMixtureDensity`,
  `Papers.arxiv_2105_11272.qpskLowCondPDFReal_false`,
  `Papers.arxiv_2105_11272.qpskLowCondPDFReal_true`,
  `Papers.arxiv_2105_11272.measurable_qpskLowCondPDFReal`,
  `Papers.arxiv_2105_11272.qpskLowCondPDFReal_pos`,
  `Papers.arxiv_2105_11272.qpskLowCondPDFReal_nonneg`,
  `Papers.arxiv_2105_11272.integrable_qpskLowCondPDFReal`,
  `Papers.arxiv_2105_11272.integral_qpskLowCondPDFReal_eq_one`: real-valued conditional planar
  densities $P_{Y \mid V^L}(y \mid v^L)$ for the low-level QPSK split and bridge to
  `InformationTheory.constellationMixtureDensity`.
- `Papers.arxiv_2105_11272.qpskLowMixPDFReal`,
  `Papers.arxiv_2105_11272.qpskLowMixPDFReal_def`,
  `Papers.arxiv_2105_11272.qpskLowMixPDFReal_pos`,
  `Papers.arxiv_2105_11272.qpskLowMixPDFReal_nonneg`,
  `Papers.arxiv_2105_11272.measurable_qpskLowMixPDFReal`,
  `Papers.arxiv_2105_11272.integrable_qpskLowMixPDFReal`,
  `Papers.arxiv_2105_11272.qpskLowChannel_comp_uniform`: uniform-input mixture density and
  output marginal measure for `Papers.arxiv_2105_11272.qpskLowChannel`.
- `Papers.arxiv_2105_11272.qpskLowCondPDF`, `Papers.arxiv_2105_11272.qpskLowCondPDF_def`,
  `Papers.arxiv_2105_11272.measurable_qpskLowCondPDF`,
  `Papers.arxiv_2105_11272.toReal_qpskLowCondPDF`,
  `Papers.arxiv_2105_11272.qpskLowCondMeasure`,
  `Papers.arxiv_2105_11272.qpskLowCondMeasure_def`,
  `Papers.arxiv_2105_11272.isProbabilityMeasure_qpskLowCondMeasure`,
  `Papers.arxiv_2105_11272.qpskLowChannel`, `Papers.arxiv_2105_11272.qpskLowChannel_def`,
  `Papers.arxiv_2105_11272.qpskLowChannel_apply`,
  `Papers.arxiv_2105_11272.isMarkovKernel_qpskLowChannel`: extended densities, conditional
  probability measures, and Markov kernel `Bool ↝ ℂ` for the low-level equivalent AWGN channel.
- `Papers.arxiv_2105_11272.qpskLowLLR_eq_log_condPDF_div`: exact identity expressing
  `Papers.arxiv_2105_11272.qpskLowLLR` as the log ratio of the low-level conditional planar
  densities for $v^L = 0$ and $v^L = 1$.
- `Papers.arxiv_2105_11272.qpskChannel`, `Papers.arxiv_2105_11272.qpskChannel_def`,
  `Papers.arxiv_2105_11272.qpskChannel_apply`,
  `Papers.arxiv_2105_11272.qpskChannel_apply_eq_complexAWGNKernel`,
  `Papers.arxiv_2105_11272.isMarkovKernel_qpskChannel`,
  `Papers.arxiv_2105_11272.qpskHighChannel`, `Papers.arxiv_2105_11272.qpskHighChannel_def`,
  `Papers.arxiv_2105_11272.qpskHighChannel_apply`,
  `Papers.arxiv_2105_11272.qpskHighChannel_apply_eq_complexAWGNKernel`,
  `Papers.arxiv_2105_11272.isMarkovKernel_qpskHighChannel`,
  `Papers.arxiv_2105_11272.qpskLowChannel_apply_eq_lintegral_qpskChannel`: full QPSK channel
  kernel `Bool × Bool ↝ ℂ`, high-level conditional QPSK channel kernel `Bool ↝ ℂ`, bridge
  identities to `InformationTheory.complexAWGNKernel`, and marginal reduction to the low-level
  equivalent channel under uniform $v^H$.
- `Papers.arxiv_2105_11272.qpskLowChannelMutualInfo`,
  `Papers.arxiv_2105_11272.qpskLowChannelMutualInfo_def`,
  `Papers.arxiv_2105_11272.channelMutualInfo_qpskLowChannel_ne_top`,
  `Papers.arxiv_2105_11272.qpskLowChannelMutualInfo_eq_channelMutualInfo`: bit-valued low-level
  mutual information $I(V^L; Y)$ and exact equivalence with `InformationTheory.channelMutualInfo`
  under uniform binary input.

## Source correspondence

Formalizes Section I (lines 49–106) and the LLR/density link of Section II-B (lines 222–228) of
`arXiv:2105.11272v1` (`convex-09.tex`):

- Section I, Fig. 1a–1c & Eq. ``: `qpskChannel`, `qpskHighChannel`,
  `qpskLowChannel`, `qpskLowChannel_apply_eq_lintegral_qpskChannel`.
- Section I, Eqs. `` and ``: `qpskLowCondPDFReal`,
  `qpskLowCondPDFReal_false`, `qpskLowCondPDFReal_true`.
- Section I, Eq. ``: `qpskLowChannelMutualInfo`,
  `qpskLowChannelMutualInfo_eq_channelMutualInfo`.
- Section II-B, Eq. `` linked to Eqs. ``–``:
  `qpskLowLLR_eq_log_condPDF_div`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder ENNReal NNReal

/-! ### Low-Level Equivalent AWGN Channel and Conditional Densities -/

section LowLevelChannel

/-- Real-valued planar conditional density $P_{Y \mid V^L}(y \mid v^L)$ for the low-level
equivalent QPSK channel over circularly symmetric complex AWGN of variance $\sigma^2$. -/
@[expose] def qpskLowCondPDFReal (A σ : ℝ) (vL : Bool) (y : ℂ) : ℝ :=
  (1 / 2 : ℝ) * (complexGaussian1DPDFReal (qpskMap A vL false) σ y +
    complexGaussian1DPDFReal (qpskMap A vL true) σ y)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskLowCondPDFReal`. -/
theorem qpskLowCondPDFReal_def (A σ : ℝ) (vL : Bool) (y : ℂ) :
    qpskLowCondPDFReal A σ vL y =
      (1 / 2 : ℝ) * (complexGaussian1DPDFReal (qpskMap A vL false) σ y +
        complexGaussian1DPDFReal (qpskMap A vL true) σ y) := rfl

/-- Bridge equating `Papers.arxiv_2105_11272.qpskLowCondPDFReal` with the uniform 2-point
constellation AWGN mixture density `InformationTheory.constellationMixtureDensity`. -/
theorem qpskLowCondPDFReal_eq_constellationMixtureDensity (A σ : ℝ) (vL : Bool) (y : ℂ) :
    qpskLowCondPDFReal A σ vL y =
      InformationTheory.constellationMixtureDensity (fun vH : Bool ↦ qpskMap A vL vH)
        (σ ^ 2) y := by
  rw [qpskLowCondPDFReal_def, InformationTheory.constellationMixtureDensity_apply,
    Fintype.card_bool, Nat.cast_ofNat, one_div, Fintype.sum_bool, add_comm,
    complexGaussian1DPDFReal_eq_complexAWGNKernelDensity,
    complexGaussian1DPDFReal_eq_complexAWGNKernelDensity]

/-- Explicit conditional density for $v^L = 0$ (`false`), matching Eq. ``. -/
theorem qpskLowCondPDFReal_false (A σ : ℝ) (y : ℂ) :
    qpskLowCondPDFReal A σ false y =
      (1 / (2 * Real.pi * σ ^ 2)) *
        (Real.exp (-‖y - qpskPoint A 0‖ ^ 2 / σ ^ 2) +
          Real.exp (-‖y - qpskPoint A 2‖ ^ 2 / σ ^ 2)) := by
  rw [qpskLowCondPDFReal_def, qpskMap_def, qpskMap_def, complexGaussian1DPDFReal_def,
    complexGaussian1DPDFReal_def]; simp only [one_div, mul_inv_rev]; ring

/-- Explicit conditional density for $v^L = 1$ (`true`), matching Eq. ``. -/
theorem qpskLowCondPDFReal_true (A σ : ℝ) (y : ℂ) :
    qpskLowCondPDFReal A σ true y =
      (1 / (2 * Real.pi * σ ^ 2)) *
        (Real.exp (-‖y - qpskPoint A 1‖ ^ 2 / σ ^ 2) +
          Real.exp (-‖y - qpskPoint A 3‖ ^ 2 / σ ^ 2)) := by
  rw [qpskLowCondPDFReal_def, qpskMap_def, qpskMap_def, complexGaussian1DPDFReal_def,
    complexGaussian1DPDFReal_def]; simp only [one_div, mul_inv_rev]; ring

/-- Measurability of `Papers.arxiv_2105_11272.qpskLowCondPDFReal A σ vL`. -/
@[fun_prop]
theorem measurable_qpskLowCondPDFReal (A σ : ℝ) (vL : Bool) :
    Measurable (qpskLowCondPDFReal A σ vL) := by
  rw [show qpskLowCondPDFReal A σ vL = fun y ↦ (1 / 2 : ℝ) *
      (complexGaussian1DPDFReal (qpskMap A vL false) σ y +
        complexGaussian1DPDFReal (qpskMap A vL true) σ y) from
    funext (qpskLowCondPDFReal_def _ _ _)]
  fun_prop

/-- Strict positivity of `Papers.arxiv_2105_11272.qpskLowCondPDFReal A σ vL y` for
$\sigma \ne 0$. -/
theorem qpskLowCondPDFReal_pos (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (vL : Bool) (y : ℂ) :
    0 < qpskLowCondPDFReal A σ vL y :=
  mul_pos (by norm_num)
    (add_pos (complexGaussian1DPDFReal_pos _ hσ y) (complexGaussian1DPDFReal_pos _ hσ y))

/-- Nonnegativity of `Papers.arxiv_2105_11272.qpskLowCondPDFReal A σ vL y`. -/
theorem qpskLowCondPDFReal_nonneg (A σ : ℝ) (vL : Bool) (y : ℂ) :
    0 ≤ qpskLowCondPDFReal A σ vL y :=
  mul_nonneg (by norm_num)
    (add_nonneg (complexGaussian1DPDFReal_nonneg _ σ y) (complexGaussian1DPDFReal_nonneg _ σ y))

/-- Integrability of `Papers.arxiv_2105_11272.qpskLowCondPDFReal A σ vL` for $\sigma > 0$. -/
theorem integrable_qpskLowCondPDFReal (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vL : Bool) :
    Integrable (qpskLowCondPDFReal A σ vL) := by
  rw [show qpskLowCondPDFReal A σ vL = fun y ↦ (1 / 2 : ℝ) *
      (complexGaussian1DPDFReal (qpskMap A vL false) σ y +
        complexGaussian1DPDFReal (qpskMap A vL true) σ y) from
    funext (qpskLowCondPDFReal_def _ _ _)]
  exact ((integrable_complexGaussian1DPDFReal _ hσ).add
    (integrable_complexGaussian1DPDFReal _ hσ)).const_mul (1 / 2)

/-- Normalization of `Papers.arxiv_2105_11272.qpskLowCondPDFReal A σ vL` for $\sigma > 0$. -/
theorem integral_qpskLowCondPDFReal_eq_one (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vL : Bool) :
    ∫ y : ℂ, qpskLowCondPDFReal A σ vL y = 1 := by
  simp_rw [qpskLowCondPDFReal_def]
  rw [integral_const_mul, integral_add (integrable_complexGaussian1DPDFReal _ hσ)
      (integrable_complexGaussian1DPDFReal _ hσ),
    integral_complexGaussian1DPDFReal_eq_one _ hσ, integral_complexGaussian1DPDFReal_eq_one _ hσ]
  norm_num

/-- Extended nonnegative conditional density for the low-level QPSK channel. -/
@[expose] def qpskLowCondPDF (A σ : ℝ) (vL : Bool) (y : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (qpskLowCondPDFReal A σ vL y)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskLowCondPDF`. -/
theorem qpskLowCondPDF_def (A σ : ℝ) (vL : Bool) (y : ℂ) :
    qpskLowCondPDF A σ vL y = ENNReal.ofReal (qpskLowCondPDFReal A σ vL y) := rfl

/-- Measurability of `Papers.arxiv_2105_11272.qpskLowCondPDF A σ vL`. -/
@[fun_prop]
theorem measurable_qpskLowCondPDF (A σ : ℝ) (vL : Bool) : Measurable (qpskLowCondPDF A σ vL) :=
  (measurable_qpskLowCondPDFReal A σ vL).ennreal_ofReal

/-- Taking `ENNReal.toReal` of `Papers.arxiv_2105_11272.qpskLowCondPDF` recovers
`Papers.arxiv_2105_11272.qpskLowCondPDFReal`. -/
@[simp]
theorem toReal_qpskLowCondPDF (A σ : ℝ) (vL : Bool) (y : ℂ) :
    (qpskLowCondPDF A σ vL y).toReal = qpskLowCondPDFReal A σ vL y :=
  ENNReal.toReal_ofReal (qpskLowCondPDFReal_nonneg A σ vL y)

/-- Conditional output probability measure on `ℂ` given the low-level bit `vL`. -/
@[expose] def qpskLowCondMeasure (A σ : ℝ) (vL : Bool) : Measure ℂ :=
  volume.withDensity (qpskLowCondPDF A σ vL)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskLowCondMeasure`. -/
theorem qpskLowCondMeasure_def (A σ : ℝ) (vL : Bool) :
    qpskLowCondMeasure A σ vL = volume.withDensity (qpskLowCondPDF A σ vL) := rfl

/-- For $\sigma > 0$, `Papers.arxiv_2105_11272.qpskLowCondMeasure A σ vL` is a probability
measure. -/
theorem isProbabilityMeasure_qpskLowCondMeasure (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vL : Bool) :
    IsProbabilityMeasure (qpskLowCondMeasure A σ vL) := by
  constructor
  rw [qpskLowCondMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h := ofReal_integral_eq_lintegral_ofReal (integrable_qpskLowCondPDFReal A hσ vL)
    (ae_of_all _ (qpskLowCondPDFReal_nonneg A σ vL))
  rw [integral_qpskLowCondPDFReal_eq_one A hσ vL, ENNReal.ofReal_one] at h; exact h.symm

/-- Low-level equivalent QPSK AWGN channel as a Markov kernel `Bool ↝ ℂ`. -/
@[expose] def qpskLowChannel (A σ : ℝ) (_hσ : 0 < σ) : ProbabilityTheory.Kernel Bool ℂ :=
  Kernel.ofFunOfCountable (qpskLowCondMeasure A σ)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskLowChannel`. -/
theorem qpskLowChannel_def (A σ : ℝ) (hσ : 0 < σ) :
    qpskLowChannel A σ hσ = Kernel.ofFunOfCountable (qpskLowCondMeasure A σ) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2105_11272.qpskLowChannel`. -/
@[simp]
theorem qpskLowChannel_apply (A σ : ℝ) (hσ : 0 < σ) (vL : Bool) :
    qpskLowChannel A σ hσ vL = qpskLowCondMeasure A σ vL := rfl

/-- Markov kernel instance for `Papers.arxiv_2105_11272.qpskLowChannel`. -/
instance isMarkovKernel_qpskLowChannel (A σ : ℝ) (hσ : 0 < σ) :
    IsMarkovKernel (qpskLowChannel A σ hσ) :=
  ⟨fun vL ↦ isProbabilityMeasure_qpskLowCondMeasure A hσ vL⟩

/-- Low-level mutual information $I(V^L; Y)$ in bits, matching Eq. ``. -/
@[expose] def qpskLowChannelMutualInfo (A σ : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * ∫ y : ℂ, ∑ d : Bool,
    qpskLowCondPDFReal A σ d y *
      Real.logb 2
        ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
          qpskLowCondPDFReal A σ d y)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskLowChannelMutualInfo`. -/
theorem qpskLowChannelMutualInfo_def (A σ : ℝ) :
    qpskLowChannelMutualInfo A σ =
      1 - (1 / 2 : ℝ) * ∫ y : ℂ, ∑ d : Bool,
        qpskLowCondPDFReal A σ d y *
          Real.logb 2
            ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
              qpskLowCondPDFReal A σ d y) := rfl

/-- Uniform-input planar mixture density $P_Y(y) = \tfrac{1}{2}(P_{Y \mid V^L}(y \mid 0) +
P_{Y \mid V^L}(y \mid 1))$ for the low-level equivalent QPSK channel. -/
def qpskLowMixPDFReal (A σ : ℝ) (y : ℂ) : ℝ :=
  (1 / 2 : ℝ) * (qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskLowMixPDFReal`. -/
theorem qpskLowMixPDFReal_def (A σ : ℝ) (y : ℂ) :
    qpskLowMixPDFReal A σ y =
      (1 / 2 : ℝ) * (qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) := by rfl

/-- Strict positivity of `Papers.arxiv_2105_11272.qpskLowMixPDFReal A σ y` for $\sigma \ne 0$. -/
theorem qpskLowMixPDFReal_pos (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (y : ℂ) :
    0 < qpskLowMixPDFReal A σ y := by
  rw [qpskLowMixPDFReal_def]
  exact mul_pos (by norm_num) (add_pos (qpskLowCondPDFReal_pos A hσ false y)
    (qpskLowCondPDFReal_pos A hσ true y))

/-- Nonnegativity of `Papers.arxiv_2105_11272.qpskLowMixPDFReal A σ y`. -/
theorem qpskLowMixPDFReal_nonneg (A σ : ℝ) (y : ℂ) :
    0 ≤ qpskLowMixPDFReal A σ y := by
  rw [qpskLowMixPDFReal_def]
  exact mul_nonneg (by norm_num) (add_nonneg (qpskLowCondPDFReal_nonneg A σ false y)
    (qpskLowCondPDFReal_nonneg A σ true y))

/-- Measurability of `Papers.arxiv_2105_11272.qpskLowMixPDFReal A σ`. -/
@[fun_prop]
theorem measurable_qpskLowMixPDFReal (A σ : ℝ) : Measurable (qpskLowMixPDFReal A σ) := by
  rw [show qpskLowMixPDFReal A σ = fun y ↦ (1 / 2 : ℝ) *
      (qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) from
    funext (qpskLowMixPDFReal_def _ _)]
  fun_prop

/-- Integrability of `Papers.arxiv_2105_11272.qpskLowMixPDFReal A σ` for $\sigma > 0$. -/
theorem integrable_qpskLowMixPDFReal (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (qpskLowMixPDFReal A σ) := by
  rw [show qpskLowMixPDFReal A σ = fun y ↦ (1 / 2 : ℝ) *
      (qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) from
    funext (qpskLowMixPDFReal_def _ _)]
  exact ((integrable_qpskLowCondPDFReal A hσ false).add
    (integrable_qpskLowCondPDFReal A hσ true)).const_mul (1 / 2)

private lemma uniformFintype_bool_singleton (b : Bool) :
    (PMF.uniformFintype Bool).toMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]

/-- Output marginal measure of `Papers.arxiv_2105_11272.qpskLowChannel` under a uniform binary
input equals planar Lebesgue measure weighted by `Papers.arxiv_2105_11272.qpskLowMixPDFReal`. -/
theorem qpskLowChannel_comp_uniform (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (qpskLowChannel A σ hσ) ∘ₘ (PMF.uniformFintype Bool).toMeasure =
      volume.withDensity (fun y ↦ ENNReal.ofReal (qpskLowMixPDFReal A σ y)) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype, Fintype.sum_bool]
  simp_rw [uniformFintype_bool_singleton, qpskLowChannel_apply, qpskLowCondMeasure_def,
    withDensity_apply _ hs]
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
  rw [← lintegral_mul_const _ (measurable_qpskLowCondPDF A σ true),
    ← lintegral_mul_const _ (measurable_qpskLowCondPDF A σ false),
    ← lintegral_add_left ((measurable_qpskLowCondPDF A σ true).mul_const _)]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [add_comm (qpskLowCondPDF A σ true y * (2 : ℝ≥0∞)⁻¹), ← add_mul, mul_comm _ (2 : ℝ≥0∞)⁻¹,
    hhalf, qpskLowCondPDF_def, qpskLowCondPDF_def, ← ENNReal.ofReal_add
      (qpskLowCondPDFReal_nonneg A σ false y) (qpskLowCondPDFReal_nonneg A σ true y),
    ← ENNReal.ofReal_mul (by norm_num)]; rfl

private lemma qpskLowCondMeasure_ac_mix (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (d : Bool) :
    qpskLowCondMeasure A σ d ≪
      volume.withDensity (fun y ↦ ENNReal.ofReal (qpskLowMixPDFReal A σ y)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [withDensity_apply _ hs] at h0
  have hae : ∀ᵐ y ∂(volume.restrict s), ENNReal.ofReal (qpskLowMixPDFReal A σ y) = 0 :=
    (lintegral_eq_zero_iff (measurable_qpskLowMixPDFReal A σ).ennreal_ofReal).1 h0
  have hnull : volume.restrict s = 0 := by
    rw [← Measure.measure_univ_eq_zero]; by_contra hne
    have : NeZero (volume.restrict s) := ⟨fun h ↦ hne (by simp [h])⟩
    obtain ⟨y, hy⟩ := hae.exists
    exact (ENNReal.ofReal_pos.mpr (qpskLowMixPDFReal_pos A hσ.ne' y)).ne' hy
  rw [qpskLowCondMeasure_def, withDensity_apply _ hs, hnull, lintegral_zero_measure]

private lemma rnDeriv_qpskLowChannel_ae (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (d : Bool) :
    (qpskLowChannel A σ hσ d).rnDeriv
        ((qpskLowChannel A σ hσ) ∘ₘ (PMF.uniformFintype Bool).toMeasure) =ᵐ[
          volume.withDensity (fun y ↦ ENNReal.ofReal (qpskLowMixPDFReal A σ y))]
      fun y ↦ ENNReal.ofReal (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y) := by
  have : SigmaFinite (qpskLowCondMeasure A σ d) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  rw [qpskLowChannel_apply, qpskLowChannel_comp_uniform A hσ]
  have hrn1 := Measure.rnDeriv_withDensity_right (qpskLowCondMeasure A σ d) volume
    (measurable_qpskLowMixPDFReal A σ).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (qpskLowMixPDFReal_pos A hσ.ne' y)).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn2 := Measure.rnDeriv_withDensity volume (measurable_qpskLowCondPDF A σ d)
  refine withDensity_absolutelyContinuous volume
    (fun y ↦ ENNReal.ofReal (qpskLowMixPDFReal A σ y)) ?_
  filter_upwards [hrn1, hrn2] with y hy1 hy2
  rw [hy1, qpskLowCondMeasure_def, hy2, qpskLowCondPDF_def, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr (qpskLowMixPDFReal_pos A hσ.ne' y).le),
    ENNReal.ofReal_inv_of_pos (qpskLowMixPDFReal_pos A hσ.ne' y)]

private lemma llr_qpskLowChannel_ae (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (d : Bool) :
    llr (qpskLowChannel A σ hσ d)
        ((qpskLowChannel A σ hσ) ∘ₘ (PMF.uniformFintype Bool).toMeasure) =ᵐ[
          volume.withDensity (fun y ↦ ENNReal.ofReal (qpskLowMixPDFReal A σ y))]
      fun y ↦ Real.log (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y) := by
  filter_upwards [rnDeriv_qpskLowChannel_ae A hσ d] with y hy
  rw [llr_def]; dsimp only
  rw [hy, ENNReal.toReal_ofReal
    (div_nonneg (qpskLowCondPDFReal_nonneg A σ d y) (qpskLowMixPDFReal_pos A hσ.ne' y).le)]

private lemma klFun_le_two_of_nonneg_of_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    ‖klFun x‖ ≤ 2 := by
  rw [Real.norm_of_nonneg (klFun_nonneg hx0), klFun_apply]
  rcases le_total x 1 with hx1 | hx1
  · linarith [mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)]
  · have hlog1 : Real.log x ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
    linarith [mul_le_mul hx2 hlog1 (Real.log_nonneg hx1) (by norm_num)]

private lemma integrable_llr_qpskLowChannel (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (d : Bool) :
    Integrable
      (llr (qpskLowChannel A σ hσ d)
        ((qpskLowChannel A σ hσ) ∘ₘ (PMF.uniformFintype Bool).toMeasure))
      (qpskLowChannel A σ hσ d) := by
  have hac : qpskLowChannel A σ hσ d ≪
      (qpskLowChannel A σ hσ) ∘ₘ (PMF.uniformFintype Bool).toMeasure := by
    rw [qpskLowChannel_apply, qpskLowChannel_comp_uniform A hσ]
    exact qpskLowCondMeasure_ac_mix A hσ d
  rw [← integrable_klFun_rnDeriv_iff hac]
  let ν := (qpskLowChannel A σ hσ) ∘ₘ (PMF.uniformFintype Bool).toMeasure
  let F : ℂ → ℝ := fun y ↦ klFun (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y)
  refine (Integrable.of_bound (by fun_prop : Measurable F).aestronglyMeasurable 2
    (ae_of_all _ fun y ↦ klFun_le_two_of_nonneg_of_le_two
      (div_nonneg (qpskLowCondPDFReal_nonneg A σ d y) (qpskLowMixPDFReal_pos A hσ.ne' y).le)
      (by rw [div_le_iff₀ (qpskLowMixPDFReal_pos A hσ.ne' y), qpskLowMixPDFReal_def]
          cases d <;> linarith [qpskLowCondPDFReal_nonneg A σ false y,
            qpskLowCondPDFReal_nonneg A σ true y]))).congr ?_
  have hrn : (qpskLowChannel A σ hσ d).rnDeriv ν =ᵐ[ν]
      fun y ↦ ENNReal.ofReal (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y) := by
    simpa [ν, qpskLowChannel_comp_uniform A hσ] using rnDeriv_qpskLowChannel_ae A hσ d
  filter_upwards [hrn] with y hy
  change klFun (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y) =
    klFun (((qpskLowChannel A σ hσ d).rnDeriv ν y).toReal)
  rw [hy, ENNReal.toReal_ofReal
    (div_nonneg (qpskLowCondPDFReal_nonneg A σ d y) (qpskLowMixPDFReal_pos A hσ.ne' y).le)]

/-- Finiteness of `InformationTheory.channelMutualInfo` for
`Papers.arxiv_2105_11272.qpskLowChannel` under uniform binary input when $\sigma > 0$. -/
theorem channelMutualInfo_qpskLowChannel_ne_top (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    InformationTheory.channelMutualInfo (PMF.uniformFintype Bool).toMeasure
        (qpskLowChannel A σ hσ) ≠ ⊤ := by
  have hμ : ∀ b : Bool, (PMF.uniformFintype Bool).toMeasure {b} ≠ ⊤ := fun _ ↦ measure_ne_top _ _
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype, Fintype.sum_bool]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ?_ (hμ true), ENNReal.mul_ne_top ?_ (hμ false)⟩
  · refine klDiv_ne_top ?_ (integrable_llr_qpskLowChannel A hσ true)
    rw [qpskLowChannel_apply, qpskLowChannel_comp_uniform A hσ]
    exact qpskLowCondMeasure_ac_mix A hσ true
  · refine klDiv_ne_top ?_ (integrable_llr_qpskLowChannel A hσ false)
    rw [qpskLowChannel_apply, qpskLowChannel_comp_uniform A hσ]
    exact qpskLowCondMeasure_ac_mix A hσ false

/-- Exact bridge equating `Papers.arxiv_2105_11272.qpskLowChannelMutualInfo A σ` (in bits) to
`InformationTheory.channelMutualInfo` of `Papers.arxiv_2105_11272.qpskLowChannel A σ hσ` under
uniform binary input divided by $\ln 2$. -/
theorem qpskLowChannelMutualInfo_eq_channelMutualInfo (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    qpskLowChannelMutualInfo A σ =
      (InformationTheory.channelMutualInfo (PMF.uniformFintype Bool).toMeasure
        (qpskLowChannel A σ hσ)).toReal / Real.log 2 := by
  let μ := (PMF.uniformFintype Bool).toMeasure
  let κ := qpskLowChannel A σ hσ
  have hac_mix : ∀ d : Bool, κ d ≪ κ ∘ₘ μ := fun d ↦ by
    rw [qpskLowChannel_apply, qpskLowChannel_comp_uniform A hσ]
    exact qpskLowCondMeasure_ac_mix A hσ d
  have hae_d : ∀ d : Bool, llr (κ d) (κ ∘ₘ μ) =ᵐ[κ d]
      fun y ↦ Real.log (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y) := fun d ↦
    (qpskLowCondMeasure_ac_mix A hσ d).ae_le (llr_qpskLowChannel_ae A hσ d)
  have hint_log : ∀ d : Bool, Integrable (fun y : ℂ ↦ qpskLowCondPDFReal A σ d y *
      Real.log (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y)) := fun d ↦ by
    have hc := (integrable_llr_qpskLowChannel A hσ d).congr (hae_d d)
    rw [qpskLowChannel_apply, qpskLowCondMeasure_def,
      integrable_withDensity_iff (measurable_qpskLowCondPDF A σ d)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hc
    refine hc.congr (ae_of_all _ fun y ↦ ?_); dsimp only; rw [toReal_qpskLowCondPDF, mul_comm]
  have hsub_eq : ∀ d : Bool,
      (fun y : ℂ ↦ qpskLowCondPDFReal A σ d y *
        Real.log ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
          qpskLowCondPDFReal A σ d y)) =
      fun y : ℂ ↦ qpskLowCondPDFReal A σ d y * Real.log 2 -
        qpskLowCondPDFReal A σ d y *
          Real.log (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y) := fun d ↦ by
    ext y
    have hpd := qpskLowCondPDFReal_pos A hσ.ne' d y
    have hpm := qpskLowMixPDFReal_pos A hσ.ne' y
    have hsum_ne := (add_pos (qpskLowCondPDFReal_pos A hσ.ne' false y)
      (qpskLowCondPDFReal_pos A hσ.ne' true y)).ne'
    rw [show ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
          qpskLowCondPDFReal A σ d y) = 2 * (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y)⁻¹
        by dsimp [qpskLowMixPDFReal]; field_simp [hpd.ne', hsum_ne],
      Real.log_mul (by norm_num) (inv_ne_zero (div_pos hpd hpm).ne'), Real.log_inv]; ring
  have hkl_eq : ∀ d : Bool, (klDiv (κ d) (κ ∘ₘ μ)).toReal = Real.log 2 -
      ∫ y : ℂ, qpskLowCondPDFReal A σ d y *
        Real.log ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
          qpskLowCondPDFReal A σ d y) := fun d ↦ by
    rw [toReal_klDiv_of_measure_eq (hac_mix d) (by rw [measure_univ, measure_univ]),
      integral_congr_ae (hae_d d), qpskLowChannel_apply, qpskLowCondMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (measurable_qpskLowCondPDF A σ d)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      show (∫ y : ℂ, (qpskLowCondPDF A σ d y).toReal •
          Real.log (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y)) =
        ∫ y : ℂ, qpskLowCondPDFReal A σ d y *
          Real.log (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y) from
        integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only; rw [toReal_qpskLowCondPDF, smul_eq_mul]),
      hsub_eq d,
      integral_sub ((integrable_qpskLowCondPDFReal A hσ d).mul_const (Real.log 2)) (hint_log d),
      integral_mul_const, integral_qpskLowCondPDFReal_eq_one A hσ d, one_mul]; ring
  have hmi_real : (InformationTheory.channelMutualInfo μ κ).toReal =
      (1 / 2 : ℝ) * ((klDiv (κ false) (κ ∘ₘ μ)).toReal + (klDiv (κ true) (κ ∘ₘ μ)).toReal) := by
    have hne0 := klDiv_ne_top (hac_mix false) (integrable_llr_qpskLowChannel A hσ false)
    have hne1 := klDiv_ne_top (hac_mix true) (integrable_llr_qpskLowChannel A hσ true)
    rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_fintype, Fintype.sum_bool]
    dsimp [μ]; simp_rw [uniformFintype_bool_singleton]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hne1 (by simp)) (ENNReal.mul_ne_top hne0 (by simp)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring
  have hint_bool : ∀ d : Bool, Integrable (fun y : ℂ ↦ qpskLowCondPDFReal A σ d y *
      Real.logb 2 ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
        qpskLowCondPDFReal A σ d y)) := fun d ↦ by
    rw [show (fun y : ℂ ↦ qpskLowCondPDFReal A σ d y * Real.logb 2
        ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
          qpskLowCondPDFReal A σ d y)) =
        fun y : ℂ ↦ (qpskLowCondPDFReal A σ d y * Real.log 2 - qpskLowCondPDFReal A σ d y *
          Real.log (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y)) / Real.log 2 by
      ext y; rw [Real.logb, mul_div_assoc', congrFun (hsub_eq d) y]]
    exact (((integrable_qpskLowCondPDFReal A hσ d).mul_const (Real.log 2)).sub
      (hint_log d)).div_const (Real.log 2)
  rw [qpskLowChannelMutualInfo_def, hmi_real]; simp_rw [Fintype.sum_bool]
  rw [integral_add (hint_bool true) (hint_bool false)]
  simp_rw [Real.logb, mul_div_assoc', integral_div, hkl_eq true, hkl_eq false]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]; ring

end LowLevelChannel

/-! ### Full QPSK Channel, High-Level Channel, and LLR/PDF Bridge -/

section ChannelBridge

/-- Exact identity linking the low-level soft-decision LLR `Papers.arxiv_2105_11272.qpskLowLLR`
(Eq. ``) to the log ratio of the low-level conditional planar densities
`Papers.arxiv_2105_11272.qpskLowCondPDFReal` for $v^L = 0$ (`false`) and $v^L = 1$ (`true`)
(Eqs. `` and ``). -/
theorem qpskLowLLR_eq_log_condPDF_div (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (y : ℂ) :
    qpskLowLLR A σ y =
      Real.log (qpskLowCondPDFReal A σ false y / qpskLowCondPDFReal A σ true y) := by
  have hc : (1 / 2 : ℝ) * (1 / (Real.pi * σ ^ 2)) ≠ 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    positivity
  rw [qpskLowLLR_def, qpskLowCondPDFReal_def, qpskLowCondPDFReal_def,
    complexGaussian1DPDFReal_def, complexGaussian1DPDFReal_def,
    complexGaussian1DPDFReal_def, complexGaussian1DPDFReal_def,
    Fintype.sum_bool, Fintype.sum_bool]
  have hnum : (1 / 2 : ℝ) *
      ((1 / (Real.pi * σ ^ 2)) * Real.exp (-‖y - qpskMap A false false‖ ^ 2 / σ ^ 2) +
       (1 / (Real.pi * σ ^ 2)) * Real.exp (-‖y - qpskMap A false true‖ ^ 2 / σ ^ 2)) =
      ((1 / 2 : ℝ) * (1 / (Real.pi * σ ^ 2))) *
        (Real.exp (-‖y - qpskMap A false true‖ ^ 2 / σ ^ 2) +
         Real.exp (-‖y - qpskMap A false false‖ ^ 2 / σ ^ 2)) := by ring
  have hden : (1 / 2 : ℝ) *
      ((1 / (Real.pi * σ ^ 2)) * Real.exp (-‖y - qpskMap A true false‖ ^ 2 / σ ^ 2) +
       (1 / (Real.pi * σ ^ 2)) * Real.exp (-‖y - qpskMap A true true‖ ^ 2 / σ ^ 2)) =
      ((1 / 2 : ℝ) * (1 / (Real.pi * σ ^ 2))) *
        (Real.exp (-‖y - qpskMap A true true‖ ^ 2 / σ ^ 2) +
         Real.exp (-‖y - qpskMap A true false‖ ^ 2 / σ ^ 2)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- Full two-level QPSK AWGN channel as a Markov kernel `(Bool × Bool) ↝ ℂ` sending
$(v^L, v^H)$ to `InformationTheory.complexGaussian1D (qpskMap A v^L v^H) (σ ^ 2)`, corresponding to
Fig. 1a. -/
@[expose] def qpskChannel (A σ : ℝ) (_hσ : 0 < σ) : ProbabilityTheory.Kernel (Bool × Bool) ℂ :=
  Kernel.ofFunOfCountable fun v ↦ InformationTheory.complexGaussian1D (qpskMap A v.1 v.2) (σ ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskChannel`. -/
theorem qpskChannel_def (A σ : ℝ) (hσ : 0 < σ) :
    qpskChannel A σ hσ =
      Kernel.ofFunOfCountable fun v ↦
        InformationTheory.complexGaussian1D (qpskMap A v.1 v.2) (σ ^ 2) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2105_11272.qpskChannel`. -/
@[simp]
theorem qpskChannel_apply (A σ : ℝ) (hσ : 0 < σ) (v : Bool × Bool) :
    qpskChannel A σ hσ v = InformationTheory.complexGaussian1D (qpskMap A v.1 v.2) (σ ^ 2) := rfl

/-- Pointwise bridge identifying `Papers.arxiv_2105_11272.qpskChannel` with unit-gain
`InformationTheory.complexAWGNKernel` evaluated at the QPSK constellation symbol. -/
theorem qpskChannel_apply_eq_complexAWGNKernel (A σ : ℝ) (hσ : 0 < σ) (v : Bool × Bool) :
    qpskChannel A σ hσ v = InformationTheory.complexAWGNKernel 1 (σ ^ 2) (qpskMap A v.1 v.2) := by
  simp only [qpskChannel_apply, complexAWGNKernel_apply, one_mul]

/-- Markov kernel instance for `Papers.arxiv_2105_11272.qpskChannel`. -/
instance isMarkovKernel_qpskChannel (A σ : ℝ) (hσ : 0 < σ) :
    IsMarkovKernel (qpskChannel A σ hσ) :=
  ⟨fun v ↦ InformationTheory.isProbabilityMeasure_complexGaussian1D (qpskMap A v.1 v.2) (σ ^ 2)⟩

/-- High-level conditional QPSK AWGN channel given the low-level bit $v^L$ as a Markov kernel
`Bool ↝ ℂ` sending $v^H$ to `InformationTheory.complexGaussian1D (qpskMap A v^L v^H) (σ ^ 2)`,
corresponding to Fig. 1c. -/
@[expose] def qpskHighChannel (A σ : ℝ) (_hσ : 0 < σ) (vL : Bool)
  : ProbabilityTheory.Kernel Bool ℂ :=
  Kernel.ofFunOfCountable fun vH ↦ InformationTheory.complexGaussian1D (qpskMap A vL vH) (σ ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskHighChannel`. -/
theorem qpskHighChannel_def (A σ : ℝ) (hσ : 0 < σ) (vL : Bool) :
    qpskHighChannel A σ hσ vL =
      Kernel.ofFunOfCountable fun vH ↦
        InformationTheory.complexGaussian1D (qpskMap A vL vH) (σ ^ 2) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2105_11272.qpskHighChannel`. -/
@[simp]
theorem qpskHighChannel_apply (A σ : ℝ) (hσ : 0 < σ) (vL vH : Bool) :
    qpskHighChannel A σ hσ vL vH =
      InformationTheory.complexGaussian1D (qpskMap A vL vH) (σ ^ 2) := rfl

/-- Pointwise bridge identifying `Papers.arxiv_2105_11272.qpskHighChannel` with unit-gain
`InformationTheory.complexAWGNKernel` evaluated at the QPSK constellation symbol. -/
theorem qpskHighChannel_apply_eq_complexAWGNKernel (A σ : ℝ) (hσ : 0 < σ) (vL vH : Bool) :
    qpskHighChannel A σ hσ vL vH =
      InformationTheory.complexAWGNKernel 1 (σ ^ 2) (qpskMap A vL vH) := by
  simp only [qpskHighChannel_apply, complexAWGNKernel_apply, one_mul]

/-- Markov kernel instance for `Papers.arxiv_2105_11272.qpskHighChannel`. -/
instance isMarkovKernel_qpskHighChannel (A σ : ℝ) (hσ : 0 < σ) (vL : Bool) :
    IsMarkovKernel (qpskHighChannel A σ hσ vL) :=
  ⟨fun vH ↦ InformationTheory.isProbabilityMeasure_complexGaussian1D (qpskMap A vL vH) (σ ^ 2)⟩

/-- Marginalizing the high-level conditional QPSK channel
`Papers.arxiv_2105_11272.qpskHighChannel` over a uniformly distributed high-level bit $v^H$ yields
the low-level equivalent channel `Papers.arxiv_2105_11272.qpskLowChannel` of Fig. 1b. -/
theorem qpskLowChannel_apply_eq_lintegral_qpskChannel (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vL : Bool) :
    qpskLowChannel A σ hσ vL =
      (qpskHighChannel A σ hσ vL) ∘ₘ (PMF.uniformFintype Bool).toMeasure := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype, Fintype.sum_bool]
  simp_rw [uniformFintype_bool_singleton, qpskHighChannel_apply,
    complexGaussian1D_sq_eq_withDensity _ hσ, withDensity_apply _ hs]
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num
  rw [← lintegral_mul_const _ (measurable_complexGaussian1DPDF _ σ),
    ← lintegral_mul_const _ (measurable_complexGaussian1DPDF _ σ),
    ← lintegral_add_left ((measurable_complexGaussian1DPDF _ σ).mul_const _),
    qpskLowChannel_apply, qpskLowCondMeasure_def, withDensity_apply _ hs]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [add_comm (complexGaussian1DPDF (qpskMap A vL true) σ y * (2 : ℝ≥0∞)⁻¹), ← add_mul,
    mul_comm _ (2 : ℝ≥0∞)⁻¹, hhalf, qpskLowCondPDF_def, qpskLowCondPDFReal_def,
    complexGaussian1DPDF_def, complexGaussian1DPDF_def,
    ← ENNReal.ofReal_add (complexGaussian1DPDFReal_nonneg _ σ y)
      (complexGaussian1DPDFReal_nonneg _ σ y),
    ← ENNReal.ofReal_mul (by norm_num)]

end ChannelBridge

end Papers.arxiv_2105_11272
