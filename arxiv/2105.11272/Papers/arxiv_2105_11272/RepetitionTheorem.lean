module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, "A Practical Consideration on Convex
Mutual Information", arXiv:2105.11272 (v1), https://arxiv.org/abs/2105.11272. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_11272.RepetitionCoding
public import Papers.arxiv_2105_11272.StrictConvexity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Repetition Achievable Rate Beyond Convex Mutual Information (Theorem 1)

This module formalizes Theorem 1 of Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang,
*A Practical Consideration on Convex Mutual Information* (`arXiv:2105.11272v1`, Section II-A),
proving that coherent $M$-repetition of low-level QPSK transmission achieves rates strictly above
the low-level mutual information curve in the zero-SNR convex regime, both information-theoretically
and operationally over the physical $(n \cdot M)$-use coherent repetition complex AWGN channel.

## Main declarations

- `Papers.arxiv_2105_11272.lowLevelRepetitionRate`,
  `Papers.arxiv_2105_11272.lowLevelRepetitionRate_def`,
  `Papers.arxiv_2105_11272.lowLevelRepetitionRate_zero`,
  `Papers.arxiv_2105_11272.lowLevelRepetitionRate_at_base`,
  `Papers.arxiv_2105_11272.lowLevelRepetitionRate_div_nat`,
  `Papers.arxiv_2105_11272.lowLevelRepetitionRate_eq_ratio`: the low-level repetition achievable
  rate function $\mathcal{R}^L(\gamma) = \frac{\mathcal{I}^L(\gamma_1)}{\gamma_1} \gamma$,
  base-SNR calibration $\mathcal{R}^L(\gamma_1) = \mathcal{I}^L(\gamma_1)$, and $1/M$ rate
  scaling at $\gamma_M = \gamma_1 / M$.
- `Papers.arxiv_2105_11272.qpskRepetitionLowChannel`,
  `Papers.arxiv_2105_11272.qpskRepetitionLowChannel_def`,
  `Papers.arxiv_2105_11272.qpskRepetitionLowChannel_apply_of_pos`,
  `Papers.arxiv_2105_11272.isMarkovKernel_qpskRepetitionLowChannel`,
  `Papers.arxiv_2105_11272.qpskRepetitionSingleSymbolLaw`,
  `Papers.arxiv_2105_11272.qpskRepetitionLowChannel_hasLaw`,
  `Papers.arxiv_2105_11272.qpskRepetitionLowChannel_eq_qpskLowChannel`,
  `Papers.arxiv_2105_11272.qpskRepetitionPerUseSNR_eq`,
  `Papers.arxiv_2105_11272.qpskRepetitionSuperChannelMutualInfo_eq`: explicit coherent
  $M$-repetition low-level super-channel Markov kernel `Bool ↝ ℂ`, exact single-use complex AWGN
  channel-law invariance, per-use SNR identity, and base-2 mutual information equivalence.
- `Papers.arxiv_2105_11272.qpskLowMutualInfo_lt_lowLevelRepetitionRate_of_strictConvexOn`,
  `Papers.arxiv_2105_11272.exists_lowLevelRepetitionRate_gt_in_convexRegion`,
  `Papers.arxiv_2105_11272.qpskLowMutualInfo_lt_lowLevelRepetitionRate_on_Icc`: conditional and
  unconditional strict-convexity forms of Theorem 1 on $[0, \gamma_c]$ and $[0, 1/16]$.
- `Papers.arxiv_2105_11272.exists_unconditional_repetition_gt_qpskLowMutualInfo`,
  `Papers.arxiv_2105_11272.concrete_repetition_gt_qpskLowMutualInfo_witness`,
  `Papers.arxiv_2105_11272.exists_repetition_gt_qpskLowMutualInfo_in_paper_region`: unconditional
  existence of $M \ge 2$ with $\mathcal{I}^L(\gamma_1 / M) < \mathcal{R}^L(\gamma_1 / M)$ for
  every $\gamma_1 > 0$, together with an explicit witness $(\gamma_1, M) = (1, 300000)$ inside
  the paper's convex region $(0, 1.5]$.
- `Papers.arxiv_2105_11272.repetitionBlock_qpskLowChannel_errorProb_eq`,
  `Papers.arxiv_2105_11272.exists_operational_repetition_code_gt_mutualInfo_of_lt`,
  `Papers.arxiv_2105_11272.exists_operational_repetition_code_on_Icc`,
  `Papers.arxiv_2105_11272.exists_unconditional_operational_repetition_code`,
  `Papers.arxiv_2105_11272.concrete_operational_repetition_code_witness`,
  `Papers.arxiv_2105_11272.concrete_operational_repetition_code_witness_lowSNR`: operational
  Theorem 1 over the physical $(n \cdot M)$-use coherent repetition complex AWGN channel, linking
  block decoding error probabilities to `qpskLowChannel` and constructing deterministic block codes
  with per-use rate strictly exceeding $\mathcal{I}^L(\gamma_1 / M)$ and vanishing error
  probability unconditionally on $(0, 1/16]$ and for every $A, \sigma > 0$.

## Source correspondence

Formalizes Section II-A (`convex-09.tex`, lines 180–211):

- Theorem 1 (``), Eqs. ``, ``, and ``:
  `lowLevelRepetitionRate`, `lowLevelRepetitionRate_at_base`, `lowLevelRepetitionRate_div_nat`,
  `lowLevelRepetitionRate_eq_ratio`, `qpskRepetitionLowChannel`,
  `qpskRepetitionSingleSymbolLaw`, `qpskRepetitionLowChannel_hasLaw`,
  `qpskRepetitionLowChannel_eq_qpskLowChannel`, `qpskRepetitionPerUseSNR_eq`,
  `qpskRepetitionSuperChannelMutualInfo_eq`.
- Eqs. `` and `` and the operational Shannon-coding claim of
  Theorem 1 (``): `qpskLowMutualInfo_lt_lowLevelRepetitionRate_of_strictConvexOn`,
  `exists_lowLevelRepetitionRate_gt_in_convexRegion`,
  `qpskLowMutualInfo_lt_lowLevelRepetitionRate_on_Icc`,
  `exists_unconditional_repetition_gt_qpskLowMutualInfo`,
  `concrete_repetition_gt_qpskLowMutualInfo_witness`,
  `exists_repetition_gt_qpskLowMutualInfo_in_paper_region`,
  `repetitionBlock_qpskLowChannel_errorProb_eq`,
  `exists_operational_repetition_code_gt_mutualInfo_of_lt`,
  `exists_operational_repetition_code_on_Icc`,
  `exists_unconditional_operational_repetition_code`,
  `concrete_operational_repetition_code_witness`,
  `concrete_operational_repetition_code_witness_lowSNR`.

## Formalization notes

1. In Section I (`convex-09.tex`, lines 133–137, Eq. ``), the literal closed-interval
   origin-secant inequality omits the offset $f(x_a)$ and fails at the right endpoint $x = x_b$
   even when $f(0) = 0$. Consequently, Theorem 1 uses the repaired open-interval secant bound on
   $(0, \gamma_1)$ with $M \ge 2$ (so $\gamma_M = \gamma_1 / M \in (0, \gamma_1)$).
2. In Section I (`convex-09.tex`, lines 108–120, Eqs. `` and ``),
   `qpskLowMutualInfo` uses the repaired squared-modulus AWGN kernel `awgnKernel` and base-2
   logarithm so that `qpskRepetitionSuperChannelMutualInfo_eq` matches
   `InformationTheory.channelMutualInfo` in bits.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Low-Level Repetition Achievable Rate Function -/

section RepetitionRate

/-- Low-level repetition achievable rate $\mathcal{R}^L(\gamma)$ anchored at base SNR $\gamma_1$,
defined by linear scaling $\mathcal{R}^L(\gamma) = \frac{\mathcal{I}^L(\gamma_1)}{\gamma_1} \gamma$.
-/
@[expose] def lowLevelRepetitionRate (γ₁ γ : ℝ) : ℝ :=
  (qpskLowMutualInfo γ₁ / γ₁) * γ

/-- Definitional unfolding of `Papers.arxiv_2105_11272.lowLevelRepetitionRate`. -/
theorem lowLevelRepetitionRate_def (γ₁ γ : ℝ) :
    lowLevelRepetitionRate γ₁ γ = (qpskLowMutualInfo γ₁ / γ₁) * γ :=
  rfl

/-- At zero SNR ($\gamma = 0$), the low-level repetition rate vanishes. -/
@[simp]
theorem lowLevelRepetitionRate_zero (γ₁ : ℝ) : lowLevelRepetitionRate γ₁ 0 = 0 := by
  simp [lowLevelRepetitionRate_def]

/-- Calibration at base SNR $\gamma_1 > 0$: $\mathcal{R}^L(\gamma_1) = \mathcal{I}^L(\gamma_1)$. -/
@[simp]
theorem lowLevelRepetitionRate_at_base {γ₁ : ℝ} (hγ₁ : 0 < γ₁) :
    lowLevelRepetitionRate γ₁ γ₁ = qpskLowMutualInfo γ₁ := by
  rw [lowLevelRepetitionRate_def, div_mul_cancel₀ _ hγ₁.ne']

/-- Rate-reduction identity under $M$-fold repetition for $\gamma_1 > 0$ and $M > 0$:
$\mathcal{R}^L(\gamma_1 / M) = \mathcal{I}^L(\gamma_1) / M$. -/
theorem lowLevelRepetitionRate_div_nat {γ₁ : ℝ} (hγ₁ : 0 < γ₁) {M : ℕ} (hM : 0 < M) :
    lowLevelRepetitionRate γ₁ (repetitionPerUseSNR γ₁ M) =
      repetitionRate (qpskLowMutualInfo γ₁) M :=
  (repetitionRate_eq_mul (qpskLowMutualInfo γ₁) hγ₁ hM rfl rfl).symm

/-- Linear secant representation of the $M$-repetition achievable rate:
$\mathcal{R}^L(\gamma_M) = \frac{\mathcal{R}^L(\gamma_1)}{\gamma_1} \gamma_M$. -/
theorem lowLevelRepetitionRate_eq_ratio {γ₁ : ℝ} (hγ₁ : 0 < γ₁) {M : ℕ} (hM : 0 < M) :
    lowLevelRepetitionRate γ₁ (repetitionPerUseSNR γ₁ M) =
      (lowLevelRepetitionRate γ₁ γ₁ / γ₁) * repetitionPerUseSNR γ₁ M := by
  rw [lowLevelRepetitionRate_div_nat hγ₁ hM, lowLevelRepetitionRate_at_base hγ₁]
  exact repetitionRate_eq_mul (qpskLowMutualInfo γ₁) hγ₁ hM rfl rfl

end RepetitionRate

/-! ### Channel-Law Invariance of Coherent $M$-Repetition on the QPSK Low-Level Channel -/

section ChannelInvariance

/-- Explicit $M$-repetition low-level QPSK super-channel Markov kernel `Bool ↝ ℂ`: for $M > 0$,
given the low-level bit $v^L$, it draws a uniform high-level bit $v^H$ and an $M$-use complex
AWGN vector $n$ from `repetitionNoiseMeasure M σ` and outputs the normalized coherent receiver
sum $\frac{1}{\sqrt{M}} \sum_{m=1}^M (x_m + n_m)$. -/
@[expose] def qpskRepetitionLowChannel (A σ : ℝ) (hσ : 0 < σ) (M : ℕ) :
    ProbabilityTheory.Kernel Bool ℂ :=
  if _hM : 0 < M then
    Kernel.ofFunOfCountable fun vL ↦
      ((PMF.uniformFintype Bool).toMeasure.prod (repetitionNoiseMeasure M σ)).map
        (fun p : Bool × (Fin M → ℂ) ↦
          repetitionNormalized M
            (fun m ↦ repetitionSymbol M (qpskMap A vL p.1) + p.2 m))
  else
    qpskLowChannel A σ hσ

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskRepetitionLowChannel`. -/
theorem qpskRepetitionLowChannel_def (A σ : ℝ) (hσ : 0 < σ) (M : ℕ) :
    qpskRepetitionLowChannel A σ hσ M =
      if _hM : 0 < M then
        Kernel.ofFunOfCountable fun vL ↦
          ((PMF.uniformFintype Bool).toMeasure.prod (repetitionNoiseMeasure M σ)).map
            (fun p : Bool × (Fin M → ℂ) ↦
              repetitionNormalized M
                (fun m ↦ repetitionSymbol M (qpskMap A vL p.1) + p.2 m))
      else
        qpskLowChannel A σ hσ :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2105_11272.qpskRepetitionLowChannel` for $M > 0$. -/
theorem qpskRepetitionLowChannel_apply_of_pos (A σ : ℝ) (hσ : 0 < σ) {M : ℕ} (hM : 0 < M)
    (vL : Bool) :
    qpskRepetitionLowChannel A σ hσ M vL =
      ((PMF.uniformFintype Bool).toMeasure.prod (repetitionNoiseMeasure M σ)).map
        (fun p : Bool × (Fin M → ℂ) ↦
          repetitionNormalized M
            (fun m ↦ repetitionSymbol M (qpskMap A vL p.1) + p.2 m)) := by
  simp only [qpskRepetitionLowChannel_def, hM, ↓reduceDIte]
  rfl

/-- Markov kernel instance for `Papers.arxiv_2105_11272.qpskRepetitionLowChannel`. -/
instance isMarkovKernel_qpskRepetitionLowChannel (A σ : ℝ) (hσ : 0 < σ) (M : ℕ) :
    IsMarkovKernel (qpskRepetitionLowChannel A σ hσ M) := by
  rw [qpskRepetitionLowChannel_def]
  split_ifs with hM
  · refine ⟨fun vL ↦ ?_⟩
    change IsProbabilityMeasure
      (((PMF.uniformFintype Bool).toMeasure.prod (repetitionNoiseMeasure M σ)).map _)
    have hmeas : Measurable (fun p : Bool × (Fin M → ℂ) ↦
        repetitionNormalized M
          (fun m ↦ repetitionSymbol M (qpskMap A vL p.1) + p.2 m)) :=
      (measurable_repetitionNormalized M).comp
        (Measurable.of_eval fun m ↦
          ((measurable_of_finite (fun b : Bool ↦ repetitionSymbol M (qpskMap A vL b))).comp
            measurable_fst).add ((measurable_pi_apply m).comp measurable_snd))
    have : AEMeasurable
        (fun p : Bool × (Fin M → ℂ) ↦
          repetitionNormalized M
            (fun m ↦ repetitionSymbol M (qpskMap A vL p.1) + p.2 m))
        ((PMF.uniformFintype Bool).toMeasure.prod (repetitionNoiseMeasure M σ)) :=
      hmeas.aemeasurable
    exact inferInstance
  · exact isMarkovKernel_qpskLowChannel A σ hσ

/-- Distributional equivalence of coherent $M$-repetition for each QPSK symbol
$\mathcal{Q}(v^L, v^H)$: under `repetitionNoiseMeasure M σ` ($M > 0$, $\sigma > 0$), the
normalized coherent receiver sum has exact single-use law
`complexGaussian1D (qpskMap A vL vH) (σ ^ 2)`. -/
theorem qpskRepetitionSingleSymbolLaw (A : ℝ) (vL vH : Bool) {σ : ℝ} (hσ : 0 < σ)
    {M : ℕ} (hM : 0 < M) :
    HasLaw
      (fun n : Fin M → ℂ ↦
        repetitionNormalized M (fun m ↦ repetitionSymbol M (qpskMap A vL vH) + n m))
      (complexGaussian1D (qpskMap A vL vH) (σ ^ 2)) (repetitionNoiseMeasure M σ) :=
  repetitionNormalized_hasLaw_singleUse hM (qpskMap A vL vH) hσ

/-- Full low-level channel-law invariance under coherent $M$-repetition: when the high-level bit
$v^H$ is drawn uniformly on `Bool` and the $M$-use noise vector $n$ is drawn from
`repetitionNoiseMeasure M σ` ($M > 0$, $\sigma > 0$), the normalized coherent receiver sum has
exact law `qpskLowChannel A σ hσ vL`. -/
theorem qpskRepetitionLowChannel_hasLaw (A : ℝ) {σ : ℝ} (hσ : 0 < σ) {M : ℕ} (hM : 0 < M)
    (vL : Bool) :
    HasLaw
      (fun p : Bool × (Fin M → ℂ) ↦
        repetitionNormalized M (fun m ↦ repetitionSymbol M (qpskMap A vL p.1) + p.2 m))
      (qpskLowChannel A σ hσ vL)
      ((PMF.uniformFintype Bool).toMeasure.prod (repetitionNoiseMeasure M σ)) := by
  let f : Bool × (Fin M → ℂ) → ℂ := fun p ↦
    repetitionNormalized M (fun m ↦ repetitionSymbol M (qpskMap A vL p.1) + p.2 m)
  have hf_meas : Measurable f :=
    (measurable_repetitionNormalized M).comp
      (Measurable.of_eval fun m ↦
        ((measurable_of_finite (fun b : Bool ↦ repetitionSymbol M (qpskMap A vL b))).comp
          measurable_fst).add ((measurable_pi_apply m).comp measurable_snd))
  refine HasLaw.mk hf_meas.aemeasurable ?_
  ext s hs
  rw [Measure.map_apply hf_meas hs,
    Measure.prod_apply (hf_meas hs), lintegral_fintype, Fintype.sum_bool]
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]
    norm_num
  have hbool :
      ∀ b : Bool, (PMF.uniformFintype Bool).toMeasure {b} = ENNReal.ofReal (1 / 2 : ℝ) := by
    intro b
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, hhalf]
  have hslice : ∀ b : Bool,
      repetitionNoiseMeasure M σ (Prod.mk b ⁻¹' (f ⁻¹' s)) =
        volume.withDensity (complexGaussian1DPDF (qpskMap A vL b) σ) s := by
    intro b
    have hlaw := qpskRepetitionSingleSymbolLaw A vL b hσ hM
    have hpre : Prod.mk b ⁻¹' (f ⁻¹' s) =
        (fun n : Fin M → ℂ ↦
          repetitionNormalized M (fun m ↦ repetitionSymbol M (qpskMap A vL b) + n m)) ⁻¹' s :=
      rfl
    rw [hpre, ← Measure.map_apply (by fun_prop) hs, hlaw.map_eq,
      complexGaussian1D_sq_eq_withDensity _ hσ]
  simp_rw [hbool, hslice, withDensity_apply _ hs,
    ← lintegral_mul_const _ (measurable_complexGaussian1DPDF (qpskMap A vL false) σ),
    ← lintegral_mul_const _ (measurable_complexGaussian1DPDF (qpskMap A vL true) σ)]
  rw [add_comm (∫⁻ a in s, complexGaussian1DPDF (qpskMap A vL true) σ a * ENNReal.ofReal (1 / 2)),
    ← lintegral_add_left
      ((measurable_complexGaussian1DPDF (qpskMap A vL false) σ).mul_const _),
    qpskLowChannel_apply, qpskLowCondMeasure_def, withDensity_apply _ hs]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [mul_comm (complexGaussian1DPDF (qpskMap A vL false) σ y) (ENNReal.ofReal (1 / 2)),
    mul_comm (complexGaussian1DPDF (qpskMap A vL true) σ y) (ENNReal.ofReal (1 / 2)),
    ← mul_add, qpskLowCondPDF_def, qpskLowCondPDFReal_def, complexGaussian1DPDF_def,
    complexGaussian1DPDF_def,
    ← ENNReal.ofReal_add (complexGaussian1DPDFReal_nonneg _ σ y)
      (complexGaussian1DPDFReal_nonneg _ σ y),
    ← ENNReal.ofReal_mul (by norm_num)]

/-- Exact kernel equality between the coherent $M$-repetition low-level super-channel and the
single-use low-level QPSK AWGN channel for every $M > 0$. -/
theorem qpskRepetitionLowChannel_eq_qpskLowChannel (A : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {M : ℕ} (hM : 0 < M) :
    qpskRepetitionLowChannel A σ hσ M = qpskLowChannel A σ hσ := by
  ext vL : 1
  rw [qpskRepetitionLowChannel_apply_of_pos A σ hσ hM vL]
  exact (qpskRepetitionLowChannel_hasLaw A hσ hM vL).map_eq

/-- Per-use SNR identity for $M$-fold repetition of any QPSK symbol $\mathcal{Q}(v^L, v^H)$:
$\|x'\|^2 / \sigma^2 = (A^2 / \sigma^2) / M = \mathrm{repetitionPerUseSNR}(A^2 / \sigma^2, M)$. -/
theorem qpskRepetitionPerUseSNR_eq (A : ℝ) {σ : ℝ} (hσ : 0 < σ) {M : ℕ} (hM : 0 < M)
    (vL vH : Bool) :
    ‖repetitionSymbol M (qpskMap A vL vH)‖ ^ 2 / σ ^ 2 =
      repetitionPerUseSNR (A ^ 2 / σ ^ 2) M :=
  (repetition_combinedSNR_eq (qpskMap A vL vH) (norm_sq_qpskMap A vL vH).symm hσ hM rfl).1

/-- Mutual information and effective rate of the combined coherent $M$-repetition QPSK low-level
super-channel `qpskRepetitionLowChannel A σ hσ M` for $A > 0$, $\sigma > 0$, and $M > 0$: its
base-2 channel mutual information equals $\mathcal{I}^L(A^2 / \sigma^2)$, and dividing by $M$
channel uses yields
`lowLevelRepetitionRate (A ^ 2 / σ ^ 2) (repetitionPerUseSNR (A ^ 2 / σ ^ 2) M)`. -/
theorem qpskRepetitionSuperChannelMutualInfo_eq {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ)
    {M : ℕ} (hM : 0 < M) :
    (InformationTheory.channelMutualInfo (PMF.uniformFintype Bool).toMeasure
        (qpskRepetitionLowChannel A σ hσ M)).toReal / Real.log 2 =
      qpskLowMutualInfo (A ^ 2 / σ ^ 2) ∧
    repetitionRate
      ((InformationTheory.channelMutualInfo (PMF.uniformFintype Bool).toMeasure
        (qpskRepetitionLowChannel A σ hσ M)).toReal / Real.log 2) M =
      lowLevelRepetitionRate (A ^ 2 / σ ^ 2) (repetitionPerUseSNR (A ^ 2 / σ ^ 2) M) := by
  have hmi :
      (InformationTheory.channelMutualInfo (PMF.uniformFintype Bool).toMeasure
          (qpskRepetitionLowChannel A σ hσ M)).toReal / Real.log 2 =
        qpskLowMutualInfo (A ^ 2 / σ ^ 2) := by
    rw [qpskRepetitionLowChannel_eq_qpskLowChannel A hσ hM,
      ← qpskLowChannelMutualInfo_eq_channelMutualInfo A hσ,
      qpskLowChannelMutualInfo_eq hA hσ]
  refine ⟨hmi, ?_⟩
  rw [hmi]
  exact (lowLevelRepetitionRate_div_nat (div_pos (sq_pos_of_pos hA) (sq_pos_of_pos hσ)) hM).symm

end ChannelInvariance

/-! ### Theorem 1: Strict Superiority of Repetition Achievable Rate -/

section TheoremOne

/-- Conditional strict-convexity form of the repetition rate bound: if $\gamma_1 > 0$,
$\mathcal{I}^L$ is strictly convex on $[0, \gamma_1]$, and $M \ge 2$, then at
$\gamma_M = \gamma_1 / M$, the low-level mutual information is strictly below both the origin secant
$\frac{\mathcal{I}^L(\gamma_1)}{\gamma_1} \gamma_M$ and the repetition achievable rate
$\mathcal{R}^L(\gamma_M)$. -/
theorem qpskLowMutualInfo_lt_lowLevelRepetitionRate_of_strictConvexOn
    {γ₁ : ℝ} (hγ₁ : 0 < γ₁)
    (hconv : StrictConvexOn ℝ (Set.Icc 0 γ₁) qpskLowMutualInfo)
    {M : ℕ} (hM : 2 ≤ M) :
    let γ_M := repetitionPerUseSNR γ₁ M
    qpskLowMutualInfo γ_M < (qpskLowMutualInfo γ₁ / γ₁) * γ_M ∧
      qpskLowMutualInfo γ_M < lowLevelRepetitionRate γ₁ γ_M := by
  have hM1 : (1 : ℝ) < (M : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hM0 : (0 : ℝ) < (M : ℝ) := by positivity
  have hmem : repetitionPerUseSNR γ₁ M ∈ Set.Ioo 0 γ₁ := by
    rw [repetitionPerUseSNR_def]
    exact ⟨div_pos hγ₁ hM0, div_lt_self hγ₁ hM1⟩
  have hsec := strictConvexOn_Icc_zero_secant_lt hconv hγ₁ qpskLowMutualInfo_zero hmem
  exact ⟨hsec, hsec⟩

/-- Existence in a strict-convexity region $[0, \gamma_c]$: whenever $\gamma_c > 0$,
$\mathcal{I}^L$ is strictly convex on $[0, \gamma_c]$, and $\gamma_1 \in (0, \gamma_c]$, taking
$M = 2$ gives an interior SNR $\gamma_2 = \gamma_1 / 2 \in (0, \gamma_c)$ where
$\mathcal{I}^L(\gamma_2) < \mathcal{R}^L(\gamma_2)$. -/
theorem exists_lowLevelRepetitionRate_gt_in_convexRegion
    {γ_c γ₁ : ℝ} (hγc : 0 < γ_c)
    (hconv : StrictConvexOn ℝ (Set.Icc 0 γ_c) qpskLowMutualInfo)
    (hγ₁ : γ₁ ∈ Set.Ioc 0 γ_c) :
    repetitionPerUseSNR γ₁ 2 ∈ Set.Ioo 0 γ_c ∧
      qpskLowMutualInfo (repetitionPerUseSNR γ₁ 2) <
        lowLevelRepetitionRate γ₁ (repetitionPerUseSNR γ₁ 2) := by
  rcases hγ₁ with ⟨hγ₁_pos, hγ₁_le⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [repetitionPerUseSNR_def]
    positivity
  · rw [repetitionPerUseSNR_def]
    calc
      γ₁ / 2 ≤ γ_c / 2 := by gcongr
      _ < γ_c := half_lt_self hγc
  · refine (qpskLowMutualInfo_lt_lowLevelRepetitionRate_of_strictConvexOn hγ₁_pos ?_ le_rfl).2
    exact ⟨convex_Icc 0 γ₁, fun x hx y hy hxy a b ha hb hab ↦
      hconv.2 (Set.Icc_subset_Icc_right hγ₁_le hx) (Set.Icc_subset_Icc_right hγ₁_le hy)
        hxy ha hb hab⟩

/-- Unconditional strict repetition superiority on the low-SNR interval $(0, 1 / 16]$: for every
$\gamma_1 \in (0, 1 / 16]$ and every repetition factor $M \ge 2$, at $\gamma_M = \gamma_1 / M$ the
low-level mutual information is strictly below both the origin secant and
$\mathcal{R}^L(\gamma_M)$. -/
theorem qpskLowMutualInfo_lt_lowLevelRepetitionRate_on_Icc
    {γ₁ : ℝ} (hγ₁ : γ₁ ∈ Set.Ioc (0 : ℝ) (1 / 16)) {M : ℕ} (hM : 2 ≤ M) :
    let γ_M := repetitionPerUseSNR γ₁ M
    qpskLowMutualInfo γ_M < (qpskLowMutualInfo γ₁ / γ₁) * γ_M ∧
      qpskLowMutualInfo γ_M < lowLevelRepetitionRate γ₁ γ_M := by
  rcases hγ₁ with ⟨hγ₁_pos, hγ₁_le⟩
  refine qpskLowMutualInfo_lt_lowLevelRepetitionRate_of_strictConvexOn hγ₁_pos ?_ hM
  exact ⟨convex_Icc 0 γ₁, fun x hx y hy hxy a b ha hb hab ↦
    strictConvexOn_qpskLowMutualInfo_Icc.2
      (Set.Icc_subset_Icc_right hγ₁_le hx)
      (Set.Icc_subset_Icc_right hγ₁_le hy) hxy ha hb hab⟩

/-- Unconditional existence on the actual QPSK low-level mutual information $\mathcal{I}^L$:
for every positive base SNR $\gamma_1 > 0$, there exists a repetition factor $M \ge 2$ such that
$\mathcal{I}^L(\gamma_1 / M) < \mathcal{R}^L(\gamma_1 / M)$. -/
theorem exists_unconditional_repetition_gt_qpskLowMutualInfo
    {γ₁ : ℝ} (hγ₁ : 0 < γ₁) :
    ∃ M : ℕ, 2 ≤ M ∧
      qpskLowMutualInfo (repetitionPerUseSNR γ₁ M) <
        lowLevelRepetitionRate γ₁ (repetitionPerUseSNR γ₁ M) := by
  have hI₁ : 0 < qpskLowMutualInfo γ₁ := qpskLowMutualInfo_pos hγ₁
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨M, hM_gt⟩ :=
    exists_nat_gt (max (2 : ℝ) ((3 * γ₁ ^ 2) / (2 * Real.log 2 * qpskLowMutualInfo γ₁)))
  have hM_ge_two : 2 ≤ M :=
    Nat.cast_le.mp ((le_max_left (2 : ℝ) _).trans hM_gt.le)
  have hM_bound : (3 * γ₁ ^ 2) / (2 * Real.log 2 * qpskLowMutualInfo γ₁) < (M : ℝ) :=
    (le_max_right (2 : ℝ) _).trans_lt hM_gt
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  refine ⟨M, hM_ge_two, ?_⟩
  have hsq : qpskLowMutualInfo (repetitionPerUseSNR γ₁ M) ≤
      (3 / (2 * Real.log 2)) * (repetitionPerUseSNR γ₁ M) ^ 2 := by
    refine qpskLowMutualInfo_le_sq ?_
    rw [repetitionPerUseSNR_def]
    positivity
  have hmul : 3 * γ₁ ^ 2 < 2 * Real.log 2 * qpskLowMutualInfo γ₁ * (M : ℝ) := by
    have hmul' := (div_lt_iff₀ (by positivity)).mp hM_bound
    linarith
  have hlt : (3 / (2 * Real.log 2)) * (repetitionPerUseSNR γ₁ M) ^ 2 <
      lowLevelRepetitionRate γ₁ (repetitionPerUseSNR γ₁ M) := by
    rw [repetitionPerUseSNR_def, lowLevelRepetitionRate_def]
    have hden : 0 < 2 * Real.log 2 * (M : ℝ) ^ 2 := by positivity
    rw [show (3 / (2 * Real.log 2)) * (γ₁ / (M : ℝ)) ^ 2 =
          (3 * γ₁ ^ 2) / (2 * Real.log 2 * (M : ℝ) ^ 2) by ring,
      show (qpskLowMutualInfo γ₁ / γ₁) * (γ₁ / (M : ℝ)) =
          (2 * Real.log 2 * qpskLowMutualInfo γ₁ * (M : ℝ)) /
            (2 * Real.log 2 * (M : ℝ) ^ 2) by
        field_simp [hγ₁.ne', hlog2.ne', hM_pos.ne']]
    exact div_lt_div_of_pos_right hmul hden
  exact hsq.trans_lt hlt

/-- Explicit numerical witness inside the convex region $(0, 1.5]$: at base SNR $\gamma_1 = 1$ and
repetition factor $M = 300000$, $\mathcal{I}^L(1 / 300000) < \mathcal{R}^L(1 / 300000)$. -/
theorem concrete_repetition_gt_qpskLowMutualInfo_witness :
    qpskLowMutualInfo (repetitionPerUseSNR 1 300000) <
      lowLevelRepetitionRate 1 (repetitionPerUseSNR 1 300000) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq : qpskLowMutualInfo (repetitionPerUseSNR 1 300000) ≤
      (3 / (2 * Real.log 2)) * (repetitionPerUseSNR 1 300000) ^ 2 := by
    refine qpskLowMutualInfo_le_sq ?_
    rw [repetitionPerUseSNR_def]
    norm_num
  have hub : (3 / (2 * Real.log 2)) * (repetitionPerUseSNR 1 300000) ^ 2 <
      (1 / 24000000000 : ℝ) := by
    rw [repetitionPerUseSNR_def]
    have hgt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    rw [show (3 / (2 * Real.log 2)) * ((1 : ℝ) / (300000 : ℕ)) ^ 2 =
          1 / (60000000000 * Real.log 2) by ring,
      one_div_lt_one_div (by positivity) (by norm_num)]
    linarith
  have hlb : (1 / 24000000000 : ℝ) < lowLevelRepetitionRate 1 (repetitionPerUseSNR 1 300000) := by
    rw [lowLevelRepetitionRate_def, repetitionPerUseSNR_def]
    have h1 := one_div_80000_lt_qpskLowMutualInfo_one
    norm_num at h1 ⊢
    linarith
  exact hsq.trans_lt (hub.trans hlb)

/-- Existence witness inside the convex SNR region $(0, 3 / 2]$: there exist
$\gamma_1 \in (0, 3 / 2]$ and $M \ge 2$ such that
$\mathcal{I}^L(\gamma_1 / M) < \mathcal{R}^L(\gamma_1 / M)$. -/
theorem exists_repetition_gt_qpskLowMutualInfo_in_paper_region :
    ∃ γ₁ ∈ Set.Ioc (0 : ℝ) (3 / 2), ∃ M : ℕ, 2 ≤ M ∧
      qpskLowMutualInfo (repetitionPerUseSNR γ₁ M) <
        lowLevelRepetitionRate γ₁ (repetitionPerUseSNR γ₁ M) :=
  ⟨1, ⟨by norm_num, by norm_num⟩, 300000, by norm_num,
    concrete_repetition_gt_qpskLowMutualInfo_witness⟩

end TheoremOne

/-! ### Operational Theorem 1 over the Physical $(n \cdot M)$-Use Repetition Channel -/

section OperationalTheoremOne

private lemma measurable_repetitionBlockNormalized (n M : ℕ) :
    Measurable (repetitionBlockNormalized n M) := by
  refine Measurable.of_eval fun i ↦ ?_
  have heq : (fun y : Fin n → Fin M → ℂ ↦ repetitionBlockNormalized n M y i) =
      fun y ↦ repetitionNormalized M (y i) :=
    funext fun y ↦ repetitionBlockNormalized_def n M y i
  rw [heq]
  exact (measurable_repetitionNormalized M).comp (measurable_pi_apply i)

/-- Exact block error-probability equivalence between the physical $(n \cdot M)$-use coherent
repetition complex AWGN channel (with $n$ independent uniformly random high-level bits
`p.1 : Fin n → Bool` and $n \cdot M$ i.i.d. AWGN variables `p.2 : Fin n → Fin M → ℂ`) and the
$n$-fold product low-level channel `Measure.pi fun i ↦ qpskLowChannel A σ hσ (x i)`. -/
theorem repetitionBlock_qpskLowChannel_errorProb_eq
    (A : ℝ) {σ : ℝ} (hσ : 0 < σ) {M : ℕ} (hM : 0 < M) (n : ℕ)
    (x : Fin n → Bool) {E : Set (Fin n → ℂ)} (hE : MeasurableSet E) :
    ((Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure).prod
        (repetitionBlockNoiseMeasure n M σ)).real
        {p | repetitionBlockNormalized n M
          (fun i j ↦ repetitionSymbol M (qpskMap A (x i) (p.1 i)) + p.2 i j) ∈ E} =
      (Measure.pi fun i : Fin n ↦ qpskLowChannel A σ hσ (x i)).real E := by
  let U : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let N : Measure (Fin M → ℂ) := repetitionNoiseMeasure M σ
  let f : (i : Fin n) → Bool × (Fin M → ℂ) → ℂ := fun i q ↦
    repetitionNormalized M (fun j ↦ repetitionSymbol M (qpskMap A (x i) q.1) + q.2 j)
  have hf_meas : ∀ i : Fin n, Measurable (f i) := fun i ↦
    (measurable_repetitionNormalized M).comp
      (Measurable.of_eval fun j ↦
        ((measurable_of_finite (fun b : Bool ↦ repetitionSymbol M (qpskMap A (x i) b))).comp
          measurable_fst).add ((measurable_pi_apply j).comp measurable_snd))
  have hf_law : ∀ i : Fin n, (U.prod N).map (f i) = qpskLowChannel A σ hσ (x i) := fun i ↦
    (qpskRepetitionLowChannel_hasLaw A hσ hM (x i)).map_eq
  have hsigma : ∀ i : Fin n, SigmaFinite ((U.prod N).map (f i)) := fun i ↦ by
    rw [hf_law i]
    infer_instance
  let Ψ : (Fin n → Bool) × (Fin n → Fin M → ℂ) → (Fin n → ℂ) := fun p ↦
    repetitionBlockNormalized n M
      (fun i j ↦ repetitionSymbol M (qpskMap A (x i) (p.1 i)) + p.2 i j)
  have hΨ_meas : Measurable Ψ := by
    refine (measurable_repetitionBlockNormalized n M).comp ?_
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    exact ((measurable_of_finite (fun b : Bool ↦ repetitionSymbol M (qpskMap A (x i) b))).comp
      ((measurable_pi_apply i).comp measurable_fst)).add
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))
  let e : (Fin n → Bool × (Fin M → ℂ)) ≃ᵐ (Fin n → Bool) × (Fin n → Fin M → ℂ) :=
    MeasurableEquiv.arrowProdEquivProdArrow Bool (Fin M → ℂ) (Fin n)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin n ↦ U.prod N)
      ((Measure.pi fun _ : Fin n ↦ U).prod (Measure.pi fun _ : Fin n ↦ N)) :=
    measurePreserving_arrowProdEquivProdArrow Bool (Fin M → ℂ) (Fin n)
      (fun _ ↦ U) (fun _ ↦ N)
  have hcomp : Ψ ∘ e = fun z : Fin n → Bool × (Fin M → ℂ) ↦ fun i : Fin n ↦ f i (z i) := by
    ext z i
    exact repetitionBlockNormalized_def n M _ i
  have hmap : ((Measure.pi fun _ : Fin n ↦ U).prod (repetitionBlockNoiseMeasure n M σ)).map Ψ =
      Measure.pi fun i : Fin n ↦ qpskLowChannel A σ hσ (x i) := by
    rw [repetitionBlockNoiseMeasure_def]
    change ((Measure.pi fun _ : Fin n ↦ U).prod (Measure.pi fun _ : Fin n ↦ N)).map Ψ = _
    rw [← hmp.map_eq, Measure.map_map hΨ_meas e.measurable, hcomp,
      Measure.pi_map_pi fun i ↦ (hf_meas i).aemeasurable]
    congr 1
    funext i
    exact hf_law i
  rw [← hmap, map_measureReal_apply hΨ_meas hE]
  rfl

/-- Operational Shannon coding form of Theorem 1 conditional on a strict rate gap: whenever
$A > 0$, $\sigma > 0$, $M > 0$, and $\mathcal{I}^L(\gamma_1 / M) < \mathcal{R}^L(\gamma_1 / M)$
at $\gamma_1 = A^2 / \sigma^2$, there exist a per-channel-use rate $R_{\mathrm{rep}}$ strictly
above $\mathcal{I}^L(\gamma_1 / M)$ and deterministic $(n \cdot M)$-use block codes
`(K n, c n, g n)` over the physical coherent $M$-repetition complex AWGN channel with measurable
decoders `g n`, per-channel-use rate at least $R_{\mathrm{rep}}$ for all $n \ge 1$, and average
block decoding error probability tending to `0` as $n \to \infty$. -/
theorem exists_operational_repetition_code_gt_mutualInfo_of_lt
    {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) {M : ℕ} (hM : 0 < M)
    (hgt : qpskLowMutualInfo (repetitionPerUseSNR (A ^ 2 / σ ^ 2) M) <
      lowLevelRepetitionRate (A ^ 2 / σ ^ 2) (repetitionPerUseSNR (A ^ 2 / σ ^ 2) M)) :
    ∃ (R_rep : ℝ) (K : ℕ → ℕ) (c : ∀ n, Fin (K n) → (Fin n → Bool))
      (g : ∀ n, (Fin n → Fin M → ℂ) → Fin (K n)),
      qpskLowMutualInfo (repetitionPerUseSNR (A ^ 2 / σ ^ 2) M) < R_rep ∧
      (∀ n, Measurable (g n)) ∧
      (∀ n, 1 ≤ n → 1 ≤ K n ∧ R_rep ≤ Real.logb 2 (K n) / ((n * M : ℕ) : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((K n : ℝ)⁻¹ * ∑ m : Fin (K n),
          ((Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure).prod
            (repetitionBlockNoiseMeasure n M σ)).real
            {p | g n (fun i j ↦
              repetitionSymbol M (qpskMap A (c n m i) (p.1 i)) + p.2 i j) ≠ m}))
        Filter.atTop (𝓝 0) := by
  let γ₁ : ℝ := A ^ 2 / σ ^ 2
  let γ_M : ℝ := repetitionPerUseSNR γ₁ M
  let R_rep : ℝ := (qpskLowMutualInfo γ_M + lowLevelRepetitionRate γ₁ γ_M) / 2
  let R₁ : ℝ := (M : ℝ) * R_rep
  have hγ₁ : 0 < γ₁ := div_pos (sq_pos_of_pos hA) (sq_pos_of_pos hσ)
  have hγ_M_nn : 0 ≤ γ_M := by
    dsimp [γ_M]
    rw [repetitionPerUseSNR_def]
    positivity
  have hI_M_nn : 0 ≤ qpskLowMutualInfo γ_M := qpskLowMutualInfo_nonneg hγ_M_nn
  have hR_rep_gt : qpskLowMutualInfo γ_M < R_rep := by
    dsimp [R_rep]
    linarith
  have hR_rep_lt : R_rep < lowLevelRepetitionRate γ₁ γ_M := by
    dsimp [R_rep]
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hR₁_nn : 0 ≤ R₁ := mul_nonneg hM_pos.le (hI_M_nn.trans hR_rep_gt.le)
  have hR₁_lt : R₁ < qpskLowMutualInfo γ₁ := by
    calc R₁ = (M : ℝ) * R_rep := rfl
      _ < (M : ℝ) * lowLevelRepetitionRate γ₁ γ_M := mul_lt_mul_of_pos_left hR_rep_lt hM_pos
      _ = (M : ℝ) * (qpskLowMutualInfo γ₁ / (M : ℝ)) := by
          rw [lowLevelRepetitionRate_div_nat hγ₁ hM, repetitionRate_def]
      _ = qpskLowMutualInfo γ₁ := mul_div_cancel₀ _ hM_pos.ne'
  obtain ⟨K, c, g₁, hg₁_meas, hrate₁, htend₁⟩ :=
    exists_code_qpskLowChannel_of_lt_mutualInfo hA hσ hR₁_nn hR₁_lt
  refine ⟨R_rep, K, c, fun n y ↦ g₁ n (repetitionBlockNormalized n M y),
    hR_rep_gt, fun n ↦ (hg₁_meas n).comp (measurable_repetitionBlockNormalized n M),
    fun n hn ↦ ?_, ?_⟩
  · refine ⟨(hrate₁ n hn).1, ?_⟩
    have hrate_div := div_le_div_of_nonneg_right (hrate₁ n hn).2 hM_pos.le
    rw [show R₁ / (M : ℝ) = R_rep by dsimp [R₁]; exact mul_div_cancel_left₀ _ hM_pos.ne',
      div_div, ← Nat.cast_mul] at hrate_div
    exact hrate_div
  · have herr_eq :
        (fun n : ℕ ↦ ((K n : ℝ)⁻¹ * ∑ m : Fin (K n),
          ((Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure).prod
            (repetitionBlockNoiseMeasure n M σ)).real
            {p | g₁ n (repetitionBlockNormalized n M (fun i j ↦
              repetitionSymbol M (qpskMap A (c n m i) (p.1 i)) + p.2 i j)) ≠ m})) =
        fun n : ℕ ↦ ((K n : ℝ)⁻¹ * ∑ m : Fin (K n),
          (Measure.pi fun i : Fin n ↦ qpskLowChannel A σ hσ (c n m i)).real
            {y | g₁ n y ≠ m}) := by
      ext n
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hE : MeasurableSet {y : Fin n → ℂ | g₁ n y ≠ m} :=
        (measurableSet_eq_fun (hg₁_meas n) measurable_const).compl
      exact repetitionBlock_qpskLowChannel_errorProb_eq A hσ hM n (c n m) hE
    rw [herr_eq]
    exact htend₁

/-- Unconditional operational Theorem 1 on the zero-SNR strict-convexity interval $(0, 1 / 16]$:
for all $A > 0$, $\sigma > 0$ with $A^2 / \sigma^2 \le 1 / 16$ and every $M \ge 2$, there exist a
per-channel-use rate $R_{\mathrm{rep}} > \mathcal{I}^L(\gamma_1 / M)$ and deterministic
$(n \cdot M)$-use block codes over the physical coherent $M$-repetition complex AWGN channel
achieving rate at least $R_{\mathrm{rep}}$ with average error probability tending to `0`. -/
theorem exists_operational_repetition_code_on_Icc
    {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hγ : A ^ 2 / σ ^ 2 ≤ 1 / 16)
    {M : ℕ} (hM : 2 ≤ M) :
    ∃ (R_rep : ℝ) (K : ℕ → ℕ) (c : ∀ n, Fin (K n) → (Fin n → Bool))
      (g : ∀ n, (Fin n → Fin M → ℂ) → Fin (K n)),
      qpskLowMutualInfo (repetitionPerUseSNR (A ^ 2 / σ ^ 2) M) < R_rep ∧
      (∀ n, Measurable (g n)) ∧
      (∀ n, 1 ≤ n → 1 ≤ K n ∧ R_rep ≤ Real.logb 2 (K n) / ((n * M : ℕ) : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((K n : ℝ)⁻¹ * ∑ m : Fin (K n),
          ((Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure).prod
            (repetitionBlockNoiseMeasure n M σ)).real
            {p | g n (fun i j ↦
              repetitionSymbol M (qpskMap A (c n m i) (p.1 i)) + p.2 i j) ≠ m}))
        Filter.atTop (𝓝 0) := by
  have hγ_pos : 0 < A ^ 2 / σ ^ 2 := div_pos (sq_pos_of_pos hA) (sq_pos_of_pos hσ)
  have hgt := (qpskLowMutualInfo_lt_lowLevelRepetitionRate_on_Icc ⟨hγ_pos, hγ⟩ hM).2
  exact exists_operational_repetition_code_gt_mutualInfo_of_lt hA hσ (by omega) hgt

/-- Unconditional operational Theorem 1 for every positive SNR: for all $A > 0$ and $\sigma > 0$,
there exists a repetition factor $M \ge 2$, a per-channel-use rate
$R_{\mathrm{rep}} > \mathcal{I}^L((A^2 / \sigma^2) / M)$, and deterministic $(n \cdot M)$-use
block codes over the physical coherent $M$-repetition complex AWGN channel achieving rate at least
$R_{\mathrm{rep}}$ with average error probability tending to `0`. -/
theorem exists_unconditional_operational_repetition_code
    {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    ∃ (M : ℕ), 2 ≤ M ∧
      ∃ (R_rep : ℝ) (K : ℕ → ℕ) (c : ∀ n, Fin (K n) → (Fin n → Bool))
        (g : ∀ n, (Fin n → Fin M → ℂ) → Fin (K n)),
        qpskLowMutualInfo (repetitionPerUseSNR (A ^ 2 / σ ^ 2) M) < R_rep ∧
        (∀ n, Measurable (g n)) ∧
        (∀ n, 1 ≤ n → 1 ≤ K n ∧ R_rep ≤ Real.logb 2 (K n) / ((n * M : ℕ) : ℝ)) ∧
        Filter.Tendsto
          (fun n : ℕ ↦ ((K n : ℝ)⁻¹ * ∑ m : Fin (K n),
            ((Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure).prod
              (repetitionBlockNoiseMeasure n M σ)).real
              {p | g n (fun i j ↦
                repetitionSymbol M (qpskMap A (c n m i) (p.1 i)) + p.2 i j) ≠ m}))
          Filter.atTop (𝓝 0) := by
  have hγ₁ : 0 < A ^ 2 / σ ^ 2 := div_pos (sq_pos_of_pos hA) (sq_pos_of_pos hσ)
  obtain ⟨M, hM, hgt⟩ := exists_unconditional_repetition_gt_qpskLowMutualInfo hγ₁
  exact ⟨M, hM, exists_operational_repetition_code_gt_mutualInfo_of_lt hA hσ (by omega) hgt⟩

/-- Concrete operational witness of Theorem 1 inside the convex region $(0, 1.5]$ at $A = 1$,
$\sigma = 1$, and $M = 300000$. -/
theorem concrete_operational_repetition_code_witness :
    ∃ (R_rep : ℝ) (K : ℕ → ℕ) (c : ∀ n, Fin (K n) → (Fin n → Bool))
      (g : ∀ n, (Fin n → Fin 300000 → ℂ) → Fin (K n)),
      qpskLowMutualInfo (repetitionPerUseSNR ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) 300000) < R_rep ∧
      (∀ n, Measurable (g n)) ∧
      (∀ n, 1 ≤ n → 1 ≤ K n ∧ R_rep ≤ Real.logb 2 (K n) / ((n * 300000 : ℕ) : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((K n : ℝ)⁻¹ * ∑ m : Fin (K n),
          ((Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure).prod
            (repetitionBlockNoiseMeasure n 300000 1)).real
            {p | g n (fun i j ↦
              repetitionSymbol 300000 (qpskMap 1 (c n m i) (p.1 i)) + p.2 i j) ≠ m}))
        Filter.atTop (𝓝 0) := by
  have hgt :
      qpskLowMutualInfo (repetitionPerUseSNR ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) 300000) <
        lowLevelRepetitionRate ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2)
          (repetitionPerUseSNR ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) 300000) := by
    simpa only [one_pow, div_one] using concrete_repetition_gt_qpskLowMutualInfo_witness
  exact exists_operational_repetition_code_gt_mutualInfo_of_lt
    zero_lt_one zero_lt_one (by norm_num) hgt

/-- Concrete low-SNR operational witness of Theorem 1 at $A = 1$, $\sigma = 4$ (so
$\gamma_1 = 1 / 16$), and $M = 2$. -/
theorem concrete_operational_repetition_code_witness_lowSNR :
    ∃ (R_rep : ℝ) (K : ℕ → ℕ) (c : ∀ n, Fin (K n) → (Fin n → Bool))
      (g : ∀ n, (Fin n → Fin 2 → ℂ) → Fin (K n)),
      qpskLowMutualInfo (repetitionPerUseSNR ((1 : ℝ) ^ 2 / (4 : ℝ) ^ 2) 2) < R_rep ∧
      (∀ n, Measurable (g n)) ∧
      (∀ n, 1 ≤ n → 1 ≤ K n ∧ R_rep ≤ Real.logb 2 (K n) / ((n * 2 : ℕ) : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((K n : ℝ)⁻¹ * ∑ m : Fin (K n),
          ((Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure).prod
            (repetitionBlockNoiseMeasure n 2 4)).real
            {p | g n (fun i j ↦
              repetitionSymbol 2 (qpskMap 1 (c n m i) (p.1 i)) + p.2 i j) ≠ m}))
        Filter.atTop (𝓝 0) :=
  exists_operational_repetition_code_on_Icc
    zero_lt_one (by norm_num) (by norm_num) le_rfl

end OperationalTheoremOne

end Papers.arxiv_2105_11272
