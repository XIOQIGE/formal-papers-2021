module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio A. Letizia, Andrea M. Tonello,
   "Discriminative Mutual Information Estimation for the Design of Channel Capacity Driven
   Autoencoders", arXiv:2111.07606 (v1), https://arxiv.org/abs/2111.07606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2111_07606.Autoencoder

/-!
# Autoencoder Cross-Entropy Loss, Label Smoothing, and Capacity-Driven Objective

This module formalizes Section II (``, ``, Eqs.
(2)–(4)) of Letizia and Tonello (`arXiv:2111.07606v1`) under standard Lean axioms:

1. **Label smoothing and categorical cross-entropy**: `uniformMsgDist`, `smoothedTargetDist`,
   `crossEntropyLoss`, `smoothedCrossEntropyLoss`, the convex-combination entropy-penalty
   decomposition `smoothedCrossEntropyLoss_eq_convex_comb`, the uniform-target KL decomposition
   `uniformPenalty_eq_log_add_discreteKLDiv`, and the conditional-entropy / mutual-information
   lower bound `condEntropyReal_le_crossEntropyLoss`.
2. **Capacity-driven autoencoder loss and channel capacity**: `capacityDrivenLoss`,
   `surrogateCapacityDrivenLoss`, variational surrogate upper bounds
   `capacityDrivenLoss_le_surrogate_of_ofReal_le` and `capacityDrivenLoss_le_surrogate_of_le`,
   constrained `channelCapacity`, and data-processing bounds `mutualInfo_encoder_channel_le` and
   `mutualInfo_postProcessed_channel_le_channelCapacity`.

## Main declarations

* `Papers.arxiv_2111_07606.uniformMsgDist`, `Papers.arxiv_2111_07606.smoothedTargetDist`
* `Papers.arxiv_2111_07606.crossEntropyLoss`,
  `Papers.arxiv_2111_07606.smoothedCrossEntropyLoss`,
  `Papers.arxiv_2111_07606.smoothedCrossEntropyLoss_eq_convex_comb`,
  `Papers.arxiv_2111_07606.uniformPenalty_eq_log_add_discreteKLDiv`,
  `Papers.arxiv_2111_07606.condEntropyReal_le_crossEntropyLoss`
* `Papers.arxiv_2111_07606.capacityDrivenLoss`,
  `Papers.arxiv_2111_07606.surrogateCapacityDrivenLoss`,
  `Papers.arxiv_2111_07606.capacityDrivenLoss_le_surrogate_of_le`,
  `Papers.arxiv_2111_07606.channelCapacity`,
  `Papers.arxiv_2111_07606.mutualInfo_postProcessed_channel_le_channelCapacity`

## Source correspondence

* `Autoencoder_MI.tex`: Section II (``,
  Eqs. (2)–(4), ``).

## Formalization Notes

None in this module (see `Papers/arxiv_2111_07606/Errata.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2111_07606

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal

section AutoencoderLoss

/-- The **uniform message distribution** $u(\hat{s}) = 1/M$ over the finite message alphabet
$\mathrm{Fin}\,M$. -/
noncomputable def uniformMsgDist (M : ℕ) (_ : Fin M) : ℝ :=
  1 / (M : ℝ)

/-- Definitional unfolding of `uniformMsgDist` as `1 / (M : ℝ)`. -/
theorem uniformMsgDist_def (M : ℕ) (s : Fin M) : uniformMsgDist M s = 1 / (M : ℝ) := by rfl

/-- The uniform message weight $1/M$ is nonnegative. -/
theorem uniformMsgDist_nonneg (M : ℕ) (s : Fin M) : 0 ≤ uniformMsgDist M s := by
  rw [uniformMsgDist_def]; positivity

/-- For $M > 0$, the uniform message weight $1/M$ is strictly positive. -/
theorem uniformMsgDist_pos {M : ℕ} (hM : 0 < M) (s : Fin M) : 0 < uniformMsgDist M s := by
  rw [uniformMsgDist_def]; exact one_div_pos.mpr (Nat.cast_pos.mpr hM)

/-- For $M > 0$, the uniform message distribution sums to $1$ over $\mathrm{Fin}\,M$. -/
@[simp, grind =]
theorem sum_uniformMsgDist {M : ℕ} (hM : 0 < M) : ∑ s : Fin M, uniformMsgDist M s = 1 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp [uniformMsgDist_def, Finset.sum_const, nsmul_eq_mul, hM_ne]

/-- The **label-smoothed target posterior distribution**
$\hat{p}_{\hat{S}|Y}(\hat{s}|y) = (1 - \epsilon)\delta_{\hat{s}, s} + \epsilon u(\hat{s})$
for a transmitted message $s \in \mathrm{Fin}\,M$, candidate decoded message
$\hat{s} \in \mathrm{Fin}\,M$, and smoothing weight $\epsilon \in \mathbb{R}$. -/
noncomputable def smoothedTargetDist (M : ℕ) (ε : ℝ) (s sHat : Fin M) : ℝ :=
  (1 - ε) * (if sHat = s then 1 else 0) + ε * uniformMsgDist M sHat

/-- Definitional unfolding of `smoothedTargetDist`. -/
theorem smoothedTargetDist_def (M : ℕ) (ε : ℝ) (s sHat : Fin M) :
    smoothedTargetDist M ε s sHat =
      (1 - ε) * (if sHat = s then 1 else 0) + ε * uniformMsgDist M sHat := by rfl

/-- On the true transmitted message $\hat{s} = s$, the label-smoothed target probability equals
$(1 - \epsilon) + \epsilon / M$. -/
@[simp, grind =]
theorem smoothedTargetDist_self (M : ℕ) (ε : ℝ) (s : Fin M) :
    smoothedTargetDist M ε s s = 1 - ε + ε * uniformMsgDist M s := by
  simp [smoothedTargetDist]

/-- On any incorrect message $\hat{s} \ne s$, the label-smoothed target probability equals
$\epsilon / M$. -/
theorem smoothedTargetDist_of_ne {M : ℕ} (ε : ℝ) {s sHat : Fin M} (h : sHat ≠ s) :
    smoothedTargetDist M ε s sHat = ε * uniformMsgDist M sHat := by
  simp [smoothedTargetDist, h]

/-- Without label smoothing ($\epsilon = 0$), the target distribution reduces to the one-hot
Kronecker delta $\delta_{\hat{s}, s}$. -/
@[simp, grind =]
theorem smoothedTargetDist_zero (M : ℕ) (s sHat : Fin M) :
    smoothedTargetDist M 0 s sHat = if sHat = s then 1 else 0 := by simp [smoothedTargetDist]

/-- At full smoothing ($\epsilon = 1$), the target distribution reduces to the uniform distribution
$u(\hat{s}) = 1/M$. -/
@[simp, grind =]
theorem smoothedTargetDist_one (M : ℕ) (s sHat : Fin M) :
    smoothedTargetDist M 1 s sHat = uniformMsgDist M sHat := by simp [smoothedTargetDist]

/-- For $\epsilon \in [0, 1]$, every mass of the label-smoothed target distribution is nonnegative.
-/
theorem smoothedTargetDist_nonneg {M : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s sHat : Fin M) : 0 ≤ smoothedTargetDist M ε s sHat := by
  rw [smoothedTargetDist_def]
  refine add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) ?_)
    (mul_nonneg hε0 (uniformMsgDist_nonneg M sHat))
  split_ifs <;> norm_num

/-- For $M > 0$ and $\epsilon \in (0, 1]$, every mass of the label-smoothed target distribution is
strictly positive. -/
theorem smoothedTargetDist_pos {M : ℕ} {ε : ℝ} (hM : 0 < M) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (s sHat : Fin M) : 0 < smoothedTargetDist M ε s sHat := by
  rw [smoothedTargetDist_def]
  refine add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε1) ?_)
    (mul_pos hε0 (uniformMsgDist_pos hM sHat))
  split_ifs <;> norm_num

/-- For $M > 0$ and any transmitted message $s \in \mathrm{Fin}\,M$, the label-smoothed target
distribution sums to $1$ over all candidate messages $\hat{s} \in \mathrm{Fin}\,M$. -/
@[simp, grind =]
theorem sum_smoothedTargetDist {M : ℕ} (hM : 0 < M) (ε : ℝ) (s : Fin M) :
    ∑ sHat : Fin M, smoothedTargetDist M ε s sHat = 1 := by
  simp_rw [smoothedTargetDist_def]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_uniformMsgDist hM]
  simp

/-- For $M > 0$ and $\epsilon \in [0, 1]$, every mass of the label-smoothed target distribution is
at most $1$. -/
theorem smoothedTargetDist_le_one {M : ℕ} {ε : ℝ} (hM : 0 < M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s sHat : Fin M) : smoothedTargetDist M ε s sHat ≤ 1 := by
  rw [← sum_smoothedTargetDist hM ε s]
  exact Finset.single_le_sum (fun i _ ↦ smoothedTargetDist_nonneg hε0 hε1 s i) (Finset.mem_univ _)

/-- The **categorical cross-entropy loss**
$\mathcal{L}(\theta_E, \theta_D) = \mathbb{E}_{(s, y) \sim \rho}[-\log p_{\hat{S}|Y}(s | y)]$
of a decoder posterior $p_{\hat{S}|Y} : \beta \to \mathrm{Fin}\,M \to \mathbb{R}$ under a joint
message-output measure $\rho$ on $\mathrm{Fin}\,M \times \beta$. -/
noncomputable def crossEntropyLoss {M : ℕ} {β : Type*} [MeasurableSpace β]
    (ρ : Measure (Fin M × β)) (pHat : β → Fin M → ℝ) : ℝ :=
  ∫ z, -Real.log (pHat z.2 z.1) ∂ρ

/-- Definitional unfolding of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {M : ℕ} {β : Type*} [MeasurableSpace β]
    (ρ : Measure (Fin M × β)) (pHat : β → Fin M → ℝ) :
    crossEntropyLoss ρ pHat = ∫ z, -Real.log (pHat z.2 z.1) ∂ρ := by rfl

/-- On the zero measure, the categorical cross-entropy loss vanishes. -/
@[simp, grind =]
theorem crossEntropyLoss_zero_measure {M : ℕ} {β : Type*} [MeasurableSpace β]
    (pHat : β → Fin M → ℝ) : crossEntropyLoss (0 : Measure (Fin M × β)) pHat = 0 := by
  simp [crossEntropyLoss]

/-- Whenever the decoder posterior satisfies $0 < p_{\hat{S}|Y}(s | y) \le 1$ for $\rho$-almost
every $(s, y)$, the categorical cross-entropy loss is nonnegative. -/
theorem crossEntropyLoss_nonneg {M : ℕ} {β : Type*} [MeasurableSpace β]
    {ρ : Measure (Fin M × β)} {pHat : β → Fin M → ℝ}
    (h : ∀ᵐ z ∂ρ, 0 < pHat z.2 z.1 ∧ pHat z.2 z.1 ≤ 1) : 0 ≤ crossEntropyLoss ρ pHat := by
  rw [crossEntropyLoss_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h] with z ⟨hpos, hle⟩
  exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle)

/-- The **label-smoothed cross-entropy loss**
$\mathcal{L}_{\epsilon}(\theta_E, \theta_D) = \mathbb{E}_{(s, y) \sim \rho}\bigl[\sum_{\hat{s}}
\hat{p}_{\hat{S}|Y}(\hat{s}|y)\bigl(-\log p_{\hat{S}|Y}(\hat{s}|y)\bigr)\bigr]$. -/
noncomputable def smoothedCrossEntropyLoss {M : ℕ} {β : Type*} [MeasurableSpace β]
    (ε : ℝ) (ρ : Measure (Fin M × β)) (pHat : β → Fin M → ℝ) : ℝ :=
  ∫ z, (∑ sHat : Fin M, smoothedTargetDist M ε z.1 sHat * (-Real.log (pHat z.2 sHat))) ∂ρ

/-- Definitional unfolding of `smoothedCrossEntropyLoss`. -/
theorem smoothedCrossEntropyLoss_def {M : ℕ} {β : Type*} [MeasurableSpace β]
    (ε : ℝ) (ρ : Measure (Fin M × β)) (pHat : β → Fin M → ℝ) :
    smoothedCrossEntropyLoss ε ρ pHat =
      ∫ z, (∑ sHat : Fin M, smoothedTargetDist M ε z.1 sHat * (-Real.log (pHat z.2 sHat))) ∂ρ :=
  by rfl

/-- Without label smoothing ($\epsilon = 0$), the label-smoothed cross-entropy loss equals the
standard categorical cross-entropy loss. -/
@[simp, grind =]
theorem smoothedCrossEntropyLoss_zero {M : ℕ} {β : Type*} [MeasurableSpace β]
    (ρ : Measure (Fin M × β)) (pHat : β → Fin M → ℝ) :
    smoothedCrossEntropyLoss 0 ρ pHat = crossEntropyLoss ρ pHat := by
  rw [smoothedCrossEntropyLoss_def, crossEntropyLoss_def]
  congr 1; ext z; simp [smoothedTargetDist_zero]

/-- For $\epsilon \in [0, 1]$ and a valid decoder posterior $0 < p_{\hat{S}|Y}(\hat{s}|y) \le 1$
almost everywhere, the label-smoothed cross-entropy loss is nonnegative. -/
theorem smoothedCrossEntropyLoss_nonneg {M : ℕ} {β : Type*} [MeasurableSpace β]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {ρ : Measure (Fin M × β)} {pHat : β → Fin M → ℝ}
    (h : ∀ᵐ z ∂ρ, ∀ sHat : Fin M, 0 < pHat z.2 sHat ∧ pHat z.2 sHat ≤ 1) :
    0 ≤ smoothedCrossEntropyLoss ε ρ pHat := by
  rw [smoothedCrossEntropyLoss_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h] with z hz
  exact Finset.sum_nonneg fun sHat _ ↦ mul_nonneg (smoothedTargetDist_nonneg hε0 hε1 z.1 sHat)
    (neg_nonneg.mpr (Real.log_nonpos (hz sHat).1.le (hz sHat).2))

/-- Pointwise decomposition of the label-smoothed cross-entropy integrand into $(1 - \epsilon)$
times the true-label negative log-likelihood plus $\epsilon$ times the uniform-target cross-entropy
penalty. -/
theorem sum_smoothedTargetDist_mul_neg_log {M : ℕ} {β : Type*}
    (ε : ℝ) (pHat : β → Fin M → ℝ) (z : Fin M × β) :
    (∑ sHat : Fin M, smoothedTargetDist M ε z.1 sHat * (-Real.log (pHat z.2 sHat))) =
      (1 - ε) * (-Real.log (pHat z.2 z.1)) +
        ε * (∑ sHat : Fin M, uniformMsgDist M sHat * (-Real.log (pHat z.2 sHat))) := by
  calc
    (∑ sHat : Fin M, smoothedTargetDist M ε z.1 sHat * (-Real.log (pHat z.2 sHat)))
        = ∑ sHat : Fin M,
            ((1 - ε) * ((if sHat = z.1 then 1 else 0) * (-Real.log (pHat z.2 sHat))) +
              ε * (uniformMsgDist M sHat * (-Real.log (pHat z.2 sHat)))) := by
          refine Finset.sum_congr rfl fun sHat _ ↦ ?_
          rw [smoothedTargetDist_def]; ring
    _ = (1 - ε) * (∑ sHat : Fin M, (if sHat = z.1 then 1 else 0) * (-Real.log (pHat z.2 sHat))) +
          ε * (∑ sHat : Fin M, uniformMsgDist M sHat * (-Real.log (pHat z.2 sHat))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (1 - ε) * (-Real.log (pHat z.2 z.1)) +
          ε * (∑ sHat : Fin M, uniformMsgDist M sHat * (-Real.log (pHat z.2 sHat))) := by simp

/-- **Entropy-penalty decomposition of label-smoothed cross-entropy**: when the true-label and
uniform-label negative log-likelihoods are integrable, the label-smoothed cross-entropy loss splits
as $(1 - \epsilon)\mathcal{L}(\theta_E, \theta_D) + \epsilon \mathbb{E}[\sum_{\hat{s}} u(\hat{s})
(-\log p_{\hat{S}|Y}(\hat{s}|y))]$. -/
theorem smoothedCrossEntropyLoss_eq_convex_comb {M : ℕ} {β : Type*} [MeasurableSpace β]
    (ε : ℝ) (ρ : Measure (Fin M × β)) (pHat : β → Fin M → ℝ)
    (h1 : Integrable (fun z : Fin M × β ↦ -Real.log (pHat z.2 z.1)) ρ)
    (h2 : Integrable (fun z : Fin M × β ↦
      ∑ sHat : Fin M, uniformMsgDist M sHat * (-Real.log (pHat z.2 sHat))) ρ) :
    smoothedCrossEntropyLoss ε ρ pHat =
      (1 - ε) * crossEntropyLoss ρ pHat +
        ε * ∫ z, (∑ sHat : Fin M, uniformMsgDist M sHat * (-Real.log (pHat z.2 sHat))) ∂ρ := by
  rw [smoothedCrossEntropyLoss_def, crossEntropyLoss_def]
  simp_rw [sum_smoothedTargetDist_mul_neg_log]
  rw [integral_add (h1.const_mul (1 - ε)) (h2.const_mul ε),
    integral_const_mul, integral_const_mul]

/-- **Uniform-target cross-entropy penalty as $\log M + D_{\mathrm{KL}}(u \Vert q)$** (Eq. (3)
of `Autoencoder_MI.tex`): for $M > 0$ and any positive decoder probability vector
$q : \mathrm{Fin}\,M \to (0, \infty)$,
$\sum_{\hat{s}} u(\hat{s})(-\log q(\hat{s})) = \log M + D_{\mathrm{KL}}(u \Vert q)$. -/
theorem uniformPenalty_eq_log_add_discreteKLDiv {M : ℕ} (hM : 0 < M) {q : Fin M → ℝ}
    (hq : ∀ s : Fin M, 0 < q s) :
    (∑ s : Fin M, uniformMsgDist M s * (-Real.log (q s))) =
      Real.log (M : ℝ) + InformationTheory.discreteKLDiv (uniformMsgDist M) q := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [InformationTheory.discreteKLDiv_eq_sum]
  have hterm : ∀ s : Fin M,
      uniformMsgDist M s * Real.log (uniformMsgDist M s / q s) =
        uniformMsgDist M s * (-Real.log (M : ℝ)) +
          uniformMsgDist M s * (-Real.log (q s)) := fun s ↦ by
    rw [uniformMsgDist_def, one_div, Real.log_div (inv_pos.mpr hM_pos).ne' (hq s).ne',
      Real.log_inv]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_uniformMsgDist hM, one_mul]
  ring

/-- The uniform-target cross-entropy penalty is always bounded below by $\log M$, with equality
when $q = u$. -/
theorem log_le_uniformPenalty {M : ℕ} (hM : 0 < M) {q : Fin M → ℝ}
    (hq : ∀ s : Fin M, 0 < q s) (hq_sum : ∑ s : Fin M, q s = 1) :
    Real.log (M : ℝ) ≤ ∑ s : Fin M, uniformMsgDist M s * (-Real.log (q s)) := by
  rw [uniformPenalty_eq_log_add_discreteKLDiv hM hq]
  exact le_add_of_nonneg_right (InformationTheory.discreteKLDiv_nonneg
    (uniformMsgDist_nonneg M) (fun s ↦ (hq s).le) (sum_uniformMsgDist hM) hq_sum
    fun s hs ↦ absurd hs (hq s).ne')

/-- `PMF`-level uniform cross-entropy decomposition from `PaperLib`:
$H_\times(\mathrm{Unif}(\mathrm{Fin}\,M), q) = \log M + D_{\mathrm{KL}}(\mathrm{Unif} \Vert q)$.
-/
theorem pmfCrossEntropy_uniformFintype_eq (M : ℕ) [NeZero M] (q : PMF (Fin M)) :
    InformationTheory.pmfCrossEntropy (PMF.uniformFintype (Fin M)) q =
      ENNReal.ofReal (Real.log (M : ℝ)) +
        InformationTheory.klDiv (PMF.uniformFintype (Fin M)).toMeasure q.toMeasure := by
  have hsh := (InformationTheory.pmfShannonEntropy_eq_log_card_iff
    (PMF.uniformFintype (Fin M))).2 rfl
  rw [Fintype.card_fin] at hsh
  rw [InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv, hsh]

/-- On a finite measurable singleton space $\beta$, conditional entropy satisfies
$H(S \mid Y) = H(S) - I(S; Y)$. -/
theorem condEntropyReal_eq_shannonEntropyReal_fst_sub_mutualInfo {M : ℕ} {β : Type*}
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (Fin M × β)) [IsProbabilityMeasure ρ] :
    InformationTheory.condEntropyReal ρ =
      InformationTheory.shannonEntropyReal ρ.fst - (InformationTheory.mutualInfo ρ).toReal := by
  have h1 := InformationTheory.shannonEntropyReal_eq_snd_add_condEntropyReal ρ
  have h2 := InformationTheory.toReal_mutualInfo_eq ρ
  linarith

/-- **Cross-entropy upper-bounds conditional entropy $H(S \mid Y) = H(S) - I(S; Y)$** (Eqs. (2)–(3)
of `Autoencoder_MI.tex`): for any joint law $\rho$ on $\mathrm{Fin}\,M \times \beta$ with finite
$\beta$ and any conditional probability family
$p_{\hat{S}|Y} : \beta \to \mathrm{Fin}\,M \to (0, 1]$ summing to $1$,
$H(S) - I(S; Y) = H(S \mid Y) \le \mathcal{L}(\theta_E, \theta_D)$. -/
theorem condEntropyReal_le_crossEntropyLoss {M : ℕ} {β : Type*}
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (Fin M × β)) [IsProbabilityMeasure ρ] (pHat : β → Fin M → ℝ)
    (hp_pos : ∀ y : β, ∀ s : Fin M, 0 < pHat y s)
    (hp_sum : ∀ y : β, ∑ s : Fin M, pHat y s = 1) :
    InformationTheory.shannonEntropyReal ρ.fst - (InformationTheory.mutualInfo ρ).toReal ≤
      crossEntropyLoss ρ pHat := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [← condEntropyReal_eq_shannonEntropyReal_fst_sub_mutualInfo ρ,
    InformationTheory.condEntropyReal_def, crossEntropyLoss_def,
    MeasureTheory.integral_fintype Integrable.of_finite, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy0 : ρ.snd.real {y} = 0
  · have hpair0 : ∀ s : Fin M, ρ.real {(s, y)} = 0 := fun s ↦ by
      have hmono : ρ {(s, y)} ≤ ρ.snd {y} := by
        rw [Measure.snd_apply (measurableSet_singleton y)]
        exact measure_mono (fun z hz ↦ by simp only [Set.mem_singleton_iff] at hz; simp [hz])
      exact le_antisymm
        ((ENNReal.toReal_mono (measure_ne_top _ _) hmono).trans hy0.le) measureReal_nonneg
    simp [hpair0]
  · have hy_pos : 0 < ρ.snd.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy0)
    have hsum_y : ∑ s : Fin M, ρ.real {(s, y)} = ρ.snd.real {y} := by
      have hset : (Prod.snd ⁻¹' ({y} : Set β) : Set (Fin M × β)) = ⋃ s : Fin M, {(s, y)} := by
        ext ⟨s, y'⟩; simp [eq_comm]
      have hmeas : ρ.snd {y} = ∑ s : Fin M, ρ {(s, y)} := by
        rw [Measure.snd_apply (measurableSet_singleton y), hset, measure_iUnion]
        · rw [tsum_fintype]
        · intro s₁ s₂ hne; simp [hne]
        · intro s; exact measurableSet_singleton (s, y)
      simp_rw [Measure.real, hmeas, ENNReal.toReal_sum fun s _ ↦ measure_ne_top ρ {(s, y)}]
    let q : Fin M → ℝ := fun s ↦ ρ.real {(s, y)} / ρ.snd.real {y}
    have hq_nn : ∀ s, 0 ≤ q s := fun s ↦ div_nonneg measureReal_nonneg hy_pos.le
    have hq_sum : ∑ s : Fin M, q s = 1 := by
      simp_rw [q, ← Finset.sum_div, hsum_y, div_self hy_pos.ne']
    have hkl := mul_nonneg hy_pos.le (InformationTheory.discreteKLDiv_nonneg hq_nn
      (fun s ↦ (hp_pos y s).le) hq_sum (hp_sum y) fun s hs ↦ absurd hs (hp_pos y s).ne')
    rw [InformationTheory.discreteKLDiv_eq_sum, Finset.mul_sum] at hkl
    have hterm : ∀ s : Fin M,
        ρ.snd.real {y} * (q s * Real.log (q s / pHat y s)) =
          ρ.real {(s, y)} * (-Real.log (pHat y s)) -
            ρ.real {(s, y)} * Real.log (ρ.snd.real {y} / ρ.real {(s, y)}) := fun s ↦ by
      by_cases hs0 : ρ.real {(s, y)} = 0
      · simp [q, hs0]
      · have hs_pos : 0 < ρ.real {(s, y)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hs0)
        dsimp only [q]
        rw [← mul_assoc, mul_div_cancel₀ _ hy_pos.ne',
          Real.log_div (div_pos hs_pos hy_pos).ne' (hp_pos y s).ne',
          Real.log_div hs_pos.ne' hy_pos.ne', Real.log_div hy_pos.ne' hs_pos.ne']
        ring
    simp_rw [hterm, Finset.sum_sub_distrib] at hkl
    have hid : ∑ s : Fin M, ρ.real {(s, y)} * (-Real.log (pHat y s)) =
        ∑ s : Fin M, ρ.real {(s, y)} • (-Real.log (pHat y s)) :=
      Finset.sum_congr rfl fun s _ ↦ (smul_eq_mul _ _).symm
    linarith [hid]

end AutoencoderLoss

section CapacityDrivenLoss

/-- The **capacity-driven autoencoder loss function**
$\hat{\mathcal{L}}(\theta_E, \theta_D) = \mathcal{L}_{\epsilon}(\theta_E, \theta_D) -
\beta_{\mathrm{reg}} I(X; Y)$. -/
noncomputable def capacityDrivenLoss {M : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (ε β_reg : ℝ) (ρ_SY : Measure (Fin M × β)) (pHat : β → Fin M → ℝ)
    (ρ_XY : Measure (α × β)) : ℝ :=
  smoothedCrossEntropyLoss ε ρ_SY pHat - β_reg * (InformationTheory.mutualInfo ρ_XY).toReal

/-- Definitional unfolding of `capacityDrivenLoss`. -/
theorem capacityDrivenLoss_def {M : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ε β_reg : ℝ) (ρ_SY : Measure (Fin M × β)) (pHat : β → Fin M → ℝ) (ρ_XY : Measure (α × β)) :
    capacityDrivenLoss ε β_reg ρ_SY pHat ρ_XY =
      smoothedCrossEntropyLoss ε ρ_SY pHat -
        β_reg * (InformationTheory.mutualInfo ρ_XY).toReal := by rfl

/-- At $\beta_{\mathrm{reg}} = 0$, the capacity-driven loss reduces to the label-smoothed
cross-entropy loss. -/
@[simp, grind =]
theorem capacityDrivenLoss_zero_reg {M : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ε : ℝ) (ρ_SY : Measure (Fin M × β)) (pHat : β → Fin M → ℝ) (ρ_XY : Measure (α × β)) :
    capacityDrivenLoss ε 0 ρ_SY pHat ρ_XY = smoothedCrossEntropyLoss ε ρ_SY pHat := by
  simp [capacityDrivenLoss]

/-- The **surrogate capacity-driven autoencoder loss** obtained by substituting a variational
mutual information estimator `miEst` for $I(X; Y)$ inside `capacityDrivenLoss`. -/
noncomputable def surrogateCapacityDrivenLoss {M : ℕ} {β : Type*} [MeasurableSpace β]
    (ε β_reg : ℝ) (ρ_SY : Measure (Fin M × β)) (pHat : β → Fin M → ℝ) (miEst : ℝ) : ℝ :=
  smoothedCrossEntropyLoss ε ρ_SY pHat - β_reg * miEst

/-- Definitional unfolding of `surrogateCapacityDrivenLoss`. -/
theorem surrogateCapacityDrivenLoss_def {M : ℕ} {β : Type*} [MeasurableSpace β]
    (ε β_reg : ℝ) (ρ_SY : Measure (Fin M × β)) (pHat : β → Fin M → ℝ) (miEst : ℝ) :
    surrogateCapacityDrivenLoss ε β_reg ρ_SY pHat miEst =
      smoothedCrossEntropyLoss ε ρ_SY pHat - β_reg * miEst := by rfl

/-- When $I(X; Y) = \mathrm{ofReal}(\mathrm{miEst})$ with $\mathrm{miEst} \ge 0$, the surrogate
loss coincides with the true capacity-driven loss. -/
theorem capacityDrivenLoss_eq_surrogate_of_eq {M : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (ε β_reg : ℝ) (ρ_SY : Measure (Fin M × β)) (pHat : β → Fin M → ℝ)
    (ρ_XY : Measure (α × β)) {miEst : ℝ}
    (hmi_nonneg : 0 ≤ miEst)
    (h : InformationTheory.mutualInfo ρ_XY = ENNReal.ofReal miEst) :
    capacityDrivenLoss ε β_reg ρ_SY pHat ρ_XY =
      surrogateCapacityDrivenLoss ε β_reg ρ_SY pHat miEst := by
  rw [capacityDrivenLoss_def, surrogateCapacityDrivenLoss_def, h, ENNReal.toReal_ofReal hmi_nonneg]

/-- **Variational upper-bound property of the surrogate autoencoder loss (`ℝ≥0∞` form)**:
for $\beta_{\mathrm{reg}} \ge 0$, finite $I(X; Y)$, and $\mathrm{ofReal}(\tilde{I}) \le I(X; Y)$,
$\hat{\mathcal{L}}(\theta_E, \theta_D) \le \hat{\mathcal{L}}_{\mathrm{surr}}(\theta_E, \theta_D)$.
-/
theorem capacityDrivenLoss_le_surrogate_of_ofReal_le {M : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (ε : ℝ) {β_reg : ℝ} (hβ : 0 ≤ β_reg)
    (ρ_SY : Measure (Fin M × β)) (pHat : β → Fin M → ℝ)
    (ρ_XY : Measure (α × β)) {miEst : ℝ}
    (hmi_fin : InformationTheory.mutualInfo ρ_XY ≠ ⊤)
    (hmi : ENNReal.ofReal miEst ≤ InformationTheory.mutualInfo ρ_XY) :
    capacityDrivenLoss ε β_reg ρ_SY pHat ρ_XY ≤
      surrogateCapacityDrivenLoss ε β_reg ρ_SY pHat miEst := by
  have hle : miEst ≤ (InformationTheory.mutualInfo ρ_XY).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hmi_fin).mp hmi
  rw [capacityDrivenLoss_def, surrogateCapacityDrivenLoss_def]
  linarith [mul_le_mul_of_nonneg_left hle hβ]

/-- **Variational upper-bound property of the surrogate autoencoder loss (real form)**:
for $\beta_{\mathrm{reg}} \ge 0$, finite $I(X; Y)$, and $\tilde{I} \le I(X; Y)$,
$\hat{\mathcal{L}}(\theta_E, \theta_D) \le \hat{\mathcal{L}}_{\mathrm{surr}}(\theta_E, \theta_D)$.
-/
theorem capacityDrivenLoss_le_surrogate_of_le {M : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (ε : ℝ) {β_reg : ℝ} (hβ : 0 ≤ β_reg)
    (ρ_SY : Measure (Fin M × β)) (pHat : β → Fin M → ℝ)
    (ρ_XY : Measure (α × β)) {miEst : ℝ}
    (hmi_fin : InformationTheory.mutualInfo ρ_XY ≠ ⊤)
    (hmi : miEst ≤ (InformationTheory.mutualInfo ρ_XY).toReal) :
    capacityDrivenLoss ε β_reg ρ_SY pHat ρ_XY ≤
      surrogateCapacityDrivenLoss ε β_reg ρ_SY pHat miEst :=
  capacityDrivenLoss_le_surrogate_of_ofReal_le ε hβ ρ_SY pHat ρ_XY hmi_fin
    ((ENNReal.ofReal_le_iff_le_toReal hmi_fin).mpr hmi)

/-- For $\beta_{\mathrm{reg}} \ge 0$, the surrogate capacity-driven loss is antitone in `miEst`. -/
theorem surrogateCapacityDrivenLoss_anti_of_nonneg {M : ℕ} {β : Type*} [MeasurableSpace β]
    (ε : ℝ) {β_reg : ℝ} (hβ : 0 ≤ β_reg)
    (ρ_SY : Measure (Fin M × β)) (pHat : β → Fin M → ℝ) {miEst₁ miEst₂ : ℝ}
    (h : miEst₁ ≤ miEst₂) :
    surrogateCapacityDrivenLoss ε β_reg ρ_SY pHat miEst₂ ≤
      surrogateCapacityDrivenLoss ε β_reg ρ_SY pHat miEst₁ := by
  rw [surrogateCapacityDrivenLoss_def, surrogateCapacityDrivenLoss_def]
  linarith [mul_le_mul_of_nonneg_left h hβ]

/-- For $\beta_{\mathrm{reg}} > 0$, strictly increasing `miEst` strictly decreases the surrogate
loss. -/
theorem surrogateCapacityDrivenLoss_lt_of_lt {M : ℕ} {β : Type*} [MeasurableSpace β]
    (ε : ℝ) {β_reg : ℝ} (hβ : 0 < β_reg)
    (ρ_SY : Measure (Fin M × β)) (pHat : β → Fin M → ℝ) {miEst₁ miEst₂ : ℝ}
    (h : miEst₁ < miEst₂) :
    surrogateCapacityDrivenLoss ε β_reg ρ_SY pHat miEst₂ <
      surrogateCapacityDrivenLoss ε β_reg ρ_SY pHat miEst₁ := by
  rw [surrogateCapacityDrivenLoss_def, surrogateCapacityDrivenLoss_def]
  linarith [mul_lt_mul_of_pos_left h hβ]

/-- The **constrained channel capacity** $C = \sup_{\mu \in \mathcal{A}} I(\mu, \kappa)$ of a
memoryless channel $\kappa : \alpha \leadsto \beta$ over admissible input laws $\mathcal{A}$. -/
noncomputable def channelCapacity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (admissible : Set (Measure α)) : ℝ≥0∞ :=
  ⨆ μ ∈ admissible, InformationTheory.channelMutualInfo μ κ

/-- Definitional unfolding of `channelCapacity`. -/
theorem channelCapacity_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (admissible : Set (Measure α)) :
    channelCapacity κ admissible = ⨆ μ ∈ admissible, InformationTheory.channelMutualInfo μ κ := by
  rfl

/-- Every admissible input distribution achieves mutual information at most `channelCapacity`. -/
theorem channelMutualInfo_le_channelCapacity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) {admissible : Set (Measure α)} {μ : Measure α} (hμ : μ ∈ admissible) :
    InformationTheory.channelMutualInfo μ κ ≤ channelCapacity κ admissible :=
  le_iSup₂ (f := fun ν _ ↦ InformationTheory.channelMutualInfo ν κ) μ hμ

/-- Over an empty admissible set, the channel capacity is $0$. -/
@[simp, grind =]
theorem channelCapacity_empty {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) : channelCapacity κ ∅ = 0 := by simp [channelCapacity]

/-- Relaxing the input constraint set $\mathcal{A}_1 \subseteq \mathcal{A}_2$ cannot decrease
channel capacity. -/
theorem channelCapacity_mono {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) {admissible₁ admissible₂ : Set (Measure α)}
    (h : admissible₁ ⊆ admissible₂) :
    channelCapacity κ admissible₁ ≤ channelCapacity κ admissible₂ :=
  iSup₂_mono' fun μ hμ ↦ ⟨μ, h hμ, le_rfl⟩

/-- **Autoencoder data-processing bound**: pushing a joint law $\rho$ forward along $F \times G$
cannot increase mutual information. -/
theorem mutualInfo_encoder_channel_le {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {F : α → γ} {G : β → δ} (hF : Measurable F) (hG : Measurable G) :
    InformationTheory.mutualInfo (ρ.map (Prod.map F G)) ≤ InformationTheory.mutualInfo ρ :=
  InformationTheory.mutualInfo_map_prodMap_le ρ hF hG

/-- If an input law $\mu \in \mathcal{A}$ passes through Markov channel $\kappa$ and is
post-processed by measurable maps $F, G$, the resulting mutual information never exceeds the
constrained channel capacity $C(\kappa, \mathcal{A})$. -/
theorem mutualInfo_postProcessed_channel_le_channelCapacity {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {κ : Kernel α β} [IsMarkovKernel κ] {admissible : Set (Measure α)}
    {μ : Measure α} [IsProbabilityMeasure μ] (hμ : μ ∈ admissible)
    {F : α → γ} {G : β → δ} (hF : Measurable F) (hG : Measurable G) :
    InformationTheory.mutualInfo ((μ ⊗ₘ κ).map (Prod.map F G)) ≤
      channelCapacity κ admissible := by
  refine (mutualInfo_encoder_channel_le (μ ⊗ₘ κ) hF hG).trans ?_
  rw [← InformationTheory.channelMutualInfo_def]
  exact channelMutualInfo_le_channelCapacity κ hμ

end CapacityDrivenLoss

end Papers.arxiv_2111_07606
