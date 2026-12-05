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

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import Papers.arxiv_2111_07606.AutoencoderLoss
public import Papers.arxiv_2111_07606.GammaDime

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# End-to-End Autoencoder Chain, AWGN Channel Capacity, Softmax Decoder, and Neural Architectures

This module formalizes the autoencoder communication chain, power-constrained complex AWGN channel
capacity, softmax decoder layer, Section V 2-layer LeakyReLU MLP discriminator with `Real.softplus`
output head, and binary-channel end-to-end benchmarks of `arXiv:2111.07606v1` under standard Lean
axioms:

1. **Autoencoder Markov chain ($S \to X = F(S) \to Y \sim \kappa(\cdot \mid X) \to \hat{S}$)**:
   `encoderChannelLaw_map_prod_id`, `channelMutualInfo_encoder_comap`, and decoder data-processing
   bound `mutualInfo_decoded_encoder_channel_le_channelCapacity`.
2. **Power-constrained complex AWGN capacity**: `powerAdmissibleComplex`,
   `complexGaussian1D_mem_powerAdmissibleComplex`, and exact evaluation
   `channelCapacity_complexAWGNKernel`.
3. **Softmax decoder layer (`Autoencoder_MI.tex`, `Results.tex`)**: `softmaxDecoder`, strict
   positivity `softmaxDecoder_pos`, normalization `sum_softmaxDecoder`, and automatic instantiation
   `condEntropyReal_le_crossEntropyLoss_softmax`.
4. **Softplus discriminator and Section V 2-layer LeakyReLU MLP architectures**:
   `softplusDiscriminator` (backed directly by canonical `PaperLib` `Real.softplus`),
   `leakyReluLayer`, `twoLayerLeakyReluFeatures`, linear `mineMlpCritic`, positive `dimeMlpDisc`
   with `Real.softplus`, continuity/measurability, and the end-to-end 200-unit $\alpha = 0.2$
   binary-channel witness `exists_softplus_mlp_ae_end_to_end_witness`.
5. **Noiseless binary channel benchmarks**: `channelCapacity_id_bool`,
   `diagonalBoolMeasure_ac_fst_prod_snd`, `integral_log_densityRatio_diagonalBoolMeasure`, and
   `capacityDrivenLoss_diagonalBool_le_surrogate`.

## Main declarations

* `Papers.arxiv_2111_07606.encoderChannelLaw_map_prod_id`,
  `Papers.arxiv_2111_07606.channelMutualInfo_encoder_comap`,
  `Papers.arxiv_2111_07606.mutualInfo_decoded_encoder_channel_le_channelCapacity`
* `Papers.arxiv_2111_07606.powerAdmissibleComplex`,
  `Papers.arxiv_2111_07606.channelCapacity_complexAWGNKernel`
* `Papers.arxiv_2111_07606.softmaxDecoder`,
  `Papers.arxiv_2111_07606.condEntropyReal_le_crossEntropyLoss_softmax`
* `Papers.arxiv_2111_07606.softplusDiscriminator`,
  `Papers.arxiv_2111_07606.leakyReluLayer`, `Papers.arxiv_2111_07606.twoLayerLeakyReluFeatures`,
  `Papers.arxiv_2111_07606.mineMlpCritic`, `Papers.arxiv_2111_07606.dimeMlpDisc`,
  `Papers.arxiv_2111_07606.exists_softplus_mlp_ae_end_to_end_witness`
* `Papers.arxiv_2111_07606.channelCapacity_id_bool`,
  `Papers.arxiv_2111_07606.capacityDrivenLoss_diagonalBool_le_surrogate`

## Source correspondence

* `Autoencoder_MI.tex`: Section II ``
  ($S \to X \to Y \to \hat{S}$ encoder–channel–decoder pipeline, power constraint, softmax decoder).
* `Results.tex`: Section V `` (Eq. (25)
  softplus discriminator output layer, lines 13–15; 2-layer 200-unit LeakyReLU with
  $\alpha = 0.2$, `MINE` linear vs `DIME` softplus, $\beta = 0.2$, $\epsilon = 0.2$, AWGN capacity
  benchmark).

## Formalization Notes

None in this module (see `Papers/arxiv_2111_07606/Errata.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2111_07606

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### 1. End-to-End Autoencoder Markov Chain `S → X = F(S) → Y ~ κ(·|X) → Ŝ = G(Y)` -/

section AutoencoderMarkovChain

/-- Pushing forward the source-output joint law `p_S ⊗ₘ κ.comap F hF` along `Prod.map F id`
recovers the channel joint law `(p_S.map F) ⊗ₘ κ` for encoded inputs `X = F(S)`. -/
theorem encoderChannelLaw_map_prod_id {σ α β : Type*}
    [MeasurableSpace σ] [MeasurableSpace α] [MeasurableSpace β]
    (p_S : Measure σ) [IsProbabilityMeasure p_S]
    {F : σ → α} (hF : Measurable F) (κ : Kernel α β) [IsMarkovKernel κ] :
    (p_S ⊗ₘ (κ.comap F hF)).map (Prod.map F id) = (p_S.map F) ⊗ₘ κ :=
  Measure.map_prodMap_compProd_comap p_S κ hF

private lemma comp_comap_eq_comp_map {σ α β : Type*}
    [MeasurableSpace σ] [MeasurableSpace α] [MeasurableSpace β]
    (p_S : Measure σ) [IsProbabilityMeasure p_S]
    {F : σ → α} (hF : Measurable F) (κ : Kernel α β) [IsMarkovKernel κ] :
    (κ.comap F hF) ∘ₘ p_S = κ ∘ₘ (p_S.map F) := by
  have h := congrArg Measure.snd (encoderChannelLaw_map_prod_id p_S hF κ)
  rw [Measure.snd_compProd] at h
  have hid : (Prod.snd : α × β → β) ∘ Prod.map F (id : β → β) = Prod.snd := by
    ext ⟨_, _⟩; rfl
  rw [← h, Measure.snd, Measure.map_map measurable_snd (by fun_prop), hid, ← Measure.snd,
    Measure.snd_compProd]

/-- **Encoder Markov chain mutual information preservation**: when `Y ~ κ(· | F(S))`, the mutual
information `I(S; Y)` equals `I(F(S); Y)`. -/
theorem channelMutualInfo_encoder_comap {σ α β : Type*}
    [MeasurableSpace σ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated σ β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (p_S : Measure σ) [IsProbabilityMeasure p_S]
    {F : σ → α} (hF : Measurable F) (κ : Kernel α β) [IsMarkovKernel κ] :
    InformationTheory.channelMutualInfo p_S (κ.comap F hF) =
      InformationTheory.channelMutualInfo (p_S.map F) κ := by
  have : IsProbabilityMeasure (p_S.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  rw [InformationTheory.channelMutualInfo_eq_lintegral_klDiv,
    InformationTheory.channelMutualInfo_eq_lintegral_klDiv, comp_comap_eq_comp_map p_S hF κ]
  have hmeas : Measurable (fun x : α ↦ InformationTheory.klDiv (κ x) (κ ∘ₘ (p_S.map F))) := by
    simpa only [Kernel.const_apply] using
      ProbabilityTheory.Kernel.measurable_klDiv
        (κ := κ) (η := Kernel.const α (κ ∘ₘ (p_S.map F)))
  rw [MeasureTheory.lintegral_map hmeas hF]
  rfl

/-- **End-to-end autoencoder data-processing capacity bound**: for any source `p_S`, encoder `F`
whose encoded law `p_S.map F` lies in `admissible`, Markov channel `κ`, and decoder `G`, the
source-to-decoded-message mutual information `I(S; G(Y))` never exceeds `channelCapacity κ
admissible`. -/
theorem mutualInfo_decoded_encoder_channel_le_channelCapacity {σ α β δ : Type*}
    [MeasurableSpace σ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    [MeasurableSpace.CountableOrCountablyGenerated σ β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (p_S : Measure σ) [IsProbabilityMeasure p_S]
    {F : σ → α} (hF : Measurable F) (κ : Kernel α β) [IsMarkovKernel κ]
    {G : β → δ} (hG : Measurable G) {admissible : Set (Measure α)}
    (hadm : p_S.map F ∈ admissible) :
    InformationTheory.mutualInfo ((p_S ⊗ₘ (κ.comap F hF)).map (Prod.map id G)) ≤
      channelCapacity κ admissible := by
  refine (mutualInfo_encoder_channel_le (p_S ⊗ₘ (κ.comap F hF)) measurable_id hG).trans ?_
  rw [← InformationTheory.channelMutualInfo_def, channelMutualInfo_encoder_comap p_S hF κ]
  exact channelMutualInfo_le_channelCapacity κ hadm

end AutoencoderMarkovChain

/-! ### 2. Power-Constrained Complex AWGN Channel Capacity -/

section PowerConstrainedAWGN

/-- Average transmit power constraint $\mathbb{E}[\|X\|^2] \le P$ on complex channel input
probability distributions. -/
def powerAdmissibleComplex (P : ℝ) : Set (Measure ℂ) :=
  {μ : Measure ℂ |
    IsProbabilityMeasure μ ∧ Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ ∧ ∫ z : ℂ, ‖z‖ ^ 2 ∂μ ≤ P}

/-- Definitional unfolding of `powerAdmissibleComplex`. -/
theorem powerAdmissibleComplex_def (P : ℝ) :
    powerAdmissibleComplex P =
      {μ : Measure ℂ |
        IsProbabilityMeasure μ ∧ Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ ∧ ∫ z : ℂ, ‖z‖ ^ 2 ∂μ ≤ P} :=
  by rfl

/-- The centered circular complex Gaussian law `complexGaussian1D 0 P` satisfies the power
constraint `powerAdmissibleComplex P` for every `P ≥ 0`. -/
theorem complexGaussian1D_mem_powerAdmissibleComplex {P : ℝ} (hP : 0 ≤ P) :
    InformationTheory.complexGaussian1D 0 P ∈ powerAdmissibleComplex P :=
  ⟨inferInstance, InformationTheory.integrable_norm_sq_complexGaussian1D 0 P,
    (InformationTheory.integral_norm_sq_complexGaussian1D hP).le⟩

/-- **Power-constrained complex AWGN channel capacity**: for gain `g : ℂ`, average power `P ≥ 0`,
and noise variance `σSq > 0`, `channelCapacity (complexAWGNKernel g σSq) (powerAdmissibleComplex P)
= ENNReal.ofReal (log (1 + P * ‖g‖^2 / σSq))`. -/
theorem channelCapacity_complexAWGNKernel (g : ℂ) {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq) :
    channelCapacity (InformationTheory.complexAWGNKernel g σSq) (powerAdmissibleComplex P) =
      ENNReal.ofReal (InformationTheory.complexAWGNCapacityNats g P σSq) := by
  refine le_antisymm ?_ ?_
  · rw [channelCapacity_def]
    refine iSup₂_le fun μ ⟨hprob, hint, hpow⟩ ↦ ?_
    have := hprob
    exact InformationTheory.channelMutualInfo_complexAWGNKernel_le μ hint g hP hσ hpow
  · rw [← InformationTheory.channelMutualInfo_complexGaussian1D_complexAWGNKernel g hP hσ]
    exact channelMutualInfo_le_channelCapacity (InformationTheory.complexAWGNKernel g σSq)
      (complexGaussian1D_mem_powerAdmissibleComplex hP)

end PowerConstrainedAWGN

/-! ### 3. Softmax Decoder Output Layer -/

section SoftmaxDecoder

/-- Softmax decoder posterior probability vector `pHat y s = softmax (logits y) s` over `Fin M`
messages. -/
noncomputable def softmaxDecoder {M : ℕ} {β : Type*} (logits : β → Fin M → ℝ) (y : β)
    (s : Fin M) : ℝ :=
  PaperLib.InformationTheory.softmax (logits y) s

/-- Definitional unfolding of `softmaxDecoder`. -/
theorem softmaxDecoder_def {M : ℕ} {β : Type*} (logits : β → Fin M → ℝ) (y : β) (s : Fin M) :
    softmaxDecoder logits y s = PaperLib.InformationTheory.softmax (logits y) s := by rfl

/-- When `M ≠ 0`, every softmax decoder probability is strictly positive. -/
theorem softmaxDecoder_pos {M : ℕ} [NeZero M] {β : Type*} (logits : β → Fin M → ℝ)
    (y : β) (s : Fin M) : 0 < softmaxDecoder logits y s := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (NeZero.pos M)
  exact PaperLib.InformationTheory.softmax_pos (logits y) s

/-- When `M ≠ 0`, the softmax decoder probabilities sum to `1` for every channel output `y`. -/
@[simp, grind =]
theorem sum_softmaxDecoder {M : ℕ} [NeZero M] {β : Type*} (logits : β → Fin M → ℝ) (y : β) :
    ∑ s : Fin M, softmaxDecoder logits y s = 1 := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (NeZero.pos M)
  exact PaperLib.InformationTheory.sum_softmax (logits y)

/-- Instantiating `condEntropyReal_le_crossEntropyLoss` with a `softmaxDecoder` guarantees
`H(S) - I(S; Y) ≤ L_CE` automatically with no manual positivity or sum-to-one side hypotheses. -/
theorem condEntropyReal_le_crossEntropyLoss_softmax {M : ℕ} [NeZero M] {β : Type*}
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (Fin M × β)) [IsProbabilityMeasure ρ] (logits : β → Fin M → ℝ) :
    InformationTheory.shannonEntropyReal ρ.fst - (InformationTheory.mutualInfo ρ).toReal ≤
      crossEntropyLoss ρ (softmaxDecoder logits) :=
  condEntropyReal_le_crossEntropyLoss ρ (softmaxDecoder logits)
    (softmaxDecoder_pos logits) (sum_softmaxDecoder logits)

end SoftmaxDecoder

/-! ### 4. Softplus Discriminator and Section V 2-Layer LeakyReLU MLP Architectures -/

section NeuralArchitectures

/-- The **softplus neural discriminator output layer**
$D^*(x, y; \theta) = \mathrm{softplus}(W_L^* \cdot z_{L-1} + b_L^*)$ using canonical
`PaperLib` `Real.softplus` (`log (1 + exp t)`) to enforce $D > 0$. -/
noncomputable def softplusDiscriminator {ι : Type*} (w : ι → ℝ) (z : ι → ℝ) (b : ℝ)
    [Fintype ι] : ℝ :=
  Real.softplus (∑ i : ι, w i * z i + b)

/-- Definitional unfolding of `softplusDiscriminator`. -/
theorem softplusDiscriminator_def {ι : Type*} (w : ι → ℝ) (z : ι → ℝ) (b : ℝ) [Fintype ι] :
    softplusDiscriminator w z b = Real.softplus (∑ i : ι, w i * z i + b) := by rfl

/-- Strict positivity `D > 0` of the softplus discriminator output layer. -/
theorem softplusDiscriminator_pos {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℝ) (b : ℝ) :
    0 < softplusDiscriminator w z b :=
  Real.softplus_pos (∑ i : ι, w i * z i + b)

/-- The softplus discriminator output is never zero. -/
theorem softplusDiscriminator_ne_zero {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℝ) (b : ℝ) :
    softplusDiscriminator w z b ≠ 0 :=
  (softplusDiscriminator_pos w z b).ne'

/-- When the feature vector `z` vanishes, `softplusDiscriminator` evaluates to `Real.softplus b`.
-/
@[simp, grind =]
theorem softplusDiscriminator_zero_features {ι : Type*} [Fintype ι] (w : ι → ℝ) (b : ℝ) :
    softplusDiscriminator w 0 b = Real.softplus b := by simp [softplusDiscriminator]

/-- When the weight vector `w` vanishes, `softplusDiscriminator` evaluates to `Real.softplus b`.
-/
@[simp, grind =]
theorem softplusDiscriminator_zero_weights {ι : Type*} [Fintype ι] (z : ι → ℝ) (b : ℝ) :
    softplusDiscriminator 0 z b = Real.softplus b := by simp [softplusDiscriminator]

/-- Continuity of `softplusDiscriminator` in the penultimate-layer feature vector `z`. -/
@[continuity, fun_prop]
theorem continuous_softplusDiscriminator {ι : Type*} [Fintype ι] (w : ι → ℝ) (b : ℝ) :
    Continuous (fun z : ι → ℝ ↦ softplusDiscriminator w z b) := by
  unfold softplusDiscriminator
  exact Real.continuous_softplus.comp (by fun_prop)

/-- Measurability of `softplusDiscriminator` in the penultimate-layer feature vector `z`. -/
@[fun_prop]
theorem measurable_softplusDiscriminator {ι : Type*} [Fintype ι] (w : ι → ℝ) (b : ℝ) :
    Measurable (fun z : ι → ℝ ↦ softplusDiscriminator w z b) :=
  (continuous_softplusDiscriminator w b).measurable

/-- A single dense neural network layer `x ↦ compMap (leakyRelu α) (W x + b)` on Euclidean space.
-/
noncomputable def leakyReluLayer {m n : ℕ} (α : ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.compMap (Real.leakyRelu α)
    (WithLp.toLp 2 (fun i : Fin n ↦ (∑ j : Fin m, W i j * x j) + b i))

/-- Definitional unfolding of `leakyReluLayer`. -/
theorem leakyReluLayer_def {m n : ℕ} (α : ℝ) (W : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    leakyReluLayer α W b x =
      EuclideanSpace.compMap (Real.leakyRelu α)
        (WithLp.toLp 2 (fun i : Fin n ↦ (∑ j : Fin m, W i j * x j) + b i)) := by rfl

private lemma continuous_finset_sum_apply {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `leakyReluLayer` for any LeakyReLU slope `α ∈ [0, 1]`. -/
theorem continuous_leakyReluLayer {m n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (W : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    Continuous (leakyReluLayer α W b) := by
  unfold leakyReluLayer
  have hcomp : Continuous (EuclideanSpace.compMap (Real.leakyRelu α) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.lipschitzWith_compMap (Real.lipschitzWith_one_leakyRelu hα0 hα1)).continuous
  refine hcomp.comp ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_))
  have hcoord : ∀ j : Fin m, Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ x j) := fun j ↦
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))
  exact (continuous_finset_sum_apply Finset.univ fun j _ ↦
    continuous_const.mul (hcoord j)).add continuous_const

/-- Section V 2-layer LeakyReLU hidden feature map on `EuclideanSpace ℝ (Fin dIn)`. -/
noncomputable def twoLayerLeakyReluFeatures {dIn H₁ H₂ : ℕ} (α : ℝ)
    (W₁ : Matrix (Fin H₁) (Fin dIn) ℝ) (b₁ : EuclideanSpace ℝ (Fin H₁))
    (W₂ : Matrix (Fin H₂) (Fin H₁) ℝ) (b₂ : EuclideanSpace ℝ (Fin H₂))
    (x : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin H₂) :=
  leakyReluLayer α W₂ b₂ (leakyReluLayer α W₁ b₁ x)

/-- Continuity of `twoLayerLeakyReluFeatures` for `α ∈ [0, 1]`. -/
theorem continuous_twoLayerLeakyReluFeatures {dIn H₁ H₂ : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (W₁ : Matrix (Fin H₁) (Fin dIn) ℝ) (b₁ : EuclideanSpace ℝ (Fin H₁))
    (W₂ : Matrix (Fin H₂) (Fin H₁) ℝ) (b₂ : EuclideanSpace ℝ (Fin H₂)) :
    Continuous (twoLayerLeakyReluFeatures α W₁ b₁ W₂ b₂) :=
  (continuous_leakyReluLayer hα0 hα1 W₂ b₂).comp (continuous_leakyReluLayer hα0 hα1 W₁ b₁)

/-- Section V MINE critic network (`Results.tex`): 2-layer LeakyReLU feature map followed by a
linear scalar output head. -/
noncomputable def mineMlpCritic {dIn H₁ H₂ : ℕ} (α : ℝ)
    (W₁ : Matrix (Fin H₁) (Fin dIn) ℝ) (b₁ : EuclideanSpace ℝ (Fin H₁))
    (W₂ : Matrix (Fin H₂) (Fin H₁) ℝ) (b₂ : EuclideanSpace ℝ (Fin H₂))
    (w : Fin H₂ → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin dIn)) : ℝ :=
  (∑ i : Fin H₂, w i * twoLayerLeakyReluFeatures α W₁ b₁ W₂ b₂ x i) + c

/-- Section V DIME / $\gamma$-DIME discriminator network (`Results.tex`): identical 2-layer
LeakyReLU feature map followed by a `Real.softplus` positivity layer. -/
noncomputable def dimeMlpDisc {dIn H₁ H₂ : ℕ} (α : ℝ)
    (W₁ : Matrix (Fin H₁) (Fin dIn) ℝ) (b₁ : EuclideanSpace ℝ (Fin H₁))
    (W₂ : Matrix (Fin H₂) (Fin H₁) ℝ) (b₂ : EuclideanSpace ℝ (Fin H₂))
    (w : Fin H₂ → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin dIn)) : ℝ :=
  Real.softplus (mineMlpCritic α W₁ b₁ W₂ b₂ w c x)

/-- Every `dimeMlpDisc` output is strictly positive. -/
theorem dimeMlpDisc_pos {dIn H₁ H₂ : ℕ} (α : ℝ)
    (W₁ : Matrix (Fin H₁) (Fin dIn) ℝ) (b₁ : EuclideanSpace ℝ (Fin H₁))
    (W₂ : Matrix (Fin H₂) (Fin H₁) ℝ) (b₂ : EuclideanSpace ℝ (Fin H₂))
    (w : Fin H₂ → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin dIn)) :
    0 < dimeMlpDisc α W₁ b₁ W₂ b₂ w c x :=
  Real.softplus_pos _

/-- Continuity of `dimeMlpDisc` for `α ∈ [0, 1]`. -/
theorem continuous_dimeMlpDisc {dIn H₁ H₂ : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (W₁ : Matrix (Fin H₁) (Fin dIn) ℝ) (b₁ : EuclideanSpace ℝ (Fin H₁))
    (W₂ : Matrix (Fin H₂) (Fin H₁) ℝ) (b₂ : EuclideanSpace ℝ (Fin H₂))
    (w : Fin H₂ → ℝ) (c : ℝ) :
    Continuous (dimeMlpDisc α W₁ b₁ W₂ b₂ w c) := by
  unfold dimeMlpDisc mineMlpCritic
  refine Real.continuous_softplus.comp
    ((continuous_finset_sum_apply Finset.univ fun i _ ↦
      continuous_const.mul ?_).add continuous_const)
  exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin H₂ ↦ ℝ))).comp
    (continuous_twoLayerLeakyReluFeatures hα0 hα1 W₁ b₁ W₂ b₂)

/-- Measurability of `dimeMlpDisc` for `α ∈ [0, 1]`. -/
theorem measurable_dimeMlpDisc {dIn H₁ H₂ : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (W₁ : Matrix (Fin H₁) (Fin dIn) ℝ) (b₁ : EuclideanSpace ℝ (Fin H₁))
    (W₂ : Matrix (Fin H₂) (Fin H₁) ℝ) (b₂ : EuclideanSpace ℝ (Fin H₂))
    (w : Fin H₂ → ℝ) (c : ℝ) :
    Measurable (dimeMlpDisc α W₁ b₁ W₂ b₂ w c) :=
  (continuous_dimeMlpDisc hα0 hα1 W₁ b₁ W₂ b₂ w c).measurable

end NeuralArchitectures

/-! ### 5. Concrete Binary-Channel Benchmarks and End-to-End MLP Witness -/

section ConcreteBenchmarks

/-- Across `Kernel.id : Kernel Bool Bool`, channel capacity equals `log 2` nats (`1` bit),
attained at `uniformBoolMeasure`. -/
theorem channelCapacity_id_bool :
    channelCapacity (Kernel.id : Kernel Bool Bool)
      {μ : Measure Bool | IsProbabilityMeasure μ} = ENNReal.ofReal (Real.log 2) := by
  refine le_antisymm ?_ ?_
  · rw [channelCapacity_def]
    refine iSup₂_le fun μ hμ ↦ ?_
    have : IsProbabilityMeasure μ := hμ
    exact (InformationTheory.channelMutualInfo_id_le_uniformBoolMeasure μ).trans_eq
      InformationTheory.channelMutualInfo_uniformBoolMeasure_id
  · rw [← InformationTheory.channelMutualInfo_uniformBoolMeasure_id]
    exact channelMutualInfo_le_channelCapacity Kernel.id
      (μ := InformationTheory.uniformBoolMeasure)
      (show IsProbabilityMeasure InformationTheory.uniformBoolMeasure from inferInstance)

/-- `diagonalBoolMeasure` is absolutely continuous with respect to `fst.prod snd`. -/
theorem diagonalBoolMeasure_ac_fst_prod_snd :
    InformationTheory.diagonalBoolMeasure ≪
      InformationTheory.diagonalBoolMeasure.fst.prod
        InformationTheory.diagonalBoolMeasure.snd := by
  rw [InformationTheory.fst_diagonalBoolMeasure, InformationTheory.snd_diagonalBoolMeasure]
  exact TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun ⟨a, b⟩ ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      InformationTheory.uniformBoolMeasure_singleton,
      InformationTheory.uniformBoolMeasure_singleton]
    simp

/-- On `diagonalBoolMeasure`, the expected log-density-ratio equals `log 2 > 0`. -/
theorem integral_log_densityRatio_diagonalBoolMeasure :
    ∫ z, Real.log (densityRatio InformationTheory.diagonalBoolMeasure z)
      ∂InformationTheory.diagonalBoolMeasure = Real.log 2 := by
  have hmi : InformationTheory.mutualInfo InformationTheory.diagonalBoolMeasure ≠ ⊤ := by
    simp [InformationTheory.mutualInfo_diagonalBoolMeasure]
  rw [← toReal_mutualInfo_eq_integral_log_densityRatio InformationTheory.diagonalBoolMeasure
    diagonalBoolMeasure_ac_fst_prod_snd hmi, InformationTheory.mutualInfo_diagonalBoolMeasure,
    ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]

/-- On `diagonalBoolMeasure`, any `softplusDiscriminator` with `∑ w_i z_i + b ≤ 0` gives a
strictly positive estimate bounded above by `log 2`, upper-bounding the capacity-driven loss (with
equality at `w = 0, b = 0`). -/
theorem capacityDrivenLoss_diagonalBool_le_surrogate {M : ℕ} {ι : Type*} [Fintype ι]
    (ε : ℝ) {β_reg : ℝ} (hβ : 0 ≤ β_reg)
    (ρ_SY : Measure (Fin M × Bool)) (pHat : Bool → Fin M → ℝ)
    (w z : ι → ℝ) {b : ℝ} (hlogit : ∑ i : ι, w i * z i + b ≤ 0) :
    0 < softplusDiscriminator w z b ∧
      capacityDrivenLoss ε β_reg ρ_SY pHat InformationTheory.diagonalBoolMeasure ≤
        surrogateCapacityDrivenLoss ε β_reg ρ_SY pHat (softplusDiscriminator w z b) ∧
      capacityDrivenLoss ε β_reg ρ_SY pHat InformationTheory.diagonalBoolMeasure =
        surrogateCapacityDrivenLoss ε β_reg ρ_SY pHat (softplusDiscriminator (0 : ι → ℝ) z 0) := by
  have hmi_fin : InformationTheory.mutualInfo InformationTheory.diagonalBoolMeasure ≠ ⊤ := by
    simp [InformationTheory.mutualInfo_diagonalBoolMeasure]
  have hmi_toReal :
      (InformationTheory.mutualInfo InformationTheory.diagonalBoolMeasure).toReal =
        Real.log 2 := by
    rw [InformationTheory.mutualInfo_diagonalBoolMeasure,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  refine ⟨softplusDiscriminator_pos w z b, ?_, ?_⟩
  · refine capacityDrivenLoss_le_surrogate_of_le ε hβ ρ_SY pHat
      InformationTheory.diagonalBoolMeasure hmi_fin ?_
    rw [hmi_toReal, softplusDiscriminator_def, ← Real.softplus_zero]
    exact Real.strictMono_softplus.monotone hlogit
  · refine capacityDrivenLoss_eq_surrogate_of_eq ε β_reg ρ_SY pHat
      InformationTheory.diagonalBoolMeasure ?_ ?_
    · rw [softplusDiscriminator_zero_weights, Real.softplus_zero]
      exact Real.log_nonneg one_le_two
    · rw [softplusDiscriminator_zero_weights, Real.softplus_zero,
        InformationTheory.mutualInfo_diagonalBoolMeasure]

/-- Canonical embedding of a binary pair `(s, y) : Bool × Bool` into
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def boolPairEmbed (z : Bool × Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if z.1 then 1 else -1, if z.2 then 1 else -1]

/-- Definitional unfolding of `boolPairEmbed`. -/
theorem boolPairEmbed_def (z : Bool × Bool) :
    boolPairEmbed z = WithLp.toLp 2 ![if z.1 then 1 else -1, if z.2 then 1 else -1] := by rfl

private lemma prod_uniformBool_singleton_toReal (p : Bool × Bool) :
    ((InformationTheory.uniformBoolMeasure.prod InformationTheory.uniformBoolMeasure).real {p}) =
      (4 : ℝ)⁻¹ := by
  rw [Measure.real_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    InformationTheory.uniformBoolMeasure_singleton,
    InformationTheory.uniformBoolMeasure_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

private lemma gammaDimeChannelBound_uniformBool_id_lt_log_two (γ : ℝ)
    {D : Bool × Bool → ℝ} (hD : ∀ z, 0 < D z) :
    gammaDimeChannelBound γ InformationTheory.uniformBoolMeasure Kernel.id D < Real.log 2 := by
  have hcomp_eq : (InformationTheory.uniformBoolMeasure ⊗ₘ (Kernel.id : Kernel Bool Bool)) =
      InformationTheory.diagonalBoolMeasure := by
    rw [Measure.compProd_id, InformationTheory.diagonalBoolMeasure_def]; rfl
  rw [gammaDimeChannelBound_def, gammaDimeChannelValue_def, gammaDimeJointValue_def,
    ← gammaDimeBound_def, gammaDimeBound_def, gammaDimeValue_def, hcomp_eq,
    InformationTheory.fst_diagonalBoolMeasure, InformationTheory.snd_diagonalBoolMeasure]
  have hint_diag :
      ∫ z, Real.log (D z) ∂InformationTheory.diagonalBoolMeasure =
        2⁻¹ * Real.log (D (true, true)) + 2⁻¹ * Real.log (D (false, false)) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    simp only [Measure.real_def, InformationTheory.diagonalBoolMeasure_singleton,
      smul_eq_mul, reduceCtorEq, ↓reduceIte, ENNReal.toReal_zero, zero_mul, add_zero, zero_add,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hint_prod :
      ∫ z, -(D z ^ γ) ∂(InformationTheory.uniformBoolMeasure.prod
        InformationTheory.uniformBoolMeasure) =
        -(4⁻¹ * (D (true, true) ^ γ + D (true, false) ^ γ +
          D (false, true) ^ γ + D (false, false) ^ γ)) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    simp only [prod_uniformBool_singleton_toReal, smul_eq_mul]
    ring
  rw [hint_diag, hint_prod]
  have ha : 0 < D (true, true) ^ γ := Real.rpow_pos_of_pos (hD _) γ
  have hb : 0 < D (false, false) ^ γ := Real.rpow_pos_of_pos (hD _) γ
  have hc : 0 < D (true, false) ^ γ := Real.rpow_pos_of_pos (hD _) γ
  have hd : 0 < D (false, true) ^ γ := Real.rpow_pos_of_pos (hD _) γ
  have hlog_a : γ * Real.log (D (true, true)) ≤ D (true, true) ^ γ / 2 - 1 + Real.log 2 := by
    rw [← Real.log_rpow (hD _)]
    have h := Real.log_le_sub_one_of_pos (div_pos ha two_pos)
    rw [Real.log_div ha.ne' two_pos.ne'] at h
    linarith
  have hlog_b : γ * Real.log (D (false, false)) ≤ D (false, false) ^ γ / 2 - 1 + Real.log 2 := by
    rw [← Real.log_rpow (hD _)]
    have h := Real.log_le_sub_one_of_pos (div_pos hb two_pos)
    rw [Real.log_div hb.ne' two_pos.ne'] at h
    linarith
  linarith

/-- **Section V end-to-end 200-unit LeakyReLU (`α = 0.2`) + Softplus MLP autoencoder witness**:
wiring `H = 200`, `α = 1/5`, `ε = 1/5`, `β = 1/5`, a non-degenerate nonzero-weight 2-layer
200-unit `dimeMlpDisc` discriminator, a `softmaxDecoder` over `Fin 2`, `gammaDimeChannelBound`,
`capacityDrivenLoss`, and `condEntropyReal_le_crossEntropyLoss_softmax` on
`uniformBoolMeasure ⊗ₘ Kernel.id`. -/
theorem exists_softplus_mlp_ae_end_to_end_witness {γ : ℝ} (hγ : 0 < γ)
    (ρ_SB : Measure (Fin 2 × Bool)) [IsProbabilityMeasure ρ_SB] (logits : Bool → Fin 2 → ℝ) :
    let α : ℝ := 1 / 5
    let ε : ℝ := 1 / 5
    let β_reg : ℝ := 1 / 5
    let pHat := softmaxDecoder logits
    ∃ (W₁ : Matrix (Fin 200) (Fin 2) ℝ) (b₁ : EuclideanSpace ℝ (Fin 200))
      (W₂ : Matrix (Fin 200) (Fin 200) ℝ) (b₂ : EuclideanSpace ℝ (Fin 200))
      (w : Fin 200 → ℝ) (c : ℝ),
      let D : Bool × Bool → ℝ :=
        fun z ↦ dimeMlpDisc α W₁ b₁ W₂ b₂ w c (boolPairEmbed z)
      W₁ ≠ 0 ∧ W₂ ≠ 0 ∧ w ≠ 0 ∧ D (false, true) ≠ D (true, true) ∧
        (∀ z : Bool × Bool, 0 < D z) ∧
        Integrable (fun z ↦ Real.log (D z)) (uniformBoolMeasure ⊗ₘ Kernel.id) ∧
        Integrable (fun z ↦ D z ^ γ)
          ((uniformBoolMeasure ⊗ₘ Kernel.id).fst.prod
            (uniformBoolMeasure ⊗ₘ Kernel.id).snd) ∧
        gammaDimeChannelBound γ uniformBoolMeasure Kernel.id D <
          gammaDimeChannelBound γ uniformBoolMeasure Kernel.id
            (gammaDimeChannelOptDisc γ uniformBoolMeasure Kernel.id) ∧
        gammaDimeChannelBound γ uniformBoolMeasure Kernel.id
            (gammaDimeChannelOptDisc γ uniformBoolMeasure Kernel.id) =
          (InformationTheory.channelMutualInfo uniformBoolMeasure
            (Kernel.id : Kernel Bool Bool)).toReal ∧
        capacityDrivenLoss ε β_reg ρ_SB pHat (uniformBoolMeasure ⊗ₘ Kernel.id) ≤
          surrogateCapacityDrivenLoss ε β_reg ρ_SB pHat
            (gammaDimeChannelBound γ uniformBoolMeasure Kernel.id D) ∧
        InformationTheory.shannonEntropyReal ρ_SB.fst - (InformationTheory.mutualInfo ρ_SB).toReal ≤
          crossEntropyLoss ρ_SB pHat := by
  intro α ε β_reg pHat
  let W₁ : Matrix (Fin 200) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0
  let W₂ : Matrix (Fin 200) (Fin 200) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0
  let w : Fin 200 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else 0
  have hW₁ : W₁ ≠ 0 := by
    intro h; have h0 := congrArg (fun M : Matrix (Fin 200) (Fin 2) ℝ ↦ M 0 0) h; simp [W₁] at h0
  have hW₂ : W₂ ≠ 0 := by
    intro h; have h0 := congrArg (fun M : Matrix (Fin 200) (Fin 200) ℝ ↦ M 0 0) h; simp [W₂] at h0
  have hw : w ≠ 0 := by
    intro h; have h0 := congrArg (fun f : Fin 200 → ℝ ↦ f 0) h; simp [w] at h0
  have hL₁_apply : ∀ (z : Bool × Bool) (i : Fin 200),
      leakyReluLayer α W₁ 0 (boolPairEmbed z) i =
        if i = 0 then Real.leakyRelu α (if z.1 then 1 else -1) else 0 := by
    intro z i
    rw [leakyReluLayer_def, EuclideanSpace.compMap_apply]
    by_cases hi : i = 0
    · subst hi
      simp only [PiLp.zero_apply, add_zero, ↓reduceIte, W₁, Matrix.of_apply, true_and]
      have hsum : ∑ j : Fin 2, (if j = 0 then (1 : ℝ) else 0) * boolPairEmbed z j =
          boolPairEmbed z 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [hsum, boolPairEmbed_def]
      rfl
    · simp only [PiLp.zero_apply, add_zero, hi, false_and, ↓reduceIte, W₁, Matrix.of_apply,
        zero_mul, Finset.sum_const_zero, Real.leakyRelu_zero]
  have hL₂_apply : ∀ (z : Bool × Bool) (i : Fin 200),
      twoLayerLeakyReluFeatures α W₁ 0 W₂ 0 (boolPairEmbed z) i =
        if i = 0 then Real.leakyRelu α (Real.leakyRelu α (if z.1 then 1 else -1)) else 0 := by
    intro z i
    rw [twoLayerLeakyReluFeatures, leakyReluLayer_def, EuclideanSpace.compMap_apply]
    by_cases hi : i = 0
    · subst hi
      simp only [PiLp.zero_apply, add_zero, ↓reduceIte, W₂, Matrix.of_apply, true_and]
      have hsum : ∑ j : Fin 200,
          (if j = 0 then (1 : ℝ) else 0) * leakyReluLayer α W₁ 0 (boolPairEmbed z) j =
          leakyReluLayer α W₁ 0 (boolPairEmbed z) 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [hsum, hL₁_apply z 0]
      simp only [↓reduceIte]
    · simp only [PiLp.zero_apply, add_zero, hi, false_and, ↓reduceIte, W₂, Matrix.of_apply,
        zero_mul, Finset.sum_const_zero, Real.leakyRelu_zero]
  have hD_eval : ∀ z : Bool × Bool,
      dimeMlpDisc α W₁ 0 W₂ 0 w 0 (boolPairEmbed z) =
        Real.softplus (if z.1 then 1 else -1 / 25) := fun z ↦ by
    rw [dimeMlpDisc, mineMlpCritic, add_zero]
    have hsum : ∑ i : Fin 200, w i * twoLayerLeakyReluFeatures α W₁ 0 W₂ 0 (boolPairEmbed z) i =
        twoLayerLeakyReluFeatures α W₁ 0 W₂ 0 (boolPairEmbed z) 0 := by
      rw [Finset.sum_eq_single 0]
      · simp [w]
      · intro i _ hi; simp [w, hi]
      · simp
    rw [hsum, hL₂_apply z 0]
    simp only [↓reduceIte]
    cases z.1 <;> simp [α, Real.leakyRelu_def] <;> norm_num
  have hD_ne : dimeMlpDisc α W₁ 0 W₂ 0 w 0 (boolPairEmbed (false, true)) ≠
      dimeMlpDisc α W₁ 0 W₂ 0 w 0 (boolPairEmbed (true, true)) := by
    rw [hD_eval (false, true), hD_eval (true, true)]
    exact (Real.strictMono_softplus (by norm_num : (-1 / 25 : ℝ) < 1)).ne
  have hmi_fin : InformationTheory.channelMutualInfo uniformBoolMeasure
      (Kernel.id : Kernel Bool Bool) ≠ ⊤ := by
    rw [InformationTheory.channelMutualInfo_uniformBoolMeasure_id]
    exact ENNReal.ofReal_ne_top
  have hcomp_eq : (uniformBoolMeasure ⊗ₘ (Kernel.id : Kernel Bool Bool)) =
      InformationTheory.diagonalBoolMeasure := by
    rw [Measure.compProd_id, InformationTheory.diagonalBoolMeasure_def]; rfl
  have hcomp_ac : (uniformBoolMeasure ⊗ₘ (Kernel.id : Kernel Bool Bool)) ≪
      (uniformBoolMeasure ⊗ₘ (Kernel.id : Kernel Bool Bool)).fst.prod
        (uniformBoolMeasure ⊗ₘ (Kernel.id : Kernel Bool Bool)).snd := by
    rw [hcomp_eq]; exact diagonalBoolMeasure_ac_fst_prod_snd
  have hopt_eq : gammaDimeChannelBound γ uniformBoolMeasure Kernel.id
      (gammaDimeChannelOptDisc γ uniformBoolMeasure Kernel.id) =
      (InformationTheory.channelMutualInfo uniformBoolMeasure
        (Kernel.id : Kernel Bool Bool)).toReal :=
    gammaDimeChannelBound_optDisc_eq_toReal_channelMutualInfo hγ hcomp_ac hmi_fin
  refine ⟨W₁, 0, W₂, 0, w, 0, hW₁, hW₂, hw, hD_ne,
    fun z ↦ dimeMlpDisc_pos _ _ _ _ _ _ _ _,
    Integrable.of_finite, Integrable.of_finite, ?_, hopt_eq, ?_,
    condEntropyReal_le_crossEntropyLoss_softmax ρ_SB logits⟩
  · rw [hopt_eq, InformationTheory.channelMutualInfo_uniformBoolMeasure_id,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
    exact gammaDimeChannelBound_uniformBool_id_lt_log_two γ
      fun z ↦ dimeMlpDisc_pos _ _ _ _ _ _ _ _
  · have hmi_fin' : InformationTheory.mutualInfo
        (uniformBoolMeasure ⊗ₘ (Kernel.id : Kernel Bool Bool)) ≠ ⊤ := by
      rwa [← InformationTheory.channelMutualInfo_def]
    refine capacityDrivenLoss_le_surrogate_of_le ε (by dsimp [β_reg]; norm_num) ρ_SB pHat
      (uniformBoolMeasure ⊗ₘ Kernel.id) hmi_fin' ?_
    rw [← InformationTheory.channelMutualInfo_def]
    exact gammaDimeChannelBound_le_toReal_channelMutualInfo γ hmi_fin
      (ae_of_all _ fun z ↦ dimeMlpDisc_pos _ _ _ _ _ _ _ _)
      Integrable.of_finite Integrable.of_finite

end ConcreteBenchmarks

end Papers.arxiv_2111_07606
