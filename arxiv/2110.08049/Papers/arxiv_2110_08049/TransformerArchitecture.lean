module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed Sana and Emilio Calvanese Strinati, "Learning Semantics: An Opportunity for Effective 6G
Communications", arXiv:2110.08049 (v1), https://arxiv.org/abs/2110.08049. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Transformer-Enabled End-to-End Semantic Communication Architecture

Formalization of the Transformer-enabled end-to-end (E2E) semantic communication architecture from
Section III.A and Figure 1 of Mohamed Sana and Emilio Calvanese Strinati, *"Learning Semantics: An
Opportunity for Effective 6G Communications"* (`arXiv:2110.08049v1`):

1. **Semantic generator (`SemanticGenerator`)**: token embedding, additive positional encoding,
   Transformer encoder stack (`NeuralNetwork.TransformerEncoderLayer.evalStack`), and projection
   into $\mathbb{R}^{N \times M}$, with `ContDiff ℝ r` smoothness.
2. **Complex symbols, power normalization, and channel encoder (`complexToRealVec`,
   `realToComplexVec`, `powerNormalizeVec`, `powerNormalizeEnsemble`, `ChannelEncoder`)**:
   isometric isomorphism between $\mathbb{C}^n$ and $\mathbb{R}^{2n}$, per-vector and ensemble
   constellation power normalization $\mathbb{E}[\|\mathbf{x}\|] = 1$, and FNN + power-scaling
   channel encoding.
3. **Wireless fading + AWGN channel (`awgnLaw`, `complexAWGNLaw`, `wirelessChannelApply`,
   `wirelessChannelKernel`)**: circularly symmetric complex AWGN
   $\mathcal{CN}(0, \sigma_n^2 \mathbf{I})$, deterministic fading $\mathbf{y} = H \mathbf{x} +
   \mathbf{n}$, and Markov kernel `wirelessChannelKernel H σSq`.
4. **Channel decoder with Zero-Forcing equalizer (`zfEqualize`, `ChannelDecoder`)**: Zero-Forcing
   equalization $H^{-1} \mathbf{y}$ followed by FNN decoding into $\mathbb{R}^{\mathrm{dimSem}}$.
5. **Semantic interpreter and E2E pipeline (`softmaxPosterior`, `SemanticInterpreter`,
   `AutoregressiveSemanticInterpreter`, `E2ESemanticPipeline`)**: Softmax posterior
   $q_\vartheta(m \mid z'_i)$, MAP decoding, feed-forward and auto-regressive interpreters with
   causal prefix invariance, and end-to-end pipeline composition.

## Main declarations (in `namespace Papers.arxiv_2110_08049`)

- **Semantic generator**: `SemanticGenerator`, `SemanticGenerator.embedSeq`,
  `SemanticGenerator.evalContinuous`, `SemanticGenerator.eval`,
  `SemanticGenerator.contDiff_evalContinuous`, `SemanticGenerator.contDiff_evalContinuous_tanh`.
- **Complex symbols & channel encoder**: `complexToRealVec`, `realToComplexVec`,
  `realToComplexVec_complexToRealVec`, `complexToRealVec_realToComplexVec`,
  `norm_sq_complexToRealVec`, `powerNormalizeVec`, `norm_powerNormalizeVec`,
  `norm_powerNormalizeVec_le_one`, `powerNormalizeEnsemble`,
  `integrable_norm_powerNormalizeEnsemble`, `integral_norm_powerNormalizeEnsemble`,
  `ChannelEncoder`, `ChannelEncoder.evalToken`, `ChannelEncoder.evalSeq`,
  `ChannelEncoder.evalComplexSeq`, `ChannelEncoder.norm_evalToken_eq`,
  `ChannelEncoder.norm_evalToken_eq_one_of_norm_eq`, `ChannelEncoder.contDiff_evalToken`,
  `ChannelEncoder.contDiff_evalSeq`.
- **Wireless channel**: `awgnLaw`, `complexAWGNLaw`, `covMatrix_awgnLaw`,
  `covMatrix_complexAWGNLaw`, `integral_eval_awgnLaw`, `integral_id_awgnLaw`,
  `wirelessChannelApply`, `wirelessChannelKernel`, `isMarkovKernel_wirelessChannelKernel`,
  `covMatrix_wirelessChannelKernel`, `integral_eval_wirelessChannelKernel`.
- **Channel decoder**: `zfEqualize`, `zfEqualize_noiseless`, `zfEqualize_apply`,
  `zfEqualize_wirelessChannelApply`, `contDiff_zfEqualize`, `ChannelDecoder`,
  `ChannelDecoder.evalToken`, `ChannelDecoder.evalSeq`,
  `ChannelDecoder.evalToken_wirelessChannelApply`, `ChannelDecoder.evalToken_noiseless`,
  `ChannelDecoder.contDiff_evalToken`, `ChannelDecoder.contDiff_evalSeq`.
- **Semantic interpreter & E2E pipeline**: `softmaxPosterior`, `softmaxPosterior_apply_toReal`,
  `softmaxPosterior_pos`, `softmaxPosterior_lt_one_of_nontrivial`,
  `argmax_logits_iff_argmax_softmaxPosterior`, `argmaxLogits`, `le_argmaxLogits`,
  `softmaxPosterior_le_argmaxLogits`, `SemanticInterpreter`, `SemanticInterpreter.encodeSeq`,
  `SemanticInterpreter.logits`, `SemanticInterpreter.posterior`, `SemanticInterpreter.decode`,
  `SemanticInterpreter.posterior_le_decode`, `AutoregressiveSemanticInterpreter`,
  `AutoregressiveSemanticInterpreter.logits`, `AutoregressiveSemanticInterpreter.posterior`,
  `AutoregressiveSemanticInterpreter.decodeToken`,
  `AutoregressiveSemanticInterpreter.logits_causal_congr`,
  `AutoregressiveSemanticInterpreter.posterior_causal_congr`,
  `AutoregressiveSemanticInterpreter.decodeToken_causal_congr`,
  `AutoregressiveSemanticInterpreter.contDiff_decodeHidden`,
  `AutoregressiveSemanticInterpreter.contDiff_logits`, `E2ESemanticPipeline`,
  `E2ESemanticPipeline.evalDeterministic`, `E2ESemanticPipeline.posteriorAt`,
  `E2ESemanticPipeline.decodedSymbols_eq_of_zf_csi`,
  `E2ESemanticPipeline.decodedSymbols_noiseless_of_zf_csi`,
  `E2ESemanticPipeline.contDiff_decodedSymbols_noise`, `exists_e2eSemanticPipeline_nontrivial`,
  `exists_autoregressiveSemanticInterpreter_causal_invariant`.

## Source correspondence

- Section III.A (`Semantic generator`), Fig. 1 (left): `SemanticGenerator`.
- Section III.A (`Channel encoder`), Fig. 1: `complexToRealVec`, `powerNormalizeVec`,
  `powerNormalizeEnsemble`, `ChannelEncoder`.
- Section III.A (`Wireless channel`), Fig. 1: `awgnLaw`, `complexAWGNLaw`, `wirelessChannelApply`,
  `wirelessChannelKernel`.
- Section III.A (`Channel decoder`), Fig. 1: `zfEqualize`, `ChannelDecoder`.
- Section III.A (`Semantic interpreter`), Eq. (12), Remark 2, Fig. 1 (right): `softmaxPosterior`,
  `SemanticInterpreter`, `AutoregressiveSemanticInterpreter`, `E2ESemanticPipeline`.
-/

@[expose] public section

namespace Papers.arxiv_2110_08049

open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Semantic Generator $G(\cdot)$ -/

section SemanticGenerator

/-- Transformer-based semantic generator $G(\cdot)$ mapping source messages
$\mathbf{m} \in \mathcal{M}_t^N$ into semantic representations
$\mathbf{z} \in \mathbb{R}^{N \times M}$ ($M = \mathrm{dimSem}$). -/
@[ext]
structure SemanticGenerator (Mt : Type*) (N d_model h d_k d_v d_ff dimSem : ℕ) where
  /-- Input token embedding mapping each source symbol in `Mt` into `ℝ^{d_model}`. -/
  embed : Mt → (Fin d_model → ℝ)
  /-- Positional encoding added to embedded source tokens at each sequence index `Fin N`. -/
  posEnc : Fin N → Fin d_model → ℝ
  /-- Stack of Transformer encoder layers processing the embedded sequence. -/
  layers : List (NeuralNetwork.TransformerEncoderLayer h d_model d_k d_v d_ff)
  /-- Affine projection from `ℝ^{d_model}` into the semantic subspace `ℝ^{dimSem}`. -/
  outProj : NeuralNetwork.AffineLayer d_model dimSem

namespace SemanticGenerator

variable {Mt : Type*} {N d_model h d_k d_v d_ff dimSem : ℕ}
  (G : SemanticGenerator Mt N d_model h d_k d_v d_ff dimSem)

/-- Embed discrete message sequence `m : Fin N → Mt` and add positional encodings `G.posEnc`. -/
def embedSeq (m : Fin N → Mt) : Fin N → Fin d_model → ℝ := fun i ↦ G.embed (m i) + G.posEnc i

lemma embedSeq_def (m : Fin N → Mt) : G.embedSeq m = fun i ↦ G.embed (m i) + G.posEnc i := rfl

@[simp, grind =]
lemma embedSeq_apply (m : Fin N → Mt) (i : Fin N) :
    G.embedSeq m i = G.embed (m i) + G.posEnc i := rfl

/-- Evaluate the continuous encoder-and-projection core of `G` on pre-embedded token vectors
`E : Fin N → Fin d_model → ℝ` with activation `act` and LayerNorm stabilizer `eps`. -/
noncomputable def evalContinuous (act : ℝ → ℝ) (eps : ℝ) (E : Fin N → Fin d_model → ℝ) :
    Fin N → Fin dimSem → ℝ :=
  fun i ↦ G.outProj.eval
    (NeuralNetwork.TransformerEncoderLayer.evalStack G.layers act eps
      (fun j ↦ E j + G.posEnc j) i)

lemma evalContinuous_def (act : ℝ → ℝ) (eps : ℝ) (E : Fin N → Fin d_model → ℝ) :
    G.evalContinuous act eps E = fun i ↦ G.outProj.eval
      (NeuralNetwork.TransformerEncoderLayer.evalStack G.layers act eps
        (fun j ↦ E j + G.posEnc j) i) := rfl

@[simp, grind =]
lemma evalContinuous_apply (act : ℝ → ℝ) (eps : ℝ) (E : Fin N → Fin d_model → ℝ) (i : Fin N) :
    G.evalContinuous act eps E i = G.outProj.eval
      (NeuralNetwork.TransformerEncoderLayer.evalStack G.layers act eps
        (fun j ↦ E j + G.posEnc j) i) := rfl

/-- Evaluate the semantic generator `G` on a discrete source message sequence `m : Fin N → Mt`. -/
noncomputable def eval (act : ℝ → ℝ) (eps : ℝ) (m : Fin N → Mt) : Fin N → Fin dimSem → ℝ :=
  G.evalContinuous act eps (fun i ↦ G.embed (m i))

lemma eval_def (act : ℝ → ℝ) (eps : ℝ) (m : Fin N → Mt) :
    G.eval act eps m = G.evalContinuous act eps (fun i ↦ G.embed (m i)) := rfl

@[simp, grind =]
lemma eval_apply (act : ℝ → ℝ) (eps : ℝ) (m : Fin N → Mt) (i : Fin N) :
    G.eval act eps m i = G.outProj.eval
      (NeuralNetwork.TransformerEncoderLayer.evalStack G.layers act eps (G.embedSeq m) i) := rfl

/-- `G.evalContinuous act eps` is `ContDiff ℝ r` whenever `act` is `ContDiff ℝ r`, `0 < eps`,
and `0 < N`. -/
theorem contDiff_evalContinuous {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hN : 0 < N) : ContDiff ℝ r (G.evalContinuous act eps) := by
  have hemb : ContDiff ℝ r (fun E : Fin N → Fin d_model → ℝ ↦ fun j ↦ E j + G.posEnc j) :=
    contDiff_pi.mpr fun j ↦
      (contDiff_apply ℝ (fun _ : Fin N ↦ Fin d_model → ℝ) j).add contDiff_const
  have henc : ContDiff ℝ r (fun E : Fin N → Fin d_model → ℝ ↦
      NeuralNetwork.TransformerEncoderLayer.evalStack G.layers act eps
        (fun j ↦ E j + G.posEnc j)) :=
    (NeuralNetwork.TransformerEncoderLayer.contDiff_evalStack G.layers ha heps hN).comp hemb
  exact contDiff_pi.mpr fun i ↦
    G.outProj.contDiff_eval.comp ((contDiff_apply ℝ (fun _ : Fin N ↦ Fin d_model → ℝ) i).comp henc)

/-- Smooth (`ContDiff ℝ ⊤`) specialization of `G.evalContinuous` for `Real.tanh`. -/
theorem contDiff_evalContinuous_tanh {eps : ℝ} (heps : 0 < eps) (hN : 0 < N) :
    ContDiff ℝ ⊤ (G.evalContinuous Real.tanh eps) :=
  G.contDiff_evalContinuous (NeuralNetwork.contDiff_tanh (k := ⊤)) heps hN

end SemanticGenerator

end SemanticGenerator

/-! ### 2. Complex Constellation Representation, Power Normalization & Channel Encoder $E(\cdot)$ -/

section ChannelEncoder

/-- Isometric representation of `z : Fin n → ℂ` in `EuclideanSpace ℝ (Fin (n * 2))` via
`finProdFinEquiv.symm`. -/
noncomputable def complexToRealVec {n : ℕ} (z : Fin n → ℂ) : EuclideanSpace ℝ (Fin (n * 2)) :=
  WithLp.toLp 2 fun r : Fin (n * 2) ↦
    let p := finProdFinEquiv.symm r
    if p.2 = 0 then (z p.1).re else (z p.1).im

@[simp, grind =]
lemma ofLp_complexToRealVec {n : ℕ} (z : Fin n → ℂ) (r : Fin (n * 2)) :
    (complexToRealVec z).ofLp r =
      if (finProdFinEquiv.symm r).2 = 0 then (z (finProdFinEquiv.symm r).1).re
      else (z (finProdFinEquiv.symm r).1).im := rfl

/-- Inverse map reconstructing `Fin n → ℂ` from `v : EuclideanSpace ℝ (Fin (n * 2))`. -/
def realToComplexVec {n : ℕ} (v : EuclideanSpace ℝ (Fin (n * 2))) : Fin n → ℂ :=
  fun k ↦ ⟨v.ofLp (finProdFinEquiv (k, 0)), v.ofLp (finProdFinEquiv (k, 1))⟩

@[simp, grind =]
lemma realToComplexVec_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin (n * 2))) (k : Fin n) :
    realToComplexVec v k =
      ⟨v.ofLp (finProdFinEquiv (k, 0)), v.ofLp (finProdFinEquiv (k, 1))⟩ := rfl

/-- `realToComplexVec` is a left inverse to `complexToRealVec`. -/
@[simp, grind =]
theorem realToComplexVec_complexToRealVec {n : ℕ} (z : Fin n → ℂ) :
    realToComplexVec (complexToRealVec z) = z := by
  ext k; simp [realToComplexVec_apply, ofLp_complexToRealVec]

/-- `complexToRealVec` is a left inverse to `realToComplexVec`. -/
@[simp, grind =]
theorem complexToRealVec_realToComplexVec {n : ℕ} (v : EuclideanSpace ℝ (Fin (n * 2))) :
    complexToRealVec (realToComplexVec v) = v := by
  apply WithLp.ofLp_injective 2; ext r
  rw [ofLp_complexToRealVec]
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [Equiv.symm_apply_apply]
  fin_cases j <;> simp [realToComplexVec_apply]

/-- Squared Euclidean norm preservation: `‖complexToRealVec z‖ ^ 2 = ∑ k : Fin n, ‖z k‖ ^ 2`. -/
theorem norm_sq_complexToRealVec {n : ℕ} (z : Fin n → ℂ) :
    ‖complexToRealVec z‖ ^ 2 = ∑ k : Fin n, ‖z k‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc
    ∑ r : Fin (n * 2), ‖(complexToRealVec z).ofLp r‖ ^ 2
      = ∑ p : Fin n × Fin 2, ‖(complexToRealVec z).ofLp (finProdFinEquiv p)‖ ^ 2 :=
        (Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl).symm
    _ = ∑ k : Fin n, ∑ j : Fin 2, ‖(complexToRealVec z).ofLp (finProdFinEquiv (k, j))‖ ^ 2 :=
        Fintype.sum_prod_type _
    _ = ∑ k : Fin n, ‖z k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fin.sum_univ_two]
        simp only [ofLp_complexToRealVec, Equiv.symm_apply_apply, ↓reduceIte,
          Fin.one_eq_zero_iff, Nat.succ_ne_self, Real.norm_eq_abs, sq_abs]
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

/-- Per-vector constellation power normalization `v ↦ (‖v‖)⁻¹ • v` (returning `0` at `v = 0`). -/
noncomputable def powerNormalizeVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖v‖ = 0 then 0 else (‖v‖)⁻¹ • v

lemma powerNormalizeVec_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    powerNormalizeVec v = if ‖v‖ = 0 then 0 else (‖v‖)⁻¹ • v := rfl

@[simp, grind =]
lemma powerNormalizeVec_zero {d : ℕ} :
    powerNormalizeVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [powerNormalizeVec_def]

/-- Any nonzero vector normalized by `powerNormalizeVec` has unit Euclidean norm. -/
theorem norm_powerNormalizeVec {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ‖powerNormalizeVec v‖ = 1 := by
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [powerNormalizeVec_def]
  split_ifs with h0
  · exact False.elim (hnorm h0)
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hnorm]

/-- Every vector normalized by `powerNormalizeVec` has Euclidean norm at most `1`. -/
theorem norm_powerNormalizeVec_le_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖powerNormalizeVec v‖ ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [norm_powerNormalizeVec hv]

/-- Ensemble constellation power normalization `X ↦ (𝔼[‖X‖])⁻¹ • X` with respect to `P`. -/
noncomputable def powerNormalizeEnsemble {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) :
    Ω → EuclideanSpace ℝ (Fin d) :=
  fun ω ↦ (∫ ω', ‖X ω'‖ ∂P)⁻¹ • X ω

@[simp, grind =]
lemma powerNormalizeEnsemble_apply {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    powerNormalizeEnsemble P X ω = (∫ ω', ‖X ω'‖ ∂P)⁻¹ • X ω := rfl

/-- Integrability of `‖X‖` is preserved under `powerNormalizeEnsemble P`. -/
theorem integrable_norm_powerNormalizeEnsemble {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MeasureTheory.Integrable (fun ω ↦ ‖X ω‖) P) :
    MeasureTheory.Integrable (fun ω ↦ ‖powerNormalizeEnsemble P X ω‖) P := by
  have heq : (fun ω ↦ ‖powerNormalizeEnsemble P X ω‖) =
      fun ω ↦ |(∫ ω', ‖X ω'‖ ∂P)⁻¹| * ‖X ω‖ := by
    ext ω; rw [powerNormalizeEnsemble_apply, norm_smul, Real.norm_eq_abs]
  rw [heq]; exact hX.const_mul _

/-- Whenever `‖X‖` is `P`-integrable with strictly positive expectation,
`powerNormalizeEnsemble P X` has expected norm `1`. -/
theorem integral_norm_powerNormalizeEnsemble {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MeasureTheory.Integrable (fun ω ↦ ‖X ω‖) P) (hpos : 0 < ∫ ω, ‖X ω‖ ∂P) :
    ∫ ω, ‖powerNormalizeEnsemble P X ω‖ ∂P = 1 := by
  set c : ℝ := ∫ ω', ‖X ω'‖ ∂P
  have hc_nonneg : 0 ≤ c⁻¹ := inv_nonneg.mpr hpos.le
  have hnorm_eq : (fun ω ↦ ‖powerNormalizeEnsemble P X ω‖) = fun ω ↦ c⁻¹ * ‖X ω‖ := by
    ext ω; rw [powerNormalizeEnsemble_apply, norm_smul, Real.norm_of_nonneg hc_nonneg]
  have hnorm_int : MeasureTheory.Integrable (fun ω ↦ ‖powerNormalizeEnsemble P X ω‖) P := by
    rw [hnorm_eq]; exact hX.const_mul c⁻¹
  have h_ofReal : ENNReal.ofReal (∫ ω, ‖powerNormalizeEnsemble P X ω‖ ∂P) = 1 := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hnorm_int
          (Filter.Eventually.of_forall fun ω ↦ norm_nonneg _),
        ← ENNReal.ofReal_one, ← inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_mul hc_nonneg,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hX
          (Filter.Eventually.of_forall fun ω ↦ norm_nonneg _),
        ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_congr fun ω ↦ ?_
    rw [congrFun hnorm_eq ω, ENNReal.ofReal_mul hc_nonneg]
  exact ENNReal.ofReal_eq_one.mp h_ofReal

/-- Feed-forward neural channel encoder $E(\cdot)$ combining semantic vectors `z_i ∈ ℝ^{dimSem}`
with source-coded vectors `s_i ∈ ℝ^{d_src}` into `n` complex channel symbols scaled by `scale⁻¹`.
-/
@[ext]
structure ChannelEncoder (dimSem d_src n : ℕ) where
  /-- Feed-forward neural network mapping concatenated `(z_i, s_i)` to `ℝ^{2n}`. -/
  fnn : NeuralNetwork.ANN
  /-- Input dimension compatibility with concatenated semantic and source-coded features. -/
  inDim_eq : fnn.inDim = dimSem + d_src
  /-- Output dimension compatibility with `n` complex (or `2n` real) channel symbols. -/
  outDim_eq : fnn.outDim = n * 2
  /-- Positive constellation normalization scale $\mu > 0$ dividing raw FNN outputs. -/
  scale : ℝ
  /-- Strict positivity of the constellation normalization scale. -/
  scale_pos : 0 < scale

namespace ChannelEncoder

variable {dimSem d_src n : ℕ} (E : ChannelEncoder dimSem d_src n)

/-- Encode a single token pair `(z, s)` into `EuclideanSpace ℝ (Fin (n * 2))`. -/
noncomputable def evalToken (act : ℝ → ℝ) (z : Fin dimSem → ℝ) (s : Fin d_src → ℝ) :
    EuclideanSpace ℝ (Fin (n * 2)) :=
  E.scale⁻¹ • WithLp.toLp 2 (E.fnn.realizeAt act E.inDim_eq E.outDim_eq (Fin.append z s))

lemma evalToken_def (act : ℝ → ℝ) (z : Fin dimSem → ℝ) (s : Fin d_src → ℝ) :
    E.evalToken act z s =
      E.scale⁻¹ • WithLp.toLp 2 (E.fnn.realizeAt act E.inDim_eq E.outDim_eq (Fin.append z s)) :=
  rfl

@[simp, grind =]
lemma ofLp_evalToken (act : ℝ → ℝ) (z : Fin dimSem → ℝ) (s : Fin d_src → ℝ) (r : Fin (n * 2)) :
    (E.evalToken act z s).ofLp r =
      E.scale⁻¹ * E.fnn.realizeAt act E.inDim_eq E.outDim_eq (Fin.append z s) r := rfl

/-- Encode a sequence of semantic vectors `Z` and source-coded vectors `S` tokenwise. -/
noncomputable def evalSeq (act : ℝ → ℝ) {N : ℕ} (Z : Fin N → Fin dimSem → ℝ)
    (S : Fin N → Fin d_src → ℝ) : Fin N → EuclideanSpace ℝ (Fin (n * 2)) :=
  fun i ↦ E.evalToken act (Z i) (S i)

@[simp, grind =]
lemma evalSeq_apply (act : ℝ → ℝ) {N : ℕ} (Z : Fin N → Fin dimSem → ℝ)
    (S : Fin N → Fin d_src → ℝ) (i : Fin N) :
    E.evalSeq act Z S i = E.evalToken act (Z i) (S i) := rfl

/-- Complex-symbol view `Fin N → Fin n → ℂ` of `E.evalSeq`. -/
noncomputable def evalComplexSeq (act : ℝ → ℝ) {N : ℕ} (Z : Fin N → Fin dimSem → ℝ)
    (S : Fin N → Fin d_src → ℝ) : Fin N → Fin n → ℂ :=
  fun i ↦ realToComplexVec (E.evalToken act (Z i) (S i))

/-- Euclidean norm of `E.evalToken act z s` scales the raw FNN output norm by `E.scale⁻¹`. -/
theorem norm_evalToken_eq (act : ℝ → ℝ) (z : Fin dimSem → ℝ) (s : Fin d_src → ℝ) :
    ‖E.evalToken act z s‖ = E.scale⁻¹ *
      ‖WithLp.toLp 2 (E.fnn.realizeAt act E.inDim_eq E.outDim_eq (Fin.append z s))‖ := by
  rw [evalToken_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr E.scale_pos.le)]

/-- When the raw FNN output has norm `E.scale`, `E.evalToken act z s` has unit Euclidean norm. -/
theorem norm_evalToken_eq_one_of_norm_eq (act : ℝ → ℝ) (z : Fin dimSem → ℝ) (s : Fin d_src → ℝ)
    (hnorm :
      ‖WithLp.toLp 2 (E.fnn.realizeAt act E.inDim_eq E.outDim_eq (Fin.append z s))‖ = E.scale) :
    ‖E.evalToken act z s‖ = 1 := by
  rw [E.norm_evalToken_eq, hnorm, inv_mul_cancel₀ E.scale_pos.ne']

/-- Joint `ContDiff ℝ r` smoothness of `E.evalToken act` in `(z, s)` for `ContDiff ℝ r act`. -/
theorem contDiff_evalToken {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act) :
    ContDiff ℝ r (fun p : (Fin dimSem → ℝ) × (Fin d_src → ℝ) ↦ E.evalToken act p.1 p.2) := by
  have happ : ContDiff ℝ r (fun p : (Fin dimSem → ℝ) × (Fin d_src → ℝ) ↦ Fin.append p.1 p.2) := by
    refine contDiff_pi.mpr fun k ↦ ?_
    refine Fin.addCases ?_ ?_ k
    · intro i
      have hleft : (fun p : (Fin dimSem → ℝ) × (Fin d_src → ℝ) ↦
          Fin.append p.1 p.2 (Fin.castAdd d_src i)) = fun p ↦ p.1 i := by
        funext p; exact Fin.append_left p.1 p.2 i
      rw [hleft]; exact (contDiff_apply ℝ (fun _ : Fin dimSem ↦ ℝ) i).comp contDiff_fst
    · intro j
      have hright : (fun p : (Fin dimSem → ℝ) × (Fin d_src → ℝ) ↦
          Fin.append p.1 p.2 (Fin.natAdd dimSem j)) = fun p ↦ p.2 j := by
        funext p; exact Fin.append_right p.1 p.2 j
      rw [hright]; exact (contDiff_apply ℝ (fun _ : Fin d_src ↦ ℝ) j).comp contDiff_snd
  have hvec : ContDiff ℝ r (fun p : (Fin dimSem → ℝ) × (Fin d_src → ℝ) ↦
      WithLp.toLp 2 (E.fnn.realizeAt act E.inDim_eq E.outDim_eq (Fin.append p.1 p.2))) :=
    (PiLp.contDiff_toLp (p := 2)).comp
      ((E.fnn.contDiff_realizeAt ha E.inDim_eq E.outDim_eq).comp happ)
  exact hvec.const_smul E.scale⁻¹

/-- Joint `ContDiff ℝ r` smoothness of `E.evalSeq act` in `(Z, S)` for `ContDiff ℝ r act`. -/
theorem contDiff_evalSeq {N : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act) :
    ContDiff ℝ r (fun p : (Fin N → Fin dimSem → ℝ) × (Fin N → Fin d_src → ℝ) ↦
      E.evalSeq act p.1 p.2) :=
  contDiff_pi.mpr fun i ↦
    (E.contDiff_evalToken ha).comp
      (((contDiff_apply ℝ (fun _ : Fin N ↦ Fin dimSem → ℝ) i).comp contDiff_fst).prodMk
        ((contDiff_apply ℝ (fun _ : Fin N ↦ Fin d_src → ℝ) i).comp contDiff_snd))

end ChannelEncoder

end ChannelEncoder

/-! ### 3. Wireless Fading + AWGN Channel -/

section WirelessChannel

/-- Centered isotropic real Gaussian noise law $\mathcal{N}(0, \sigma^2 \mathbf{I}_d)$. -/
noncomputable def awgnLaw (d : ℕ) (σSq : ℝ) : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian 0 (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))

lemma awgnLaw_def (d : ℕ) (σSq : ℝ) :
    awgnLaw d σSq =
      ProbabilityTheory.multivariateGaussian 0 (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- Circularly symmetric complex AWGN law $\mathcal{CN}(0, \sigma_n^2 \mathbf{I}_n)$ on
`EuclideanSpace ℝ (Fin (n * 2))` with per-real-component variance $\sigma_n^2 / 2$. -/
noncomputable def complexAWGNLaw (n : ℕ) (σSq : ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n * 2))) :=
  awgnLaw (n * 2) (σSq / 2)

instance isProbabilityMeasure_awgnLaw (d : ℕ) (σSq : ℝ) :
    MeasureTheory.IsProbabilityMeasure (awgnLaw d σSq) :=
  inferInstanceAs (MeasureTheory.IsProbabilityMeasure
    (ProbabilityTheory.multivariateGaussian 0 (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))))

/-- For `0 ≤ σSq`, the covariance matrix of `awgnLaw d σSq` equals `σSq • 1`. -/
theorem covMatrix_awgnLaw (d : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    TauCeti.covMatrix (awgnLaw d σSq) = σSq • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  TauCeti.Probability.covMatrix_multivariateGaussian 0 (Matrix.PosSemidef.one.smul hσ)

/-- For `0 ≤ σSq`, the covariance matrix of `complexAWGNLaw n σSq` equals `(σSq / 2) • 1`. -/
theorem covMatrix_complexAWGNLaw (n : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    TauCeti.covMatrix (complexAWGNLaw n σSq) =
      (σSq / 2) • (1 : Matrix (Fin (n * 2)) (Fin (n * 2)) ℝ) :=
  covMatrix_awgnLaw (n * 2) (div_nonneg hσ zero_le_two)

/-- Every coordinate of `awgnLaw d σSq` has expectation `0`. -/
theorem integral_eval_awgnLaw (d : ℕ) (σSq : ℝ) (i : Fin d) :
    ∫ x, x i ∂awgnLaw d σSq = 0 := by
  rw [awgnLaw_def, TauCeti.Probability.integral_eval_multivariateGaussian]; rfl

/-- The Bochner mean vector of `awgnLaw d σSq` is `0`. -/
theorem integral_id_awgnLaw (d : ℕ) (σSq : ℝ) : ∫ x, x ∂awgnLaw d σSq = 0 := by
  rw [awgnLaw_def, ProbabilityTheory.integral_id_multivariateGaussian]

/-- Deterministic linear fading + additive noise channel $\mathbf{y} = H \mathbf{x} + \mathbf{n}$.
-/
noncomputable def wirelessChannelApply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x n : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  H.toEuclideanLin x + n

@[simp, grind =]
lemma wirelessChannelApply_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x n : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    wirelessChannelApply H x n i = H.toEuclideanLin x i + n i := rfl

@[simp, grind =]
lemma wirelessChannelApply_zero_noise {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    wirelessChannelApply H x 0 = H.toEuclideanLin x := by
  ext i; simp [wirelessChannelApply_apply]

/-- Stochastic Markov transition kernel for the fading + AWGN wireless channel
$\mathbf{y} \mid \mathbf{x} \sim \mathcal{N}(H \mathbf{x}, \sigma^2 \mathbf{I}_d)$. -/
noncomputable def wirelessChannelKernel {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (σSq : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun x := ProbabilityTheory.multivariateGaussian (H.toEuclideanLin x)
    (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))
  measurable' :=
    ProbabilityTheory.measurable_multivariateGaussian.comp
      ((H.toEuclideanLin.continuous_of_finiteDimensional.measurable).prodMk measurable_const)

@[simp, grind =]
lemma wirelessChannelKernel_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (σSq : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    wirelessChannelKernel H σSq x =
      ProbabilityTheory.multivariateGaussian (H.toEuclideanLin x)
        (σSq • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

instance isMarkovKernel_wirelessChannelKernel {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (σSq : ℝ) :
    ProbabilityTheory.IsMarkovKernel (wirelessChannelKernel H σSq) :=
  ⟨fun x ↦ inferInstanceAs (MeasureTheory.IsProbabilityMeasure
    (ProbabilityTheory.multivariateGaussian (H.toEuclideanLin x)
      (σSq • (1 : Matrix (Fin d) (Fin d) ℝ))))⟩

/-- For `0 ≤ σSq`, the conditional covariance matrix of `wirelessChannelKernel H σSq x` is
`σSq • 1`. -/
theorem covMatrix_wirelessChannelKernel {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.covMatrix (wirelessChannelKernel H σSq x) =
      σSq • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  TauCeti.Probability.covMatrix_multivariateGaussian (H.toEuclideanLin x)
    (Matrix.PosSemidef.one.smul hσ)

/-- Each coordinate of `wirelessChannelKernel H σSq x` has conditional mean
`(H.toEuclideanLin x) i`. -/
theorem integral_eval_wirelessChannelKernel {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (σSq : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∫ y, y i ∂wirelessChannelKernel H σSq x = H.toEuclideanLin x i := by
  rw [wirelessChannelKernel_apply, TauCeti.Probability.integral_eval_multivariateGaussian]

end WirelessChannel

/-! ### 4. Channel Decoder $D(\cdot)$ with Zero-Forcing Equalizer -/

section ChannelDecoder

/-- Zero-Forcing (ZF) linear channel equalizer $\hat{\mathbf{x}} = H^{-1} \mathbf{y}$. -/
noncomputable def zfEqualize {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  H⁻¹.toEuclideanLin y

lemma zfEqualize_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    zfEqualize H y = H⁻¹.toEuclideanLin y := rfl

/-- In the noiseless regime (`n = 0`), Zero-Forcing equalization recovers `x` when `IsUnit H.det`.
-/
theorem zfEqualize_noiseless {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det)
    (x : EuclideanSpace ℝ (Fin d)) :
    zfEqualize H (H.toEuclideanLin x) = x := by
  apply WithLp.ofLp_injective 2; ext i
  change (H⁻¹.mulVec (H.mulVec x.ofLp)) i = x.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hH, Matrix.one_mulVec]

/-- Under fading `H` with `IsUnit H.det` and additive noise `n`, Zero-Forcing equalization yields
`x + H⁻¹.toEuclideanLin n`. -/
theorem zfEqualize_apply {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det)
    (x n : EuclideanSpace ℝ (Fin d)) :
    zfEqualize H (H.toEuclideanLin x + n) = x + H⁻¹.toEuclideanLin n := by
  rw [zfEqualize_def, map_add, ← zfEqualize_def, zfEqualize_noiseless hH x]

/-- Zero-Forcing equalization composed with `wirelessChannelApply H x n` yields
`x + H⁻¹.toEuclideanLin n` whenever `IsUnit H.det`. -/
theorem zfEqualize_wirelessChannelApply {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsUnit H.det)
    (x n : EuclideanSpace ℝ (Fin d)) :
    zfEqualize H (wirelessChannelApply H x n) = x + H⁻¹.toEuclideanLin n :=
  zfEqualize_apply hH x n

/-- When `IsUnit H.det`, `zfEqualize H` is `ContDiff ℝ r` on `EuclideanSpace ℝ (Fin d)` for every
order `r`. -/
theorem contDiff_zfEqualize {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : IsUnit H.det)
    {r : WithTop ℕ∞} : ContDiff ℝ r (zfEqualize H) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { H.toEuclideanLin with
      invFun := zfEqualize H
      left_inv := zfEqualize_noiseless hH
      right_inv := fun y ↦ by
        apply WithLp.ofLp_injective 2; ext i
        change (H.mulVec (H⁻¹.mulVec y.ofLp)) i = y.ofLp i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hH, Matrix.one_mulVec] }
  exact e.symm.toLinearMap.toContinuousLinearMap.contDiff

/-- Channel decoder $D(\cdot)$ performing Zero-Forcing equalization with matrix `fading` followed
by feed-forward neural network decoding into the semantic subspace `ℝ^{dimSem}`. -/
@[ext]
structure ChannelDecoder (n dimSem : ℕ) where
  /-- Channel fading matrix $H \in \mathbb{R}^{2n \times 2n}$ inverted by Zero-Forcing. -/
  fading : Matrix (Fin (n * 2)) (Fin (n * 2)) ℝ
  /-- Feed-forward neural network mapping equalized symbols to decoded semantic vectors. -/
  fnn : NeuralNetwork.ANN
  /-- Input dimension compatibility with the `2n` equalized real channel coordinates. -/
  inDim_eq : fnn.inDim = n * 2
  /-- Output dimension compatibility with the semantic representation dimension `dimSem`. -/
  outDim_eq : fnn.outDim = dimSem

namespace ChannelDecoder

variable {n dimSem : ℕ} (D : ChannelDecoder n dimSem)

/-- Decode a single received channel vector `y : EuclideanSpace ℝ (Fin (n * 2))`. -/
noncomputable def evalToken (act : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin (n * 2))) :
    Fin dimSem → ℝ :=
  D.fnn.realizeAt act D.inDim_eq D.outDim_eq (zfEqualize D.fading y).ofLp

lemma evalToken_def (act : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin (n * 2))) :
    D.evalToken act y =
      D.fnn.realizeAt act D.inDim_eq D.outDim_eq (zfEqualize D.fading y).ofLp := rfl

@[simp, grind =]
lemma evalToken_apply (act : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin (n * 2))) (i : Fin dimSem) :
    D.evalToken act y i =
      D.fnn.realizeAt act D.inDim_eq D.outDim_eq (zfEqualize D.fading y).ofLp i := rfl

/-- Decode a sequence of received channel vectors `Y : Fin N → EuclideanSpace ℝ (Fin (n * 2))`. -/
noncomputable def evalSeq (act : ℝ → ℝ) {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin (n * 2))) :
    Fin N → Fin dimSem → ℝ :=
  fun i ↦ D.evalToken act (Y i)

@[simp, grind =]
lemma evalSeq_apply (act : ℝ → ℝ) {N : ℕ} (Y : Fin N → EuclideanSpace ℝ (Fin (n * 2))) (i : Fin N) :
    D.evalSeq act Y i = D.evalToken act (Y i) := rfl

/-- When `D.fading = H` with `IsUnit H.det`, decoding `wirelessChannelApply H x noise` reduces to
evaluating `D.fnn` on `x + H⁻¹.toEuclideanLin noise`. -/
theorem evalToken_wirelessChannelApply (act : ℝ → ℝ) {H : Matrix (Fin (n * 2)) (Fin (n * 2)) ℝ}
    (hcsi : D.fading = H) (hH : IsUnit H.det)
    (x noise : EuclideanSpace ℝ (Fin (n * 2))) :
    D.evalToken act (wirelessChannelApply H x noise) =
      D.fnn.realizeAt act D.inDim_eq D.outDim_eq (x + H⁻¹.toEuclideanLin noise).ofLp := by
  rw [evalToken_def, hcsi, zfEqualize_wirelessChannelApply hH]

/-- Noiseless channel-decoder recovery when `D.fading = H` and `IsUnit H.det`. -/
theorem evalToken_noiseless (act : ℝ → ℝ) {H : Matrix (Fin (n * 2)) (Fin (n * 2)) ℝ}
    (hcsi : D.fading = H) (hH : IsUnit H.det) (x : EuclideanSpace ℝ (Fin (n * 2))) :
    D.evalToken act (H.toEuclideanLin x) =
      D.fnn.realizeAt act D.inDim_eq D.outDim_eq x.ofLp := by
  rw [evalToken_def, hcsi, zfEqualize_noiseless hH]

/-- `D.evalToken act` is `ContDiff ℝ r` whenever `act` is `ContDiff ℝ r` and
`IsUnit D.fading.det`. -/
theorem contDiff_evalToken {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    (hH : IsUnit D.fading.det) : ContDiff ℝ r (D.evalToken act) :=
  (D.fnn.contDiff_realizeAt ha D.inDim_eq D.outDim_eq).comp
    ((PiLp.contDiff_ofLp (p := 2)).comp (contDiff_zfEqualize D.fading hH))

/-- `D.evalSeq act` is `ContDiff ℝ r` whenever `act` is `ContDiff ℝ r` and
`IsUnit D.fading.det`. -/
theorem contDiff_evalSeq {N : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    (hH : IsUnit D.fading.det) : ContDiff ℝ r (D.evalSeq act (N := N)) :=
  contDiff_pi.mpr fun i ↦
    (D.contDiff_evalToken ha hH).comp
      (contDiff_apply ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin (n * 2))) i)

end ChannelDecoder

end ChannelDecoder

/-! ### 5. Semantic Interpreter $I(\cdot)$ — Feed-Forward & Auto-Regressive Variants -/

section SemanticInterpreter

/-- Softmax posterior probability distribution $q_\vartheta(m \mid z'_i)$ over a finite nonempty
receiver vocabulary `Mr` induced by real-valued logits `logits : Mr → ℝ`. -/
noncomputable def softmaxPosterior {Mr : Type*} [Fintype Mr] [Nonempty Mr] (logits : Mr → ℝ) :
    PMF Mr :=
  PMF.ofFintype (fun m ↦ ENNReal.ofReal (Finset.univ.softmax logits m)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ Finset.softmax_nonneg Finset.univ logits m),
      Finset.sum_softmax Finset.univ_nonempty, ENNReal.ofReal_one])

@[simp, grind =]
lemma softmaxPosterior_apply {Mr : Type*} [Fintype Mr] [Nonempty Mr] (logits : Mr → ℝ) (m : Mr) :
    softmaxPosterior logits m = ENNReal.ofReal (Finset.univ.softmax logits m) := by
  simp [softmaxPosterior]

/-- The real-valued mass `(softmaxPosterior logits m).toReal` equals
`Finset.univ.softmax logits m`. -/
theorem softmaxPosterior_apply_toReal {Mr : Type*} [Fintype Mr] [Nonempty Mr]
    (logits : Mr → ℝ) (m : Mr) :
    (softmaxPosterior logits m).toReal = Finset.univ.softmax logits m := by
  rw [softmaxPosterior_apply, ENNReal.toReal_ofReal (Finset.softmax_nonneg Finset.univ logits m)]

/-- Every candidate symbol `m : Mr` receives strictly positive posterior probability. -/
theorem softmaxPosterior_pos {Mr : Type*} [Fintype Mr] [Nonempty Mr]
    (logits : Mr → ℝ) (m : Mr) : 0 < softmaxPosterior logits m := by
  rw [softmaxPosterior_apply]
  exact ENNReal.ofReal_pos.mpr (Finset.softmax_pos Finset.univ_nonempty logits m)

/-- On any nontrivial finite vocabulary (`Nontrivial Mr`), every Softmax posterior mass is `< 1`.
-/
theorem softmaxPosterior_lt_one_of_nontrivial {Mr : Type*} [Fintype Mr] [Nontrivial Mr]
    (logits : Mr → ℝ) (m : Mr) : softmaxPosterior logits m < 1 := by
  classical
  obtain ⟨m', hm'⟩ := exists_ne m
  have hsum : ∑ j : Mr, Finset.univ.softmax logits j = 1 :=
    Finset.sum_softmax Finset.univ_nonempty logits
  have hsub : Finset.univ.softmax logits m + Finset.univ.softmax logits m' ≤
      ∑ j : Mr, Finset.univ.softmax logits j := by
    rw [← Finset.sum_pair hm'.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ ↦ Finset.softmax_nonneg Finset.univ logits j)
  have hpos' : 0 < Finset.univ.softmax logits m' :=
    Finset.softmax_pos Finset.univ_nonempty logits m'
  have hlt : Finset.univ.softmax logits m < 1 := by linarith
  rw [softmaxPosterior_apply, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (Finset.softmax_nonneg Finset.univ logits m)).mpr hlt

/-- Order equivalence between raw logits and Softmax posterior probabilities. -/
theorem argmax_logits_iff_argmax_softmaxPosterior {Mr : Type*} [Fintype Mr] [Nonempty Mr]
    (logits : Mr → ℝ) (m' m : Mr) :
    logits m' ≤ logits m ↔ softmaxPosterior logits m' ≤ softmaxPosterior logits m := by
  rw [softmaxPosterior_apply, softmaxPosterior_apply,
    ENNReal.ofReal_le_ofReal_iff (Finset.softmax_nonneg Finset.univ logits m),
    Finset.softmax_apply, Finset.softmax_apply,
    div_le_div_iff_of_pos_right (Finset.sum_exp_pos Finset.univ_nonempty logits),
    Real.exp_le_exp]

/-- Deterministic argmax selector over a finite nonempty vocabulary `Mr` maximizing `logits`. -/
noncomputable def argmaxLogits {Mr : Type*} [Fintype Mr] [Nonempty Mr] (logits : Mr → ℝ) : Mr :=
  Classical.choose (Finset.exists_max_image Finset.univ logits Finset.univ_nonempty)

/-- `argmaxLogits logits` achieves the global maximum of `logits` over `Mr`. -/
theorem le_argmaxLogits {Mr : Type*} [Fintype Mr] [Nonempty Mr] (logits : Mr → ℝ) (m' : Mr) :
    logits m' ≤ logits (argmaxLogits logits) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ logits Finset.univ_nonempty)).2
    m' (Finset.mem_univ m')

/-- `argmaxLogits logits` maximizes `softmaxPosterior logits` over all `m' : Mr`. -/
theorem softmaxPosterior_le_argmaxLogits {Mr : Type*} [Fintype Mr] [Nonempty Mr]
    (logits : Mr → ℝ) (m' : Mr) :
    softmaxPosterior logits m' ≤ softmaxPosterior logits (argmaxLogits logits) :=
  (argmax_logits_iff_argmax_softmaxPosterior logits m' (argmaxLogits logits)).mp
    (le_argmaxLogits logits m')

/-- Non-autoregressive Transformer-based semantic interpreter $I(\cdot)$ mapping decoded semantic
sequences $\mathbf{z}' \in \mathbb{R}^{N \times \mathrm{dimSem}}$ to Softmax posteriors and MAP
decoded messages $\hat{\mathbf{m}} \in \mathcal{M}_r^N$. -/
@[ext]
structure SemanticInterpreter (Mr : Type*) [Fintype Mr] (dimSem d_model h d_k d_v d_ff : ℕ) where
  /-- Affine input projection from `ℝ^{dimSem}` into the Transformer model space `ℝ^{d_model}`. -/
  inProj : NeuralNetwork.AffineLayer dimSem d_model
  /-- Stack of Transformer encoder layers extracting contextual semantic features. -/
  layers : List (NeuralNetwork.TransformerEncoderLayer h d_model d_k d_v d_ff)
  /-- Affine classification head mapping `ℝ^{d_model}` to logits over `Mr`. -/
  outHead : NeuralNetwork.AffineLayer d_model (Fintype.card Mr)

namespace SemanticInterpreter

variable {Mr : Type*} [Fintype Mr] {dimSem d_model h d_k d_v d_ff : ℕ}
  (I : SemanticInterpreter Mr dimSem d_model h d_k d_v d_ff)

/-- Hidden sequence representation produced by `I.inProj` followed by `I.layers`. -/
noncomputable def encodeSeq (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) : Fin N → Fin d_model → ℝ :=
  NeuralNetwork.TransformerEncoderLayer.evalStack I.layers act eps (fun j ↦ I.inProj.eval (Z' j))

/-- Tokenwise vocabulary logits `Mr → ℝ` at position `i : Fin N` given `Z'`. -/
noncomputable def logits (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (i : Fin N) (m : Mr) : ℝ :=
  I.outHead.eval (I.encodeSeq act eps Z' i) (Fintype.equivFin Mr m)

@[simp, grind =]
lemma logits_apply (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (i : Fin N) (m : Mr) :
    I.logits act eps Z' i m =
      I.outHead.eval (I.encodeSeq act eps Z' i) (Fintype.equivFin Mr m) := rfl

/-- `I.logits act eps · i` is `ContDiff ℝ r` in `Z'` whenever `act` is `ContDiff ℝ r`,
`0 < eps`, and `0 < N`. -/
theorem contDiff_logits {N : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hN : 0 < N) (i : Fin N) :
    ContDiff ℝ r (fun Z' : Fin N → Fin dimSem → ℝ ↦ I.logits act eps Z' i) := by
  have hin : ContDiff ℝ r (fun Z' : Fin N → Fin dimSem → ℝ ↦ fun j ↦ I.inProj.eval (Z' j)) :=
    contDiff_pi.mpr fun j ↦
      I.inProj.contDiff_eval.comp (contDiff_apply ℝ (fun _ : Fin N ↦ Fin dimSem → ℝ) j)
  have henc : ContDiff ℝ r (I.encodeSeq act eps (N := N)) :=
    (NeuralNetwork.TransformerEncoderLayer.contDiff_evalStack I.layers ha heps hN).comp hin
  have hout : ContDiff ℝ r (fun Z' : Fin N → Fin dimSem → ℝ ↦
      I.outHead.eval (I.encodeSeq act eps Z' i)) :=
    I.outHead.contDiff_eval.comp ((contDiff_apply ℝ (fun _ : Fin N ↦ Fin d_model → ℝ) i).comp henc)
  exact contDiff_pi.mpr fun m ↦
    (contDiff_apply ℝ (fun _ : Fin (Fintype.card Mr) ↦ ℝ) (Fintype.equivFin Mr m)).comp hout

/-- Tokenwise Softmax posterior
$q_\vartheta(\cdot \mid z'_i) \in \mathrm{PMF}(\mathcal{M}_r)$ at position `i : Fin N`. -/
noncomputable def posterior [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (i : Fin N) : PMF Mr :=
  softmaxPosterior (I.logits act eps Z' i)

lemma posterior_def [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (i : Fin N) :
    I.posterior act eps Z' i = softmaxPosterior (I.logits act eps Z' i) := rfl

@[simp, grind =]
lemma posterior_apply [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (i : Fin N) (m : Mr) :
    I.posterior act eps Z' i m =
      ENNReal.ofReal (Finset.univ.softmax (I.logits act eps Z' i) m) := by
  simp [posterior_def]

/-- MAP decoded message sequence $\hat{\mathbf{m}} \in \mathcal{M}_r^N$. -/
noncomputable def decode [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) : Fin N → Mr :=
  fun i ↦ argmaxLogits (I.logits act eps Z' i)

@[simp, grind =]
lemma decode_apply [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (i : Fin N) :
    I.decode act eps Z' i = argmaxLogits (I.logits act eps Z' i) := rfl

/-- Optimality of `I.decode`: `I.decode act eps Z' i` maximizes `I.posterior act eps Z' i`. -/
theorem posterior_le_decode [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (i : Fin N) (m : Mr) :
    I.posterior act eps Z' i m ≤ I.posterior act eps Z' i (I.decode act eps Z' i) :=
  softmaxPosterior_le_argmaxLogits (I.logits act eps Z' i) m

end SemanticInterpreter

/-- Auto-regressive Transformer-based semantic interpreter conditioning step-`i` target decoding on
decoded semantic memory $\mathbf{z}' \in \mathbb{R}^{N \times \mathrm{dimSem}}$ (via `fullMask`
cross-attention) and previously interpreted target tokens $Y_{\le i}$ (via `causalMask`
self-attention). -/
@[ext]
structure AutoregressiveSemanticInterpreter (Mr : Type*) [Fintype Mr]
    (dimSem d_model h d_k d_v d_ff L : ℕ) where
  /-- Affine projection mapping decoded semantic vectors `ℝ^{dimSem}` into `ℝ^{d_model}`. -/
  memProj : NeuralNetwork.AffineLayer dimSem d_model
  /-- Target token embedding mapping receiver symbols `Mr` into `ℝ^{d_model}`. -/
  outEmbed : Mr → (Fin d_model → ℝ)
  /-- Positional encoding added to embedded target prefix tokens across `Fin L`. -/
  posEnc : Fin L → Fin d_model → ℝ
  /-- Stack of causal Transformer decoder layers attending to target prefix and memory. -/
  layers : List (NeuralNetwork.TransformerDecoderLayer h d_model d_k d_v d_ff)
  /-- Affine output head producing logits over `Mr`. -/
  outHead : NeuralNetwork.AffineLayer d_model (Fintype.card Mr)

namespace AutoregressiveSemanticInterpreter

variable {Mr : Type*} [Fintype Mr] {dimSem d_model h d_k d_v d_ff L : ℕ}
  (I : AutoregressiveSemanticInterpreter Mr dimSem d_model h d_k d_v d_ff L)

/-- Project decoded semantic vectors `Z'` into decoder memory space `Fin N → Fin d_model → ℝ`. -/
def embedMemory {N : ℕ} (Z' : Fin N → Fin dimSem → ℝ) : Fin N → Fin d_model → ℝ :=
  fun j ↦ I.memProj.eval (Z' j)

@[simp, grind =]
lemma embedMemory_apply {N : ℕ} (Z' : Fin N → Fin dimSem → ℝ) (j : Fin N) :
    I.embedMemory Z' j = I.memProj.eval (Z' j) := rfl

/-- Embed target symbol sequence `Y : Fin L → Mr` and add target positional encodings `I.posEnc`. -/
def embedTarget (Y : Fin L → Mr) : Fin L → Fin d_model → ℝ := fun j ↦ I.outEmbed (Y j) + I.posEnc j

@[simp, grind =]
lemma embedTarget_apply (Y : Fin L → Mr) (j : Fin L) :
    I.embedTarget Y j = I.outEmbed (Y j) + I.posEnc j := rfl

/-- Decoder hidden states produced by `I.layers` from semantic memory `Z'` and target `Y`. -/
noncomputable def decodeHidden (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (Y : Fin L → Mr) : Fin L → Fin d_model → ℝ :=
  NeuralNetwork.TransformerDecoderLayer.evalStack I.layers act eps
    (I.embedMemory Z') (I.embedTarget Y)

lemma decodeHidden_def (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (Y : Fin L → Mr) :
    I.decodeHidden act eps Z' Y =
      NeuralNetwork.TransformerDecoderLayer.evalStack I.layers act eps
        (I.embedMemory Z') (I.embedTarget Y) := rfl

/-- `I.decodeHidden act eps · Y` is `ContDiff ℝ r` in semantic memory `Z'` whenever `act` is
`ContDiff ℝ r`, `0 < eps`, and `0 < N`. -/
theorem contDiff_decodeHidden {N : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hN : 0 < N) (Y : Fin L → Mr) :
    ContDiff ℝ r (fun Z' : Fin N → Fin dimSem → ℝ ↦ I.decodeHidden act eps Z' Y) := by
  have hmem : ContDiff ℝ r (I.embedMemory (N := N)) :=
    contDiff_pi.mpr fun j ↦
      I.memProj.contDiff_eval.comp (contDiff_apply ℝ (fun _ : Fin N ↦ Fin dimSem → ℝ) j)
  exact (NeuralNetwork.TransformerDecoderLayer.contDiff_evalStack
    I.layers ha heps hN).comp (hmem.prodMk (contDiff_const (c := I.embedTarget Y)))

/-- Step-`i` logits `Mr → ℝ` of the auto-regressive semantic interpreter. -/
noncomputable def logits (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (Y : Fin L → Mr) (i : Fin L) (m : Mr) : ℝ :=
  I.outHead.eval (I.decodeHidden act eps Z' Y i) (Fintype.equivFin Mr m)

@[simp, grind =]
lemma logits_apply (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (Y : Fin L → Mr) (i : Fin L) (m : Mr) :
    I.logits act eps Z' Y i m =
      I.outHead.eval (I.decodeHidden act eps Z' Y i) (Fintype.equivFin Mr m) := rfl

/-- Step-`i` auto-regressive logits are `ContDiff ℝ r` in semantic memory `Z'` whenever `act` is
`ContDiff ℝ r`, `0 < eps`, and `0 < N`. -/
theorem contDiff_logits {N : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hN : 0 < N) (Y : Fin L → Mr) (i : Fin L) :
    ContDiff ℝ r (fun Z' : Fin N → Fin dimSem → ℝ ↦ I.logits act eps Z' Y i) := by
  have hout : ContDiff ℝ r (fun Z' : Fin N → Fin dimSem → ℝ ↦
      I.outHead.eval (I.decodeHidden act eps Z' Y i)) :=
    I.outHead.contDiff_eval.comp ((contDiff_apply ℝ (fun _ : Fin L ↦ Fin d_model → ℝ) i).comp
      (I.contDiff_decodeHidden ha heps hN Y))
  exact contDiff_pi.mpr fun m ↦
    (contDiff_apply ℝ (fun _ : Fin (Fintype.card Mr) ↦ ℝ) (Fintype.equivFin Mr m)).comp hout

/-- Step-`i` Softmax posterior
$q_\vartheta(\cdot \mid z', Y_{\le i}) \in \mathrm{PMF}(\mathcal{M}_r)$. -/
noncomputable def posterior [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (Y : Fin L → Mr) (i : Fin L) : PMF Mr :=
  softmaxPosterior (I.logits act eps Z' Y i)

lemma posterior_def [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (Y : Fin L → Mr) (i : Fin L) :
    I.posterior act eps Z' Y i = softmaxPosterior (I.logits act eps Z' Y i) := rfl

@[simp, grind =]
lemma posterior_apply [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (Y : Fin L → Mr) (i : Fin L) (m : Mr) :
    I.posterior act eps Z' Y i m =
      ENNReal.ofReal (Finset.univ.softmax (I.logits act eps Z' Y i) m) := by
  simp [posterior_def]

/-- Step-`i` MAP decoded symbol of the auto-regressive semantic interpreter. -/
noncomputable def decodeToken [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (Y : Fin L → Mr) (i : Fin L) : Mr :=
  argmaxLogits (I.logits act eps Z' Y i)

lemma decodeToken_def [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) (Y : Fin L → Mr) (i : Fin L) :
    I.decodeToken act eps Z' Y i = argmaxLogits (I.logits act eps Z' Y i) := rfl

/-- Exact causal invariance of auto-regressive logits: at step `i : Fin L`,
`I.logits act eps Z' Y i` depends only on prefix inputs `Y j` with `j.val ≤ i.val`. -/
theorem logits_causal_congr (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) {Y₁ Y₂ : Fin L → Mr} {i : Fin L}
    (hY : ∀ j : Fin L, j.val ≤ i.val → Y₁ j = Y₂ j) :
    I.logits act eps Z' Y₁ i = I.logits act eps Z' Y₂ i := by
  have hhid : I.decodeHidden act eps Z' Y₁ i = I.decodeHidden act eps Z' Y₂ i := by
    rw [decodeHidden_def, decodeHidden_def]
    refine NeuralNetwork.TransformerDecoderLayer.evalStack_causal_congr
      I.layers act eps (I.embedMemory Z') fun j hj ↦ ?_
    rw [embedTarget_apply, embedTarget_apply, hY j hj]
  ext m
  rw [logits_apply, logits_apply, hhid]

/-- Exact causal invariance of the auto-regressive Softmax posterior: at step `i : Fin L`,
$q_\vartheta(\cdot \mid z', Y_{\le i})$ depends only on prefix tokens `Y j` (`j.val ≤ i.val`). -/
theorem posterior_causal_congr [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) {Y₁ Y₂ : Fin L → Mr} {i : Fin L}
    (hY : ∀ j : Fin L, j.val ≤ i.val → Y₁ j = Y₂ j) :
    I.posterior act eps Z' Y₁ i = I.posterior act eps Z' Y₂ i := by
  rw [posterior_def, posterior_def, I.logits_causal_congr act eps Z' hY]

/-- Exact causal invariance of step-`i` auto-regressive MAP token decoding. -/
theorem decodeToken_causal_congr [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ) {N : ℕ}
    (Z' : Fin N → Fin dimSem → ℝ) {Y₁ Y₂ : Fin L → Mr} {i : Fin L}
    (hY : ∀ j : Fin L, j.val ≤ i.val → Y₁ j = Y₂ j) :
    I.decodeToken act eps Z' Y₁ i = I.decodeToken act eps Z' Y₂ i := by
  rw [decodeToken_def, decodeToken_def, I.logits_causal_congr act eps Z' hY]

end AutoregressiveSemanticInterpreter

end SemanticInterpreter

/-! ### 6. End-to-End Semantic Communication Pipeline & Non-Vacuity Witnesses -/

section Pipeline

/-- Complete end-to-end Transformer-based semantic communication pipeline composing the semantic
generator $G(\cdot)$, source coder $S(\cdot)$, channel encoder $E(\cdot)$, wireless fading matrix
$H$, channel decoder $D(\cdot)$ with Zero-Forcing equalizer, and semantic interpreter $I(\cdot)$. -/
@[ext]
structure E2ESemanticPipeline (Mt Mr : Type*) [Fintype Mr]
    (N dimSem d_src n d_model h d_k d_v d_ff : ℕ) where
  /-- Transformer semantic generator $G(\cdot)$ mapping messages into semantic vectors. -/
  generator : SemanticGenerator Mt N d_model h d_k d_v d_ff dimSem
  /-- Source coder $S(\cdot)$ extracting source-coded features per token. -/
  sourceCode : (Fin N → Mt) → (Fin N → Fin d_src → ℝ)
  /-- Feed-forward + power-normalized channel encoder $E(\cdot)$. -/
  channelEncoder : ChannelEncoder dimSem d_src n
  /-- Physical wireless channel fading matrix $H \in \mathbb{R}^{2n \times 2n}$. -/
  channelMatrix : Matrix (Fin (n * 2)) (Fin (n * 2)) ℝ
  /-- Zero-Forcing + FNN channel decoder $D(\cdot)$. -/
  channelDecoder : ChannelDecoder n dimSem
  /-- Transformer semantic interpreter $I(\cdot)$ producing posteriors and decoded messages. -/
  interpreter : SemanticInterpreter Mr dimSem d_model h d_k d_v d_ff

namespace E2ESemanticPipeline

variable {Mt Mr : Type*} [Fintype Mr] {N dimSem d_src n d_model h d_k d_v d_ff : ℕ}
  (P : E2ESemanticPipeline Mt Mr N dimSem d_src n d_model h d_k d_v d_ff)

/-- Semantic representation sequence $\mathbf{z} = G(\mathbf{m})$. -/
noncomputable def semanticSymbols (act : ℝ → ℝ) (eps : ℝ) (m : Fin N → Mt) :
    Fin N → Fin dimSem → ℝ :=
  P.generator.eval act eps m

/-- Power-normalized channel input sequence $\mathbf{x} = E(\mathbf{z}, S(\mathbf{m}))$. -/
noncomputable def channelSymbols (act : ℝ → ℝ) (eps : ℝ) (m : Fin N → Mt) :
    Fin N → EuclideanSpace ℝ (Fin (n * 2)) :=
  P.channelEncoder.evalSeq act (P.semanticSymbols act eps m) (P.sourceCode m)

/-- Channel output sequence $\mathbf{y}_i = H \mathbf{x}_i + \mathbf{n}_i$ under noise `noise`. -/
noncomputable def receivedSymbols (act : ℝ → ℝ) (eps : ℝ)
    (noise : Fin N → EuclideanSpace ℝ (Fin (n * 2))) (m : Fin N → Mt) :
    Fin N → EuclideanSpace ℝ (Fin (n * 2)) :=
  fun i ↦ wirelessChannelApply P.channelMatrix (P.channelSymbols act eps m i) (noise i)

/-- Decoded semantic sequence $\mathbf{z}' = D(\mathbf{y})$ after ZF and FNN decoding. -/
noncomputable def decodedSymbols (act : ℝ → ℝ) (eps : ℝ)
    (noise : Fin N → EuclideanSpace ℝ (Fin (n * 2))) (m : Fin N → Mt) :
    Fin N → Fin dimSem → ℝ :=
  P.channelDecoder.evalSeq act (P.receivedSymbols act eps noise m)

/-- Tokenwise receiver posterior distribution
$q_\vartheta(\cdot \mid z'_i) \in \mathrm{PMF}(\mathcal{M}_r)$ at position `i : Fin N`. -/
noncomputable def posteriorAt [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ)
    (noise : Fin N → EuclideanSpace ℝ (Fin (n * 2))) (m : Fin N → Mt) (i : Fin N) : PMF Mr :=
  P.interpreter.posterior act eps (P.decodedSymbols act eps noise m) i

lemma posteriorAt_def [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ)
    (noise : Fin N → EuclideanSpace ℝ (Fin (n * 2))) (m : Fin N → Mt) (i : Fin N) :
    P.posteriorAt act eps noise m i =
      P.interpreter.posterior act eps (P.decodedSymbols act eps noise m) i := rfl

@[simp, grind =]
lemma posteriorAt_apply [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ)
    (noise : Fin N → EuclideanSpace ℝ (Fin (n * 2))) (m : Fin N → Mt) (i : Fin N) (m' : Mr) :
    P.posteriorAt act eps noise m i m' =
      ENNReal.ofReal (Finset.univ.softmax
        (P.interpreter.logits act eps (P.decodedSymbols act eps noise m) i) m') := by
  simp [posteriorAt_def]

/-- End-to-end deterministic MAP message reconstruction $\hat{\mathbf{m}} \in \mathcal{M}_r^N$. -/
noncomputable def evalDeterministic [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ)
    (noise : Fin N → EuclideanSpace ℝ (Fin (n * 2))) (m : Fin N → Mt) : Fin N → Mr :=
  P.interpreter.decode act eps (P.decodedSymbols act eps noise m)

@[simp, grind =]
lemma evalDeterministic_apply [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ)
    (noise : Fin N → EuclideanSpace ℝ (Fin (n * 2))) (m : Fin N → Mt) (i : Fin N) :
    P.evalDeterministic act eps noise m i =
      argmaxLogits (P.interpreter.logits act eps (P.decodedSymbols act eps noise m) i) := rfl

/-- Every candidate receiver message receives strictly positive posterior probability. -/
theorem posteriorAt_pos [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ)
    (noise : Fin N → EuclideanSpace ℝ (Fin (n * 2))) (m : Fin N → Mt) (i : Fin N) (m' : Mr) :
    0 < P.posteriorAt act eps noise m i m' :=
  softmaxPosterior_pos (P.interpreter.logits act eps (P.decodedSymbols act eps noise m) i) m'

/-- At every token position `i`, `P.evalDeterministic act eps noise m i` maximizes
`P.posteriorAt`. -/
theorem posteriorAt_le_evalDeterministic [Nonempty Mr] (act : ℝ → ℝ) (eps : ℝ)
    (noise : Fin N → EuclideanSpace ℝ (Fin (n * 2))) (m : Fin N → Mt) (i : Fin N) (m' : Mr) :
    P.posteriorAt act eps noise m i m' ≤
      P.posteriorAt act eps noise m i (P.evalDeterministic act eps noise m i) :=
  P.interpreter.posterior_le_decode act eps (P.decodedSymbols act eps noise m) i m'

/-- Under perfect receiver CSI (`P.channelDecoder.fading = P.channelMatrix`) and invertible
channel matrix (`IsUnit P.channelMatrix.det`), Zero-Forcing equalization cancels `P.channelMatrix`
in `P.decodedSymbols`. -/
theorem decodedSymbols_eq_of_zf_csi (act : ℝ → ℝ) (eps : ℝ)
    (noise : Fin N → EuclideanSpace ℝ (Fin (n * 2))) (m : Fin N → Mt)
    (hcsi : P.channelDecoder.fading = P.channelMatrix) (hH : IsUnit P.channelMatrix.det)
    (i : Fin N) :
    P.decodedSymbols act eps noise m i =
      P.channelDecoder.fnn.realizeAt act P.channelDecoder.inDim_eq P.channelDecoder.outDim_eq
        (P.channelSymbols act eps m i + P.channelMatrix⁻¹.toEuclideanLin (noise i)).ofLp := by
  exact P.channelDecoder.evalToken_wirelessChannelApply act hcsi hH
    (P.channelSymbols act eps m i) (noise i)

/-- In the noiseless regime (`noise = 0`) with perfect CSI and invertible channel matrix,
`P.decodedSymbols` evaluates `P.channelDecoder.fnn` directly on `P.channelSymbols`. -/
theorem decodedSymbols_noiseless_of_zf_csi (act : ℝ → ℝ) (eps : ℝ) (m : Fin N → Mt)
    (hcsi : P.channelDecoder.fading = P.channelMatrix) (hH : IsUnit P.channelMatrix.det)
    (i : Fin N) :
    P.decodedSymbols act eps 0 m i =
      P.channelDecoder.fnn.realizeAt act P.channelDecoder.inDim_eq P.channelDecoder.outDim_eq
        (P.channelSymbols act eps m i).ofLp := by
  rw [P.decodedSymbols_eq_of_zf_csi act eps 0 m hcsi hH i]
  simp

/-- For fixed source sequence `m`, `P.decodedSymbols act eps · m` is `ContDiff ℝ r` in the
channel noise vector `noise` whenever `act` is `ContDiff ℝ r` and
`IsUnit P.channelDecoder.fading.det`. -/
theorem contDiff_decodedSymbols_noise {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    (hH : IsUnit P.channelDecoder.fading.det) (eps : ℝ) (m : Fin N → Mt) :
    ContDiff ℝ r (fun noise : Fin N → EuclideanSpace ℝ (Fin (n * 2)) ↦
      P.decodedSymbols act eps noise m) := by
  have hrec : ContDiff ℝ r (fun noise : Fin N → EuclideanSpace ℝ (Fin (n * 2)) ↦
      P.receivedSymbols act eps noise m) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    change ContDiff ℝ r fun noise : Fin N → EuclideanSpace ℝ (Fin (n * 2)) ↦
      P.channelMatrix.toEuclideanLin (P.channelSymbols act eps m i) + noise i
    exact contDiff_const.add
      (contDiff_apply ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin (n * 2))) i)
  exact (P.channelDecoder.contDiff_evalSeq ha hH).comp hrec

end E2ESemanticPipeline

/-! #### Non-Vacuity & Causal Invariance Witnesses -/

section Witness

private def witnessRectMatrix {m n : ℕ} : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

private def witnessAffine2 : NeuralNetwork.AffineLayer 2 2 := ⟨1, 0⟩
private def witnessHead : NeuralNetwork.AttentionHead 2 2 2 :=
  ⟨witnessAffine2, witnessAffine2, witnessAffine2⟩
private def witnessMHA : NeuralNetwork.MultiHeadAttention 1 2 2 2 :=
  ⟨fun _ ↦ witnessHead, witnessAffine2⟩
private def witnessFFN : NeuralNetwork.FeedForwardSublayer 2 2 := ⟨witnessAffine2, witnessAffine2⟩
private def witnessNorm : NeuralNetwork.LayerNormAffine 2 := ⟨fun _ ↦ 1, 0⟩
private def witnessEncoderLayer : NeuralNetwork.TransformerEncoderLayer 1 2 2 2 2 :=
  ⟨witnessMHA, witnessFFN, witnessNorm, witnessNorm⟩
private def witnessDecoderLayer : NeuralNetwork.TransformerDecoderLayer 1 2 2 2 2 :=
  ⟨witnessMHA, witnessMHA, witnessFFN, witnessNorm, witnessNorm, witnessNorm⟩

private def witnessPipeline : E2ESemanticPipeline (Fin 2) (Fin 3) 2 2 1 1 2 1 2 2 2 where
  generator :=
    { embed := fun m a ↦ if m = a then 1 else 0
      posEnc := fun _ _ ↦ 0
      layers := [witnessEncoderLayer]
      outProj := witnessAffine2 }
  sourceCode m _ := if m 0 = 0 then 1 else -1
  channelEncoder :=
    { fnn := NeuralNetwork.ANN.single ⟨witnessRectMatrix, 0⟩
      inDim_eq := rfl
      outDim_eq := rfl
      scale := 1
      scale_pos := zero_lt_one }
  channelMatrix := 1
  channelDecoder :=
    { fading := 1
      fnn := NeuralNetwork.ANN.single witnessAffine2
      inDim_eq := rfl
      outDim_eq := rfl }
  interpreter :=
    { inProj := witnessAffine2
      layers := [witnessEncoderLayer]
      outHead := by simpa only [Fintype.card_fin] using (⟨witnessRectMatrix, 0⟩ :
        NeuralNetwork.AffineLayer 2 3) }

private def witnessARInterpreter : AutoregressiveSemanticInterpreter (Fin 3) 2 2 1 2 2 2 2 where
  memProj := witnessAffine2
  outEmbed m a := if m.val = a.val then 1 else 0
  posEnc _ _ := 0
  layers := [witnessDecoderLayer]
  outHead := by
    simpa only [Fintype.card_fin] using (⟨witnessRectMatrix, 0⟩ : NeuralNetwork.AffineLayer 2 3)

/-- Non-vacuity witness: there exists a nontrivial `E2ESemanticPipeline` with invertible fading
matrix (`IsUnit P.channelMatrix.det`), positive channel-encoder normalization scale, and valid
Softmax posteriors over a nontrivial 3-symbol receiver vocabulary. -/
theorem exists_e2eSemanticPipeline_nontrivial :
    ∃ (P : E2ESemanticPipeline (Fin 2) (Fin 3) 2 2 1 1 2 1 2 2 2)
      (m : Fin 2 → Fin 2) (noise : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsUnit P.channelMatrix.det ∧
      P.channelDecoder.fading = P.channelMatrix ∧
      (∀ i m', 0 < P.posteriorAt Real.tanh 1 noise m i m' ∧
        P.posteriorAt Real.tanh 1 noise m i m' < 1) ∧
      (∀ i m', P.posteriorAt Real.tanh 1 noise m i m' ≤
        P.posteriorAt Real.tanh 1 noise m i (P.evalDeterministic Real.tanh 1 noise m i)) := by
  refine ⟨witnessPipeline, fun i ↦ i, 0, ?_, rfl, ?_, ?_⟩
  · simp [witnessPipeline]
  · intro i m'
    refine ⟨witnessPipeline.posteriorAt_pos Real.tanh 1 0 (fun j ↦ j) i m', ?_⟩
    exact softmaxPosterior_lt_one_of_nontrivial _ m'
  · intro i m'
    exact witnessPipeline.posteriorAt_le_evalDeterministic Real.tanh 1 0 (fun j ↦ j) i m'

/-- Non-vacuity and causal invariance witness for `AutoregressiveSemanticInterpreter`: changing
future target token `Y 1` leaves the step-`0` Softmax posterior identically unchanged. -/
theorem exists_autoregressiveSemanticInterpreter_causal_invariant :
    ∃ (I : AutoregressiveSemanticInterpreter (Fin 3) 2 2 1 2 2 2 2)
      (Z' : Fin 2 → Fin 2 → ℝ) (Y₁ Y₂ : Fin 2 → Fin 3),
      Y₁ 0 = Y₂ 0 ∧ Y₁ 1 ≠ Y₂ 1 ∧
      I.posterior Real.tanh 1 Z' Y₁ 0 = I.posterior Real.tanh 1 Z' Y₂ 0 := by
  refine ⟨witnessARInterpreter, fun _ _ ↦ 0, fun _ ↦ 0, fun j ↦ if j = 0 then 0 else 1,
    rfl, by decide, ?_⟩
  refine witnessARInterpreter.posterior_causal_congr Real.tanh 1 (fun _ _ ↦ 0) fun j hj ↦ ?_
  have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
  subst hj0
  rfl

end Witness

end Pipeline

end Papers.arxiv_2110_08049
