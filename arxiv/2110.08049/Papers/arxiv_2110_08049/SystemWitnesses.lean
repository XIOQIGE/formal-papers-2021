module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed Sana and Emilio Calvanese Strinati, "Learning Semantics: An Opportunity for Effective 6G
Communications", arXiv:2110.08049 (v1), https://arxiv.org/abs/2110.08049. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2110_08049.AdaptiveEncoding
public import Papers.arxiv_2110_08049.TransformerArchitecture

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# End-to-End Intended-Domain System Witnesses

Concrete, non-degenerate intended-domain system witnesses connecting the information-theoretic
semantic communication model (`Papers.arxiv_2110_08049.SemanticChannel`), the Transformer-based
end-to-end architecture (`Papers.arxiv_2110_08049.TransformerArchitecture`), and the BLEU-$4$ and
character-length adaptive symbol allocation framework (`Papers.arxiv_2110_08049.AdaptiveEncoding`)
from Mohamed Sana and Emilio Calvanese Strinati, *"Learning Semantics: An Opportunity for Effective
6G Communications"* (`main.tex`, `arXiv:2110.08049v1`, Sections
II–IV), proved under standard Lean axioms.

## Main declarations (in `namespace Papers.arxiv_2110_08049`)

- **Multi-layer Transformer E2E pipeline & auto-regressive interpreter witnesses (`Section III.A` &
  `Fig. 1`)**:
  - `exists_nondegenerate_e2e_system_witness`: constructs a concrete $2$-layer
    Transformer encoder/decoder pipeline (`Mt = Fin 3`, `Mr = Fin 3`, `N = 3`, `dModel = 4`,
    `h = 2` heads of dimension `dHead = 2`, `dFF = 8`, `dimSem = 4`, `n = 2` complex channel
    symbols per word) with $2$-layer `ANN` channel encoder and decoder, non-identity invertible
    $4 \times 4$ fading matrix $H = \mathrm{diag}(2, 1, 2, 1)$, and AWGN variance
    $\sigma_n^2 = 1/4$, simultaneously verifying invertible fading and perfect receiver CSI,
    circularly symmetric complex AWGN covariance, Zero-Forcing noiseless recovery, non-trivial
    Softmax posteriors and MAP optimality, unit-norm constellation power normalization, and
    `ContDiff ℝ ∞` smoothness.
  - `exists_nondegenerate_ar_interpreter_witness`: constructs a concrete $2$-layer
    `AutoregressiveSemanticInterpreter` (`Mr = Fin 3`, `N = 3`, `dModel = 4`, `h = 2`, `dHead = 2`,
    `dFF = 8`, `dimSem = 4`) with injective target embeddings, verifying causal prefix invariance
    of Softmax posteriors and `ContDiff ℝ ∞` smoothness of step-wise logits.
- **Character-length adaptive symbol allocation, BLEU-$4$, and trade-off witness (`Section III.B`
  Eq. (14) & `Section IV` Eq. (15))**:
  - `exists_adaptive_symbol_allocation_bleu_witness`: evaluates `charLen = ![1, 2, 4]`
    on `m = ![0, 1, 2]` with `nMin = 1`, `nMax = 4`, proving exact weights `1/7, 2/7, 4/7`,
    distinct symbol counts `2, 3, 4` with average `3 < 4`, unit self-BLEU and zero distortion
    (both `bleuScore 3` on the 3-word sentence and `bleuFourScore` on its 4-word extension),
    and strict dominance in `accuracyComplexityTradeoff`.
- **Cross-language mismatch, semantic compression, and rate-capacity witness (`Section II.A–C`,
  `Section III.B` Eq. (13), & `Section IV`)**:
  - `ternarySymmetricChannel`: full-support noisy discrete channel on `Fin 3` with
    diagonal retention probability `2 / 3` and off-diagonal transition probability `1 / 6`.
  - `exists_cross_language_mismatch_rate_capacity_witness`: pairs uniform French
    source `PMF.uniformFintype (Fin 4)` and semantic map `![0, 1, 2, 2] : Fin 4 → Fin 3` with
    `ternarySymmetricChannel`, simultaneously proving zero semantic redundancy, strictly
    positive semantic ambiguity, strict entropy compression, a `1 / 4` Bayes $0$-$1$ error lower
    bound for all decoders `Fin 3 → Fin 3` and `Fin 3 → Fin 4`, Data Processing inequalities,
    and strictly positive average transmission rate bounded by Shannon capacity.

## Source correspondence

All references are to `main.tex` (`arXiv:2110.08049v1`):
- Section II.A–C, Eqs. (1)–(4) and (7) (lines 148–193): semantic redundancy, semantic ambiguity,
  entropy compression, and Data Processing in
  `exists_cross_language_mismatch_rate_capacity_witness`.
- Section III.A, Fig. 1, Eq. (12), and Remark 2 (lines 240–286): multi-layer Transformer E2E
  pipeline, Zero-Forcing equalization, Softmax MAP interpretation, and auto-regressive causal
  decoding in `exists_nondegenerate_e2e_system_witness` and
  `exists_nondegenerate_ar_interpreter_witness`.
- Section III.B, Eq. (13) (``, lines 295–297) and Eq. (14)
  (``, lines 302–304): average transmission rate and accuracy–complexity
  trade-off $\tau$ in `exists_cross_language_mismatch_rate_capacity_witness` and
  `exists_adaptive_symbol_allocation_bleu_witness`.
- Section IV, Eq. (15) and language-mismatch evaluation (lines 313–368): BLEU-$4$ evaluation,
  character-weighted adaptive symbol allocation, and cross-language collision error bounds in
  `exists_adaptive_symbol_allocation_bleu_witness` and
  `exists_cross_language_mismatch_rate_capacity_witness`.

## Formalization notes

- For circularly symmetric complex AWGN $\mathcal{CN}(0, \sigma_n^2 \mathbf{I}_n)$ with complex
  variance $\sigma_n^2 = 1/4$ (`main.tex:269`), each real and imaginary coordinate in
  $\mathbb{R}^{2n}$ carries variance $\sigma_n^2 / 2 = 1/8$ (`covMatrix_complexAWGNLaw`), whereas
  the real-valued channel kernel covariance matrix on $\mathbb{R}^{2n}$ is
  $\sigma_n^2 \mathbf{I}_{2n} = (1/4)\mathbf{I}_4$ (`covMatrix_wirelessChannelKernel`);
  `exists_nondegenerate_e2e_system_witness` verifies both identities explicitly.
- In Section IV (`main.tex:315, 345–350`), $4$-gram BLEU (`bleuFourScore`) requires sequences of
  length at least $4$ so that $4$-gram counts are non-empty (`bleuScore_self`); on the $3$-word
  sentence `m = ![0, 1, 2]`, $3$-gram BLEU equals $1$, while $4$-gram BLEU equals $1$ on the
  $4$-word sentence block `List.ofFn m ++ [0]`.
- Cross-vocabulary Bayes $0$-$1$ error lower bounds (`main.tex:366–368`) compare decoder outputs
  `g (f m) : Mr` against a reference translation `refTrans : Mt → Mr`
  (`cross_vocab_bayes_error_lower_bound`), or source-recovery outputs `g : X → Mt` against `id`
  (`bayes_error_lower_bound_of_collision`);
  `exists_cross_language_mismatch_rate_capacity_witness` establishes the `1 / 4` lower bound in both
  formulations.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_08049

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory

/-! ### 1. Multi-Layer Transformer E2E Pipeline & Auto-Regressive Witnesses -/

section TransformerSystemWitnesses

private def rectDiagMatrix {m n : ℕ} (c : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then c else 0

private def shiftRectMatrix {m n : ℕ} (offset : ℕ) (c : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val + offset = j.val then c else 0

private def witnessHead0 : NeuralNetwork.AttentionHead 4 2 2 where
  wq := ⟨rectDiagMatrix 1, ![1 / 2, 0]⟩
  wk := ⟨rectDiagMatrix 1, ![0, 1 / 2]⟩
  wv := ⟨rectDiagMatrix 1, 0⟩

private def witnessHead1 : NeuralNetwork.AttentionHead 4 2 2 where
  wq := ⟨shiftRectMatrix 2 1, ![0, 1 / 2]⟩
  wk := ⟨shiftRectMatrix 2 1, ![1 / 2, 0]⟩
  wv := ⟨shiftRectMatrix 2 1, 0⟩

private def witnessMHA : NeuralNetwork.MultiHeadAttention 2 4 2 2 where
  heads := ![witnessHead0, witnessHead1]
  wo := ⟨rectDiagMatrix 1, ![1 / 4, -1 / 4, 1 / 4, -1 / 4]⟩

private def witnessFFN1 : NeuralNetwork.FeedForwardSublayer 4 8 where
  fc1 := ⟨rectDiagMatrix 1, ![1 / 2, 0, -1 / 2, 0, 1 / 2, 0, -1 / 2, 0]⟩
  fc2 := ⟨rectDiagMatrix 1, 0⟩

private def witnessFFN2 : NeuralNetwork.FeedForwardSublayer 4 8 where
  fc1 := ⟨rectDiagMatrix (1 / 2), ![0, 1 / 2, 0, -1 / 2, 0, 1 / 2, 0, -1 / 2]⟩
  fc2 := ⟨rectDiagMatrix 1, ![1 / 4, 0, -1 / 4, 0]⟩

private def witnessNorm1 : NeuralNetwork.LayerNormAffine 4 where
  gain := ![1, 1, 1, 1]
  bias := ![0, 1 / 4, 0, -1 / 4]

private def witnessNorm2 : NeuralNetwork.LayerNormAffine 4 where
  gain := ![1, 1, 1, 1]
  bias := ![1 / 4, 0, -1 / 4, 0]

private def witnessEncLayer1 : NeuralNetwork.TransformerEncoderLayer 2 4 2 2 8 where
  selfAttn := witnessMHA
  ffn := witnessFFN1
  norm1 := witnessNorm1
  norm2 := witnessNorm2

private def witnessEncLayer2 : NeuralNetwork.TransformerEncoderLayer 2 4 2 2 8 where
  selfAttn := witnessMHA
  ffn := witnessFFN2
  norm1 := witnessNorm2
  norm2 := witnessNorm1

private def witnessDecLayer1 : NeuralNetwork.TransformerDecoderLayer 2 4 2 2 8 where
  selfAttn := witnessMHA
  crossAttn := witnessMHA
  ffn := witnessFFN1
  norm1 := witnessNorm1
  norm2 := witnessNorm2
  norm3 := witnessNorm1

private def witnessDecLayer2 : NeuralNetwork.TransformerDecoderLayer 2 4 2 2 8 where
  selfAttn := witnessMHA
  crossAttn := witnessMHA
  ffn := witnessFFN2
  norm1 := witnessNorm2
  norm2 := witnessNorm1
  norm3 := witnessNorm2

private def witnessEncChain : NeuralNetwork.ANNChain 6 4 :=
  .cons (k := 8) ⟨rectDiagMatrix 1, 0⟩ (.single ⟨shiftRectMatrix 4 1, 0⟩)

private def witnessEncANN : NeuralNetwork.ANN where
  inDim := 6
  outDim := 4
  chain := witnessEncChain

private def witnessDecANN : NeuralNetwork.ANN where
  inDim := 4
  outDim := 4
  chain := .cons (k := 8) ⟨rectDiagMatrix 1, 0⟩
    (.single ⟨rectDiagMatrix 1, ![1 / 4, -1 / 4, 1 / 4, -1 / 4]⟩)

private def witnessFadingMatrix : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  Matrix.diagonal ![2, 1, 2, 1]

private def witnessE2EPipeline : E2ESemanticPipeline (Fin 3) (Fin 3) 3 4 2 2 4 2 2 2 8 where
  generator :=
    { embed := fun w a ↦ if w.val = a.val then 1 else 0
      posEnc := fun i a ↦ if i.val + 1 = a.val then 1 / 2 else 0
      layers := [witnessEncLayer1, witnessEncLayer2]
      outProj := ⟨rectDiagMatrix 1, 0⟩ }
  sourceCode m i :=
    if m i = 0 then ![5, 1] else if m i = 1 then ![5, -1] else ![5, 2]
  channelEncoder :=
    { fnn := witnessEncANN
      inDim_eq := rfl
      outDim_eq := rfl
      scale := 2
      scale_pos := by norm_num }
  channelMatrix := witnessFadingMatrix
  channelDecoder :=
    { fading := witnessFadingMatrix
      fnn := witnessDecANN
      inDim_eq := rfl
      outDim_eq := rfl }
  interpreter :=
    { inProj := ⟨rectDiagMatrix 1, 0⟩
      layers := [witnessEncLayer1, witnessEncLayer2]
      outHead := ⟨rectDiagMatrix 1, ![1 / 2, 0, -1 / 2]⟩ }

private def witnessARInterpreter : AutoregressiveSemanticInterpreter (Fin 3) 4 4 2 2 2 8 3 where
  memProj := ⟨rectDiagMatrix 1, 0⟩
  outEmbed w a := if w.val = a.val then 1 else 0
  posEnc i a := if i.val + 1 = a.val then 1 / 2 else 0
  layers := [witnessDecLayer1, witnessDecLayer2]
  outHead := ⟨rectDiagMatrix 1, ![1 / 2, 0, -1 / 2]⟩

private lemma witnessFadingMatrix_ne_one : witnessFadingMatrix ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [witnessFadingMatrix] at h00

private lemma isUnit_witnessFadingMatrix_det : IsUnit witnessFadingMatrix.det := by
  have hdet : witnessFadingMatrix.det = 4 := by
    rw [witnessFadingMatrix, Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num
  rw [hdet]
  exact Ne.isUnit (by norm_num)

private lemma witnessEncChain_realize_coord0 (z : Fin 4 → ℝ) (s : Fin 2 → ℝ) (hs0 : s 0 = 5) :
    witnessEncChain.realize Real.tanh (Fin.append z s) 0 = Real.tanh 5 := by
  rw [witnessEncChain, NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply]
  dsimp only
  rw [Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Finset.sum_eq_single (4 : Fin 8)]
  · rw [shiftRectMatrix, Matrix.of_apply]
    split_ifs with h4
    · rw [one_mul, NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply]
      dsimp only
      rw [Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
        Finset.sum_eq_single (Fin.natAdd 4 (0 : Fin 2))]
      · rw [rectDiagMatrix, Matrix.of_apply]
        split_ifs with h4'
        · rw [one_mul, Fin.append_right, hs0]
        · exact False.elim (h4' rfl)
      · intro j _ hj
        rw [rectDiagMatrix, Matrix.of_apply]
        split_ifs with hj'
        · exact False.elim (hj (Fin.ext hj'.symm))
        · exact zero_mul _
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · exact False.elim (h4 rfl)
  · intro j _ hj
    rw [shiftRectMatrix, Matrix.of_apply]
    split_ifs with hj'
    · exact False.elim (hj (Fin.ext hj'.symm))
    · exact zero_mul _
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma witnessE2EPipeline_channelSymbol_coord0 (m : Fin 3 → Fin 3) (i : Fin 3) :
    (witnessE2EPipeline.channelSymbols Real.tanh 1 m i).ofLp 0 = 2⁻¹ * Real.tanh 5 := by
  have hs0 : witnessE2EPipeline.sourceCode m i 0 = 5 := by
    change (if m i = 0 then (![5, 1] : Fin 2 → ℝ)
      else if m i = 1 then ![5, -1] else ![5, 2]) 0 = 5
    split_ifs <;> rfl
  change (witnessE2EPipeline.channelEncoder.evalToken Real.tanh
    (witnessE2EPipeline.semanticSymbols Real.tanh 1 m i)
    (witnessE2EPipeline.sourceCode m i)).ofLp 0 = 2⁻¹ * Real.tanh 5
  rw [ChannelEncoder.ofLp_evalToken]
  exact congrArg (2⁻¹ * ·) (witnessEncChain_realize_coord0 _ _ hs0)

private lemma witnessE2EPipeline_channelSymbol_ne_zero (m : Fin 3 → Fin 3) (i : Fin 3) :
    witnessE2EPipeline.channelSymbols Real.tanh 1 m i ≠ 0 := by
  intro h0
  have hc := congrFun (congrArg WithLp.ofLp h0) 0
  rw [witnessE2EPipeline_channelSymbol_coord0] at hc
  have htanh : 0 < Real.tanh 5 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos 5)
  simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero,
    false_or] at hc
  exact htanh.ne' hc

private lemma injective_oneHotFin :
    Function.Injective (fun (w : Fin 3) (a : Fin 4) ↦ if w.val = a.val then (1 : ℝ) else 0) := by
  intro w₁ w₂ hw
  have hc := congrFun hw ⟨w₁.val, by omega⟩
  dsimp only at hc
  simp only [↓reduceIte] at hc
  split_ifs at hc with heq
  · exact Fin.ext heq.symm
  · norm_num at hc

/-- Concrete non-degenerate end-to-end Transformer system witness (`Mt = Fin 3`, `Mr = Fin 3`,
`N = 3`, `dModel = 4`, `h = 2` heads of dimension `dHead = 2`, `dFF = 8`, `dimSem = 4`, `n = 2`
complex channel symbols per word, `2`-layer Transformer encoder/decoder, `2`-layer `ANN` channel
encoder/decoder, non-identity invertible fading $H = \mathrm{diag}(2, 1, 2, 1)$, and AWGN variance
$\sigma_n^2 = 1/4$), verifying injective token embeddings, positive power-normalization scale,
invertible fading and perfect CSI, circularly symmetric complex and real AWGN covariances,
Zero-Forcing noisy and noiseless recovery, unit-norm constellation power normalization,
complex-to-real isometry, non-trivial Softmax posteriors and MAP optimality (agreeing with
`mapSemanticDecodePMF`), and `ContDiff ℝ ∞` smoothness across all modules. -/
theorem exists_nondegenerate_e2e_system_witness :
    ∃ (P : E2ESemanticPipeline (Fin 3) (Fin 3) 3 4 2 2 4 2 2 2 8)
      (m : Fin 3 → Fin 3) (noise : Fin 3 → EuclideanSpace ℝ (Fin (2 * 2))),
      P.generator.layers.length = 2 ∧
      P.interpreter.layers.length = 2 ∧
      P.channelEncoder.fnn.length = 2 ∧
      P.channelDecoder.fnn.length = 2 ∧
      Function.Injective P.generator.embed ∧
      0 < P.channelEncoder.scale ∧
      P.channelMatrix ≠ 1 ∧
      IsUnit P.channelMatrix.det ∧
      P.channelDecoder.fading = P.channelMatrix ∧
      TauCeti.covMatrix (complexAWGNLaw 2 (1 / 4)) = (1 / 8 : ℝ) • 1 ∧
      (∀ x : EuclideanSpace ℝ (Fin (2 * 2)),
        TauCeti.covMatrix (wirelessChannelKernel P.channelMatrix (1 / 4) x) = (1 / 4 : ℝ) • 1) ∧
      (∀ i : Fin 3, ‖powerNormalizeVec (P.channelSymbols Real.tanh 1 m i)‖ = 1) ∧
      (∀ i : Fin 3,
        complexToRealVec (P.channelEncoder.evalComplexSeq Real.tanh
          (P.semanticSymbols Real.tanh 1 m) (P.sourceCode m) i) =
        P.channelSymbols Real.tanh 1 m i) ∧
      (∀ i : Fin 3, P.decodedSymbols Real.tanh 1 noise m i =
        P.channelDecoder.fnn.realizeAt Real.tanh P.channelDecoder.inDim_eq
          P.channelDecoder.outDim_eq
          (P.channelSymbols Real.tanh 1 m i + P.channelMatrix⁻¹.toEuclideanLin (noise i)).ofLp) ∧
      (∀ i : Fin 3, P.decodedSymbols Real.tanh 1 0 m i =
        P.channelDecoder.fnn.realizeAt Real.tanh P.channelDecoder.inDim_eq
          P.channelDecoder.outDim_eq (P.channelSymbols Real.tanh 1 m i).ofLp) ∧
      (∀ i m', 0 < P.posteriorAt Real.tanh 1 noise m i m' ∧
        P.posteriorAt Real.tanh 1 noise m i m' < 1) ∧
      (∀ i m', P.posteriorAt Real.tanh 1 noise m i m' ≤
        P.posteriorAt Real.tanh 1 noise m i (P.evalDeterministic Real.tanh 1 noise m i)) ∧
      (∀ i : Fin 3,
        P.posteriorAt Real.tanh 1 noise m i
          (mapSemanticDecodePMF (P.posteriorAt Real.tanh 1 noise m i)) =
        P.posteriorAt Real.tanh 1 noise m i (P.evalDeterministic Real.tanh 1 noise m i)) ∧
      ContDiff ℝ ⊤ (P.generator.evalContinuous Real.tanh 1) ∧
      ContDiff ℝ ⊤ (fun p : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦
        P.channelEncoder.evalToken Real.tanh p.1 p.2) ∧
      ContDiff ℝ ⊤ (P.channelDecoder.evalToken Real.tanh) ∧
      ContDiff ℝ ⊤ (fun noise' : Fin 3 → EuclideanSpace ℝ (Fin (2 * 2)) ↦
        P.decodedSymbols Real.tanh 1 noise' m) := by
  let m : Fin 3 → Fin 3 := ![0, 1, 2]
  let noise : Fin 3 → EuclideanSpace ℝ (Fin (2 * 2)) :=
    fun i ↦ WithLp.toLp 2 ![(i.val : ℝ) / 8, -1 / 8, 1 / 8, 0]
  have htanh : ContDiff ℝ ⊤ Real.tanh := NeuralNetwork.contDiff_tanh (k := ⊤)
  refine ⟨witnessE2EPipeline, m, noise, rfl, rfl, rfl, rfl, injective_oneHotFin,
    witnessE2EPipeline.channelEncoder.scale_pos, witnessFadingMatrix_ne_one,
    isUnit_witnessFadingMatrix_det, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    witnessE2EPipeline.generator.contDiff_evalContinuous_tanh zero_lt_one (by decide),
    witnessE2EPipeline.channelEncoder.contDiff_evalToken htanh,
    witnessE2EPipeline.channelDecoder.contDiff_evalToken htanh isUnit_witnessFadingMatrix_det,
    witnessE2EPipeline.contDiff_decodedSymbols_noise htanh isUnit_witnessFadingMatrix_det 1 m⟩
  · rw [covMatrix_complexAWGNLaw 2 (by norm_num)]
    norm_num
  · intro x
    exact covMatrix_wirelessChannelKernel witnessE2EPipeline.channelMatrix (by norm_num) x
  · intro i
    exact norm_powerNormalizeVec (witnessE2EPipeline_channelSymbol_ne_zero m i)
  · intro i
    exact complexToRealVec_realToComplexVec (witnessE2EPipeline.channelSymbols Real.tanh 1 m i)
  · intro i
    exact witnessE2EPipeline.decodedSymbols_eq_of_zf_csi Real.tanh 1 noise m rfl
      isUnit_witnessFadingMatrix_det i
  · intro i
    exact witnessE2EPipeline.decodedSymbols_noiseless_of_zf_csi Real.tanh 1 m rfl
      isUnit_witnessFadingMatrix_det i
  · intro i m'
    exact ⟨witnessE2EPipeline.posteriorAt_pos Real.tanh 1 noise m i m',
      softmaxPosterior_lt_one_of_nontrivial _ m'⟩
  · intro i m'
    exact witnessE2EPipeline.posteriorAt_le_evalDeterministic Real.tanh 1 noise m i m'
  · intro i
    exact le_antisymm
      (witnessE2EPipeline.posteriorAt_le_evalDeterministic Real.tanh 1 noise m i _)
      (mapSemanticDecodePMF_spec (witnessE2EPipeline.posteriorAt Real.tanh 1 noise m i) _)

/-- Concrete non-degenerate $2$-layer `AutoregressiveSemanticInterpreter` witness (`Mr = Fin 3`,
`N = 3`, `dModel = 4`, `h = 2` heads of dimension `dHead = 2`, `dFF = 8`, `dimSem = 4`), verifying
injective target embeddings, exact causal prefix invariance of step-`0` and step-`1` Softmax
posteriors, and `ContDiff ℝ ∞` smoothness of step-wise logits. -/
theorem exists_nondegenerate_ar_interpreter_witness :
    ∃ (I : AutoregressiveSemanticInterpreter (Fin 3) 4 4 2 2 2 8 3)
      (Z' : Fin 3 → Fin 4 → ℝ) (Y₁ Y₂ : Fin 3 → Fin 3),
      I.layers.length = 2 ∧
      Function.Injective I.outEmbed ∧
      (∀ j : Fin 3, j.val ≤ (1 : Fin 3).val → Y₁ j = Y₂ j) ∧
      Y₁ 2 ≠ Y₂ 2 ∧
      I.posterior Real.tanh 1 Z' Y₁ 0 = I.posterior Real.tanh 1 Z' Y₂ 0 ∧
      I.posterior Real.tanh 1 Z' Y₁ 1 = I.posterior Real.tanh 1 Z' Y₂ 1 ∧
      (∀ i : Fin 3, ContDiff ℝ ⊤ (fun Z : Fin 3 → Fin 4 → ℝ ↦
        I.logits Real.tanh 1 Z Y₁ i)) := by
  let Z' : Fin 3 → Fin 4 → ℝ := fun i a ↦ if i.val = a.val then 1 else 0
  let Y₁ : Fin 3 → Fin 3 := ![0, 1, 0]
  let Y₂ : Fin 3 → Fin 3 := ![0, 1, 2]
  have hprefix : ∀ j : Fin 3, j.val ≤ (1 : Fin 3).val → Y₁ j = Y₂ j := by
    intro j hj
    fin_cases j <;> simp [Y₁, Y₂] at hj ⊢
  refine ⟨witnessARInterpreter, Z', Y₁, Y₂, rfl, injective_oneHotFin, hprefix,
    by decide, ?_, ?_, ?_⟩
  · refine witnessARInterpreter.posterior_causal_congr Real.tanh 1 Z' fun j hj ↦ ?_
    exact hprefix j (hj.trans (by decide))
  · exact witnessARInterpreter.posterior_causal_congr Real.tanh 1 Z' hprefix
  · intro i
    exact witnessARInterpreter.contDiff_logits (NeuralNetwork.contDiff_tanh (k := ⊤))
      zero_lt_one (by decide) Y₁ i

end TransformerSystemWitnesses

/-! ### 2. Adaptive Symbol Allocation, BLEU-4 & Trade-Off Witness -/

section AdaptiveAllocationWitness

private lemma adaptiveSymbolCount_eq_of_bounds {nMin nMax N k : ℕ} {p_i : ℝ}
    (hk_min : nMin ≤ k) (hk_max : k ≤ nMax)
    (hlo : (k : ℝ) ≤ (nMax : ℝ) * (N : ℝ) * p_i + 1 / 2)
    (hhi : (nMax : ℝ) * (N : ℝ) * p_i + 1 / 2 < (k : ℝ) + 1) :
    adaptiveSymbolCount nMin nMax N p_i = k := by
  have hfloor : ⌊(nMax : ℝ) * (N : ℝ) * p_i + 1 / 2⌋₊ = k :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hlo)).mpr ⟨hlo, hhi⟩
  rw [adaptiveSymbolCount_def, hfloor, max_eq_right hk_min, min_eq_left hk_max]

private lemma adaptiveSymbolCount_eq_max_of_ge {nMin nMax N : ℕ} {p_i : ℝ}
    (hMinMax : nMin ≤ nMax) (hge : (nMax : ℝ) ≤ (nMax : ℝ) * (N : ℝ) * p_i + 1 / 2) :
    adaptiveSymbolCount nMin nMax N p_i = nMax := by
  have hfloor : nMax ≤ ⌊(nMax : ℝ) * (N : ℝ) * p_i + 1 / 2⌋₊ :=
    (Nat.le_floor_iff ((Nat.cast_nonneg nMax).trans hge)).mpr hge
  rw [adaptiveSymbolCount_def, max_eq_right (hMinMax.trans hfloor), min_eq_right hfloor]

/-- Concrete character-length adaptive symbol allocation, BLEU-$4$ evaluation, and
accuracy–complexity trade-off ($\tau$) dominance witness on `Fin 3` with word lengths `![1, 2, 4]`,
sentence `m = ![0, 1, 2]`, `nMin = 1`, and `nMax = 4`, proving exact character weights
`1/7, 2/7, 4/7`, distinct symbol allocations `2, 3, 4` with average `3 < 4`, unit self-BLEU and
zero distortion, and strict $\tau$-dominance over fixed `nMax = 4` encoding. -/
theorem exists_adaptive_symbol_allocation_bleu_witness :
    let charLen : Fin 3 → ℕ := ![1, 2, 4]
    let m : Fin 3 → Fin 3 := ![0, 1, 2]
    let s₄ : List (Fin 3) := List.ofFn m ++ [0]
    charWeight charLen m 0 = 1 / 7 ∧
      charWeight charLen m 1 = 2 / 7 ∧
      charWeight charLen m 2 = 4 / 7 ∧
      wordAdaptiveSymbols 1 4 charLen m 0 = 2 ∧
      wordAdaptiveSymbols 1 4 charLen m 1 = 3 ∧
      wordAdaptiveSymbols 1 4 charLen m 2 = 4 ∧
      avgAdaptiveSymbols 1 4 charLen m = 3 ∧
      avgAdaptiveSymbols 1 4 charLen m < 4 ∧
      bleuScore 3 (List.ofFn m) (List.ofFn m) = 1 ∧
      bleuDistortion 3 (List.ofFn m) (List.ofFn m) = 0 ∧
      bleuFourScore s₄ s₄ = 1 ∧
      bleuDistortion 4 s₄ s₄ = 0 ∧
      accuracyComplexityTradeoff (4 : ℝ) (bleuDistortion 4 s₄ s₄) <
        accuracyComplexityTradeoff (avgAdaptiveSymbols 1 4 charLen m) (bleuDistortion 4 s₄ s₄) := by
  let charLen : Fin 3 → ℕ := ![1, 2, 4]
  let m : Fin 3 → Fin 3 := ![0, 1, 2]
  let s₄ : List (Fin 3) := List.ofFn m ++ [0]
  have htot : totalCharLen charLen m = 7 := by
    rw [totalCharLen_def, Fin.sum_univ_three]
    rfl
  have hw0 : charWeight charLen m 0 = 1 / 7 := by
    rw [charWeight_def, htot]; norm_num [charLen, m]
  have hw1 : charWeight charLen m 1 = 2 / 7 := by
    rw [charWeight_def, htot]; norm_num [charLen, m]
  have hw2 : charWeight charLen m 2 = 4 / 7 := by
    rw [charWeight_def, htot]; norm_num [charLen, m]
  have hn0 : wordAdaptiveSymbols 1 4 charLen m 0 = 2 := by
    rw [wordAdaptiveSymbols_def]
    exact adaptiveSymbolCount_eq_of_bounds (by norm_num) (by norm_num)
      (by rw [hw0]; norm_num) (by rw [hw0]; norm_num)
  have hn1 : wordAdaptiveSymbols 1 4 charLen m 1 = 3 := by
    rw [wordAdaptiveSymbols_def]
    exact adaptiveSymbolCount_eq_of_bounds (by norm_num) (by norm_num)
      (by rw [hw1]; norm_num) (by rw [hw1]; norm_num)
  have hn2 : wordAdaptiveSymbols 1 4 charLen m 2 = 4 := by
    rw [wordAdaptiveSymbols_def]
    exact adaptiveSymbolCount_eq_max_of_ge (by norm_num) (by rw [hw2]; norm_num)
  have havg : avgAdaptiveSymbols 1 4 charLen m = 3 := by
    rw [avgAdaptiveSymbols_def, Fin.sum_univ_three, hn0, hn1, hn2]
    norm_num
  have havg_lt : avgAdaptiveSymbols 1 4 charLen m < 4 := by
    rw [havg]; norm_num
  have hbleu3 : bleuScore 3 (List.ofFn m) (List.ofFn m) = 1 :=
    bleuScore_self (by norm_num) (by simp)
  have hdist3 : bleuDistortion 3 (List.ofFn m) (List.ofFn m) = 0 :=
    bleuDistortion_self (by norm_num) (by simp)
  have hbleu4 : bleuFourScore s₄ s₄ = 1 := by
    rw [bleuFourScore_def]
    exact bleuScore_self (by norm_num) (by simp [s₄])
  have hdist4 : bleuDistortion 4 s₄ s₄ = 0 :=
    bleuDistortion_self (by norm_num) (by simp [s₄])
  have htau : accuracyComplexityTradeoff (4 : ℝ) (bleuDistortion 4 s₄ s₄) <
      accuracyComplexityTradeoff (avgAdaptiveSymbols 1 4 charLen m) (bleuDistortion 4 s₄ s₄) := by
    rw [hdist4]
    exact accuracyComplexityTradeoff_lt_of_fewer_symbols
      (by rw [havg]; norm_num) havg_lt le_rfl zero_lt_one
  exact ⟨hw0, hw1, hw2, hn0, hn1, hn2, havg, havg_lt, hbleu3, hdist3, hbleu4, hdist4, htau⟩

end AdaptiveAllocationWitness

/-! ### 3. Cross-Language Mismatch, Semantic Compression & Rate-Capacity Witness -/

section CrossLanguageRateWitness

private lemma ofReal_add₃ {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a + b + c = 1) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal c = 1 := by
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc, habc,
    ENNReal.ofReal_one]

/-- Full-support ternary symmetric discrete channel on `Fin 3` retaining each symbol with
probability `2 / 3` and transitioning to each of the two other symbols with probability `1 / 6`. -/
def ternarySymmetricChannel : DiscreteChannel (Fin 3) (Fin 3) :=
  fun x ↦ PMF.ofFintype
    (fun y : Fin 3 ↦ ENNReal.ofReal (if y = x then 2 / 3 else 1 / 6))
    (by
      rw [Fin.sum_univ_three]
      fin_cases x <;> norm_num <;>
        exact ofReal_add₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num))

@[simp, grind =]
lemma ternarySymmetricChannel_apply (x y : Fin 3) :
    ternarySymmetricChannel x y = ENNReal.ofReal (if y = x then 2 / 3 else 1 / 6) := rfl

private lemma toReal_ternarySymmetricChannel_apply (x y : Fin 3) :
    (ternarySymmetricChannel x y).toReal = if y = x then 2 / 3 else 1 / 6 := by
  rw [ternarySymmetricChannel_apply, ENNReal.toReal_ofReal]
  split_ifs <;> norm_num

private lemma toReal_encoderSymbolPMF_witness_apply (y : Fin 3) :
    (encoderSymbolPMF (PMF.uniformFintype (Fin 4)) (![0, 1, 2, 2] : Fin 4 → Fin 3) y).toReal =
      if y = 2 then 1 / 2 else 1 / 4 := by
  rw [toReal_encoderSymbolPMF_apply, Fin.sum_univ_four]
  have hquarter : (PMF.uniformFintype (Fin 4) 0).toReal = 1 / 4 := by
    simp [PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hunif : ∀ m : Fin 4, (PMF.uniformFintype (Fin 4) m).toReal = 1 / 4 := fun m ↦ by
    simp [PMF.uniformFintype_apply]
  simp_rw [hunif]
  fin_cases y <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] <;>
    norm_num

private lemma channelMutualInfo_witness_pos :
    0 < channelMutualInfo
      (encoderSymbolPMF (PMF.uniformFintype (Fin 4)) (![0, 1, 2, 2] : Fin 4 → Fin 3))
      ternarySymmetricChannel := by
  let pX : PMF (Fin 3) :=
    encoderSymbolPMF (PMF.uniformFintype (Fin 4)) (![0, 1, 2, 2] : Fin 4 → Fin 3)
  refine lt_of_le_of_ne (channelMutualInfo_nonneg pX ternarySymmetricChannel) ?_
  intro hzero
  have hnat0 : channelMutualInfoNat pX ternarySymmetricChannel = 0 := by
    rw [channelMutualInfoNat_eq_channelMutualInfo_mul_log, ← hzero, zero_mul]
  rw [channelMutualInfoNat_def] at hnat0
  have hmi0 : mutualInfo (channelJointPMF pX ternarySymmetricChannel).toMeasure = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).1 hnat0).resolve_right (mutualInfo_ne_top_of_fintype _)
  have hprod := mutualInfo_eq_zero_iff.1 hmi0
  have h00 := congrArg (fun μ ↦ μ ({(0, 0)} : Set (Fin 3 × Fin 3))) hprod
  have hlhs : (channelJointPMF pX ternarySymmetricChannel).toMeasure {(0, 0)} =
      pX 0 * ternarySymmetricChannel 0 0 := by
    rw [PMF.toMeasure_apply_singleton _ (0, 0) (measurableSet_singleton _),
      channelJointPMF_apply]
  have hfst : (channelJointPMF pX ternarySymmetricChannel).toMeasure.fst = pX.toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
  have hsnd : (channelJointPMF pX ternarySymmetricChannel).toMeasure.snd =
      (channelOutputPMF pX ternarySymmetricChannel).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]
  have hrhs : ((channelJointPMF pX ternarySymmetricChannel).toMeasure.fst.prod
      (channelJointPMF pX ternarySymmetricChannel).toMeasure.snd) {(0, 0)} =
      pX 0 * channelOutputPMF pX ternarySymmetricChannel 0 := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hfst, hsnd,
      pX.toMeasure_apply_singleton 0 (measurableSet_singleton 0),
      (channelOutputPMF pX ternarySymmetricChannel).toMeasure_apply_singleton 0
        (measurableSet_singleton 0)]
  rw [hlhs, hrhs] at h00
  have htr := congrArg ENNReal.toReal h00
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_channelOutputPMF_apply,
    Fin.sum_univ_three] at htr
  have hp0 : (pX 0).toReal = 1 / 4 := by
    simpa [pX] using toReal_encoderSymbolPMF_witness_apply 0
  have hp1 : (pX 1).toReal = 1 / 4 := by
    simpa [pX] using toReal_encoderSymbolPMF_witness_apply 1
  have hp2 : (pX 2).toReal = 1 / 2 := by
    simpa [pX] using toReal_encoderSymbolPMF_witness_apply 2
  rw [hp0, hp1, hp2,
    toReal_ternarySymmetricChannel_apply 0 0,
    toReal_ternarySymmetricChannel_apply 1 0,
    toReal_ternarySymmetricChannel_apply 2 0] at htr
  norm_num at htr

/-- Concrete cross-language mismatch, semantic compression, Data Processing, and rate-capacity
witness (`Mt = Fin 4` French vocabulary mapped via `![0, 1, 2, 2]` into `Mr = Fin 3` English
vocabulary under uniform source `PMF.uniformFintype (Fin 4)` and `ternarySymmetricChannel`),
simultaneously establishing zero semantic redundancy, strictly positive semantic ambiguity, strict
entropy compression, a `1 / 4` Bayes $0$-$1$ error lower bound for every decoder `Fin 3 → Fin 3`
and `Fin 3 → Fin 4`, Data Processing inequalities, and strictly positive average transmission rate
bounded above by Shannon capacity. -/
theorem exists_cross_language_mismatch_rate_capacity_witness :
    let pM : PMF (Fin 4) := PMF.uniformFintype (Fin 4)
    let f : Fin 4 → Fin 3 := ![0, 1, 2, 2]
    let refTrans : Fin 4 → Fin 3 := ![0, 1, 1, 2]
    let Wenc : DiscreteChannel (Fin 4) (Fin 3) := fun m ↦ PMF.pure (f m)
    let Wch : DiscreteChannel (Fin 3) (Fin 3) := ternarySymmetricChannel
    (∀ x y : Fin 3, y ∈ (Wch x).support) ∧
      semanticRedundancy pM Wenc = 0 ∧
      0 < semanticAmbiguity pM Wenc ∧
      0 < condEntropyReal (channelJointPMF pM Wenc).toMeasure ∧
      pmfShannonEntropyReal (encoderSymbolPMF pM f) < pmfShannonEntropyReal pM ∧
      (∀ g : Fin 3 → Fin 3,
        (1 / 4 : ℝ) ≤ ∑ m : Fin 4, (pM m).toReal * (if g (f m) ≠ refTrans m then 1 else 0)) ∧
      (∀ g : Fin 3 → Fin 4,
        (1 / 4 : ℝ) ≤ ∑ m : Fin 4, (pM m).toReal * (if g (f m) ≠ m then 1 else 0)) ∧
      channelMutualInfoNat pM (fun m ↦ (Wenc m).bind Wch) ≤
        channelMutualInfoNat (encoderSymbolPMF pM f) Wch ∧
      channelMutualInfoNat pM (fun m ↦ (Wenc m).bind Wch) ≤ encoderMutualInfo pM Wenc ∧
      channelMutualInfoNat (encoderSymbolPMF pM f) Wch ≤ encoderMutualInfo pM Wenc ∧
      0 < avgTransmissionRate (channelMutualInfo (encoderSymbolPMF pM f) Wch) 1 ∧
      avgTransmissionRate (channelMutualInfo (encoderSymbolPMF pM f) Wch) 1 ≤
        avgTransmissionRate (infoCapacity Wch) 1 := by
  let pM : PMF (Fin 4) := PMF.uniformFintype (Fin 4)
  let f : Fin 4 → Fin 3 := ![0, 1, 2, 2]
  let refTrans : Fin 4 → Fin 3 := ![0, 1, 1, 2]
  let Wenc : DiscreteChannel (Fin 4) (Fin 3) := fun m ↦ PMF.pure (f m)
  let Wch : DiscreteChannel (Fin 3) (Fin 3) := ternarySymmetricChannel
  have hm2 : (2 : Fin 4) ∈ pM.support := by simp [pM]
  have hm3 : (3 : Fin 4) ∈ pM.support := by simp [pM]
  have hcol : f 2 = f 3 := by decide
  have hamb : 0 < semanticAmbiguity pM Wenc :=
    semanticAmbiguity_pos_of_collision pM f (by decide) hm2 hm3 hcol
  have hmin : min (pM 2).toReal (pM 3).toReal = 1 / 4 := by
    simp [pM, PMF.uniformFintype_apply, ENNReal.toReal_inv]
  refine ⟨?_,
    semanticRedundancy_det_eq_zero pM f,
    hamb,
    condEntropyReal_channelJointPMF_pure_pos (by decide) hm2 hm3 rfl hcol.symm,
    ?_,
    fun g ↦ hmin ▸ (cross_vocab_bayes_error_lower_bound (by decide) hm2 hm3 rfl hcol.symm g).2,
    fun g ↦ hmin ▸ (bayes_error_lower_bound_of_collision (by decide) hm2 hm3 rfl hcol.symm g).2,
    ?_,
    endToEnd_mutualInfo_le_encoderMutualInfo pM Wenc Wch,
    channelMutualInfoNat_le_encoderMutualInfo_det pM f Wch,
    ?_,
    avgTransmissionRate_le_capacity (encoderSymbolPMF pM f) Wch zero_lt_one⟩
  · intro x y
    rw [PMF.mem_support_iff, ternarySymmetricChannel_apply]
    split_ifs <;> simp
  · linarith [semanticAmbiguity_det_eq_sub pM f]
  · have h := endToEnd_mutualInfo_le_channelMutualInfo pM Wenc Wch
    rwa [stochasticSymbolPMF_pure_eq] at h
  · rw [avgTransmissionRate_def, div_one]
    exact channelMutualInfo_witness_pos

end CrossLanguageRateWitness

end Papers.arxiv_2110_08049

end
