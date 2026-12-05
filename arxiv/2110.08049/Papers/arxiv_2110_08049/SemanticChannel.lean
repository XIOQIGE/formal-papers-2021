module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed Sana and Emilio Calvanese Strinati, "Learning Semantics: An Opportunity for Effective 6G
Communications", arXiv:2110.08049 (v1), https://arxiv.org/abs/2110.08049. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Semantic Source, Channel Coding, Decoder, and Performance Metrics

Formalization of the information-theoretic semantic communication system model and end-to-end
performance measures from Mohamed Sana and Emilio Calvanese Strinati, *Learning Semantics: An
Opportunity for Effective 6G Communications* (`main.tex`,
`arXiv:2110.08049v1`, Sections II.A–II.C and III.B), proved under standard Lean axioms.

## Main declarations (in `namespace Papers.arxiv_2110_08049`)

- **Semantic encoder symbol distributions (`Section II.A`)**: `encoderSymbolPMF`,
  `encoderSymbolPMF_apply`, `encoderSymbolPMF_apply_fintype`, `encoderSymbolPMF_eq_bind_pure`,
  `encoderSymbolMeasure`, `encoderSymbolMeasure_eq_bind_dirac`,
  `encoderSymbolMeasure_apply_eq_lintegral`, `stochasticSymbolPMF`, `stochasticSymbolPMF_pure_eq`.
- **Semantic redundancy, semantic ambiguity, and complexity (`Section II.A`)**:
  `encoderJointMeasure`, `detEncoderJointMeasure`, `semanticRedundancy`, `semanticAmbiguity`,
  `semanticRedundancy_nonneg`, `semanticAmbiguity_nonneg`, `semanticRedundancy_det_eq_zero`,
  `semanticAmbiguity_eq_zero_of_injOn`, `semanticAmbiguity_pos_of_collision`, `encoderMutualInfo`,
  `encoderMutualInfoBits`, `encoderMutualInfo_eq_sub_semanticRedundancy`,
  `encoderMutualInfo_eq_sub_semanticAmbiguity`, `encoderMutualInfo_eq_entropy_of_redundancy_zero`,
  `encoderMutualInfo_det_eq_entropy`, `isMinOn_encoderMutualInfo_iff_isMinOn_entropy`.
- **MAP semantic decoder and Bayes optimality (`Section II.B` & `Section III.A`)**:
  `mapSemanticDecode`, `mapSemanticDecode_spec`, `mapSemanticDecode_isGreatest`,
  `mapSemanticDecodePMF`, `mapSemanticDecodePMF_spec`, `mapSemanticDecodePMF_bayes_optimal`.
- **Semantic equivalence, channel mutual information, and Data Processing (`Section II.C`)**:
  `semanticErrorProb`, `symbolErrorProb`, `semanticErrorProb_nonneg`, `semanticErrorProb_le_one`,
  `semanticErrorProb_le_symbolErrorProb`, `semanticErrorProb_lt_symbolErrorProb_of_equiv_confusion`,
  `semanticQuotient_entropy_le`, `channelMutualInfoNat`, `kernelChannelMutualInfo`,
  `channelMutualInfoNat_nonneg`, `channelMutualInfoNat_le_entropy_X`,
  `channelMutualInfoNat_le_entropy_Y`, `endToEnd_mutualInfo_le_channelMutualInfo`,
  `endToEnd_mutualInfo_le_encoderMutualInfo`,
  `channelMutualInfoNat_le_encoderMutualInfo_of_redundancy_zero`,
  `channelMutualInfoNat_le_encoderMutualInfo_det`.
- **Performance measures & non-vacuity witness (`Section III.B`)**: `avgTransmissionRate`,
  `avgTransmissionRate_nonneg`, `avgTransmissionRate_le_of_le`, `accuracyComplexityTradeoff`,
  `accuracyComplexityTradeoff_nonneg`, `accuracyComplexityTradeoff_le_inv`,
  `accuracyComplexityTradeoff_lt_of_fewer_symbols`,
  `exists_semantic_compression_and_error_gap_witness`.

## Source correspondence

All references are to `main.tex` (`arXiv:2110.08049v1`):
- Section II.A, Eq. (1) (``, lines 148–150): `encoderSymbolPMF`,
  `encoderSymbolMeasure`, `stochasticSymbolPMF`.
- Section II.A, semantic redundancy and ambiguity (lines 151–152): `semanticRedundancy`,
  `semanticAmbiguity`, `semanticRedundancy_det_eq_zero`,
  `semanticAmbiguity_eq_zero_of_injOn`, `semanticAmbiguity_pos_of_collision`.
- Section II.A, Eq. (2) (``, lines 152–154) and Lemma 1, Eq. (3) (lines 157–166):
  `encoderMutualInfo`, `encoderMutualInfo_eq_sub_semanticRedundancy`,
  `encoderMutualInfo_eq_entropy_of_redundancy_zero`, `encoderMutualInfo_det_eq_entropy`,
  `isMinOn_encoderMutualInfo_iff_isMinOn_entropy`.
- Section II.B, Eq. (4) (lines 172–174) and Section III.A, Eq. (12) (lines 280–282):
  `mapSemanticDecode`, `mapSemanticDecodePMF`, `mapSemanticDecodePMF_bayes_optimal`.
- Section II.C, semantic equivalence and Eq. (7) (``, lines 187–193):
  `semanticErrorProb`, `symbolErrorProb`, `semanticQuotient_entropy_le`,
  `channelMutualInfoNat`, `kernelChannelMutualInfo`,
  `endToEnd_mutualInfo_le_channelMutualInfo`, `endToEnd_mutualInfo_le_encoderMutualInfo`,
  `channelMutualInfoNat_le_encoderMutualInfo_det`.
- Section III.B, Eq. (13) (``, lines 295–297) and Eq. (14)
  (``, lines 302–304): `avgTransmissionRate`,
  `accuracyComplexityTradeoff`.

## Formalization Notes

- In Eq. (1) (``), the source uses Dirac notation $\delta(x - f_\theta(m))$ for
  both discrete and continuous spaces; we formalize both the discrete `PMF` pushforward
  (`encoderSymbolPMF`) and the general measurable-space `Measure` pushforward
  (`encoderSymbolMeasure`).
- In the proof of Lemma 1 (`main.tex:164`), the source writes $I_\theta(X; M) =
  H(X) - H_\theta(X \mid M)$ without the $\theta$ subscript on $H(X)$ used in `main.tex:160`;
  both denote the encoded symbol entropy.
- Section III.B (`main.tex:295-297`) labels $R$ in `(bits/s)` while Section II uses natural
  logarithms (`\log`); `channelMutualInfoNat` expresses $I_\theta(X; Y)$ in nats while
  `InformationTheory.channelMutualInfo` expresses it in bits (`encoderMutualInfoBits` divides by
  $\log 2$).
- For a general stochastic Markov chain $M \to X \to Y$, Data Processing yields $I(M; Y) \le
  I(X; Y)$ (`endToEnd_mutualInfo_le_channelMutualInfo`) and $I(M; Y) \le I(M; X)$
  (`endToEnd_mutualInfo_le_encoderMutualInfo`) unconditionally, whereas $I(X; Y) \le I(M; X)$
  (`channelMutualInfoNat_le_encoderMutualInfo_of_redundancy_zero`,
  `channelMutualInfoNat_le_encoderMutualInfo_det`) requires $H_\theta(X \mid M) = 0$ (e.g.,
  deterministic $x = f_\theta(m)$, as when $|M| = 1$ and $X$ is stochastic one has $I(M; X) = 0 <
  I(X; Y)$).
- Optimization problems in Eq. (2), Eq. (4), Eq. (7), and Eq. (12) omit tie-breaking and
  existence hypotheses; we resolve `argmax` via `Classical.choose` on finite nonempty alphabets
  (`mapSemanticDecode`) and parameter minimization via `IsMinOn`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_08049

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Semantic encoder symbol distributions -/

section EncoderDistribution

variable {M X : Type*}

/-- Pushforward symbol probability mass function $p_\theta(x) = \sum_{m : x = f(m)} p_M(m)$
induced by source `pM : PMF M` and deterministic semantic encoder `f : M → X`. -/
def encoderSymbolPMF (pM : PMF M) (f : M → X) : PMF X := pM.map f
lemma encoderSymbolPMF_def (pM : PMF M) (f : M → X) : encoderSymbolPMF pM f = pM.map f := rfl

/-- Pointwise evaluation of `encoderSymbolPMF pM f` at symbol `x` as a Kronecker-delta sum. -/
@[simp, grind =]
theorem encoderSymbolPMF_apply (pM : PMF M) (f : M → X) (x : X) :
    encoderSymbolPMF pM f x =
      ∑' m : M, @ite ℝ≥0∞ (x = f m) (Classical.propDecidable _) (pM m) 0 :=
  PMF.map_apply f pM x

/-- Finite-sum evaluation of `encoderSymbolPMF pM f` over a finite source alphabet `M`. -/
theorem encoderSymbolPMF_apply_fintype [Fintype M] (pM : PMF M) (f : M → X) (x : X) :
    encoderSymbolPMF pM f x =
      ∑ m : M, @ite ℝ≥0∞ (x = f m) (Classical.propDecidable _) (pM m) 0 := by
  rw [encoderSymbolPMF_apply, tsum_fintype]

/-- Decidable-equality finite-sum evaluation of `encoderSymbolPMF pM f`. -/
theorem encoderSymbolPMF_apply_eq_sum [Fintype M] [DecidableEq X] (pM : PMF M) (f : M → X)
    (x : X) : encoderSymbolPMF pM f x = ∑ m : M, if x = f m then pM m else 0 := by
  rw [encoderSymbolPMF_apply_fintype]
  exact Finset.sum_congr rfl fun m _ ↦ by by_cases hx : x = f m <;> simp [hx]

/-- Real-valued finite-sum evaluation of `(encoderSymbolPMF pM f x).toReal`. -/
theorem toReal_encoderSymbolPMF_apply [Fintype M] [DecidableEq X] (pM : PMF M) (f : M → X)
    (x : X) :
    (encoderSymbolPMF pM f x).toReal = ∑ m : M, if x = f m then (pM m).toReal else 0 := by
  rw [encoderSymbolPMF_apply_eq_sum,
    ENNReal.toReal_sum fun m _ ↦ by
      split_ifs <;> [exact pM.apply_ne_top m; exact ENNReal.zero_ne_top]]
  exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp

/-- Monadic bind representation `encoderSymbolPMF pM f = pM.bind (fun m ↦ PMF.pure (f m))`. -/
theorem encoderSymbolPMF_eq_bind_pure (pM : PMF M) (f : M → X) :
    encoderSymbolPMF pM f = pM.bind (fun m ↦ PMF.pure (f m)) := by
  ext x
  rw [encoderSymbolPMF_apply, PMF.bind_apply]
  exact tsum_congr fun m ↦ by by_cases hx : x = f m <;> simp [PMF.pure_apply, hx]

/-- Pushforward symbol measure $\mu_M \circ f^{-1}$ on a general measurable space `X`. -/
def encoderSymbolMeasure [MeasurableSpace M] [MeasurableSpace X] (μM : Measure M) (f : M → X) :
    Measure X := μM.map f
lemma encoderSymbolMeasure_def [MeasurableSpace M] [MeasurableSpace X] (μM : Measure M)
    (f : M → X) : encoderSymbolMeasure μM f = μM.map f := rfl

/-- Giry-monad Dirac representation `encoderSymbolMeasure μM f = μM.bind (Measure.dirac ∘ f)`. -/
theorem encoderSymbolMeasure_eq_bind_dirac [MeasurableSpace M] [MeasurableSpace X]
    (μM : Measure M) {f : M → X} (hf : Measurable f) :
    encoderSymbolMeasure μM f = μM.bind (Measure.dirac ∘ f) := by
  rw [encoderSymbolMeasure_def]; exact (Measure.bind_dirac_eq_map μM hf).symm

/-- Integral representation `(encoderSymbolMeasure μM f) A = ∫⁻ m, Measure.dirac (f m) A ∂μM`. -/
theorem encoderSymbolMeasure_apply_eq_lintegral [MeasurableSpace M] [MeasurableSpace X]
    (μM : Measure M) {f : M → X} (hf : Measurable f) {A : Set X} (hA : MeasurableSet A) :
    encoderSymbolMeasure μM f A = ∫⁻ m, Measure.dirac (f m) A ∂μM := by
  rw [encoderSymbolMeasure_eq_bind_dirac μM hf,
    Measure.bind_apply hA (Measure.measurable_dirac.comp hf).aemeasurable]; rfl

/-- Symbol probability mass function induced by `pM` and stochastic encoder `Wenc`. -/
def stochasticSymbolPMF (pM : PMF M) (Wenc : DiscreteChannel M X) : PMF X :=
  channelOutputPMF pM Wenc
lemma stochasticSymbolPMF_def (pM : PMF M) (Wenc : DiscreteChannel M X) :
    stochasticSymbolPMF pM Wenc = channelOutputPMF pM Wenc := rfl

/-- A deterministic encoder `fun m ↦ PMF.pure (f m)` induces `encoderSymbolPMF pM f`. -/
theorem stochasticSymbolPMF_pure_eq (pM : PMF M) (f : M → X) :
    stochasticSymbolPMF pM (fun m ↦ PMF.pure (f m)) = encoderSymbolPMF pM f := by
  rw [stochasticSymbolPMF_def, channelOutputPMF_def, encoderSymbolPMF_eq_bind_pure]

/-- Finite-sum evaluation of `stochasticSymbolPMF pM Wenc` over a finite source alphabet `M`. -/
theorem stochasticSymbolPMF_apply_fintype [Fintype M] (pM : PMF M) (Wenc : DiscreteChannel M X)
    (x : X) : stochasticSymbolPMF pM Wenc x = ∑ m : M, pM m * Wenc m x :=
  channelOutputPMF_apply_fintype pM Wenc x

end EncoderDistribution

/-! ### Semantic redundancy, semantic ambiguity, and encoder mutual information -/

section RedundancyAndComplexity

variable {M X : Type*}

/-- Joint message–symbol measure on `M × X` induced by source `pM` and encoder `Wenc`. -/
def encoderJointMeasure [MeasurableSpace M] [MeasurableSpace X] (pM : PMF M)
    (Wenc : DiscreteChannel M X) : Measure (M × X) := (channelJointPMF pM Wenc).toMeasure
lemma encoderJointMeasure_def [MeasurableSpace M] [MeasurableSpace X] (pM : PMF M)
    (Wenc : DiscreteChannel M X) :
    encoderJointMeasure pM Wenc = (channelJointPMF pM Wenc).toMeasure := rfl

/-- `encoderJointMeasure pM Wenc` is a probability measure on `M × X`. -/
instance instIsProbabilityMeasureEncoderJointMeasure [MeasurableSpace M] [MeasurableSpace X]
    (pM : PMF M) (Wenc : DiscreteChannel M X) :
    IsProbabilityMeasure (encoderJointMeasure pM Wenc) := by
  rw [encoderJointMeasure_def]; infer_instance

/-- Joint message–symbol measure on `M × X` for a deterministic semantic encoder `f : M → X`. -/
def detEncoderJointMeasure [MeasurableSpace M] [MeasurableSpace X] (pM : PMF M) (f : M → X) :
    Measure (M × X) := encoderJointMeasure pM (fun m ↦ PMF.pure (f m))
lemma detEncoderJointMeasure_def [MeasurableSpace M] [MeasurableSpace X] (pM : PMF M)
    (f : M → X) :
    detEncoderJointMeasure pM f = encoderJointMeasure pM (fun m ↦ PMF.pure (f m)) := rfl

private lemma fst_encoderJointMeasure [MeasurableSpace M] [MeasurableSpace X] (pM : PMF M)
    (Wenc : DiscreteChannel M X) : (encoderJointMeasure pM Wenc).fst = pM.toMeasure := by
  rw [encoderJointMeasure_def, Measure.fst, PMF.toMeasure_map _ _ measurable_fst,
    map_fst_channelJointPMF]

private lemma snd_encoderJointMeasure [MeasurableSpace M] [MeasurableSpace X] (pM : PMF M)
    (Wenc : DiscreteChannel M X) :
    (encoderJointMeasure pM Wenc).snd = (stochasticSymbolPMF pM Wenc).toMeasure := by
  rw [encoderJointMeasure_def, stochasticSymbolPMF_def, Measure.snd,
    PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]

/-- Semantic redundancy $H_\theta(X \mid M)$ of `Wenc` under `pM`. -/
def semanticRedundancy [Fintype M] [Fintype X] [MeasurableSpace M] [MeasurableSpace X]
    (pM : PMF M) (Wenc : DiscreteChannel M X) : ℝ :=
  condEntropyReal ((encoderJointMeasure pM Wenc).map Prod.swap)
lemma semanticRedundancy_def [Fintype M] [Fintype X] [MeasurableSpace M] [MeasurableSpace X]
    (pM : PMF M) (Wenc : DiscreteChannel M X) :
    semanticRedundancy pM Wenc = condEntropyReal ((encoderJointMeasure pM Wenc).map Prod.swap) :=
  rfl

/-- Semantic ambiguity $H_\theta(M \mid X)$ of `Wenc` under `pM`. -/
def semanticAmbiguity [Fintype M] [Fintype X] [MeasurableSpace M] [MeasurableSpace X]
    (pM : PMF M) (Wenc : DiscreteChannel M X) : ℝ :=
  condEntropyReal (encoderJointMeasure pM Wenc)
lemma semanticAmbiguity_def [Fintype M] [Fintype X] [MeasurableSpace M] [MeasurableSpace X]
    (pM : PMF M) (Wenc : DiscreteChannel M X) :
    semanticAmbiguity pM Wenc = condEntropyReal (encoderJointMeasure pM Wenc) := rfl

/-- Semantic redundancy $H_\theta(X \mid M)$ is nonnegative. -/
theorem semanticRedundancy_nonneg [Fintype M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (Wenc : DiscreteChannel M X) : 0 ≤ semanticRedundancy pM Wenc := by
  rw [semanticRedundancy_def]; exact condEntropyReal_nonneg _

/-- Semantic ambiguity $H_\theta(M \mid X)$ is nonnegative. -/
theorem semanticAmbiguity_nonneg [Fintype M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (Wenc : DiscreteChannel M X) : 0 ≤ semanticAmbiguity pM Wenc := by
  rw [semanticAmbiguity_def]; exact condEntropyReal_nonneg _

/-- Any deterministic semantic encoder $x = f(m)$ has zero semantic redundancy
$H_\theta(X \mid M) = 0$. -/
theorem semanticRedundancy_det_eq_zero [Fintype M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (f : M → X) : semanticRedundancy pM (fun m ↦ PMF.pure (f m)) = 0 := by
  classical
  rw [semanticRedundancy_def, condEntropyReal_eq_zero_iff]
  intro m _
  refine ⟨f m, ?_⟩
  rw [Measure.snd_map_swap, fst_encoderJointMeasure,
    Measure.map_apply measurable_swap (measurableSet_singleton (f m, m)),
    show Prod.swap ⁻¹' ({(f m, m)} : Set (X × M)) = {(m, f m)} by ext ⟨a, b⟩; simp [and_comm],
    encoderJointMeasure_def,
    (channelJointPMF pM (fun m ↦ PMF.pure (f m))).toMeasure_apply_singleton _
      (measurableSet_singleton _),
    pM.toMeasure_apply_singleton m (measurableSet_singleton m),
    channelJointPMF_apply, PMF.pure_apply_self, mul_one]

/-- Encoder mutual information complexity $I_\theta(X; M)$ in natural units (nats). -/
def encoderMutualInfo [MeasurableSpace M] [MeasurableSpace X] (pM : PMF M)
    (Wenc : DiscreteChannel M X) : ℝ := (mutualInfo (encoderJointMeasure pM Wenc)).toReal
lemma encoderMutualInfo_def [MeasurableSpace M] [MeasurableSpace X] (pM : PMF M)
    (Wenc : DiscreteChannel M X) :
    encoderMutualInfo pM Wenc = (mutualInfo (encoderJointMeasure pM Wenc)).toReal := rfl

/-- Encoder mutual information complexity $I_\theta(X; M)$ in bits (base-$2$ logarithms). -/
def encoderMutualInfoBits [MeasurableSpace M] [MeasurableSpace X] (pM : PMF M)
    (Wenc : DiscreteChannel M X) : ℝ := encoderMutualInfo pM Wenc / Real.log 2
lemma encoderMutualInfoBits_def [MeasurableSpace M] [MeasurableSpace X] (pM : PMF M)
    (Wenc : DiscreteChannel M X) :
    encoderMutualInfoBits pM Wenc = encoderMutualInfo pM Wenc / Real.log 2 := rfl

/-- On finite measurable singleton alphabets, `encoderMutualInfoBits` coincides with
`InformationTheory.channelMutualInfo`. -/
theorem encoderMutualInfoBits_eq_channelMutualInfo [Fintype M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (Wenc : DiscreteChannel M X) :
    encoderMutualInfoBits pM Wenc = channelMutualInfo pM Wenc := by
  rw [encoderMutualInfoBits_def, encoderMutualInfo_def, encoderJointMeasure_def,
    toReal_mutualInfo_channelJointPMF]

/-- Encoder mutual information complexity $I_\theta(X; M)$ is nonnegative. -/
theorem encoderMutualInfo_nonneg [MeasurableSpace M] [MeasurableSpace X] (pM : PMF M)
    (Wenc : DiscreteChannel M X) : 0 ≤ encoderMutualInfo pM Wenc := by
  rw [encoderMutualInfo_def]; exact ENNReal.toReal_nonneg

/-- Chain-rule decomposition $I_\theta(X; M) = H_\theta(X) - H_\theta(X \mid M)$. -/
theorem encoderMutualInfo_eq_sub_semanticRedundancy [Fintype M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (Wenc : DiscreteChannel M X) :
    encoderMutualInfo pM Wenc =
      pmfShannonEntropyReal (stochasticSymbolPMF pM Wenc) - semanticRedundancy pM Wenc := by
  rw [encoderMutualInfo_def, semanticRedundancy_def,
    toReal_mutualInfo_eq (encoderJointMeasure pM Wenc),
    shannonEntropyReal_eq_fst_add_condEntropyReal_swap (encoderJointMeasure pM Wenc),
    snd_encoderJointMeasure, shannonEntropyReal_toMeasure]; ring

/-- Chain-rule decomposition $I_\theta(X; M) = H(M) - H_\theta(M \mid X)$. -/
theorem encoderMutualInfo_eq_sub_semanticAmbiguity [Fintype M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (Wenc : DiscreteChannel M X) :
    encoderMutualInfo pM Wenc = pmfShannonEntropyReal pM - semanticAmbiguity pM Wenc := by
  rw [encoderMutualInfo_def, semanticAmbiguity_def,
    toReal_mutualInfo_eq (encoderJointMeasure pM Wenc),
    shannonEntropyReal_eq_snd_add_condEntropyReal (encoderJointMeasure pM Wenc),
    fst_encoderJointMeasure, shannonEntropyReal_toMeasure]; ring

/-- For a deterministic encoder $x = f(m)$, semantic ambiguity equals $H(M) - H_\theta(X)$. -/
theorem semanticAmbiguity_det_eq_sub [Fintype M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (f : M → X) :
    semanticAmbiguity pM (fun m ↦ PMF.pure (f m)) =
      pmfShannonEntropyReal pM - pmfShannonEntropyReal (encoderSymbolPMF pM f) := by
  have h1 := encoderMutualInfo_eq_sub_semanticRedundancy pM (fun m ↦ PMF.pure (f m))
  have h2 := encoderMutualInfo_eq_sub_semanticAmbiguity pM (fun m ↦ PMF.pure (f m))
  rw [semanticRedundancy_det_eq_zero, stochasticSymbolPMF_pure_eq, sub_zero] at h1
  linarith

/-- For a deterministic encoder $x = f(m)$, semantic ambiguity $H_\theta(M \mid X)$ vanishes iff
`f` is injective on `pM.support`. -/
theorem semanticAmbiguity_det_eq_zero_iff [Fintype M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (f : M → X) :
    semanticAmbiguity pM (fun m ↦ PMF.pure (f m)) = 0 ↔ Set.InjOn f pM.support := by
  rw [semanticAmbiguity_det_eq_sub, sub_eq_zero, eq_comm, encoderSymbolPMF_def,
    pmfShannonEntropyReal_map_eq_iff]

/-- If `f` is injective on `pM.support`, its semantic ambiguity $H_\theta(M \mid X)$ vanishes. -/
theorem semanticAmbiguity_eq_zero_of_injOn [Fintype M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (f : M → X) (hinj : Set.InjOn f pM.support) :
    semanticAmbiguity pM (fun m ↦ PMF.pure (f m)) = 0 :=
  (semanticAmbiguity_det_eq_zero_iff pM f).2 hinj

/-- If two distinct supported messages `m₁ ≠ m₂` collide (`f m₁ = f m₂`), semantic ambiguity is
strictly positive: $H_\theta(M \mid X) > 0$. -/
theorem semanticAmbiguity_pos_of_collision [Fintype M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (f : M → X) {m₁ m₂ : M} (hne : m₁ ≠ m₂) (hm₁ : m₁ ∈ pM.support)
    (hm₂ : m₂ ∈ pM.support) (hcol : f m₁ = f m₂) :
    0 < semanticAmbiguity pM (fun m ↦ PMF.pure (f m)) :=
  lt_of_le_of_ne (semanticAmbiguity_nonneg pM _)
    (Ne.symm fun h0 ↦ hne ((semanticAmbiguity_det_eq_zero_iff pM f).1 h0 hm₁ hm₂ hcol))

/-- When semantic redundancy vanishes ($H_\theta(X \mid M) = 0$), encoder mutual information
complexity equals symbol entropy: $I_\theta(X; M) = H_\theta(X)$. -/
theorem encoderMutualInfo_eq_entropy_of_redundancy_zero [Fintype M] [Fintype X]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] (pM : PMF M) (Wenc : DiscreteChannel M X)
    (hred : semanticRedundancy pM Wenc = 0) :
    encoderMutualInfo pM Wenc = pmfShannonEntropyReal (stochasticSymbolPMF pM Wenc) := by
  rw [encoderMutualInfo_eq_sub_semanticRedundancy, hred, sub_zero]

/-- For any deterministic semantic encoder $x = f(m)$, $I_\theta(X; M) = H_\theta(X)$. -/
theorem encoderMutualInfo_det_eq_entropy [Finite M] [Fintype X] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF M) (f : M → X) :
    encoderMutualInfo pM (fun m ↦ PMF.pure (f m)) =
      pmfShannonEntropyReal (encoderSymbolPMF pM f) := by
  let _ : Fintype M := Fintype.ofFinite M
  rw [encoderMutualInfo_eq_entropy_of_redundancy_zero pM _ (semanticRedundancy_det_eq_zero pM f),
    stochasticSymbolPMF_pure_eq]

/-- Equivalence of complexity minimization and symbol-entropy minimization for deterministic
semantic encoders: $\theta_0$ minimizes $I_\theta(X; M)$ on $S$ iff $\theta_0$ minimizes
$H_\theta(X)$ on $S$. -/
theorem isMinOn_encoderMutualInfo_iff_isMinOn_entropy {Θ : Type*} [Finite M] [Fintype X]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] (pM : PMF M) (f : Θ → M → X) (S : Set Θ) (θ₀ : Θ) :
    IsMinOn (fun θ ↦ encoderMutualInfo pM (fun m ↦ PMF.pure (f θ m))) S θ₀ ↔
      IsMinOn (fun θ ↦ pmfShannonEntropyReal (encoderSymbolPMF pM (f θ))) S θ₀ := by
  simp_rw [isMinOn_iff, encoderMutualInfo_det_eq_entropy]

end RedundancyAndComplexity

/-! ### MAP semantic decoder and Bayes optimality -/

section MapDecoder

variable {Mr Y : Type*}

/-- Maximum a posteriori (MAP) semantic decoder selecting a message in `Mr` maximizing `q`. -/
def mapSemanticDecode [Fintype Mr] [Nonempty Mr] (q : Mr → ℝ) : Mr :=
  Classical.choose (Finset.exists_max_image Finset.univ q Finset.univ_nonempty)

lemma mapSemanticDecode_def [Fintype Mr] [Nonempty Mr] (q : Mr → ℝ) :
    mapSemanticDecode q =
      Classical.choose (Finset.exists_max_image Finset.univ q Finset.univ_nonempty) := rfl

/-- Maximality specification of `mapSemanticDecode q`: `q m' ≤ q (mapSemanticDecode q)`. -/
theorem mapSemanticDecode_spec [Fintype Mr] [Nonempty Mr] (q : Mr → ℝ) (m' : Mr) :
    q m' ≤ q (mapSemanticDecode q) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ q Finset.univ_nonempty)).2
    m' (Finset.mem_univ m')

/-- `q (mapSemanticDecode q)` is the greatest element of `Set.range q`. -/
theorem mapSemanticDecode_isGreatest [Fintype Mr] [Nonempty Mr] (q : Mr → ℝ) :
    IsGreatest (Set.range q) (q (mapSemanticDecode q)) :=
  ⟨⟨mapSemanticDecode q, rfl⟩, by rintro _ ⟨m', rfl⟩; exact mapSemanticDecode_spec q m'⟩

/-- MAP semantic decoder specialized to a posterior probability mass function `q : PMF Mr`. -/
def mapSemanticDecodePMF [Fintype Mr] [Nonempty Mr] (q : PMF Mr) : Mr :=
  mapSemanticDecode (fun m ↦ (q m).toReal)
lemma mapSemanticDecodePMF_def [Fintype Mr] [Nonempty Mr] (q : PMF Mr) :
    mapSemanticDecodePMF q = mapSemanticDecode (fun m ↦ (q m).toReal) := rfl

/-- Posterior maximality of `mapSemanticDecodePMF q`: `q m' ≤ q (mapSemanticDecodePMF q)`. -/
theorem mapSemanticDecodePMF_spec [Fintype Mr] [Nonempty Mr] (q : PMF Mr) (m' : Mr) :
    q m' ≤ q (mapSemanticDecodePMF q) :=
  (ENNReal.toReal_le_toReal (q.apply_ne_top m') (q.apply_ne_top _)).1
    (mapSemanticDecode_spec (fun m ↦ (q m).toReal) m')

private lemma expected_correct_eq_sum_post [Fintype Mr] [DecidableEq Mr] [Fintype Y]
    (pM : PMF Mr) (W : DiscreteChannel Mr Y) (post : Y → PMF Mr)
    (hbayes : ∀ (m : Mr) (y : Y), pM m * W m y = channelOutputPMF pM W y * post y m)
    (δ : Y → Mr) :
    (∑ m : Mr, (pM m).toReal * ∑ y : Y, (W m y).toReal * (if δ y = m then 1 else 0)) =
      ∑ y : Y, (channelOutputPMF pM W y).toReal * (post y (δ y)).toReal := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single (δ y)]
  · simp only [↓reduceIte, mul_one, ← ENNReal.toReal_mul, hbayes]
  · intro m _ hm; simp [hm.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ (δ y)))

private lemma expected_correct_add_error [Fintype Mr] [DecidableEq Mr] [Fintype Y]
    (pM : PMF Mr) (W : DiscreteChannel Mr Y) (δ : Y → Mr) :
    (∑ m : Mr, (pM m).toReal * ∑ y : Y, (W m y).toReal * (if δ y = m then 1 else 0)) +
      (∑ m : Mr, (pM m).toReal * ∑ y : Y, (W m y).toReal * (if δ y ≠ m then 1 else 0)) = 1 := by
  rw [← Finset.sum_add_distrib]
  have hrow : ∀ m : Mr,
      (pM m).toReal * (∑ y : Y, (W m y).toReal * (if δ y = m then 1 else 0)) +
        (pM m).toReal * (∑ y : Y, (W m y).toReal * (if δ y ≠ m then 1 else 0)) =
      (pM m).toReal := fun m ↦ by
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hinner : (∑ y : Y, ((W m y).toReal * (if δ y = m then 1 else 0) +
        (W m y).toReal * (if δ y ≠ m then 1 else 0))) = 1 := by
      rw [← (W m).sum_toReal_eq_one]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : δ y = m <;> simp [h]
    rw [hinner, mul_one]
  simp_rw [hrow, pM.sum_toReal_eq_one]

/-- **Bayes optimality of MAP semantic decoding**: given prior `pM`, forward channel `W`, and true
posterior family `post` satisfying `pM m * W m y = channelOutputPMF pM W y * post y m`, the MAP
decoder `y ↦ mapSemanticDecodePMF (post y)` maximizes expected correct-decoding probability and
minimizes $0$-$1$ symbol error probability among all deterministic decoders `δ : Y → Mr`. -/
theorem mapSemanticDecodePMF_bayes_optimal [Fintype Mr] [Nonempty Mr] [DecidableEq Mr] [Fintype Y]
    (pM : PMF Mr) (W : DiscreteChannel Mr Y) (post : Y → PMF Mr)
    (hbayes : ∀ (m : Mr) (y : Y), pM m * W m y = channelOutputPMF pM W y * post y m)
    (δ : Y → Mr) :
    (∑ m : Mr, (pM m).toReal * ∑ y : Y, (W m y).toReal * (if δ y = m then 1 else 0)) ≤
      (∑ m : Mr, (pM m).toReal *
        ∑ y : Y, (W m y).toReal * (if mapSemanticDecodePMF (post y) = m then 1 else 0)) ∧
    (∑ m : Mr, (pM m).toReal *
        ∑ y : Y, (W m y).toReal * (if mapSemanticDecodePMF (post y) ≠ m then 1 else 0)) ≤
      (∑ m : Mr, (pM m).toReal * ∑ y : Y, (W m y).toReal * (if δ y ≠ m then 1 else 0)) := by
  have hcorr :
      (∑ m : Mr, (pM m).toReal * ∑ y : Y, (W m y).toReal * (if δ y = m then 1 else 0)) ≤
        (∑ m : Mr, (pM m).toReal *
          ∑ y : Y, (W m y).toReal * (if mapSemanticDecodePMF (post y) = m then 1 else 0)) := by
    rw [expected_correct_eq_sum_post pM W post hbayes δ,
      expected_correct_eq_sum_post pM W post hbayes (fun y ↦ mapSemanticDecodePMF (post y))]
    refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact (ENNReal.toReal_le_toReal ((post y).apply_ne_top _) ((post y).apply_ne_top _)).2
      (mapSemanticDecodePMF_spec (post y) (δ y))
  exact ⟨hcorr, by linarith [expected_correct_add_error pM W δ,
    expected_correct_add_error pM W (fun y ↦ mapSemanticDecodePMF (post y))]⟩

end MapDecoder

/-! ### Semantic equivalence, channel mutual information, and Data Processing Inequality -/

section SemanticChannelAndDPI

variable {M X Y : Type*}

/-- End-to-end semantic error probability under `Setoid M` (probability that `¬ (m ≈ m')`). -/
def semanticErrorProb [Fintype M] [Setoid M] (pM : PMF M) (W_e2e : DiscreteChannel M M) : ℝ :=
  ∑ m : M, (pM m).toReal *
    ∑ m' : M, @ite ℝ (¬ (m ≈ m')) (Classical.propDecidable _) (W_e2e m m').toReal 0
lemma semanticErrorProb_def [Fintype M] [Setoid M] (pM : PMF M) (W_e2e : DiscreteChannel M M) :
    semanticErrorProb pM W_e2e =
      ∑ m : M, (pM m).toReal *
        ∑ m' : M, @ite ℝ (¬ (m ≈ m')) (Classical.propDecidable _) (W_e2e m m').toReal 0 := rfl

/-- Decidable-relation sum formula for `semanticErrorProb`. -/
theorem semanticErrorProb_eq_sum [Fintype M] [Setoid M] [DecidableRel ((· ≈ ·) : M → M → Prop)]
    (pM : PMF M) (W_e2e : DiscreteChannel M M) :
    semanticErrorProb pM W_e2e =
      ∑ m : M, (pM m).toReal * ∑ m' : M, if ¬ (m ≈ m') then (W_e2e m m').toReal else 0 := by
  rw [semanticErrorProb_def]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun m' _ ↦ by by_cases h : m ≈ m' <;> simp [h]

/-- Classical Level-A symbol error probability (probability that `m ≠ m'`). -/
def symbolErrorProb [Fintype M] (pM : PMF M) (W_e2e : DiscreteChannel M M) : ℝ :=
  ∑ m : M, (pM m).toReal *
    ∑ m' : M, @ite ℝ (m ≠ m') (Classical.propDecidable _) (W_e2e m m').toReal 0
lemma symbolErrorProb_def [Fintype M] (pM : PMF M) (W_e2e : DiscreteChannel M M) :
    symbolErrorProb pM W_e2e =
      ∑ m : M, (pM m).toReal *
        ∑ m' : M, @ite ℝ (m ≠ m') (Classical.propDecidable _) (W_e2e m m').toReal 0 := rfl

/-- Decidable-equality sum formula for `symbolErrorProb`. -/
theorem symbolErrorProb_eq_sum [Fintype M] [DecidableEq M] (pM : PMF M)
    (W_e2e : DiscreteChannel M M) :
    symbolErrorProb pM W_e2e =
      ∑ m : M, (pM m).toReal * ∑ m' : M, if m ≠ m' then (W_e2e m m').toReal else 0 := by
  rw [symbolErrorProb_def]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun m' _ ↦ by by_cases h : m = m' <;> simp [h]

private lemma weightedErrorSum_nonneg [Fintype M] (pM : PMF M) (W : DiscreteChannel M M)
    (P : M → M → Prop) [DecidableRel P] :
    0 ≤ ∑ m : M, (pM m).toReal * ∑ m' : M, if P m m' then (W m m').toReal else 0 :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
    Finset.sum_nonneg fun m' _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma weightedErrorSum_le_one [Fintype M] (pM : PMF M) (W : DiscreteChannel M M)
    (P : M → M → Prop) [DecidableRel P] :
    (∑ m : M, (pM m).toReal * ∑ m' : M, if P m m' then (W m m').toReal else 0) ≤ 1 := by
  calc (∑ m : M, (pM m).toReal * ∑ m' : M, if P m m' then (W m m').toReal else 0)
      ≤ ∑ m : M, (pM m).toReal * 1 := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← (W m).sum_toReal_eq_one]
        exact Finset.sum_le_sum fun m' _ ↦ by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := by simp [pM.sum_toReal_eq_one]

/-- Semantic error probability is nonnegative. -/
theorem semanticErrorProb_nonneg [Fintype M] [Setoid M] (pM : PMF M)
    (W_e2e : DiscreteChannel M M) : 0 ≤ semanticErrorProb pM W_e2e := by
  classical
  rw [semanticErrorProb_eq_sum]
  exact weightedErrorSum_nonneg pM W_e2e (fun m m' ↦ ¬ (m ≈ m'))

/-- Semantic error probability is at most `1`. -/
theorem semanticErrorProb_le_one [Fintype M] [Setoid M] (pM : PMF M)
    (W_e2e : DiscreteChannel M M) : semanticErrorProb pM W_e2e ≤ 1 := by
  classical
  rw [semanticErrorProb_eq_sum]
  exact weightedErrorSum_le_one pM W_e2e (fun m m' ↦ ¬ (m ≈ m'))

/-- Symbol error probability is nonnegative. -/
theorem symbolErrorProb_nonneg [Fintype M] (pM : PMF M) (W_e2e : DiscreteChannel M M) :
    0 ≤ symbolErrorProb pM W_e2e := by
  classical
  rw [symbolErrorProb_eq_sum]
  exact weightedErrorSum_nonneg pM W_e2e (· ≠ ·)

/-- Symbol error probability is at most `1`. -/
theorem symbolErrorProb_le_one [Fintype M] (pM : PMF M) (W_e2e : DiscreteChannel M M) :
    symbolErrorProb pM W_e2e ≤ 1 := by
  classical
  rw [symbolErrorProb_eq_sum]
  exact weightedErrorSum_le_one pM W_e2e (· ≠ ·)

private lemma semanticErrorRow_le_symbolErrorRow [Fintype M] [Setoid M]
    [DecidableRel ((· ≈ ·) : M → M → Prop)] [DecidableEq M] (W_e2e : DiscreteChannel M M) (m : M) :
    (∑ m' : M, if ¬ (m ≈ m') then (W_e2e m m').toReal else 0) ≤
      ∑ m' : M, if m ≠ m' then (W_e2e m m').toReal else 0 := by
  refine Finset.sum_le_sum fun m' _ ↦ ?_
  by_cases h : m = m'
  · subst h; simp [Setoid.refl]
  · by_cases he : m ≈ m' <;> simp [h, he, ENNReal.toReal_nonneg]

/-- Semantic error probability never exceeds classical symbol error probability. -/
theorem semanticErrorProb_le_symbolErrorProb [Fintype M] [Setoid M] (pM : PMF M)
    (W_e2e : DiscreteChannel M M) : semanticErrorProb pM W_e2e ≤ symbolErrorProb pM W_e2e := by
  classical
  rw [semanticErrorProb_eq_sum, symbolErrorProb_eq_sum]
  exact Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_left (semanticErrorRow_le_symbolErrorRow W_e2e m) ENNReal.toReal_nonneg

/-- Whenever two distinct supported messages `m₁ ≠ m₂` are semantically equivalent (`m₁ ≈ m₂`) and
confused by `W_e2e` with positive probability (`m₂ ∈ (W_e2e m₁).support`), semantic error
probability is strictly smaller than symbol error probability. -/
theorem semanticErrorProb_lt_symbolErrorProb_of_equiv_confusion [Fintype M] [Setoid M]
    (pM : PMF M) (W_e2e : DiscreteChannel M M) {m₁ m₂ : M} (hm₁ : m₁ ∈ pM.support)
    (hne : m₁ ≠ m₂) (hequiv : m₁ ≈ m₂) (hconf : m₂ ∈ (W_e2e m₁).support) :
    semanticErrorProb pM W_e2e < symbolErrorProb pM W_e2e := by
  classical
  rw [semanticErrorProb_eq_sum, symbolErrorProb_eq_sum]
  have hp₁ : 0 < (pM m₁).toReal :=
    ENNReal.toReal_pos ((pM.mem_support_iff m₁).1 hm₁) (pM.apply_ne_top m₁)
  have hw₁₂ : 0 < (W_e2e m₁ m₂).toReal :=
    ENNReal.toReal_pos (((W_e2e m₁).mem_support_iff m₂).1 hconf) ((W_e2e m₁).apply_ne_top m₂)
  have hinner_lt :
      (∑ m' : M, if ¬ (m₁ ≈ m') then (W_e2e m₁ m').toReal else 0) <
        ∑ m' : M, if m₁ ≠ m' then (W_e2e m₁ m').toReal else 0 := by
    refine Finset.sum_lt_sum (fun m' _ ↦ ?_) ⟨m₂, Finset.mem_univ m₂, by simp [hequiv, hne, hw₁₂]⟩
    by_cases h : m₁ = m'
    · subst h; simp [Setoid.refl]
    · by_cases he : m₁ ≈ m' <;> simp [h, he, ENNReal.toReal_nonneg]
  exact Finset.sum_lt_sum
    (fun m _ ↦ mul_le_mul_of_nonneg_left
      (semanticErrorRow_le_symbolErrorRow W_e2e m) ENNReal.toReal_nonneg)
    ⟨m₁, Finset.mem_univ m₁, mul_lt_mul_of_pos_left hinner_lt hp₁⟩

/-- MAP semantic decoding minimizes $0$-$1$ `symbolErrorProb` among all deterministic decoders
`δ : Y → Mr` when the posterior family `post` satisfies Bayes' rule. -/
theorem mapSemanticDecodePMF_minimizes_symbolErrorProb {Mr : Type*} [Fintype Mr] [Nonempty Mr]
    [Finite Y] (pM : PMF Mr) (W : DiscreteChannel Mr Y) (post : Y → PMF Mr)
    (hbayes : ∀ (m : Mr) (y : Y), pM m * W m y = channelOutputPMF pM W y * post y m)
    (δ : Y → Mr) :
    symbolErrorProb pM (fun m ↦ (W m).map (fun y ↦ mapSemanticDecodePMF (post y))) ≤
      symbolErrorProb pM (fun m ↦ (W m).map δ) := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  have herr_eq : ∀ d : Y → Mr,
      symbolErrorProb pM (fun m ↦ (W m).map d) =
        ∑ m : Mr, (pM m).toReal * ∑ y : Y, (W m y).toReal * (if d y ≠ m then 1 else 0) := by
    intro d; rw [symbolErrorProb_eq_sum]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    have h1 : (∑ m' : Mr, if m ≠ m' then ((W m).map d m').toReal else 0) =
        1 - ((W m).map d m).toReal := by
      have htot := ((W m).map d).sum_toReal_eq_one
      have herase : Finset.univ.erase m = Finset.univ.filter (fun m' : Mr ↦ m ≠ m') := by
        ext m'; simp [eq_comm]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ m), herase,
        Finset.sum_filter] at htot; linarith
    have h2 : (∑ y : Y, (W m y).toReal * (if d y ≠ m then 1 else 0)) =
        1 - ∑ y : Y, (W m y).toReal * (if d y = m then 1 else 0) := by
      have hsplit : (∑ y : Y, (W m y).toReal * (if d y = m then 1 else 0)) +
          (∑ y : Y, (W m y).toReal * (if d y ≠ m then 1 else 0)) = 1 := by
        rw [← Finset.sum_add_distrib, ← (W m).sum_toReal_eq_one]
        exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : d y = m <;> simp [h]
      linarith
    have h3 : ((W m).map d m).toReal = ∑ y : Y, (W m y).toReal * (if d y = m then 1 else 0) := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun y _ ↦ by
        split_ifs <;> [exact (W m).apply_ne_top y; exact ENNReal.zero_ne_top]]
      exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : m = d y <;> simp [h, eq_comm]
    linarith
  rw [herr_eq, herr_eq]; exact (mapSemanticDecodePMF_bayes_optimal pM W post hbayes δ).2

/-- **Quotient entropy compression**: if `f : M → X` is invariant under semantic equivalence,
$H_\theta(X) \le H([M]_\approx) \le H(M)$. -/
theorem semanticQuotient_entropy_le [Fintype M] [Fintype X] [s : Setoid M]
    [DecidableRel ((· ≈ ·) : M → M → Prop)] (pM : PMF M) (f : M → X)
    (hinv : ∀ m₁ m₂ : M, m₁ ≈ m₂ → f m₁ = f m₂) :
    pmfShannonEntropyReal (encoderSymbolPMF pM f) ≤
        pmfShannonEntropyReal (pM.map (Quotient.mk s)) ∧
      pmfShannonEntropyReal (pM.map (Quotient.mk s)) ≤ pmfShannonEntropyReal pM := by
  have hfactor : encoderSymbolPMF pM f = (pM.map (Quotient.mk s)).map (Quotient.lift f hinv) := by
    rw [encoderSymbolPMF_def, PMF.map_comp]; rfl
  exact ⟨hfactor ▸ pmfShannonEntropyReal_map_le (pM.map (Quotient.mk s)) (Quotient.lift f hinv),
    pmfShannonEntropyReal_map_le pM (Quotient.mk s)⟩

/-- Strict semantic quotient compression: if `m₁ ≠ m₂`, `m₁, m₂ ∈ pM.support`, and `m₁ ≈ m₂`,
then $H([M]_\approx) < H(M)$. -/
theorem semanticQuotient_entropy_lt_of_equiv [Fintype M] [s : Setoid M]
    [DecidableRel ((· ≈ ·) : M → M → Prop)] (pM : PMF M) {m₁ m₂ : M} (hne : m₁ ≠ m₂)
    (hm₁ : m₁ ∈ pM.support) (hm₂ : m₂ ∈ pM.support) (hequiv : m₁ ≈ m₂) :
    pmfShannonEntropyReal (pM.map (Quotient.mk s)) < pmfShannonEntropyReal pM :=
  lt_of_le_of_ne (pmfShannonEntropyReal_map_le pM (Quotient.mk s)) fun heq ↦
    hne ((pmfShannonEntropyReal_map_eq_iff pM (Quotient.mk s)).1 heq hm₁ hm₂
      (Quotient.sound hequiv))

/-- Channel mutual information $I(p_X, W_{\mathrm{ch}})$ in natural units (nats). -/
def channelMutualInfoNat [MeasurableSpace X] [MeasurableSpace Y] (pX : PMF X)
    (Wch : DiscreteChannel X Y) : ℝ := (mutualInfo (channelJointPMF pX Wch).toMeasure).toReal
lemma channelMutualInfoNat_def [MeasurableSpace X] [MeasurableSpace Y] (pX : PMF X)
    (Wch : DiscreteChannel X Y) :
    channelMutualInfoNat pX Wch = (mutualInfo (channelJointPMF pX Wch).toMeasure).toReal := rfl

/-- On finite measurable singleton alphabets, `channelMutualInfoNat = channelMutualInfo * log 2`. -/
theorem channelMutualInfoNat_eq_channelMutualInfo_mul_log [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (pX : PMF X) (Wch : DiscreteChannel X Y) :
    channelMutualInfoNat pX Wch = channelMutualInfo pX Wch * Real.log 2 := by
  rw [channelMutualInfoNat_def, ← toReal_mutualInfo_channelJointPMF pX Wch,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']

/-- Extended-nonnegative Markov-kernel channel mutual information
$I(\mu_X, \kappa_{\mathrm{ch}})$. -/
def kernelChannelMutualInfo [MeasurableSpace X] [MeasurableSpace Y] (μX : Measure X)
    (κch : Kernel X Y) : ℝ≥0∞ := mutualInfo (μX ⊗ₘ κch)
lemma kernelChannelMutualInfo_def [MeasurableSpace X] [MeasurableSpace Y] (μX : Measure X)
    (κch : Kernel X Y) : kernelChannelMutualInfo μX κch = mutualInfo (μX ⊗ₘ κch) := rfl

/-- Channel mutual information in nats is nonnegative. -/
theorem channelMutualInfoNat_nonneg [MeasurableSpace X] [MeasurableSpace Y] (pX : PMF X)
    (Wch : DiscreteChannel X Y) : 0 ≤ channelMutualInfoNat pX Wch := by
  rw [channelMutualInfoNat_def]; exact ENNReal.toReal_nonneg

/-- Channel mutual information never exceeds the input symbol entropy:
$I_\theta(X; Y) \le H_\theta(X)$. -/
theorem channelMutualInfoNat_le_entropy_X [Fintype X] [Finite Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) (Wch : DiscreteChannel X Y) :
    channelMutualInfoNat pX Wch ≤ pmfShannonEntropyReal pX := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [channelMutualInfoNat_eq_channelMutualInfo_mul_log, ← le_div_iff₀ hlog]
  refine (channelMutualInfo_le_pmfEntropyBase_two pX Wch).trans_eq ?_
  rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]

/-- Channel mutual information never exceeds the output symbol entropy:
$I_\theta(X; Y) \le H_\theta(Y)$. -/
theorem channelMutualInfoNat_le_entropy_Y [Finite X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) (Wch : DiscreteChannel X Y) :
    channelMutualInfoNat pX Wch ≤ pmfShannonEntropyReal (channelOutputPMF pX Wch) := by
  let _ : Fintype X := Fintype.ofFinite X
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcond : 0 ≤ ∑ x : X, (pX x).toReal * pmfShannonEntropyReal (Wch x) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)
  rw [channelMutualInfoNat_eq_channelMutualInfo_mul_log, channelMutualInfo_def,
    div_mul_cancel₀ _ hlog.ne']; linarith

private def pmfKernel {α β : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (W : DiscreteChannel α β) : Kernel α β :=
  ⟨fun a ↦ (W a).toMeasure, measurable_of_countable _⟩

private instance instIsMarkovKernelPmfKernel {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (W : DiscreteChannel α β) :
    IsMarkovKernel (pmfKernel W) where
  isProbabilityMeasure a := by change IsProbabilityMeasure (W a).toMeasure; infer_instance

private lemma lintegral_pmf_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂p.toMeasure = ∑ x : α, p x * f x := by
  rw [lintegral_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [p.toMeasure_apply_singleton x (measurableSet_singleton x), mul_comm]

private lemma pmfKernel_comp_toMeasure {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β]
    (p : PMF α) (W : DiscreteChannel α β) :
    pmfKernel W ∘ₘ p.toMeasure = (channelOutputPMF p W).toMeasure := by
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  ext s hs
  rw [Measure.bind_apply hs (pmfKernel W).aemeasurable, lintegral_pmf_fintype,
    (channelOutputPMF p W).toMeasure_apply hs, tsum_fintype, channelOutputPMF_def]
  have hlhs : (∑ a : α, p a * pmfKernel W a s) = ∑ a : α, p a * ∑ b : β, s.indicator (W a) b :=
    Finset.sum_congr rfl fun a _ ↦ congrArg (p a * ·) <| by
      change (W a).toMeasure s = ∑ b : β, s.indicator (W a) b
      rw [(W a).toMeasure_apply hs, tsum_fintype]
  have hrhs : (∑ b : β, s.indicator (p.bind W) b) = ∑ b : β, ∑ a : α, p a * s.indicator (W a) b :=
    Finset.sum_congr rfl fun b _ ↦ by
      by_cases hbs : b ∈ s <;> simp [hbs, PMF.bind_apply, tsum_fintype]
  rw [hlhs, hrhs, Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]

private lemma toMeasure_compProd_pmfKernel {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β]
    (p : PMF α) (W : DiscreteChannel α β) :
    p.toMeasure ⊗ₘ pmfKernel W = (channelJointPMF p W).toMeasure := by
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype β := Fintype.ofFinite β
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_pmf_fintype,
    (channelJointPMF p W).toMeasure_apply hs, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change p a * (W a).toMeasure (Prod.mk a ⁻¹' s) = ∑ b : β, s.indicator (channelJointPMF p W) (a, b)
  rw [(W a).toMeasure_apply (measurable_prodMk_left hs), tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : (a, b) ∈ s
  · have hb : b ∈ Prod.mk a ⁻¹' s := hab; simp [hab, hb, channelJointPMF_apply]
  · have hb : b ∉ Prod.mk a ⁻¹' s := hab; simp [hab, hb]

private lemma mutualInfo_channelJointPMF_eq_lintegral {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (p : PMF α) (W : DiscreteChannel α β) :
    mutualInfo (channelJointPMF p W).toMeasure =
      ∫⁻ a, klDiv (pmfKernel W a) (pmfKernel W ∘ₘ p.toMeasure) ∂p.toMeasure := by
  rw [← toMeasure_compProd_pmfKernel, mutualInfo_def, Measure.fst_compProd,
    Measure.snd_compProd, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  simp only [Kernel.const_apply]

/-- **Data Processing Inequality (first Markov link)**: for any Markov chain $M \to X \to Y$,
end-to-end mutual information never exceeds channel mutual information:
$I(M; Y) \le I_\theta(X; Y)$. -/
theorem endToEnd_mutualInfo_le_channelMutualInfo [Finite M] [Finite X] [Finite Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y) :
    channelMutualInfoNat pM (fun m ↦ (Wenc m).bind Wch) ≤
      channelMutualInfoNat (stochasticSymbolPMF pM Wenc) Wch := by
  let _ : Fintype M := Fintype.ofFinite M; let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let We2e : DiscreteChannel M Y := fun m ↦ (Wenc m).bind Wch
  let pX : PMF X := stochasticSymbolPMF pM Wenc
  have hout : channelOutputPMF pM We2e = channelOutputPMF pX Wch := by
    change pM.bind (fun m ↦ (Wenc m).bind Wch) = (pM.bind Wenc).bind Wch
    exact (PMF.bind_bind pM Wenc Wch).symm
  have hdiff :
      (channelMutualInfo pX Wch - channelMutualInfo pM We2e) * Real.log 2 =
        ∑ m : M, (pM m).toReal * (channelMutualInfo (Wenc m) Wch * Real.log 2) := by
    rw [channelMutualInfo_def, channelMutualInfo_def, hout, ← sub_div, div_mul_cancel₀ _ hlog.ne']
    have hsplit : (∑ x : X, (pX x).toReal * pmfShannonEntropyReal (Wch x)) =
        ∑ m : M, (pM m).toReal * ∑ x : X, (Wenc m x).toReal * pmfShannonEntropyReal (Wch x) := by
      simp_rw [pX, stochasticSymbolPMF_def, toReal_channelOutputPMF_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsplit, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [channelMutualInfo_def, div_mul_cancel₀ _ hlog.ne']
    change (pM m).toReal * pmfShannonEntropyReal (channelOutputPMF (Wenc m) Wch) - _ = _
    ring
  have hnn : 0 ≤ (channelMutualInfo pX Wch - channelMutualInfo pM We2e) * Real.log 2 := by
    rw [hdiff]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (channelMutualInfo_nonneg _ _) hlog.le)
  rw [channelMutualInfoNat_eq_channelMutualInfo_mul_log,
    channelMutualInfoNat_eq_channelMutualInfo_mul_log]; linarith

/-- **Data Processing Inequality (second Markov link)**: for any Markov chain $M \to X \to Y$,
end-to-end mutual information never exceeds encoder mutual information:
$I(M; Y) \le I_\theta(X; M)$. -/
theorem endToEnd_mutualInfo_le_encoderMutualInfo [Finite M] [Finite X] [Finite Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y) :
    channelMutualInfoNat pM (fun m ↦ (Wenc m).bind Wch) ≤ encoderMutualInfo pM Wenc := by
  let We2e : DiscreteChannel M Y := fun m ↦ (Wenc m).bind Wch
  have hcomp_row : ∀ m : M, pmfKernel We2e m = pmfKernel Wch ∘ₘ pmfKernel Wenc m := fun m ↦ by
    change (channelOutputPMF (Wenc m) Wch).toMeasure = pmfKernel Wch ∘ₘ (Wenc m).toMeasure
    exact (pmfKernel_comp_toMeasure (Wenc m) Wch).symm
  have hcomp_marg :
      pmfKernel We2e ∘ₘ pM.toMeasure = pmfKernel Wch ∘ₘ (pmfKernel Wenc ∘ₘ pM.toMeasure) := by
    rw [pmfKernel_comp_toMeasure, pmfKernel_comp_toMeasure, pmfKernel_comp_toMeasure]
    congr 1; rw [channelOutputPMF_def, channelOutputPMF_def, channelOutputPMF_def, PMF.bind_bind]
  have hmi_le : mutualInfo (channelJointPMF pM We2e).toMeasure ≤
      mutualInfo (channelJointPMF pM Wenc).toMeasure := by
    rw [mutualInfo_channelJointPMF_eq_lintegral pM We2e,
      mutualInfo_channelJointPMF_eq_lintegral pM Wenc]
    refine lintegral_mono fun m ↦ ?_
    rw [hcomp_row m, hcomp_marg]
    exact klDiv_comp_right_le (pmfKernel Wenc m) (pmfKernel Wenc ∘ₘ pM.toMeasure) (pmfKernel Wch)
  rw [channelMutualInfoNat_def, encoderMutualInfo_def, encoderJointMeasure_def]
  exact ENNReal.toReal_mono (mutualInfo_ne_top_of_fintype _) hmi_le

/-- When semantic redundancy vanishes ($H_\theta(X \mid M) = 0$), channel mutual information
never exceeds encoder mutual information: $I_\theta(X; Y) \le I_\theta(X; M)$. -/
theorem channelMutualInfoNat_le_encoderMutualInfo_of_redundancy_zero [Fintype M] [Fintype X]
    [Finite Y] [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (Wenc : DiscreteChannel M X) (Wch : DiscreteChannel X Y)
    (hred : semanticRedundancy pM Wenc = 0) :
    channelMutualInfoNat (stochasticSymbolPMF pM Wenc) Wch ≤ encoderMutualInfo pM Wenc :=
  (channelMutualInfoNat_le_entropy_X (stochasticSymbolPMF pM Wenc) Wch).trans_eq
    (encoderMutualInfo_eq_entropy_of_redundancy_zero pM Wenc hred).symm

/-- For any deterministic semantic encoder $x = f(m)$, channel mutual information never exceeds
encoder mutual information: $I_\theta(X; Y) \le I_\theta(X; M)$. -/
theorem channelMutualInfoNat_le_encoderMutualInfo_det [Finite M] [Finite X] [Finite Y]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pM : PMF M) (f : M → X) (Wch : DiscreteChannel X Y) :
    channelMutualInfoNat (encoderSymbolPMF pM f) Wch ≤
      encoderMutualInfo pM (fun m ↦ PMF.pure (f m)) := by
  let _ : Fintype M := Fintype.ofFinite M; let _ : Fintype X := Fintype.ofFinite X
  rw [← stochasticSymbolPMF_pure_eq pM f]
  exact channelMutualInfoNat_le_encoderMutualInfo_of_redundancy_zero pM
    (fun m ↦ PMF.pure (f m)) Wch (semanticRedundancy_det_eq_zero pM f)

end SemanticChannelAndDPI

/-! ### System performance measures and non-vacuity witness -/

section PerformanceMeasures

/-- Average transmission rate $R = I_\theta(X; Y) / T_s$. -/
def avgTransmissionRate (I_XY T_s : ℝ) : ℝ := I_XY / T_s
lemma avgTransmissionRate_def (I_XY T_s : ℝ) : avgTransmissionRate I_XY T_s = I_XY / T_s := rfl

/-- Average transmission rate is nonnegative whenever `0 ≤ I_XY` and `0 < T_s`. -/
theorem avgTransmissionRate_nonneg {I_XY T_s : ℝ} (hI : 0 ≤ I_XY) (hT : 0 < T_s) :
    0 ≤ avgTransmissionRate I_XY T_s := by
  rw [avgTransmissionRate_def]; exact div_nonneg hI hT.le

/-- Monotonicity of `avgTransmissionRate` in the mutual information `I_XY` for `0 < T_s`. -/
theorem avgTransmissionRate_le_of_le {I₁ I₂ T_s : ℝ} (hI : I₁ ≤ I₂) (hT : 0 < T_s) :
    avgTransmissionRate I₁ T_s ≤ avgTransmissionRate I₂ T_s := by
  rw [avgTransmissionRate_def, avgTransmissionRate_def]; exact div_le_div_of_nonneg_right hI hT.le

/-- Average transmission rate in bits/s is bounded above by `infoCapacity Wch / T_s`. -/
theorem avgTransmissionRate_le_capacity {X Y : Type*} [Fintype X] [Fintype Y] (pX : PMF X)
    (Wch : DiscreteChannel X Y) {T_s : ℝ} (hT : 0 < T_s) :
    avgTransmissionRate (channelMutualInfo pX Wch) T_s ≤
      avgTransmissionRate (infoCapacity Wch) T_s :=
  avgTransmissionRate_le_of_le (channelMutualInfo_le_infoCapacity pX Wch) hT

/-- Accuracy vs. complexity trade-off metric $\tau = (1 / \mathbb{E}[n]) \times (1 - \psi)$. -/
def accuracyComplexityTradeoff (expectedSymbols semanticError : ℝ) : ℝ :=
  (1 / expectedSymbols) * (1 - semanticError)
lemma accuracyComplexityTradeoff_def (expectedSymbols semanticError : ℝ) :
    accuracyComplexityTradeoff expectedSymbols semanticError =
      (1 / expectedSymbols) * (1 - semanticError) := rfl

/-- `accuracyComplexityTradeoff` is nonnegative whenever `0 < expectedSymbols` and
`semanticError ≤ 1`. -/
theorem accuracyComplexityTradeoff_nonneg {expectedSymbols semanticError : ℝ}
    (hn : 0 < expectedSymbols) (hψ : semanticError ≤ 1) :
    0 ≤ accuracyComplexityTradeoff expectedSymbols semanticError := by
  rw [accuracyComplexityTradeoff_def]
  exact mul_nonneg (one_div_nonneg.2 hn.le) (sub_nonneg.2 hψ)

/-- `accuracyComplexityTradeoff` is bounded above by `1 / expectedSymbols`. -/
theorem accuracyComplexityTradeoff_le_inv {expectedSymbols semanticError : ℝ}
    (hn : 0 < expectedSymbols) (hψ : 0 ≤ semanticError) :
    accuracyComplexityTradeoff expectedSymbols semanticError ≤ 1 / expectedSymbols := by
  rw [accuracyComplexityTradeoff_def]
  exact mul_le_of_le_one_right (one_div_nonneg.2 hn.le) (sub_le_self 1 hψ)

/-- Semantic compression gain: using strictly fewer symbols per message (`0 < n₁ < n₂`) with no
greater semantic error (`ψ₁ ≤ ψ₂ < 1`) strictly improves $\tau$. -/
theorem accuracyComplexityTradeoff_lt_of_fewer_symbols {n₁ n₂ ψ₁ ψ₂ : ℝ} (hn₁ : 0 < n₁)
    (hn₁₂ : n₁ < n₂) (hψ₁₂ : ψ₁ ≤ ψ₂) (hψ₂ : ψ₂ < 1) :
    accuracyComplexityTradeoff n₂ ψ₂ < accuracyComplexityTradeoff n₁ ψ₁ := by
  have hinv : 1 / n₂ < 1 / n₁ := one_div_lt_one_div_of_lt hn₁ hn₁₂
  calc accuracyComplexityTradeoff n₂ ψ₂
      = (1 / n₂) * (1 - ψ₂) := accuracyComplexityTradeoff_def n₂ ψ₂
    _ < (1 / n₁) * (1 - ψ₂) := mul_lt_mul_of_pos_right hinv (sub_pos.2 hψ₂)
    _ ≤ (1 / n₁) * (1 - ψ₁) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hψ₁₂ 1) (one_div_nonneg.2 hn₁.le)
    _ = accuracyComplexityTradeoff n₁ ψ₁ := (accuracyComplexityTradeoff_def n₁ ψ₁).symm

/-- Concrete non-vacuity and strict-separation witness on `Fin 3` and `Bool`: merging two
semantically equivalent synonyms (`1` and `2`) into `false` yields zero semantic redundancy,
strictly positive semantic ambiguity, strictly compressed symbol entropy, and strictly lower
semantic error than symbol error under synonym confusion. -/
theorem exists_semantic_compression_and_error_gap_witness :
    let s : Setoid (Fin 3) :=
      { r := fun a b ↦ decide (a = 0) = decide (b = 0)
        iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
    let pM : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
    let f : Fin 3 → Bool := fun a ↦ decide (a = 0)
    let W_e2e : DiscreteChannel (Fin 3) (Fin 3) := fun _ ↦ PMF.uniformFintype (Fin 3)
    semanticRedundancy pM (fun a ↦ PMF.pure (f a)) = 0 ∧
      0 < semanticAmbiguity pM (fun a ↦ PMF.pure (f a)) ∧
      pmfShannonEntropyReal (encoderSymbolPMF pM f) < pmfShannonEntropyReal pM ∧
      @semanticErrorProb (Fin 3) _ s pM W_e2e < symbolErrorProb pM W_e2e := by
  let s : Setoid (Fin 3) :=
    { r := fun a b ↦ decide (a = 0) = decide (b = 0)
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ }
  let pM : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
  let f : Fin 3 → Bool := fun a ↦ decide (a = 0)
  let W_e2e : DiscreteChannel (Fin 3) (Fin 3) := fun _ ↦ PMF.uniformFintype (Fin 3)
  have hm1 : (1 : Fin 3) ∈ pM.support := by simp [pM]
  have hm2 : (2 : Fin 3) ∈ pM.support := by simp [pM]
  have hcol : f 1 = f 2 := by decide
  have hequiv : s.r 1 2 := show decide ((1 : Fin 3) = 0) = decide ((2 : Fin 3) = 0) by decide
  have hconf : (2 : Fin 3) ∈ (W_e2e 1).support := by simp [W_e2e]
  refine ⟨semanticRedundancy_det_eq_zero pM f,
    semanticAmbiguity_pos_of_collision pM f (by decide) hm1 hm2 hcol, ?_,
    @semanticErrorProb_lt_symbolErrorProb_of_equiv_confusion (Fin 3) _ s pM W_e2e 1 2
      hm1 (by decide) hequiv hconf⟩
  have hpos := semanticAmbiguity_pos_of_collision pM f (by decide) hm1 hm2 hcol
  linarith [semanticAmbiguity_det_eq_sub pM f]

end PerformanceMeasures

end Papers.arxiv_2110_08049

end
