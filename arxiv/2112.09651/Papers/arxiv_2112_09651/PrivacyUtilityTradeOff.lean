module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihong Wu, Jinchuan Tang, Shuping Dang,
   Gaojie Chen, "Data Privacy and Utility Trade-Off Based on Mutual Information Neural
   Estimator", arXiv:2112.09651 (v1), https://arxiv.org/abs/2112.09651. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.PrivacyFunnel
public import PaperLib.InformationTheory.RateDistortion.Defs
public import Papers.arxiv_2112_09651.MutualInformationEstimator

/-!
# Privacy-Utility Trade-Off and the Markov Chain $S \to X \to Y$

This module formalizes the system model (Section II, Fig. 1) and the primal privacy-funnel and dual
MINE privacy-utility trade-off optimization formulations (Section III-C, Eq. (13) and Eq. (14);
Section IV-B/C budget monotonicity) from Qihong Wu, Jinchuan Tang, Shuping Dang, and Gaojie Chen,
*"Data Privacy and Utility Trade-Off Based on Mutual Information Neural Estimator"*
(`arXiv:2112.09651v1`), under standard Lean axioms.

Both measure-theoretic Markov-kernel (`Kernel X Y`) and finite discrete (`DiscreteChannel X Y`)
formulations are provided, recalling the general Markov-chain and primal privacy funnel foundations
from `PaperLib.InformationTheory.InformationBottleneck.PrivacyFunnel` and connecting the dual
MINE objective in Eq. (14) to `neuralMutualInfoBound` and `neuralMutualInfoBoundBits` from
`Papers.arxiv_2112_09651.MutualInformationEstimator` (see
`Papers.arxiv_2112_09651.EmpiricalPrivacyTradeOff` for the finite-sample empirical formulation via
`mineEstimatorBits`).

## Main declarations

* **Section II (Fig. 1) — Measure-theoretic Markov chain $S \to X \to Y$**:
  `privacyMechanismJointSY`, `privacyMechanismJointXY`,
  `mutualInfo_privacyMechanismJointSY_le_source`, `mutualInfo_privacyMechanismJointSY_le_utility`,
  `mutualInfo_privacyMechanismJointSY_le_utility_of_standardBorel`,
  `mutualInfo_privacyMechanismJointSY_const`.
* **Section III-C, Eq. (13) — Measure-theoretic and discrete primal privacy funnel**:
  `distortionFeasibleKernels`, `measurePrimalPrivacyFunnel`, `measurePrimalPrivacyFunnel_anti`,
  `measurePrimalPrivacyFunnel_le_source`, `exists_nontrivial_measurePrimalPrivacyFunnel`,
  `discretePrivacyJointSY`, `discretePrivacyLeakageNat`, `discretePrivacyLeakageBit`,
  `discretePrivacyLeakageNat_eq_inferenceCostGain`, `discreteDataUtilityNat`,
  `discreteDataUtilityBit`, `discretePrivacyLeakageNat_channelMix_le`, `primalPrivacyFunnel`,
  `primalPrivacyFunnel_nonneg`, `primalPrivacyFunnel_anti`,
  `primalPrivacyFunnel_diag_eq_rateDistortion`, `primalPrivacyFunnel_mix_le`,
  `convexOn_primalPrivacyFunnel`, `exists_primalPrivacyFunnel_pos_and_zero`.
* **Section III-C, Eq. (14) & Section IV-B/C — Dual MINE & exact trade-offs (nats and bits)**:
  `minePrivacyFeasibleKernels`, `minePrivacyUtilityTradeOff`, `minePrivacyUtilityTradeOff_mono`,
  `exactPrivacyFeasibleKernels`, `mem_exactPrivacyFeasibleKernels_zero_iff_indep`,
  `exactPrivacyFeasibleKernels_subset_mine`, `minePrivacyUtilityTradeOff_le_iSup_mutualInfo`,
  `measurePrivacyUtilityTradeOff`, `measurePrivacyUtilityTradeOff_mono`,
  `exactPrivacyFeasibleKernelsBits`, `minePrivacyFeasibleKernelsBits`,
  `minePrivacyUtilityTradeOffBits`, `minePrivacyUtilityTradeOffBits_mono`,
  `exactPrivacyFeasibleKernelsBits_subset_mineBits`,
  `minePrivacyUtilityTradeOffBits_le_iSup_mutualInfoBits`,
  `measurePrivacyUtilityTradeOffBits`, `measurePrivacyUtilityTradeOffBits_mono`,
  `exists_nontrivial_measurePrivacyUtilityTradeOff`, `exists_nontrivial_minePrivacyUtilityTradeOff`,
  `exists_nontrivial_measurePrivacyUtilityTradeOffBits`,
  `exists_nontrivial_minePrivacyUtilityTradeOffBits`,
  `exactDiscretePrivacyFeasibleSet`, `exactPrivacyUtilityTradeOff`,
  `exactPrivacyUtilityTradeOff_nonneg`, `exactPrivacyUtilityTradeOff_le_entropy`,
  `exactPrivacyUtilityTradeOff_mono`, `mem_exactDiscretePrivacyFeasibleSet_zero_iff_indep`,
  `exactPrivacyUtilityTradeOff_diag_zero`, `exactPrivacyUtilityTradeOff_diag_eq_entropy_of_le`,
  `exists_nontrivial_privacy_utility_tradeoff`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2112.09651v1`):
  - Section II (lines 561–573, Fig. 1 `PrivacyMechanism.eps`): Markov chain
    $S \to X \to Y$ induced by sensitive data $S$, correlated data $X$, and privacy mechanism
    $P_{Y \mid X}$.
  - Section III-C, Eq. (13) (lines 723–726) and Eq. (14) (lines 730–734): primal privacy funnel
    and dual MINE privacy-utility trade-off $T_\epsilon(X;Y)$.
  - Section IV-B (lines 815–821) and Section IV-C (lines 836–865): monotonicity
    of maximum utility in the privacy budget $\epsilon$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_09651

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Section II: Measure-Theoretic Markov Chain $S \to X \to Y$ -/

section MeasureMarkovChain

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]

/-- Induced joint distribution of sensitive data $S$ and published data $Y$ under $S \to X \to Y$
for prior `ρ : Measure (S × X)` and privacy mechanism `κ : Kernel X Y`. -/
abbrev privacyMechanismJointSY (ρ : Measure (S × X)) (κ : Kernel X Y) : Measure (S × Y) :=
  PaperLib.InformationTheory.privacyMechanismJointSY ρ κ

/-- Definitional unfolding of `privacyMechanismJointSY`. -/
lemma privacyMechanismJointSY_def (ρ : Measure (S × X)) (κ : Kernel X Y) :
    privacyMechanismJointSY ρ κ = (Kernel.id ∥ₖ κ) ∘ₘ ρ :=
  PaperLib.InformationTheory.privacyMechanismJointSY_def ρ κ

/-- When `ρ` is a probability measure and `κ` is a Markov kernel, `privacyMechanismJointSY ρ κ` is
a probability measure on `S × Y`. -/
theorem isProbabilityMeasure_privacyMechanismJointSY (ρ : Measure (S × X)) (κ : Kernel X Y)
    [IsProbabilityMeasure ρ] [IsMarkovKernel κ] :
    IsProbabilityMeasure (privacyMechanismJointSY ρ κ) :=
  PaperLib.InformationTheory.isProbabilityMeasure_privacyMechanismJointSY ρ κ

/-- First marginal of `privacyMechanismJointSY ρ κ` on $S$ equals `ρ.fst`. -/
theorem fst_privacyMechanismJointSY (ρ : Measure (S × X)) (κ : Kernel X Y) [IsMarkovKernel κ] :
    (privacyMechanismJointSY ρ κ).fst = ρ.fst :=
  PaperLib.InformationTheory.fst_privacyMechanismJointSY ρ κ

/-- Second marginal of `privacyMechanismJointSY ρ κ` on $Y$ equals `κ ∘ₘ ρ.snd`. -/
theorem snd_privacyMechanismJointSY (ρ : Measure (S × X)) (κ : Kernel X Y) [IsSFiniteKernel κ] :
    (privacyMechanismJointSY ρ κ).snd = κ ∘ₘ ρ.snd :=
  PaperLib.InformationTheory.snd_privacyMechanismJointSY ρ κ

/-- Induced joint distribution of $(X, Y)$ under privacy mechanism `κ` applied to `ρ.snd`. -/
abbrev privacyMechanismJointXY (ρ : Measure (S × X)) (κ : Kernel X Y) : Measure (X × Y) :=
  PaperLib.InformationTheory.privacyMechanismJointXY ρ κ

/-- Definitional unfolding of `privacyMechanismJointXY`. -/
lemma privacyMechanismJointXY_def (ρ : Measure (S × X)) (κ : Kernel X Y) :
    privacyMechanismJointXY ρ κ = ρ.snd ⊗ₘ κ :=
  PaperLib.InformationTheory.privacyMechanismJointXY_def ρ κ

/-- When `ρ` is a probability measure and `κ` is a Markov kernel, `privacyMechanismJointXY ρ κ` is
a probability measure on `X × Y`. -/
theorem isProbabilityMeasure_privacyMechanismJointXY (ρ : Measure (S × X)) (κ : Kernel X Y)
    [IsProbabilityMeasure ρ] [IsMarkovKernel κ] :
    IsProbabilityMeasure (privacyMechanismJointXY ρ κ) :=
  PaperLib.InformationTheory.isProbabilityMeasure_privacyMechanismJointXY ρ κ

/-- First marginal of `privacyMechanismJointXY ρ κ` recovers `ρ.snd`. -/
theorem fst_privacyMechanismJointXY (ρ : Measure (S × X)) (κ : Kernel X Y)
    [SFinite ρ] [IsMarkovKernel κ] : (privacyMechanismJointXY ρ κ).fst = ρ.snd :=
  PaperLib.InformationTheory.fst_privacyMechanismJointXY ρ κ

/-- Second marginal of `privacyMechanismJointXY ρ κ` equals `κ ∘ₘ ρ.snd`. -/
theorem snd_privacyMechanismJointXY (ρ : Measure (S × X)) (κ : Kernel X Y)
    [SFinite ρ] [IsSFiniteKernel κ] : (privacyMechanismJointXY ρ κ).snd = κ ∘ₘ ρ.snd :=
  PaperLib.InformationTheory.snd_privacyMechanismJointXY ρ κ

/-- Mutual information $I(X; Y)$ of `privacyMechanismJointXY ρ κ` equals `mutualInfo (ρ.snd ⊗ₘ κ)`.
-/
theorem mutualInfo_privacyMechanismJointXY (ρ : Measure (S × X)) (κ : Kernel X Y) :
    mutualInfo (privacyMechanismJointXY ρ κ) = mutualInfo (ρ.snd ⊗ₘ κ) :=
  PaperLib.InformationTheory.mutualInfo_privacyMechanismJointXY ρ κ

/-- Relative-entropy representation of the data utility $I(X; Y)$ of `privacyMechanismJointXY ρ κ`.
-/
theorem mutualInfo_privacyMechanismJointXY_eq_klDiv (ρ : Measure (S × X)) (κ : Kernel X Y)
    [IsProbabilityMeasure ρ] [IsMarkovKernel κ] :
    mutualInfo (privacyMechanismJointXY ρ κ) = klDiv (ρ.snd ⊗ₘ κ) (ρ.snd.prod (κ ∘ₘ ρ.snd)) :=
  PaperLib.InformationTheory.mutualInfo_privacyMechanismJointXY_eq_klDiv ρ κ

/-- **Data processing inequality along $S \to X \to Y$ (source leakage bound)**:
`mutualInfo (privacyMechanismJointSY ρ κ) ≤ mutualInfo ρ` ($I(S; Y) \le I(S; X)$). -/
theorem mutualInfo_privacyMechanismJointSY_le_source (ρ : Measure (S × X)) (κ : Kernel X Y)
    [IsProbabilityMeasure ρ] [IsMarkovKernel κ] :
    mutualInfo (privacyMechanismJointSY ρ κ) ≤ mutualInfo ρ :=
  PaperLib.InformationTheory.mutualInfo_privacyMechanismJointSY_le_source ρ κ

/-- When `ρ = (μX ⊗ₘ η).map Prod.swap`, `privacyMechanismJointSY ρ κ` equals
`(η ∥ₖ Kernel.id) ∘ₘ (μX ⊗ₘ κ)`. -/
theorem privacyMechanismJointSY_map_swap_compProd (μX : Measure X) (η : Kernel X S)
    (κ : Kernel X Y) [SFinite μX] [IsSFiniteKernel η] [IsSFiniteKernel κ] :
    privacyMechanismJointSY ((μX ⊗ₘ η).map Prod.swap) κ = (η ∥ₖ Kernel.id) ∘ₘ (μX ⊗ₘ κ) :=
  PaperLib.InformationTheory.privacyMechanismJointSY_map_swap_compProd μX η κ

/-- **Data processing inequality along $S \to X \to Y$ (utility upper bound on privacy leakage)**:
when $(S, X)$ has law `(μX ⊗ₘ η).map Prod.swap`, privacy leakage $I(S; Y)$ never exceeds retained
data utility $I(X; Y) = I(\mu_X \otimes_m \kappa)$. -/
theorem mutualInfo_privacyMechanismJointSY_le_utility (μX : Measure X) (η : Kernel X S)
    (κ : Kernel X Y) [IsProbabilityMeasure μX] [IsMarkovKernel η] [IsMarkovKernel κ] :
    mutualInfo (privacyMechanismJointSY ((μX ⊗ₘ η).map Prod.swap) κ) ≤
      mutualInfo (μX ⊗ₘ κ) :=
  PaperLib.InformationTheory.mutualInfo_privacyMechanismJointSY_le_utility μX η κ

/-- **Data processing inequality along $S \to X \to Y$ (general Standard Borel utility bound)**:
for any probability measure `ρ : Measure (S × X)` on a nonempty Standard Borel space `S` and any
Markov kernel `κ : Kernel X Y`, privacy leakage $I(S; Y)$ never exceeds retained utility $I(X; Y)$.
-/
theorem mutualInfo_privacyMechanismJointSY_le_utility_of_standardBorel [StandardBorelSpace S]
    [Nonempty S] (ρ : Measure (S × X)) (κ : Kernel X Y) [IsProbabilityMeasure ρ]
    [IsMarkovKernel κ] :
    mutualInfo (privacyMechanismJointSY ρ κ) ≤ mutualInfo (privacyMechanismJointXY ρ κ) :=
  PaperLib.InformationTheory.mutualInfo_privacyMechanismJointSY_le_utility_of_standardBorel ρ κ

/-- Under a constant kernel `Kernel.const X ν`, `privacyMechanismJointSY` factors as
`ρ.fst.prod ν`. -/
theorem privacyMechanismJointSY_const (ρ : Measure (S × X)) (ν : Measure Y)
    [SFinite ρ] [SFinite ν] :
    privacyMechanismJointSY ρ (Kernel.const X ν) = ρ.fst.prod ν :=
  PaperLib.InformationTheory.privacyMechanismJointSY_const ρ ν

/-- An input-independent constant privacy mechanism `Kernel.const X ν` yields zero privacy leakage
$I(S; Y) = 0$. -/
theorem mutualInfo_privacyMechanismJointSY_const (ρ : Measure (S × X)) (ν : Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    mutualInfo (privacyMechanismJointSY ρ (Kernel.const X ν)) = 0 :=
  PaperLib.InformationTheory.mutualInfo_privacyMechanismJointSY_const ρ ν

end MeasureMarkovChain

/-! ### Section III-C: Measure-Theoretic Primal Privacy Funnel & Dual MINE Trade-Off -/

section MeasurePrivacyTradeOff

variable {S X Y Θ₁ Θ₂ : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]

/-- Set of Markov privacy kernels `κ : Kernel X Y` meeting distortion budget
$\mathbb{E}_{P_{X,Y}}[d(X, Y)] \le D$ (Section III-C, Eq. 13). -/
abbrev distortionFeasibleKernels (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) :
    Set (Kernel X Y) :=
  PaperLib.InformationTheory.distortionFeasibleKernels ρ d D

/-- Definitional unfolding of `distortionFeasibleKernels`. -/
lemma distortionFeasibleKernels_def (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) :
    distortionFeasibleKernels ρ d D =
      {κ : Kernel X Y | IsMarkovKernel κ ∧ ∫⁻ z, d z.1 z.2 ∂(privacyMechanismJointXY ρ κ) ≤ D} :=
  PaperLib.InformationTheory.distortionFeasibleKernels_def ρ d D

/-- Increasing the distortion budget `D₁ ≤ D₂` enlarges `distortionFeasibleKernels`. -/
theorem distortionFeasibleKernels_mono (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) {D₁ D₂ : ℝ≥0∞}
    (hD : D₁ ≤ D₂) : distortionFeasibleKernels ρ d D₁ ⊆ distortionFeasibleKernels ρ d D₂ :=
  PaperLib.InformationTheory.distortionFeasibleKernels_mono ρ d hD

/-- **Measure-theoretic Primal Privacy Funnel** (Section III-C, Eq. 13):
$\inf_{P_{Y \mid X} : \mathbb{E}_{P_{X,Y}}[d(X, Y)] \le D} I(S; Y) \in [0, \infty]$. -/
abbrev measurePrimalPrivacyFunnel (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) : ℝ≥0∞ :=
  PaperLib.InformationTheory.measurePrimalPrivacyFunnel ρ d D

/-- Definitional unfolding of `measurePrimalPrivacyFunnel`. -/
lemma measurePrimalPrivacyFunnel_def (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) (D : ℝ≥0∞) :
    measurePrimalPrivacyFunnel ρ d D =
      ⨅ κ ∈ distortionFeasibleKernels ρ d D, mutualInfo (privacyMechanismJointSY ρ κ) :=
  PaperLib.InformationTheory.measurePrimalPrivacyFunnel_def ρ d D

/-- **Distortion antitonicity of the measure-theoretic primal privacy funnel** for `D₁ ≤ D₂`. -/
theorem measurePrimalPrivacyFunnel_anti (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞) {D₁ D₂ : ℝ≥0∞}
    (hD : D₁ ≤ D₂) :
    measurePrimalPrivacyFunnel ρ d D₂ ≤ measurePrimalPrivacyFunnel ρ d D₁ :=
  PaperLib.InformationTheory.measurePrimalPrivacyFunnel_anti ρ d hD

/-- **Source mutual information upper bound on the measure-theoretic primal privacy funnel**:
whenever `distortionFeasibleKernels ρ d D` is nonempty, `measurePrimalPrivacyFunnel ρ d D` never
exceeds the source mutual information `mutualInfo ρ`. -/
theorem measurePrimalPrivacyFunnel_le_source (ρ : Measure (S × X)) (d : X → Y → ℝ≥0∞)
    (D : ℝ≥0∞) [IsProbabilityMeasure ρ]
    (hne : (distortionFeasibleKernels ρ d D).Nonempty) :
    measurePrimalPrivacyFunnel ρ d D ≤ mutualInfo ρ :=
  PaperLib.InformationTheory.measurePrimalPrivacyFunnel_le_source ρ d D hne

/-- Exact privacy-feasible Markov kernels `{κ | IsMarkovKernel κ ∧ I(S; Y) ≤ ε}`
(Section III-C, Eq. 14). -/
def exactPrivacyFeasibleKernels (ρ : Measure (S × X)) (ε : ℝ≥0∞) : Set (Kernel X Y) :=
  {κ : Kernel X Y | IsMarkovKernel κ ∧ mutualInfo (privacyMechanismJointSY ρ κ) ≤ ε}

/-- Definitional unfolding of `exactPrivacyFeasibleKernels`. -/
lemma exactPrivacyFeasibleKernels_def (ρ : Measure (S × X)) (ε : ℝ≥0∞) :
    exactPrivacyFeasibleKernels ρ ε =
      {κ : Kernel X Y | IsMarkovKernel κ ∧ mutualInfo (privacyMechanismJointSY ρ κ) ≤ ε} := by rfl

/-- **Measure-theoretic zero-budget statistical independence characterization** (Section III-C,
Eq. 14): a kernel `κ` is feasible at zero privacy budget `ε = 0` iff it is a Markov kernel and the
induced $(S, Y)$ joint distribution equals the product of its marginals. -/
theorem mem_exactPrivacyFeasibleKernels_zero_iff_indep (ρ : Measure (S × X))
    [IsProbabilityMeasure ρ] (κ : Kernel X Y) :
    κ ∈ exactPrivacyFeasibleKernels ρ 0 ↔
      IsMarkovKernel κ ∧
        privacyMechanismJointSY ρ κ =
          (privacyMechanismJointSY ρ κ).fst.prod (privacyMechanismJointSY ρ κ).snd := by
  rw [exactPrivacyFeasibleKernels_def, Set.mem_ofPred_eq]
  refine and_congr_right fun hκ ↦ ?_
  rw [nonpos_iff_eq_zero, mutualInfo_eq_zero_iff]

/-- MINE privacy-feasible Markov kernels `{κ | IsMarkovKernel κ ∧ I_Θ(S; Y) ≤ ε}` evaluated via
`neuralMutualInfoBound` (Section III-C, Eq. 14). -/
def minePrivacyFeasibleKernels (ρ : Measure (S × X)) (TSY : Θ₁ → S × Y → ℝ) (ε : ℝ≥0∞) :
    Set (Kernel X Y) :=
  {κ : Kernel X Y | IsMarkovKernel κ ∧ neuralMutualInfoBound (privacyMechanismJointSY ρ κ) TSY ≤ ε}

/-- Definitional unfolding of `minePrivacyFeasibleKernels`. -/
lemma minePrivacyFeasibleKernels_def (ρ : Measure (S × X)) (TSY : Θ₁ → S × Y → ℝ) (ε : ℝ≥0∞) :
    minePrivacyFeasibleKernels ρ TSY ε =
      {κ : Kernel X Y |
        IsMarkovKernel κ ∧ neuralMutualInfoBound (privacyMechanismJointSY ρ κ) TSY ≤ ε} := by rfl

/-- Increasing the privacy budget `ε₁ ≤ ε₂` enlarges `minePrivacyFeasibleKernels`. -/
theorem minePrivacyFeasibleKernels_mono (ρ : Measure (S × X)) (TSY : Θ₁ → S × Y → ℝ)
    {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    minePrivacyFeasibleKernels ρ TSY ε₁ ⊆ minePrivacyFeasibleKernels ρ TSY ε₂ :=
  fun _ hκ ↦ ⟨hκ.1, hκ.2.trans hε⟩

/-- **Exact-to-MINE feasibility relaxation**: because the neural estimator lower-bounds true mutual
information (Eq. 11), every exact privacy-feasible kernel `I(S; Y) ≤ ε` is MINE privacy-feasible
whenever `TSY` satisfies the Donsker–Varadhan integrability hypotheses. -/
theorem exactPrivacyFeasibleKernels_subset_mine (ρ : Measure (S × X)) [IsProbabilityMeasure ρ]
    (TSY : Θ₁ → S × Y → ℝ) (ε : ℝ≥0∞)
    (hInt : ∀ κ ∈ exactPrivacyFeasibleKernels ρ ε,
      (∀ θ, Integrable (TSY θ) (privacyMechanismJointSY ρ κ)) ∧
      (∀ θ, Integrable (fun z ↦ Real.exp (TSY θ z))
        ((privacyMechanismJointSY ρ κ).fst.prod (privacyMechanismJointSY ρ κ).snd))) :
    exactPrivacyFeasibleKernels ρ ε ⊆ minePrivacyFeasibleKernels ρ TSY ε := by
  intro κ hκ
  have _ : IsMarkovKernel κ := hκ.1
  obtain ⟨hρ, hprod⟩ := hInt κ hκ
  exact ⟨hκ.1, (neuralMutualInfoBound_le_mutualInfo
    (privacyMechanismJointSY ρ κ) TSY hρ hprod).trans hκ.2⟩

/-- **Dual MINE Privacy-Utility Trade-Off** $T_\varepsilon(X; Y)$ (Section III-C, Eq. 14):
supremum of `neuralMutualInfoBound (privacyMechanismJointXY ρ κ) TXY` over all
Markov privacy mechanisms `κ : Kernel X Y` satisfying
`neuralMutualInfoBound (privacyMechanismJointSY ρ κ) TSY ≤ ε`. -/
def minePrivacyUtilityTradeOff (ρ : Measure (S × X)) (TSY : Θ₁ → S × Y → ℝ)
    (TXY : Θ₂ → X × Y → ℝ) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ κ ∈ minePrivacyFeasibleKernels ρ TSY ε,
    neuralMutualInfoBound (privacyMechanismJointXY ρ κ) TXY

/-- Definitional unfolding of `minePrivacyUtilityTradeOff`. -/
lemma minePrivacyUtilityTradeOff_def (ρ : Measure (S × X)) (TSY : Θ₁ → S × Y → ℝ)
    (TXY : Θ₂ → X × Y → ℝ) (ε : ℝ≥0∞) :
    minePrivacyUtilityTradeOff ρ TSY TXY ε =
      ⨆ κ ∈ minePrivacyFeasibleKernels ρ TSY ε,
        neuralMutualInfoBound (privacyMechanismJointXY ρ κ) TXY := by rfl

/-- **Budget monotonicity of the Dual MINE Privacy-Utility Trade-Off** (Eq. 14, Section IV-B/C):
for `ε₁ ≤ ε₂`, `minePrivacyUtilityTradeOff ρ TSY TXY ε₁ ≤ minePrivacyUtilityTradeOff ρ TSY TXY ε₂`.
-/
theorem minePrivacyUtilityTradeOff_mono (ρ : Measure (S × X)) (TSY : Θ₁ → S × Y → ℝ)
    (TXY : Θ₂ → X × Y → ℝ) {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    minePrivacyUtilityTradeOff ρ TSY TXY ε₁ ≤ minePrivacyUtilityTradeOff ρ TSY TXY ε₂ := by
  rw [minePrivacyUtilityTradeOff_def, minePrivacyUtilityTradeOff_def]
  exact biSup_mono (minePrivacyFeasibleKernels_mono ρ TSY hε)

/-- **Upper bound of the Dual MINE Trade-Off by exact mutual information**: whenever `TXY` is
integrable for all MINE-feasible kernels, `minePrivacyUtilityTradeOff` never exceeds the supremum
of true data utility `mutualInfo (privacyMechanismJointXY ρ κ)` over MINE-feasible kernels. -/
theorem minePrivacyUtilityTradeOff_le_iSup_mutualInfo (ρ : Measure (S × X))
    [IsProbabilityMeasure ρ] (TSY : Θ₁ → S × Y → ℝ) (TXY : Θ₂ → X × Y → ℝ) (ε : ℝ≥0∞)
    (hInt : ∀ κ ∈ minePrivacyFeasibleKernels ρ TSY ε,
      (∀ θ, Integrable (TXY θ) (privacyMechanismJointXY ρ κ)) ∧
      (∀ θ, Integrable (fun z ↦ Real.exp (TXY θ z))
        ((privacyMechanismJointXY ρ κ).fst.prod (privacyMechanismJointXY ρ κ).snd))) :
    minePrivacyUtilityTradeOff ρ TSY TXY ε ≤
      ⨆ κ ∈ minePrivacyFeasibleKernels ρ TSY ε, mutualInfo (privacyMechanismJointXY ρ κ) := by
  rw [minePrivacyUtilityTradeOff_def]
  refine iSup₂_le fun κ hκ ↦ ?_
  have _ : IsMarkovKernel κ := hκ.1
  obtain ⟨hρ, hprod⟩ := hInt κ hκ
  exact (neuralMutualInfoBound_le_mutualInfo (privacyMechanismJointXY ρ κ) TXY hρ hprod).trans
    (le_biSup (fun κ' ↦ mutualInfo (privacyMechanismJointXY ρ κ')) hκ)

/-- Any constant probability mechanism `Kernel.const X ν` lies in `exactPrivacyFeasibleKernels`. -/
theorem const_mem_exactPrivacyFeasibleKernels (ρ : Measure (S × X)) (ν : Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] (ε : ℝ≥0∞) :
    Kernel.const X ν ∈ exactPrivacyFeasibleKernels ρ ε := by
  rw [exactPrivacyFeasibleKernels_def]
  refine ⟨inferInstance, ?_⟩
  rw [mutualInfo_privacyMechanismJointSY_const]; exact zero_le

/-- Exact base-2 (bits) privacy-feasible Markov kernels
`{κ | IsMarkovKernel κ ∧ I^(2)(S; Y) ≤ ε}` (Section III-C, Eq. 14). -/
def exactPrivacyFeasibleKernelsBits (ρ : Measure (S × X)) (ε : ℝ≥0∞) : Set (Kernel X Y) :=
  {κ : Kernel X Y | IsMarkovKernel κ ∧ mutualInfoBits (privacyMechanismJointSY ρ κ) ≤ ε}

/-- Membership characterization for `exactPrivacyFeasibleKernelsBits`. -/
theorem mem_exactPrivacyFeasibleKernelsBits_iff {ρ : Measure (S × X)} {ε : ℝ≥0∞}
    {κ : Kernel X Y} :
    κ ∈ exactPrivacyFeasibleKernelsBits ρ ε ↔
      IsMarkovKernel κ ∧ mutualInfoBits (privacyMechanismJointSY ρ κ) ≤ ε := Iff.rfl

/-- Any constant probability mechanism `Kernel.const X ν` lies in
`exactPrivacyFeasibleKernelsBits`. -/
theorem const_mem_exactPrivacyFeasibleKernelsBits (ρ : Measure (S × X)) (ν : Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] (ε : ℝ≥0∞) :
    Kernel.const X ν ∈ exactPrivacyFeasibleKernelsBits ρ ε := by
  refine ⟨inferInstance, ?_⟩
  rw [mutualInfoBits_def, mutualInfo_privacyMechanismJointSY_const, ENNReal.zero_div]
  exact zero_le

/-- Base-2 (bits) MINE privacy-feasible Markov kernels
`{κ | IsMarkovKernel κ ∧ I_Θ^(2)(S; Y) ≤ ε}` via `neuralMutualInfoBoundBits` (Eq. 14). -/
def minePrivacyFeasibleKernelsBits (ρ : Measure (S × X)) (TSY : Θ₁ → S × Y → ℝ)
    (ε : ℝ≥0∞) : Set (Kernel X Y) :=
  {κ : Kernel X Y |
    IsMarkovKernel κ ∧ neuralMutualInfoBoundBits (privacyMechanismJointSY ρ κ) TSY ≤ ε}

/-- Membership characterization for `minePrivacyFeasibleKernelsBits`. -/
theorem mem_minePrivacyFeasibleKernelsBits_iff {ρ : Measure (S × X)} {TSY : Θ₁ → S × Y → ℝ}
    {ε : ℝ≥0∞} {κ : Kernel X Y} :
    κ ∈ minePrivacyFeasibleKernelsBits ρ TSY ε ↔
      IsMarkovKernel κ ∧ neuralMutualInfoBoundBits (privacyMechanismJointSY ρ κ) TSY ≤ ε :=
  Iff.rfl

/-- Increasing the privacy budget `ε₁ ≤ ε₂` enlarges `minePrivacyFeasibleKernelsBits`. -/
theorem minePrivacyFeasibleKernelsBits_mono (ρ : Measure (S × X)) (TSY : Θ₁ → S × Y → ℝ)
    {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    minePrivacyFeasibleKernelsBits ρ TSY ε₁ ⊆ minePrivacyFeasibleKernelsBits ρ TSY ε₂ :=
  fun _ hκ ↦ ⟨hκ.1, hκ.2.trans hε⟩

/-- **Exact-to-MINE base-2 feasibility relaxation**: every exact base-2 privacy-feasible kernel
`I^(2)(S; Y) ≤ ε` is base-2 MINE privacy-feasible whenever `TSY` and `2^TSY` are integrable. -/
theorem exactPrivacyFeasibleKernelsBits_subset_mineBits (ρ : Measure (S × X))
    [IsProbabilityMeasure ρ] (TSY : Θ₁ → S × Y → ℝ) (ε : ℝ≥0∞)
    (hInt : ∀ κ ∈ exactPrivacyFeasibleKernelsBits ρ ε,
      (∀ θ, Integrable (TSY θ) (privacyMechanismJointSY ρ κ)) ∧
      (∀ θ, Integrable (fun z ↦ (2 : ℝ) ^ (TSY θ z))
        ((privacyMechanismJointSY ρ κ).fst.prod (privacyMechanismJointSY ρ κ).snd))) :
    exactPrivacyFeasibleKernelsBits ρ ε ⊆ minePrivacyFeasibleKernelsBits ρ TSY ε := by
  intro κ hκ
  have _ : IsMarkovKernel κ := hκ.1
  obtain ⟨hρ, hprod⟩ := hInt κ hκ
  exact ⟨hκ.1, (neuralMutualInfoBoundBits_le_mutualInfoBits
    (privacyMechanismJointSY ρ κ) TSY hρ hprod).trans hκ.2⟩

/-- **Base-2 (bits) Dual MINE Privacy-Utility Trade-Off** $T_\varepsilon^{(2)}(X; Y)$
(Section III-C, Eq. 14): supremum of `neuralMutualInfoBoundBits (privacyMechanismJointXY ρ κ) TXY`
over `minePrivacyFeasibleKernelsBits ρ TSY ε`. -/
def minePrivacyUtilityTradeOffBits (ρ : Measure (S × X)) (TSY : Θ₁ → S × Y → ℝ)
    (TXY : Θ₂ → X × Y → ℝ) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ κ ∈ minePrivacyFeasibleKernelsBits ρ TSY ε,
    neuralMutualInfoBoundBits (privacyMechanismJointXY ρ κ) TXY

/-- Definitional unfolding of `minePrivacyUtilityTradeOffBits`. -/
lemma minePrivacyUtilityTradeOffBits_def (ρ : Measure (S × X)) (TSY : Θ₁ → S × Y → ℝ)
    (TXY : Θ₂ → X × Y → ℝ) (ε : ℝ≥0∞) :
    minePrivacyUtilityTradeOffBits ρ TSY TXY ε =
      ⨆ κ ∈ minePrivacyFeasibleKernelsBits ρ TSY ε,
        neuralMutualInfoBoundBits (privacyMechanismJointXY ρ κ) TXY := by rfl

/-- **Budget monotonicity of `minePrivacyUtilityTradeOffBits`** (Eq. 14, Section IV-B/C): for
`ε₁ ≤ ε₂`, `minePrivacyUtilityTradeOffBits` at `ε₁` is at most at `ε₂`. -/
theorem minePrivacyUtilityTradeOffBits_mono (ρ : Measure (S × X)) (TSY : Θ₁ → S × Y → ℝ)
    (TXY : Θ₂ → X × Y → ℝ) {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    minePrivacyUtilityTradeOffBits ρ TSY TXY ε₁ ≤
      minePrivacyUtilityTradeOffBits ρ TSY TXY ε₂ :=
  biSup_mono (minePrivacyFeasibleKernelsBits_mono ρ TSY hε)

/-- **Upper bound of `minePrivacyUtilityTradeOffBits` by exact base-2 mutual information**. -/
theorem minePrivacyUtilityTradeOffBits_le_iSup_mutualInfoBits (ρ : Measure (S × X))
    [IsProbabilityMeasure ρ] (TSY : Θ₁ → S × Y → ℝ) (TXY : Θ₂ → X × Y → ℝ) (ε : ℝ≥0∞)
    (hInt : ∀ κ ∈ minePrivacyFeasibleKernelsBits ρ TSY ε,
      (∀ θ, Integrable (TXY θ) (privacyMechanismJointXY ρ κ)) ∧
      (∀ θ, Integrable (fun z ↦ (2 : ℝ) ^ (TXY θ z))
        ((privacyMechanismJointXY ρ κ).fst.prod (privacyMechanismJointXY ρ κ).snd))) :
    minePrivacyUtilityTradeOffBits ρ TSY TXY ε ≤
      ⨆ κ ∈ minePrivacyFeasibleKernelsBits ρ TSY ε,
        mutualInfoBits (privacyMechanismJointXY ρ κ) := by
  refine iSup₂_le fun κ hκ ↦ ?_
  have _ : IsMarkovKernel κ := hκ.1
  obtain ⟨hρ, hprod⟩ := hInt κ hκ
  exact (neuralMutualInfoBoundBits_le_mutualInfoBits
      (privacyMechanismJointXY ρ κ) TXY hρ hprod).trans
    (le_biSup (fun κ' ↦ mutualInfoBits (privacyMechanismJointXY ρ κ')) hκ)

end MeasurePrivacyTradeOff

section MeasurePrivacyTradeOffExplicitOutput

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]

/-- **Measure-theoretic Exact Dual Privacy-Utility Trade-Off** (Section III-C, Eq. 14):
$\sup_{\kappa : \text{Markov},\, I(S; Y) \le \varepsilon} I(X; Y) \in [0, \infty]$. -/
def measurePrivacyUtilityTradeOff (Y : Type*) [MeasurableSpace Y] (ρ : Measure (S × X))
    (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ κ ∈ exactPrivacyFeasibleKernels (Y := Y) ρ ε, mutualInfo (privacyMechanismJointXY ρ κ)

/-- Definitional unfolding of `measurePrivacyUtilityTradeOff`. -/
lemma measurePrivacyUtilityTradeOff_def (Y : Type*) [MeasurableSpace Y] (ρ : Measure (S × X))
    (ε : ℝ≥0∞) :
    measurePrivacyUtilityTradeOff Y ρ ε =
      ⨆ κ ∈ exactPrivacyFeasibleKernels (Y := Y) ρ ε,
        mutualInfo (privacyMechanismJointXY ρ κ) := by rfl

/-- **Budget monotonicity of `measurePrivacyUtilityTradeOff`**: for `ε₁ ≤ ε₂`,
`measurePrivacyUtilityTradeOff Y ρ ε₁ ≤ measurePrivacyUtilityTradeOff Y ρ ε₂`. -/
theorem measurePrivacyUtilityTradeOff_mono (Y : Type*) [MeasurableSpace Y] (ρ : Measure (S × X))
    {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    measurePrivacyUtilityTradeOff Y ρ ε₁ ≤ measurePrivacyUtilityTradeOff Y ρ ε₂ := by
  rw [measurePrivacyUtilityTradeOff_def, measurePrivacyUtilityTradeOff_def]
  exact biSup_mono fun _ hκ ↦ ⟨hκ.1, hκ.2.trans hε⟩

/-- **Measure-theoretic Base-2 (bits) Exact Dual Privacy-Utility Trade-Off** (Section III-C,
Eq. 14): $\sup_{\kappa : \text{Markov},\, I^{(2)}(S; Y) \le \varepsilon} I^{(2)}(X; Y)$. -/
def measurePrivacyUtilityTradeOffBits (Y : Type*) [MeasurableSpace Y] (ρ : Measure (S × X))
    (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ κ ∈ exactPrivacyFeasibleKernelsBits (Y := Y) ρ ε, mutualInfoBits (privacyMechanismJointXY ρ κ)

/-- Definitional unfolding of `measurePrivacyUtilityTradeOffBits`. -/
lemma measurePrivacyUtilityTradeOffBits_def (Y : Type*) [MeasurableSpace Y] (ρ : Measure (S × X))
    (ε : ℝ≥0∞) :
    measurePrivacyUtilityTradeOffBits Y ρ ε =
      ⨆ κ ∈ exactPrivacyFeasibleKernelsBits (Y := Y) ρ ε,
        mutualInfoBits (privacyMechanismJointXY ρ κ) := by rfl

/-- **Budget monotonicity of `measurePrivacyUtilityTradeOffBits`**: for `ε₁ ≤ ε₂`,
`measurePrivacyUtilityTradeOffBits` at `ε₁` is at most at `ε₂`. -/
theorem measurePrivacyUtilityTradeOffBits_mono (Y : Type*) [MeasurableSpace Y]
    (ρ : Measure (S × X)) {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    measurePrivacyUtilityTradeOffBits Y ρ ε₁ ≤ measurePrivacyUtilityTradeOffBits Y ρ ε₂ :=
  biSup_mono fun _ hκ ↦ ⟨hκ.1, hκ.2.trans hε⟩

end MeasurePrivacyTradeOffExplicitOutput

section MeasurePrivacyNonVacuity

private lemma measurable_diagBool : Measurable (fun b : Bool ↦ (b, b)) :=
  measurable_of_finite _

private lemma privacyMechanismJointSY_diagonalBoolMeasure (κ : Kernel Bool Bool)
    [IsSFiniteKernel κ] :
    privacyMechanismJointSY diagonalBoolMeasure κ =
      privacyMechanismJointXY diagonalBoolMeasure κ := by
  rw [privacyMechanismJointSY_def, privacyMechanismJointXY_def, snd_diagonalBoolMeasure]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.compProd_apply hs,
    diagonalBoolMeasure_def, lintegral_map (Kernel.measurable_coe _ hs) measurable_diagBool]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_apply hs,
    lintegral_dirac' _ (measurable_of_finite _)]

private lemma privacyMechanismJointXY_diagonalBoolMeasure_id :
    privacyMechanismJointXY diagonalBoolMeasure Kernel.id = diagonalBoolMeasure := by
  rw [privacyMechanismJointXY_def, snd_diagonalBoolMeasure, diagonalBoolMeasure_def]
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply measurable_diagBool hs,
    ← lintegral_indicator_one (hs.preimage measurable_diagBool)]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.id_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hx : (x, x) ∈ s <;> simp [hx]

private lemma eq_id_of_hamming_lintegral_nonpos (κ : Kernel Bool Bool) [IsMarkovKernel κ]
    (h0 : ∫⁻ z : Bool × Bool, (if z.1 = z.2 then (0 : ℝ≥0∞) else 1)
        ∂(privacyMechanismJointXY diagonalBoolMeasure κ) ≤ 0) :
    κ = Kernel.id := by
  let S_neq : Set (Bool × Bool) := {z : Bool × Bool | z.1 ≠ z.2}
  have hEq : (fun z : Bool × Bool ↦ if z.1 = z.2 then (0 : ℝ≥0∞) else 1) =
      S_neq.indicator 1 := by
    ext z
    by_cases h : z.1 = z.2 <;> simp [S_neq, h]
  rw [hEq, lintegral_indicator_one MeasurableSet.of_discrete, privacyMechanismJointXY_def,
    snd_diagonalBoolMeasure, Measure.compProd_apply MeasurableSet.of_discrete,
    uniformBoolMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_finite _), lintegral_dirac' _ (measurable_of_finite _),
    nonpos_iff_eq_zero] at h0
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  have hboth := add_eq_zero.mp h0
  have hfalse : κ false (Prod.mk false ⁻¹' S_neq) = 0 :=
    (mul_eq_zero.mp hboth.1).resolve_left hhalf
  have htrue : κ true (Prod.mk true ⁻¹' S_neq) = 0 :=
    (mul_eq_zero.mp hboth.2).resolve_left hhalf
  have hnotb : ∀ b : Bool, κ b {!b} = 0 := by
    intro b
    cases b
    · convert hfalse using 2; ext y; cases y <;> simp [S_neq]
    · convert htrue using 2; ext y; cases y <;> simp [S_neq]
  ext b s hs
  have huniv : ({b} : Set Bool) ∪ {!b} = Set.univ := by
    ext y; cases b <;> cases y <;> simp
  have hdisj : Disjoint ({b} : Set Bool) {!b} := by
    rw [Set.disjoint_singleton]; cases b <;> decide
  have hkb : κ b {b} = 1 := by
    have hsum : κ b {b} + κ b {!b} = 1 := by
      rw [← measure_union hdisj MeasurableSet.of_discrete, huniv, measure_univ]
    rw [hnotb b, add_zero] at hsum
    exact hsum
  rw [Kernel.id_apply, Measure.dirac_apply' _ hs]
  by_cases hb : b ∈ s
  · rw [Set.indicator_of_mem hb, Pi.one_apply]
    exact le_antisymm ((measure_mono (Set.subset_univ s)).trans measure_univ.le)
      (hkb ▸ measure_mono (Set.singleton_subset_iff.mpr hb))
  · rw [Set.indicator_of_notMem hb]
    have hsub : s ⊆ {!b} := by
      intro y hy
      simp only [Set.mem_singleton_iff]
      cases b <;> cases y <;> simp_all
    exact le_antisymm ((measure_mono hsub).trans (hnotb b).le) zero_le

private lemma neuralMutualInfoBound_diagonalBoolMeasure_pos :
    0 < neuralMutualInfoBound diagonalBoolMeasure
      (fun (θ : ℝ) (z : Bool × Bool) ↦ if z.1 = z.2 then θ else 0) := by
  let T : ℝ → Bool × Bool → ℝ := fun θ z ↦ if z.1 = z.2 then θ else 0
  have hdiag : ∫ z, T 1 z ∂diagonalBoolMeasure = 1 := by
    rw [diagonalBoolMeasure_def,
      integral_map measurable_diagBool.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    simp only [T, ↓reduceIte, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
  have hinner : ∀ a : Bool,
      ∫ b, Real.exp (T 1 (a, b)) ∂uniformBoolMeasure = (Real.exp 1 + 1) / 2 := by
    intro a
    rw [uniformBoolMeasure_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    cases a <;> simp [T, NNReal.smul_def] <;> ring
  have hprod : ∫ z, Real.exp (T 1 z)
      ∂(diagonalBoolMeasure.fst.prod diagonalBoolMeasure.snd) = (Real.exp 1 + 1) / 2 := by
    rw [fst_diagonalBoolMeasure, snd_diagonalBoolMeasure, integral_prod _ Integrable.of_finite]
    simp_rw [hinner]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
  have hdv_pos : 0 < ∫ z, T 1 z ∂diagonalBoolMeasure -
      Real.log (∫ z, Real.exp (T 1 z)
        ∂(diagonalBoolMeasure.fst.prod diagonalBoolMeasure.snd)) := by
    rw [hdiag, hprod]
    have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hlt : (Real.exp 1 + 1) / 2 < Real.exp 1 := by linarith
    have hlog_lt : Real.log ((Real.exp 1 + 1) / 2) < 1 := by
      calc Real.log ((Real.exp 1 + 1) / 2) < Real.log (Real.exp 1) :=
            Real.log_lt_log (by linarith) hlt
        _ = 1 := Real.log_exp 1
    linarith
  rw [neuralMutualInfoBound_def]
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hdv_pos)
    (le_iSup (fun θ : ℝ ↦ ENNReal.ofReal (∫ z, T θ z ∂diagonalBoolMeasure -
      Real.log (∫ z, Real.exp (T θ z)
        ∂(diagonalBoolMeasure.fst.prod diagonalBoolMeasure.snd)))) 1)

/-- **Intended-domain non-vacuity of the measure-theoretic primal privacy funnel**: on `Bool`
with `ρ = diagonalBoolMeasure` and Hamming distortion `d x y = if x = y then 0 else 1`, the
primal privacy funnel equals `ENNReal.ofReal (Real.log 2) > 0` at `D = 0` and vanishes at `D = 1`.
-/
theorem exists_nontrivial_measurePrimalPrivacyFunnel :
    ∃ (ρ : Measure (Bool × Bool)) (d : Bool → Bool → ℝ≥0∞),
      IsProbabilityMeasure ρ ∧
      measurePrimalPrivacyFunnel ρ d 0 = ENNReal.ofReal (Real.log 2) ∧
      0 < measurePrimalPrivacyFunnel ρ d 0 ∧
      measurePrimalPrivacyFunnel ρ d 1 = 0 := by
  let ρ : Measure (Bool × Bool) := diagonalBoolMeasure
  let d : Bool → Bool → ℝ≥0∞ := fun x y ↦ if x = y then 0 else 1
  have h0_eq : measurePrimalPrivacyFunnel ρ d 0 = ENNReal.ofReal (Real.log 2) := by
    rw [measurePrimalPrivacyFunnel_def]
    refine le_antisymm ?_ ?_
    · have hid_mem : Kernel.id ∈ distortionFeasibleKernels ρ d 0 := by
        rw [distortionFeasibleKernels_def, Set.mem_ofPred_eq]
        refine ⟨inferInstance, ?_⟩
        rw [privacyMechanismJointXY_diagonalBoolMeasure_id, diagonalBoolMeasure_def,
          lintegral_map (measurable_of_finite _) measurable_diagBool]
        simp [d]
      calc ⨅ κ ∈ distortionFeasibleKernels ρ d 0, mutualInfo (privacyMechanismJointSY ρ κ)
          ≤ mutualInfo (privacyMechanismJointSY ρ Kernel.id) :=
            biInf_le (fun κ ↦ mutualInfo (privacyMechanismJointSY ρ κ)) hid_mem
        _ = ENNReal.ofReal (Real.log 2) := by
            rw [privacyMechanismJointSY_diagonalBoolMeasure,
              privacyMechanismJointXY_diagonalBoolMeasure_id, mutualInfo_diagonalBoolMeasure]
    · refine le_iInf₂ fun κ hκ ↦ ?_
      rw [distortionFeasibleKernels_def, Set.mem_ofPred_eq] at hκ
      have _ : IsMarkovKernel κ := hκ.1
      have hκ_eq : κ = Kernel.id := eq_id_of_hamming_lintegral_nonpos κ hκ.2
      rw [hκ_eq, privacyMechanismJointSY_diagonalBoolMeasure,
        privacyMechanismJointXY_diagonalBoolMeasure_id, mutualInfo_diagonalBoolMeasure]
  have h1_eq : measurePrimalPrivacyFunnel ρ d 1 = 0 := by
    rw [measurePrimalPrivacyFunnel_def, ← nonpos_iff_eq_zero]
    have hconst_mem : Kernel.const Bool uniformBoolMeasure ∈ distortionFeasibleKernels ρ d 1 := by
      rw [distortionFeasibleKernels_def, Set.mem_ofPred_eq]
      refine ⟨inferInstance, ?_⟩
      calc ∫⁻ z, d z.1 z.2 ∂(privacyMechanismJointXY ρ (Kernel.const Bool uniformBoolMeasure))
          ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(privacyMechanismJointXY ρ (Kernel.const Bool uniformBoolMeasure)) :=
            lintegral_mono fun z ↦ by dsimp only [d]; split_ifs <;> simp
        _ = 1 := by simp
    calc ⨅ κ ∈ distortionFeasibleKernels ρ d 1, mutualInfo (privacyMechanismJointSY ρ κ)
        ≤ mutualInfo (privacyMechanismJointSY ρ (Kernel.const Bool uniformBoolMeasure)) :=
          biInf_le (fun κ ↦ mutualInfo (privacyMechanismJointSY ρ κ)) hconst_mem
      _ = 0 := mutualInfo_privacyMechanismJointSY_const ρ uniformBoolMeasure
  exact ⟨ρ, d, inferInstance, h0_eq,
    h0_eq.symm ▸ ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two), h1_eq⟩

/-- **Intended-domain non-vacuity of the measure-theoretic exact dual trade-off**: on `Bool`
with `ρ = diagonalBoolMeasure` and `ε = ENNReal.ofReal (Real.log 2)`, the exact dual trade-off
vanishes at `0` and attains `ENNReal.ofReal (Real.log 2) ∈ (0, ∞)` at `ε`. -/
theorem exists_nontrivial_measurePrivacyUtilityTradeOff :
    ∃ (ρ : Measure (Bool × Bool)) (ε : ℝ≥0∞),
      IsProbabilityMeasure ρ ∧
      measurePrivacyUtilityTradeOff Bool ρ 0 = 0 ∧
      measurePrivacyUtilityTradeOff Bool ρ ε = ENNReal.ofReal (Real.log 2) ∧
      0 < measurePrivacyUtilityTradeOff Bool ρ ε ∧
      measurePrivacyUtilityTradeOff Bool ρ ε < ∞ := by
  let ρ : Measure (Bool × Bool) := diagonalBoolMeasure
  let ε : ℝ≥0∞ := ENNReal.ofReal (Real.log 2)
  have hle : ∀ δ : ℝ≥0∞, measurePrivacyUtilityTradeOff Bool ρ δ ≤ δ := fun δ ↦ by
    rw [measurePrivacyUtilityTradeOff_def]
    refine iSup₂_le fun κ hκ ↦ ?_
    have _ : IsMarkovKernel κ := hκ.1
    rw [← privacyMechanismJointSY_diagonalBoolMeasure κ]
    exact hκ.2
  have h0 : measurePrivacyUtilityTradeOff Bool ρ 0 = 0 := nonpos_iff_eq_zero.mp (hle 0)
  have hε : measurePrivacyUtilityTradeOff Bool ρ ε = ε := by
    refine le_antisymm (hle ε) ?_
    have hid_mem : Kernel.id ∈ exactPrivacyFeasibleKernels (Y := Bool) ρ ε := by
      rw [exactPrivacyFeasibleKernels_def, Set.mem_ofPred_eq]
      refine ⟨inferInstance, ?_⟩
      rw [privacyMechanismJointSY_diagonalBoolMeasure,
        privacyMechanismJointXY_diagonalBoolMeasure_id, mutualInfo_diagonalBoolMeasure]
    rw [measurePrivacyUtilityTradeOff_def]
    calc ε = mutualInfo (privacyMechanismJointXY ρ Kernel.id) := by
          rw [privacyMechanismJointXY_diagonalBoolMeasure_id, mutualInfo_diagonalBoolMeasure]
      _ ≤ ⨆ κ ∈ exactPrivacyFeasibleKernels (Y := Bool) ρ ε,
            mutualInfo (privacyMechanismJointXY ρ κ) :=
          le_biSup (fun κ ↦ mutualInfo (privacyMechanismJointXY ρ κ)) hid_mem
  exact ⟨ρ, ε, inferInstance, h0, hε,
    hε.symm ▸ ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two), hε.symm ▸ ENNReal.ofReal_lt_top⟩

/-- **Intended-domain non-vacuity of the Dual MINE Privacy-Utility Trade-Off**: on `Bool` with
`ρ = diagonalBoolMeasure`, `TSY = TXY = fun θ z ↦ if z.1 = z.2 then θ else 0`, and
`ε = ENNReal.ofReal (Real.log 2)`, the joint integrability hypotheses of
`exactPrivacyFeasibleKernels_subset_mine` and `minePrivacyUtilityTradeOff_le_iSup_mutualInfo`
hold, the MINE-feasible set is nonempty, and the dual MINE trade-off lies strictly in
`(0, ENNReal.ofReal (Real.log 2)] ⊂ (0, ∞)`. -/
theorem exists_nontrivial_minePrivacyUtilityTradeOff :
    ∃ (ρ : Measure (Bool × Bool)) (TSY TXY : ℝ → Bool × Bool → ℝ) (ε : ℝ≥0∞),
      IsProbabilityMeasure ρ ∧
      (∀ κ ∈ exactPrivacyFeasibleKernels ρ ε,
        (∀ θ, Integrable (TSY θ) (privacyMechanismJointSY ρ κ)) ∧
        (∀ θ, Integrable (fun z ↦ Real.exp (TSY θ z))
          ((privacyMechanismJointSY ρ κ).fst.prod (privacyMechanismJointSY ρ κ).snd))) ∧
      (∀ κ ∈ minePrivacyFeasibleKernels ρ TSY ε,
        (∀ θ, Integrable (TXY θ) (privacyMechanismJointXY ρ κ)) ∧
        (∀ θ, Integrable (fun z ↦ Real.exp (TXY θ z))
          ((privacyMechanismJointXY ρ κ).fst.prod (privacyMechanismJointXY ρ κ).snd))) ∧
      (minePrivacyFeasibleKernels ρ TSY ε).Nonempty ∧
      0 < minePrivacyUtilityTradeOff ρ TSY TXY ε ∧
      minePrivacyUtilityTradeOff ρ TSY TXY ε ≤ ENNReal.ofReal (Real.log 2) ∧
      minePrivacyUtilityTradeOff ρ TSY TXY ε < ∞ := by
  let ρ : Measure (Bool × Bool) := diagonalBoolMeasure
  let TSY : ℝ → Bool × Bool → ℝ := fun θ z ↦ if z.1 = z.2 then θ else 0
  let ε : ℝ≥0∞ := ENNReal.ofReal (Real.log 2)
  have hIntSY : ∀ κ ∈ exactPrivacyFeasibleKernels ρ ε,
      (∀ θ, Integrable (TSY θ) (privacyMechanismJointSY ρ κ)) ∧
      (∀ θ, Integrable (fun z ↦ Real.exp (TSY θ z))
        ((privacyMechanismJointSY ρ κ).fst.prod (privacyMechanismJointSY ρ κ).snd)) := by
    intro κ hκ
    have _ : IsMarkovKernel κ := hκ.1
    exact ⟨fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite⟩
  have hIntXY : ∀ κ ∈ minePrivacyFeasibleKernels ρ TSY ε,
      (∀ θ, Integrable (TSY θ) (privacyMechanismJointXY ρ κ)) ∧
      (∀ θ, Integrable (fun z ↦ Real.exp (TSY θ z))
        ((privacyMechanismJointXY ρ κ).fst.prod (privacyMechanismJointXY ρ κ).snd)) := by
    intro κ hκ
    have _ : IsMarkovKernel κ := hκ.1
    exact ⟨fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite⟩
  have hid_exact : Kernel.id ∈ exactPrivacyFeasibleKernels ρ ε := by
    rw [exactPrivacyFeasibleKernels_def, Set.mem_ofPred_eq]
    refine ⟨inferInstance, ?_⟩
    rw [privacyMechanismJointSY_diagonalBoolMeasure,
      privacyMechanismJointXY_diagonalBoolMeasure_id, mutualInfo_diagonalBoolMeasure]
  have hid_mine : Kernel.id ∈ minePrivacyFeasibleKernels ρ TSY ε :=
    exactPrivacyFeasibleKernels_subset_mine ρ TSY ε hIntSY hid_exact
  have hpos : 0 < minePrivacyUtilityTradeOff ρ TSY TSY ε := by
    rw [minePrivacyUtilityTradeOff_def]
    refine lt_of_lt_of_le ?_
      (le_biSup (fun κ ↦ neuralMutualInfoBound (privacyMechanismJointXY ρ κ) TSY) hid_mine)
    rw [privacyMechanismJointXY_diagonalBoolMeasure_id]
    exact neuralMutualInfoBound_diagonalBoolMeasure_pos
  have hle : minePrivacyUtilityTradeOff ρ TSY TSY ε ≤ ENNReal.ofReal (Real.log 2) := by
    calc minePrivacyUtilityTradeOff ρ TSY TSY ε
        ≤ ⨆ κ ∈ minePrivacyFeasibleKernels ρ TSY ε,
            mutualInfo (privacyMechanismJointXY ρ κ) :=
          minePrivacyUtilityTradeOff_le_iSup_mutualInfo ρ TSY TSY ε hIntXY
      _ ≤ ENNReal.ofReal (Real.log 2) := by
          refine iSup₂_le fun κ hκ ↦ ?_
          have _ : IsMarkovKernel κ := hκ.1
          rw [← privacyMechanismJointSY_diagonalBoolMeasure κ]
          exact (mutualInfo_privacyMechanismJointSY_le_source ρ κ).trans
            mutualInfo_diagonalBoolMeasure.le
  exact ⟨ρ, TSY, TSY, ε, inferInstance, hIntSY, hIntXY, ⟨Kernel.id, hid_mine⟩, hpos, hle,
    lt_of_le_of_lt hle ENNReal.ofReal_lt_top⟩

private lemma mutualInfoBits_diagonalBoolMeasure :
    mutualInfoBits diagonalBoolMeasure = 1 := by
  rw [mutualInfoBits_def, mutualInfo_diagonalBoolMeasure,
    ENNReal.div_self (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne' ENNReal.ofReal_ne_top]

private lemma neuralMutualInfoBoundBits_diagonalBoolMeasure_pos :
    0 < neuralMutualInfoBoundBits diagonalBoolMeasure
      (fun (θ : ℝ) (z : Bool × Bool) ↦ if z.1 = z.2 then θ else 0) := by
  let T : ℝ → Bool × Bool → ℝ := fun θ z ↦ if z.1 = z.2 then θ else 0
  have hdiag : ∫ z, T 1 z ∂diagonalBoolMeasure = 1 := by
    rw [diagonalBoolMeasure_def,
      integral_map measurable_diagBool.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    simp only [T, ↓reduceIte, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
  have hinner : ∀ a : Bool,
      ∫ b, (2 : ℝ) ^ (T 1 (a, b)) ∂uniformBoolMeasure = (2 + 1) / 2 := fun a ↦ by
    rw [uniformBoolMeasure_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    cases a <;> simp [T, NNReal.smul_def] <;> ring
  have hprod : ∫ z, (2 : ℝ) ^ (T 1 z)
      ∂(diagonalBoolMeasure.fst.prod diagonalBoolMeasure.snd) = (2 + 1) / 2 := by
    rw [fst_diagonalBoolMeasure, snd_diagonalBoolMeasure, integral_prod _ Integrable.of_finite]
    simp_rw [hinner]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
  have hdv_pos : 0 < ∫ z, T 1 z ∂diagonalBoolMeasure -
      Real.logb 2 (∫ z, (2 : ℝ) ^ (T 1 z)
        ∂(diagonalBoolMeasure.fst.prod diagonalBoolMeasure.snd)) := by
    rw [hdiag, hprod]
    have hlt : Real.logb 2 ((2 + 1 : ℝ) / 2) < 1 :=
      (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)).trans_eq
        (Real.logb_self_eq_one one_lt_two)
    linarith
  rw [neuralMutualInfoBoundBits_def]
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hdv_pos)
    (le_iSup (fun θ : ℝ ↦ ENNReal.ofReal (∫ z, T θ z ∂diagonalBoolMeasure -
      Real.logb 2 (∫ z, (2 : ℝ) ^ (T θ z)
        ∂(diagonalBoolMeasure.fst.prod diagonalBoolMeasure.snd)))) 1)

/-- **Intended-domain non-vacuity of the measure-theoretic base-2 exact dual trade-off**:
on `Bool` with `ρ = diagonalBoolMeasure` and `ε = 1` bit, `measurePrivacyUtilityTradeOffBits`
vanishes at `0` and attains `1 ∈ (0, ∞)` at `ε = 1`. -/
theorem exists_nontrivial_measurePrivacyUtilityTradeOffBits :
    ∃ (ρ : Measure (Bool × Bool)) (ε : ℝ≥0∞),
      IsProbabilityMeasure ρ ∧ measurePrivacyUtilityTradeOffBits Bool ρ 0 = 0 ∧
      measurePrivacyUtilityTradeOffBits Bool ρ ε = 1 ∧
      0 < measurePrivacyUtilityTradeOffBits Bool ρ ε ∧
      measurePrivacyUtilityTradeOffBits Bool ρ ε < ∞ := by
  let ρ : Measure (Bool × Bool) := diagonalBoolMeasure
  have hle : ∀ δ : ℝ≥0∞, measurePrivacyUtilityTradeOffBits Bool ρ δ ≤ δ := fun δ ↦
    iSup₂_le fun κ hκ ↦ by
      have _ : IsMarkovKernel κ := hκ.1
      rw [← privacyMechanismJointSY_diagonalBoolMeasure κ]; exact hκ.2
  have h1 : measurePrivacyUtilityTradeOffBits Bool ρ 1 = 1 := by
    refine le_antisymm (hle 1) ?_
    have hid_mem : Kernel.id ∈ exactPrivacyFeasibleKernelsBits (Y := Bool) ρ 1 :=
      ⟨inferInstance, by
        rw [privacyMechanismJointSY_diagonalBoolMeasure,
          privacyMechanismJointXY_diagonalBoolMeasure_id, mutualInfoBits_diagonalBoolMeasure]⟩
    calc (1 : ℝ≥0∞) = mutualInfoBits (privacyMechanismJointXY ρ Kernel.id) := by
          rw [privacyMechanismJointXY_diagonalBoolMeasure_id, mutualInfoBits_diagonalBoolMeasure]
      _ ≤ _ := le_biSup (fun κ ↦ mutualInfoBits (privacyMechanismJointXY ρ κ)) hid_mem
  exact ⟨ρ, 1, inferInstance, nonpos_iff_eq_zero.mp (hle 0), h1,
    h1.symm ▸ zero_lt_one, h1.symm ▸ ENNReal.one_lt_top⟩

/-- **Intended-domain non-vacuity of the base-2 Dual MINE Privacy-Utility Trade-Off**: on `Bool`
with `ρ = diagonalBoolMeasure`, `TSY = TXY = fun θ z ↦ if z.1 = z.2 then θ else 0`, and
`ε = 1` bit, the integrability hypotheses hold, the feasible set is nonempty, and
`minePrivacyUtilityTradeOffBits ρ TSY TXY 1 ∈ (0, 1] ⊂ (0, ∞)`. -/
theorem exists_nontrivial_minePrivacyUtilityTradeOffBits :
    ∃ (ρ : Measure (Bool × Bool)) (TSY TXY : ℝ → Bool × Bool → ℝ) (ε : ℝ≥0∞),
      IsProbabilityMeasure ρ ∧
      (∀ κ ∈ exactPrivacyFeasibleKernelsBits ρ ε,
        (∀ θ, Integrable (TSY θ) (privacyMechanismJointSY ρ κ)) ∧
        (∀ θ, Integrable (fun z ↦ (2 : ℝ) ^ (TSY θ z))
          ((privacyMechanismJointSY ρ κ).fst.prod (privacyMechanismJointSY ρ κ).snd))) ∧
      (∀ κ ∈ minePrivacyFeasibleKernelsBits ρ TSY ε,
        (∀ θ, Integrable (TXY θ) (privacyMechanismJointXY ρ κ)) ∧
        (∀ θ, Integrable (fun z ↦ (2 : ℝ) ^ (TXY θ z))
          ((privacyMechanismJointXY ρ κ).fst.prod (privacyMechanismJointXY ρ κ).snd))) ∧
      (minePrivacyFeasibleKernelsBits ρ TSY ε).Nonempty ∧
      0 < minePrivacyUtilityTradeOffBits ρ TSY TXY ε ∧
      minePrivacyUtilityTradeOffBits ρ TSY TXY ε ≤ 1 ∧
      minePrivacyUtilityTradeOffBits ρ TSY TXY ε < ∞ := by
  let ρ : Measure (Bool × Bool) := diagonalBoolMeasure
  let TSY : ℝ → Bool × Bool → ℝ := fun θ z ↦ if z.1 = z.2 then θ else 0
  have hIntSY : ∀ κ ∈ exactPrivacyFeasibleKernelsBits ρ 1,
      (∀ θ, Integrable (TSY θ) (privacyMechanismJointSY ρ κ)) ∧
      (∀ θ, Integrable (fun z ↦ (2 : ℝ) ^ (TSY θ z))
        ((privacyMechanismJointSY ρ κ).fst.prod (privacyMechanismJointSY ρ κ).snd)) :=
    fun κ hκ ↦ let _ := hκ.1; ⟨fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite⟩
  have hIntXY : ∀ κ ∈ minePrivacyFeasibleKernelsBits ρ TSY 1,
      (∀ θ, Integrable (TSY θ) (privacyMechanismJointXY ρ κ)) ∧
      (∀ θ, Integrable (fun z ↦ (2 : ℝ) ^ (TSY θ z))
        ((privacyMechanismJointXY ρ κ).fst.prod (privacyMechanismJointXY ρ κ).snd)) := by
    intro κ hκ
    have _ : IsMarkovKernel κ := hκ.1
    exact ⟨fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite⟩
  have hid_mine : Kernel.id ∈ minePrivacyFeasibleKernelsBits ρ TSY 1 :=
    exactPrivacyFeasibleKernelsBits_subset_mineBits ρ TSY 1 hIntSY ⟨inferInstance, by
      rw [privacyMechanismJointSY_diagonalBoolMeasure,
        privacyMechanismJointXY_diagonalBoolMeasure_id, mutualInfoBits_diagonalBoolMeasure]⟩
  have hpos : 0 < minePrivacyUtilityTradeOffBits ρ TSY TSY 1 := by
    refine lt_of_lt_of_le ?_
      (le_biSup (fun κ ↦ neuralMutualInfoBoundBits (privacyMechanismJointXY ρ κ) TSY) hid_mine)
    rw [privacyMechanismJointXY_diagonalBoolMeasure_id]
    exact neuralMutualInfoBoundBits_diagonalBoolMeasure_pos
  have hle : minePrivacyUtilityTradeOffBits ρ TSY TSY 1 ≤ 1 := by
    refine (minePrivacyUtilityTradeOffBits_le_iSup_mutualInfoBits ρ TSY TSY 1 hIntXY).trans ?_
    refine iSup₂_le fun κ hκ ↦ ?_
    have _ : IsMarkovKernel κ := hκ.1
    rw [← privacyMechanismJointSY_diagonalBoolMeasure κ, mutualInfoBits_def]
    exact ENNReal.div_le_of_le_mul (by
      simpa using (mutualInfo_privacyMechanismJointSY_le_source ρ κ).trans
        mutualInfo_diagonalBoolMeasure.le)
  exact ⟨ρ, TSY, TSY, 1, inferInstance, hIntSY, hIntXY, ⟨Kernel.id, hid_mine⟩, hpos, hle,
    lt_of_le_of_lt hle ENNReal.one_lt_top⟩

end MeasurePrivacyNonVacuity

/-! ### Section III-C: Discrete Markov Chain, Primal Funnel, and Exact Dual Trade-Off -/

section DiscreteMarkovChainAndPrivacyFunnel

variable {S X Y : Type*}

/-- Induced discrete joint PMF of $(S, Y)$ under $S \to X \to Y$ generated by `pSX : PMF (S × X)`
and `W : DiscreteChannel X Y`. -/
abbrev discretePrivacyJointSY (pSX : PMF (S × X)) (W : DiscreteChannel X Y) : PMF (S × Y) :=
  PaperLib.InformationTheory.discretePrivacyJointSY pSX W

/-- Definitional unfolding of `discretePrivacyJointSY`. -/
lemma discretePrivacyJointSY_def (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyJointSY pSX W = pSX.bind fun sx ↦ (W sx.2).map (Prod.mk sx.1) :=
  PaperLib.InformationTheory.discretePrivacyJointSY_def pSX W

/-- On a finite alphabet `X`, `discretePrivacyJointSY pSX W (s, y) = ∑ x : X, pSX (s, x) * W x y`.
-/
theorem discretePrivacyJointSY_apply [Fintype X] (pSX : PMF (S × X)) (W : DiscreteChannel X Y)
    (s : S) (y : Y) :
    discretePrivacyJointSY pSX W (s, y) = ∑ x : X, pSX (s, x) * W x y :=
  PaperLib.InformationTheory.discretePrivacyJointSY_apply pSX W s y

/-- Product-element evaluation of `discretePrivacyJointSY pSX W` at `z : S × Y`. -/
theorem discretePrivacyJointSY_apply_prod [Fintype X] (pSX : PMF (S × X))
    (W : DiscreteChannel X Y) (z : S × Y) :
    discretePrivacyJointSY pSX W z = ∑ x : X, pSX (z.1, x) * W x z.2 :=
  PaperLib.InformationTheory.discretePrivacyJointSY_apply_prod pSX W z

/-- First marginal of `discretePrivacyJointSY pSX W` on $S$ equals `pSX.map Prod.fst`. -/
theorem map_fst_discretePrivacyJointSY (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    (discretePrivacyJointSY pSX W).map Prod.fst = pSX.map Prod.fst :=
  PaperLib.InformationTheory.map_fst_discretePrivacyJointSY pSX W

/-- Second marginal of `discretePrivacyJointSY pSX W` on $Y$ equals
`channelOutputPMF (pSX.map Prod.snd) W`. -/
theorem map_snd_discretePrivacyJointSY (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    (discretePrivacyJointSY pSX W).map Prod.snd = channelOutputPMF (pSX.map Prod.snd) W :=
  PaperLib.InformationTheory.map_snd_discretePrivacyJointSY pSX W

/-- Linearity of `discretePrivacyJointSY` in convex mixtures of discrete privacy channels. -/
theorem discretePrivacyJointSY_channelMix {a b : ℝ≥0} (hab : a + b = 1)
    (pSX : PMF (S × X)) (W₁ W₂ : DiscreteChannel X Y) :
    discretePrivacyJointSY pSX (channelMix hab W₁ W₂) =
      (discretePrivacyJointSY pSX W₁).mix hab (discretePrivacyJointSY pSX W₂) :=
  PaperLib.InformationTheory.discretePrivacyJointSY_channelMix hab pSX W₁ W₂

/-- When $S = X$ with diagonal joint prior `pX.map (fun x ↦ (x, x))`, `discretePrivacyJointSY`
reduces to `channelJointPMF pX W`. -/
theorem discretePrivacyJointSY_diag (pX : PMF X) (W : DiscreteChannel X Y) :
    discretePrivacyJointSY (pX.map fun x ↦ (x, x)) W = channelJointPMF pX W :=
  PaperLib.InformationTheory.discretePrivacyJointSY_diag pX W

private lemma map_snd_diag (pX : PMF X) : (pX.map fun x ↦ (x, x)).map Prod.snd = pX := by
  rw [PMF.map_comp, show (Prod.snd ∘ fun x : X ↦ (x, x)) = id from rfl, PMF.map_id]

private lemma log_two_pos_put : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Discrete privacy leakage $\Delta C = I(S; Y)$ (in nats, Eq. (6) and Eq. (13)) on measurable
spaces `S` and `Y`. -/
abbrev discretePrivacyLeakageNat [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) : ℝ :=
  PaperLib.InformationTheory.discretePrivacyLeakageNat pSX W

/-- Definitional unfolding of `discretePrivacyLeakageNat`. -/
lemma discretePrivacyLeakageNat_def [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageNat pSX W =
      (mutualInfo (discretePrivacyJointSY pSX W).toMeasure).toReal :=
  PaperLib.InformationTheory.discretePrivacyLeakageNat_def pSX W

/-- **Eq. (13) objective identification**: the discrete privacy leakage objective
`discretePrivacyLeakageNat pSX W` coincides with the expected inference cost gain
$\Delta C = H(S) - H(S \mid Y)$ of the induced $(S, Y)$ joint distribution. -/
theorem discretePrivacyLeakageNat_eq_inferenceCostGain [Fintype S] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageNat pSX W =
      inferenceCostGain (discretePrivacyJointSY pSX W).toMeasure := by
  rw [discretePrivacyLeakageNat_def, inferenceCostGain_eq_toReal_mutualInfo]

/-- Base-$2$ discrete privacy leakage $\Delta C = I(S; Y)$ (in bits) induced by `pSX` and `W`. -/
abbrev discretePrivacyLeakageBit [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) : ℝ :=
  PaperLib.InformationTheory.discretePrivacyLeakageBit pSX W

/-- Definitional unfolding of `discretePrivacyLeakageBit`. -/
lemma discretePrivacyLeakageBit_def [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageBit pSX W = discretePrivacyLeakageNat pSX W / Real.log 2 :=
  PaperLib.InformationTheory.discretePrivacyLeakageBit_def pSX W

/-- Conversion `discretePrivacyLeakageNat pSX W = Real.log 2 * discretePrivacyLeakageBit pSX W`. -/
theorem discretePrivacyLeakageNat_eq_log_two_mul_bit [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageNat pSX W = Real.log 2 * discretePrivacyLeakageBit pSX W :=
  PaperLib.InformationTheory.discretePrivacyLeakageNat_eq_log_two_mul_bit pSX W

/-- Discrete privacy leakage is always nonnegative: `0 ≤ discretePrivacyLeakageNat pSX W`. -/
theorem discretePrivacyLeakageNat_nonneg [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    0 ≤ discretePrivacyLeakageNat pSX W :=
  PaperLib.InformationTheory.discretePrivacyLeakageNat_nonneg pSX W

/-- Discrete privacy leakage never exceeds `pmfShannonEntropyReal (pSX.map Prod.fst)`. -/
theorem discretePrivacyLeakageNat_le_pmfShannonEntropyReal_fst [Fintype S] [Finite Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageNat pSX W ≤ pmfShannonEntropyReal (pSX.map Prod.fst) :=
  PaperLib.InformationTheory.discretePrivacyLeakageNat_le_pmfShannonEntropyReal_fst pSX W

/-- Discrete privacy leakage never exceeds
`pmfShannonEntropyReal (channelOutputPMF (pSX.map Prod.snd) W)`. -/
theorem discretePrivacyLeakageNat_le_pmfShannonEntropyReal_snd [Finite S] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageNat pSX W ≤
      pmfShannonEntropyReal (channelOutputPMF (pSX.map Prod.snd) W) :=
  PaperLib.InformationTheory.discretePrivacyLeakageNat_le_pmfShannonEntropyReal_snd pSX W

/-- A constant deterministic privacy mechanism `fun _ ↦ PMF.pure y₀` leaks zero information. -/
theorem discretePrivacyLeakageNat_const_pure [Finite S] [Finite Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (y₀ : Y) :
    discretePrivacyLeakageNat pSX (fun _ ↦ PMF.pure y₀) = 0 :=
  PaperLib.InformationTheory.discretePrivacyLeakageNat_const_pure pSX y₀

/-- **Convexity of discrete privacy leakage in the privacy mechanism `W`** under `channelMix`. -/
theorem discretePrivacyLeakageNat_channelMix_le [Finite S] [Finite Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {a b : ℝ≥0} (hab : a + b = 1) (pSX : PMF (S × X)) (W₁ W₂ : DiscreteChannel X Y) :
    discretePrivacyLeakageNat pSX (channelMix hab W₁ W₂) ≤
      (a : ℝ) * discretePrivacyLeakageNat pSX W₁ +
        (b : ℝ) * discretePrivacyLeakageNat pSX W₂ :=
  PaperLib.InformationTheory.discretePrivacyLeakageNat_channelMix_le hab pSX W₁ W₂

/-- Under diagonal correlation $S = X$, `discretePrivacyLeakageNat` equals
`channelMutualInfoNat pX W`. -/
theorem discretePrivacyLeakageNat_diag [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) (W : DiscreteChannel X Y) :
    discretePrivacyLeakageNat (pX.map fun x ↦ (x, x)) W = channelMutualInfoNat pX W :=
  PaperLib.InformationTheory.discretePrivacyLeakageNat_diag pX W

/-- Discrete data utility $I(X; Y)$ (in nats, Eq. (14)) retained by `W` under `pSX`. -/
abbrev discreteDataUtilityNat [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) : ℝ :=
  PaperLib.InformationTheory.discreteDataUtilityNat pSX W

/-- Definitional unfolding of `discreteDataUtilityNat`. -/
lemma discreteDataUtilityNat_def [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discreteDataUtilityNat pSX W = channelMutualInfoNat (pSX.map Prod.snd) W :=
  PaperLib.InformationTheory.discreteDataUtilityNat_def pSX W

/-- Base-$2$ discrete data utility $I(X; Y)$ (in bits) retained by `W` under `pSX`. -/
abbrev discreteDataUtilityBit [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) : ℝ :=
  PaperLib.InformationTheory.discreteDataUtilityBit pSX W

/-- Definitional unfolding of `discreteDataUtilityBit`. -/
lemma discreteDataUtilityBit_def [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discreteDataUtilityBit pSX W = channelMutualInfo (pSX.map Prod.snd) W :=
  PaperLib.InformationTheory.discreteDataUtilityBit_def pSX W

/-- Conversion `discreteDataUtilityNat pSX W = Real.log 2 * discreteDataUtilityBit pSX W`. -/
theorem discreteDataUtilityNat_eq_log_two_mul_bit [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discreteDataUtilityNat pSX W = Real.log 2 * discreteDataUtilityBit pSX W :=
  PaperLib.InformationTheory.discreteDataUtilityNat_eq_log_two_mul_bit pSX W

/-- Discrete data utility is always nonnegative: `0 ≤ discreteDataUtilityNat pSX W`. -/
theorem discreteDataUtilityNat_nonneg [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    0 ≤ discreteDataUtilityNat pSX W :=
  PaperLib.InformationTheory.discreteDataUtilityNat_nonneg pSX W

/-- Discrete data utility never exceeds `pmfShannonEntropyReal (pSX.map Prod.snd)`. -/
theorem discreteDataUtilityNat_le_pmfShannonEntropyReal [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    discreteDataUtilityNat pSX W ≤ pmfShannonEntropyReal (pSX.map Prod.snd) :=
  PaperLib.InformationTheory.discreteDataUtilityNat_le_pmfShannonEntropyReal pSX W

/-- A constant deterministic privacy mechanism `fun _ ↦ PMF.pure y₀` retains zero data utility. -/
theorem discreteDataUtilityNat_const_pure [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (y₀ : Y) :
    discreteDataUtilityNat pSX (fun _ ↦ PMF.pure y₀) = 0 :=
  PaperLib.InformationTheory.discreteDataUtilityNat_const_pure pSX y₀

/-- Convexity of discrete data utility in the privacy mechanism `W` under `channelMix`. -/
theorem discreteDataUtilityNat_channelMix_le [Fintype X] [Fintype Y] {a b : ℝ≥0} (hab : a + b = 1)
    (pSX : PMF (S × X)) (W₁ W₂ : DiscreteChannel X Y) :
    discreteDataUtilityNat pSX (channelMix hab W₁ W₂) ≤
      (a : ℝ) * discreteDataUtilityNat pSX W₁ + (b : ℝ) * discreteDataUtilityNat pSX W₂ :=
  PaperLib.InformationTheory.discreteDataUtilityNat_channelMix_le hab pSX W₁ W₂

/-- Under diagonal correlation $S = X$, `discreteDataUtilityNat` equals
`channelMutualInfoNat pX W`. -/
theorem discreteDataUtilityNat_diag [Fintype X] [Fintype Y]
    (pX : PMF X) (W : DiscreteChannel X Y) :
    discreteDataUtilityNat (pX.map fun x ↦ (x, x)) W = channelMutualInfoNat pX W :=
  PaperLib.InformationTheory.discreteDataUtilityNat_diag pX W

/-- **Discrete Primal Privacy Funnel** (Section III-C, Eq. (13)): minimum privacy
leakage $\inf_{P_{Y|X} : E_{P_{X,Y}}[d(X,Y)] \le D} \Delta C$ over distortion-`D`-feasible
discrete privacy channels. -/
abbrev primalPrivacyFunnel [Fintype X] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) (D : ℝ) : ℝ :=
  PaperLib.InformationTheory.primalPrivacyFunnel pSX d D

/-- Definitional unfolding of `primalPrivacyFunnel`. -/
lemma primalPrivacyFunnel_def [Fintype X] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) (D : ℝ) :
    primalPrivacyFunnel pSX d D =
      sInf (discretePrivacyLeakageNat pSX '' rdFeasibleChannels (pSX.map Prod.snd) d D) :=
  PaperLib.InformationTheory.primalPrivacyFunnel_def pSX d D

/-- The image of any set of discrete channels under `discretePrivacyLeakageNat pSX` is bounded
below by `0`. -/
theorem bddBelow_image_discretePrivacyLeakageNat [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (𝓐 : Set (DiscreteChannel X Y)) :
    BddBelow (discretePrivacyLeakageNat pSX '' 𝓐) :=
  PaperLib.InformationTheory.bddBelow_image_discretePrivacyLeakageNat pSX 𝓐

/-- Every distortion-`D`-feasible privacy mapping bounds `primalPrivacyFunnel pSX d D` from above.
-/
theorem primalPrivacyFunnel_le_of_mem_rdFeasibleChannels [Fintype X] [Fintype Y]
    [MeasurableSpace S] [MeasurableSpace Y] {pSX : PMF (S × X)} {d : X → Y → ℝ}
    {D : ℝ} {W : DiscreteChannel X Y} (hW : W ∈ rdFeasibleChannels (pSX.map Prod.snd) d D) :
    primalPrivacyFunnel pSX d D ≤ discretePrivacyLeakageNat pSX W :=
  PaperLib.InformationTheory.primalPrivacyFunnel_le_of_mem_rdFeasibleChannels hW

/-- Nonnegativity of `primalPrivacyFunnel pSX d D`. -/
theorem primalPrivacyFunnel_nonneg [Fintype X] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) (D : ℝ) :
    0 ≤ primalPrivacyFunnel pSX d D :=
  PaperLib.InformationTheory.primalPrivacyFunnel_nonneg pSX d D

/-- **Distortion antitonicity of the discrete primal privacy funnel** for `D₁ ≤ D₂`. -/
theorem primalPrivacyFunnel_anti [Fintype X] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) {D₁ D₂ : ℝ}
    (hne : (rdFeasibleChannels (pSX.map Prod.snd) d D₁).Nonempty) (hD : D₁ ≤ D₂) :
    primalPrivacyFunnel pSX d D₂ ≤ primalPrivacyFunnel pSX d D₁ :=
  PaperLib.InformationTheory.primalPrivacyFunnel_anti pSX d hne hD

/-- **Reduction of the primal privacy funnel to Shannon's rate-distortion function** when $S = X$.
-/
theorem primalPrivacyFunnel_diag_eq_rateDistortion [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) (d : X → Y → ℝ) (D : ℝ) :
    primalPrivacyFunnel (pX.map fun x ↦ (x, x)) d D = rateDistortion pX d D :=
  PaperLib.InformationTheory.primalPrivacyFunnel_diag_eq_rateDistortion pX d D

/-- **Mixture convexity inequality for `primalPrivacyFunnel`**: for `a, b : ℝ≥0` with `a + b = 1`
and feasible distortion budgets `D₁, D₂`,
$P(p_{S,X}, d, a D_1 + b D_2) \le a\, P(p_{S,X}, d, D_1) + b\, P(p_{S,X}, d, D_2)$. -/
theorem primalPrivacyFunnel_mix_le [Finite S] [Fintype X] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) {D₁ D₂ : ℝ}
    (hne₁ : (rdFeasibleChannels (pSX.map Prod.snd) d D₁).Nonempty)
    (hne₂ : (rdFeasibleChannels (pSX.map Prod.snd) d D₂).Nonempty)
    {a b : ℝ≥0} (hab : a + b = 1) :
    primalPrivacyFunnel pSX d ((a : ℝ) * D₁ + (b : ℝ) * D₂) ≤
      (a : ℝ) * primalPrivacyFunnel pSX d D₁ + (b : ℝ) * primalPrivacyFunnel pSX d D₂ :=
  PaperLib.InformationTheory.primalPrivacyFunnel_mix_le pSX d hne₁ hne₂ hab

/-- **Convexity of the discrete primal privacy funnel** `primalPrivacyFunnel pSX d` on its
feasible distortion domain `{D : ℝ | (rdFeasibleChannels (pSX.map Prod.snd) d D).Nonempty}`. -/
theorem convexOn_primalPrivacyFunnel [Finite S] [Fintype X] [Fintype Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (d : X → Y → ℝ) :
    ConvexOn ℝ {D : ℝ | (rdFeasibleChannels (pSX.map Prod.snd) d D).Nonempty}
      (primalPrivacyFunnel pSX d) :=
  PaperLib.InformationTheory.convexOn_primalPrivacyFunnel pSX d

/-- **Intended-domain non-vacuity of the discrete primal privacy funnel**: on `Bool` under the
diagonal uniform binary prior and Hamming distortion, the primal privacy funnel equals
`Real.log 2 > 0` at zero distortion budget `D = 0` and vanishes at `D = 1`. -/
theorem exists_primalPrivacyFunnel_pos_and_zero :
    ∃ (pSX : PMF (Bool × Bool)) (d : Bool → Bool → ℝ),
      (∀ x y, 0 ≤ d x y) ∧
      primalPrivacyFunnel (Y := Bool) pSX d 0 = Real.log 2 ∧
      0 < primalPrivacyFunnel (Y := Bool) pSX d 0 ∧
      primalPrivacyFunnel (Y := Bool) pSX d 1 = 0 :=
  PaperLib.InformationTheory.exists_primalPrivacyFunnel_pos_and_zero

/-- Exact discrete privacy-feasible set `{W : DiscreteChannel X Y | I(S; Y) ≤ ε}`
(Section III-C, Eq. 14). -/
def exactDiscretePrivacyFeasibleSet [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (ε : ℝ) : Set (DiscreteChannel X Y) :=
  {W : DiscreteChannel X Y | discretePrivacyLeakageNat pSX W ≤ ε}

/-- Definitional unfolding of `exactDiscretePrivacyFeasibleSet`. -/
lemma exactDiscretePrivacyFeasibleSet_def [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (ε : ℝ) :
    exactDiscretePrivacyFeasibleSet (Y := Y) pSX ε =
      {W : DiscreteChannel X Y | discretePrivacyLeakageNat pSX W ≤ ε} := by rfl

/-- Membership characterization for `exactDiscretePrivacyFeasibleSet`. -/
@[simp, grind =]
theorem mem_exactDiscretePrivacyFeasibleSet_iff [MeasurableSpace S] [MeasurableSpace Y]
    {pSX : PMF (S × X)} {ε : ℝ} {W : DiscreteChannel X Y} :
    W ∈ exactDiscretePrivacyFeasibleSet pSX ε ↔ discretePrivacyLeakageNat pSX W ≤ ε := by
  rw [exactDiscretePrivacyFeasibleSet_def]; rfl

/-- Exact discrete privacy-utility trade-off $T_\varepsilon(X; Y)$ (in nats, Eq. 14). -/
def exactPrivacyUtilityTradeOff [Fintype X] [Fintype Y] [MeasurableSpace S] [MeasurableSpace Y]
    (pSX : PMF (S × X)) (ε : ℝ) : ℝ :=
  sSup (discreteDataUtilityNat pSX '' exactDiscretePrivacyFeasibleSet (Y := Y) pSX ε)

/-- Definitional unfolding of `exactPrivacyUtilityTradeOff`. -/
lemma exactPrivacyUtilityTradeOff_def [Fintype X] [Fintype Y] [MeasurableSpace S]
    [MeasurableSpace Y] (pSX : PMF (S × X)) (ε : ℝ) :
    exactPrivacyUtilityTradeOff (Y := Y) pSX ε =
      sSup (discreteDataUtilityNat pSX '' exactDiscretePrivacyFeasibleSet (Y := Y) pSX ε) := by rfl

/-- For `0 ≤ ε`, the constant channel `fun _ ↦ PMF.pure y₀` is privacy-feasible. -/
theorem const_pure_mem_exactDiscretePrivacyFeasibleSet [Finite S] [Finite Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (y₀ : Y) {ε : ℝ} (hε : 0 ≤ ε) :
    (fun _ : X ↦ PMF.pure y₀) ∈ exactDiscretePrivacyFeasibleSet pSX ε := by
  rw [mem_exactDiscretePrivacyFeasibleSet_iff, discretePrivacyLeakageNat_const_pure]; exact hε

/-- On a nonempty finite output alphabet `Y`, `exactDiscretePrivacyFeasibleSet` is nonempty for
`0 ≤ ε`. -/
theorem exactDiscretePrivacyFeasibleSet_nonempty [Finite S] [Finite Y] [Nonempty Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) {ε : ℝ} (hε : 0 ≤ ε) :
    (exactDiscretePrivacyFeasibleSet (Y := Y) pSX ε).Nonempty := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ⟨fun _ ↦ PMF.pure y₀, const_pure_mem_exactDiscretePrivacyFeasibleSet pSX y₀ hε⟩

/-- The image of any set of channels under `discreteDataUtilityNat pSX` is bounded above by
`pmfShannonEntropyReal (pSX.map Prod.snd)`. -/
theorem bddAbove_image_discreteDataUtilityNat [Fintype X] [Fintype Y]
    (pSX : PMF (S × X)) (𝓐 : Set (DiscreteChannel X Y)) :
    BddAbove (discreteDataUtilityNat pSX '' 𝓐) :=
  ⟨pmfShannonEntropyReal (pSX.map Prod.snd), by
    rintro _ ⟨W, _, rfl⟩; exact discreteDataUtilityNat_le_pmfShannonEntropyReal pSX W⟩

/-- Every privacy-feasible `W` satisfies
`discreteDataUtilityNat pSX W ≤ exactPrivacyUtilityTradeOff pSX ε`. -/
theorem le_exactPrivacyUtilityTradeOff_of_mem [Fintype X] [Fintype Y]
    [MeasurableSpace S] [MeasurableSpace Y]
    {pSX : PMF (S × X)} {ε : ℝ} {W : DiscreteChannel X Y}
    (hW : W ∈ exactDiscretePrivacyFeasibleSet pSX ε) :
    discreteDataUtilityNat pSX W ≤ exactPrivacyUtilityTradeOff (Y := Y) pSX ε := by
  rw [exactPrivacyUtilityTradeOff_def]
  exact le_csSup (bddAbove_image_discreteDataUtilityNat pSX _) ⟨W, hW, rfl⟩

/-- For `0 ≤ ε` and nonempty `Y`, `0 ≤ exactPrivacyUtilityTradeOff pSX ε`. -/
theorem exactPrivacyUtilityTradeOff_nonneg [Finite S] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ exactPrivacyUtilityTradeOff (Y := Y) pSX ε := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  rw [← discreteDataUtilityNat_const_pure pSX y₀]
  exact le_exactPrivacyUtilityTradeOff_of_mem
    (const_pure_mem_exactDiscretePrivacyFeasibleSet pSX y₀ hε)

/-- For `0 ≤ ε` and nonempty `Y`, `exactPrivacyUtilityTradeOff pSX ε` never exceeds
`pmfShannonEntropyReal (pSX.map Prod.snd)`. -/
theorem exactPrivacyUtilityTradeOff_le_entropy [Finite S] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) {ε : ℝ} (hε : 0 ≤ ε) :
    exactPrivacyUtilityTradeOff (Y := Y) pSX ε ≤ pmfShannonEntropyReal (pSX.map Prod.snd) := by
  rw [exactPrivacyUtilityTradeOff_def]
  exact csSup_le ((exactDiscretePrivacyFeasibleSet_nonempty pSX hε).image _)
    (by rintro _ ⟨W, _, rfl⟩; exact discreteDataUtilityNat_le_pmfShannonEntropyReal pSX W)

/-- **Monotonicity of `exactPrivacyUtilityTradeOff` in the privacy budget**: for `0 ≤ ε₁ ≤ ε₂`,
`exactPrivacyUtilityTradeOff pSX ε₁ ≤ exactPrivacyUtilityTradeOff pSX ε₂`. -/
theorem exactPrivacyUtilityTradeOff_mono [Finite S] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) :
    exactPrivacyUtilityTradeOff (Y := Y) pSX ε₁ ≤ exactPrivacyUtilityTradeOff (Y := Y) pSX ε₂ := by
  rw [exactPrivacyUtilityTradeOff_def, exactPrivacyUtilityTradeOff_def]
  exact csSup_le_csSup (bddAbove_image_discreteDataUtilityNat pSX _)
    ((exactDiscretePrivacyFeasibleSet_nonempty pSX hε₁).image _)
    (Set.image_mono fun _ hW ↦ le_trans hW hε)

/-- **Zero-budget statistical independence characterization**: `W` is feasible at `ε = 0` iff the
induced $(S, Y)$ joint distribution equals the product of its marginals. -/
theorem mem_exactDiscretePrivacyFeasibleSet_zero_iff_indep [Finite S] [Finite Y]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Y) :
    W ∈ exactDiscretePrivacyFeasibleSet pSX 0 ↔
      (discretePrivacyJointSY pSX W).toMeasure =
        (discretePrivacyJointSY pSX W).toMeasure.fst.prod
          (discretePrivacyJointSY pSX W).toMeasure.snd := by
  let ρ := (discretePrivacyJointSY pSX W).toMeasure
  have hfin : mutualInfo ρ ≠ ∞ := mutualInfo_ne_top_of_fintype ρ
  have hle0 : discretePrivacyLeakageNat pSX W ≤ 0 ↔ discretePrivacyLeakageNat pSX W = 0 :=
    ⟨fun h ↦ le_antisymm h (discretePrivacyLeakageNat_nonneg pSX W), fun h ↦ h.le⟩
  rw [mem_exactDiscretePrivacyFeasibleSet_iff, hle0, discretePrivacyLeakageNat_def,
    ENNReal.toReal_eq_zero_iff, or_iff_left hfin, mutualInfo_eq_zero_iff]

/-- Under diagonal correlation $S = X$, `exactPrivacyUtilityTradeOff` at budget `0 ≤ ε` is `≤ ε`. -/
theorem exactPrivacyUtilityTradeOff_diag_le_budget [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) {ε : ℝ} (hε : 0 ≤ ε) :
    exactPrivacyUtilityTradeOff (Y := Y) (pX.map fun x ↦ (x, x)) ε ≤ ε := by
  rw [exactPrivacyUtilityTradeOff_def]
  refine csSup_le ((exactDiscretePrivacyFeasibleSet_nonempty (pX.map fun x ↦ (x, x)) hε).image _) ?_
  rintro _ ⟨W, hW, rfl⟩
  rw [mem_exactDiscretePrivacyFeasibleSet_iff, discretePrivacyLeakageNat_diag] at hW
  rwa [discreteDataUtilityNat_diag]

/-- Under diagonal correlation $S = X$, zero privacy budget (`ε = 0`) forces zero data utility. -/
@[simp, grind =]
theorem exactPrivacyUtilityTradeOff_diag_zero [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pX : PMF X) :
    exactPrivacyUtilityTradeOff (Y := Y) (pX.map fun x ↦ (x, x)) 0 = 0 :=
  le_antisymm (exactPrivacyUtilityTradeOff_diag_le_budget pX le_rfl)
    (exactPrivacyUtilityTradeOff_nonneg (pX.map fun x ↦ (x, x)) le_rfl)

/-- Under diagonal correlation $S = X = Y$, whenever `pmfShannonEntropyReal pX ≤ ε`, the identity
channel attains full source entropy `pmfShannonEntropyReal pX`. -/
theorem exactPrivacyUtilityTradeOff_diag_eq_entropy_of_le [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pX : PMF X) {ε : ℝ} (hε : pmfShannonEntropyReal pX ≤ ε) :
    exactPrivacyUtilityTradeOff (Y := X) (pX.map fun x ↦ (x, x)) ε =
      pmfShannonEntropyReal pX := by
  have hε0 : 0 ≤ ε := (pmfShannonEntropyReal_nonneg pX).trans hε
  refine le_antisymm ?_ ?_
  · simpa only [map_snd_diag] using
      exactPrivacyUtilityTradeOff_le_entropy (Y := X) (pX.map fun x ↦ (x, x)) hε0
  · have hfeas : (fun x : X ↦ PMF.pure x) ∈
        exactDiscretePrivacyFeasibleSet (Y := X) (pX.map fun x ↦ (x, x)) ε := by
      rw [mem_exactDiscretePrivacyFeasibleSet_iff, discretePrivacyLeakageNat_diag,
        channelMutualInfoNat_idChannel]
      exact hε
    have hval : discreteDataUtilityNat (Y := X) (pX.map fun x ↦ (x, x)) (fun x ↦ PMF.pure x) =
        pmfShannonEntropyReal pX := by
      rw [discreteDataUtilityNat_diag, channelMutualInfoNat_idChannel]
    rw [← hval]
    exact le_exactPrivacyUtilityTradeOff_of_mem hfeas

/-- **Intended-domain non-vacuity of the discrete privacy-utility trade-off**: on `Bool` with the
diagonal uniform binary prior `pSX = (PMF.uniformFintype Bool).map (fun x ↦ (x, x))`, maximum
utility separates strictly between zero budget (`0`) and full budget (`Real.log 2 > 0`). -/
theorem exists_nontrivial_privacy_utility_tradeoff :
    ∃ pSX : PMF (Bool × Bool),
      exactPrivacyUtilityTradeOff (Y := Bool) pSX 0 = 0 ∧
      exactPrivacyUtilityTradeOff (Y := Bool) pSX (Real.log 2) = Real.log 2 ∧
      exactPrivacyUtilityTradeOff (Y := Bool) pSX 0 <
        exactPrivacyUtilityTradeOff (Y := Bool) pSX (Real.log 2) := by
  let pX : PMF Bool := PMF.uniformFintype Bool
  have hent : pmfShannonEntropyReal pX = Real.log 2 := by
    have hcard := (pmfShannonEntropyReal_eq_log_card_iff pX).mpr rfl
    simpa using hcard
  refine ⟨pX.map fun x ↦ (x, x), exactPrivacyUtilityTradeOff_diag_zero pX, ?_, ?_⟩
  · rw [exactPrivacyUtilityTradeOff_diag_eq_entropy_of_le pX hent.le, hent]
  · rw [exactPrivacyUtilityTradeOff_diag_zero pX,
      exactPrivacyUtilityTradeOff_diag_eq_entropy_of_le pX hent.le, hent]
    exact log_two_pos_put

end DiscreteMarkovChainAndPrivacyFunnel

end Papers.arxiv_2112_09651

end
