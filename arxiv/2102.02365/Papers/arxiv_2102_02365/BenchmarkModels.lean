module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kiessling, Emanuel Ström, Raúl
   Tempone, "Wind Field Reconstruction with Adaptive Random Fourier Features", arXiv:2102.02365,
   https://arxiv.org/abs/2102.02365, DOI: https://doi.org/10.1098/rspa.2021.0236. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02365.Defs
public import Papers.arxiv_2102_02365.EmpiricalLossSystem
public import PaperLib.Statistics.Bayesian.UniversalKriging
public import PaperLib.Analysis.GibbsMeasuresAs.Specification
public import PaperLib.Computability.DecisionTree.AxisAlignedTree
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic

/-!
# Adaptive Random Fourier Features Algorithm and Benchmarking Models

Formalization of the adaptive random Fourier features Metropolis algorithm and the spatial
interpolation benchmarking models under standard Lean axioms.

## Main declarations

* **Min-expectation & RFF**: `expectedFourierLoss`, `iInf_expectedFourierLoss_le_expectation`,
  `rffAcceptProb`, `metropolisPMF_eq_of_negLogNorm`, `empiricalLossMinCoeffs`,
  `isEmpiricalLossMinimizer_empiricalLossMinCoeffs`, `roundScaledVec`,
  `rffGaussianProposalMeasure`, `rffGaussianProposalStepPMF`, `rffGaussianProposalPMF`,
  `rffInitialState`, `rffSingleFreqStepPMF`, `rffSweepStepPMF`,
  `rffSweepStepPMF_finOne_eq_rffSingleFreqStepPMF`, `rffSweepChainPMF`, `rffFinalStatePMF`,
  `rffGaussianChainPMF`, `rffGaussianFinalStatePMF`, `rffOutputModel`, defaults
  (`defaultRFFFreqCount`, `defaultRFFSteps`, etc.).
* **IDW**: `idwWeight`, `idwInterpolant`, `idwInterpolant_at_site`,
  `idwInterpolant_zero_eq_mean`, `idwInterpolant_mem_of_convex`,
  `idwInterpolant_coord_bounds`, `idwInterpolant_norm_le`, `tendsto_idwInterpolant_atTop`.
* **Kriging & normal eqs**: `krigingCovMatrix`, `krigingCovVec`, `krigingInterpolant`,
  `krigingInterpolant_apply_eq_krigingMean_zeroTrend`,
  `krigingInterpolant_apply_eq_universalKriging`, `krigingInterpolant_at_site`, `l2CovMatrix`,
  `l2CovVec`, `l2PredSqErr`, `krigingWeights_isMin_iff`, `krigingWeights_unique`.
* **RF, NN & combo**: `degLeThreeExponents`, `card_degLeThreeExponents`, `rfPolyFeatureMap`,
  `rfPolyFeatureVec`, `defaultRandomForestTreeCount`, `rfForestEval`, `rfPolyModel`,
  `rfPolyModel_mem_of_convex`, `rfPolyModel_coord_bounds`, `rfPolyModel_norm_le`,
  `threeLayerReLUANN`, `threeLayerReLUNet`, `continuous_threeLayerReLUNet`,
  `threeLayerReLUNet_zero_bias_posHomog`, `weightedModelCombo`, `weightedModelCombo_unbiased`,
  `weightedModelCombo_sq_err_le`, `qualityOfFit_weightedModelCombo_le`.

## Source correspondence

* Section `\label{sec: Fourier features}` (`main.tex`,
  lines 165–223, Algorithm `\ref{alg: RFF}`). In `main.tex`, the symbol `γ` is overloaded
  between the Sobolev frequency-rescaling hyperparameter (§3.1.1, line 135) and the Metropolis
  transition-probability exponent (Algorithm 1, lines 199, 211, 222); Algorithm 1 declarations
  here decouple these into `γSob` and `γMet`, respectively.
* Section `\label{sec: Benchmarking}` (`main.tex`,
  lines 231–273): IDW, Kriging, Random forest, Feedforward neural network, Weighted combination.
-/

public section

namespace Papers.arxiv_2102_02365

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped InnerProductSpace BigOperators Topology

section RandomFourierFeaturesAlgorithm

private theorem iInf_le_expectation_iInf {Ω α : Type*} [MeasurableSpace Ω] [Nonempty α]
    (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → α → ℝ)
    (hbdd : BddBelow (Set.range (fun p : Ω × α ↦ g p.1 p.2)))
    (hint : Integrable (fun ω ↦ ⨅ a : α, g ω a) P) :
    ⨅ p : Ω × α, g p.1 p.2 ≤ ∫ ω, ⨅ a : α, g ω a ∂P := by
  set m := ⨅ p : Ω × α, g p.1 p.2
  rw [← (by rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] :
    ∫ _ : Ω, m ∂P = m)]
  exact integral_mono (integrable_const m) hint fun ω ↦ le_ciInf fun a ↦ ciInf_le hbdd (ω, a)

/-- Expected pointwise regularized Fourier loss under a joint data distribution `ρX`, with
Sobolev frequency-rescaling hyperparameter `γ`. -/
noncomputable def expectedFourierLoss {K : ℕ}
    (ρX : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ∫ p, fourierLoss lam eta γ ω β p.1 p.2 ∂ρX

/-- Unfolding of `expectedFourierLoss`. -/
lemma expectedFourierLoss_def {K : ℕ}
    (ρX : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    expectedFourierLoss ρX lam eta γ ω β = ∫ p, fourierLoss lam eta γ ω β p.1 p.2 ∂ρX := by rfl

/-- When `0 ≤ lam`, `0 ≤ eta`, and `0 ≤ γ`, `expectedFourierLoss` is nonnegative. -/
lemma expectedFourierLoss_nonneg {K : ℕ}
    (ρX : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    {lam eta γ : ℝ} (hlam : 0 ≤ lam) (heta : 0 ≤ eta) (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    0 ≤ expectedFourierLoss ρX lam eta γ ω β := by
  rw [expectedFourierLoss_def]; refine integral_nonneg fun p ↦ ?_
  dsimp only; rw [fourierLoss_def]
  exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hlam
    (fourierSobolevNormSq_nonneg hγ ω β))) (mul_nonneg heta (fourierDivNormSq_nonneg ω β))

/-- Specialization of `iInf_le_expectation_iInf` to `expectedFourierLoss`. -/
theorem iInf_expectedFourierLoss_le_expectation {K : ℕ}
    (ρX : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (Pω : Measure (Fin K → EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure Pω]
    {lam eta γ : ℝ} (hlam : 0 ≤ lam) (heta : 0 ≤ eta) (hγ : 0 ≤ γ)
    (hint : Integrable (fun ω ↦ ⨅ β : Fin K → EuclideanSpace ℂ (Fin 2),
      expectedFourierLoss ρX lam eta γ ω β) Pω) :
    ⨅ p : (Fin K → EuclideanSpace ℝ (Fin 2)) × (Fin K → EuclideanSpace ℂ (Fin 2)),
        expectedFourierLoss ρX lam eta γ p.1 p.2 ≤
      ∫ ω, ⨅ β : Fin K → EuclideanSpace ℂ (Fin 2), expectedFourierLoss ρX lam eta γ ω β ∂Pω :=
  iInf_le_expectation_iInf Pω (expectedFourierLoss ρX lam eta γ)
    ⟨0, fun _ ⟨p, hp⟩ ↦ hp ▸ expectedFourierLoss_nonneg ρX hlam heta hγ p.1 p.2⟩ hint

/-- Metropolis acceptance probability `min 1 ((‖βNew‖ / ‖βOld‖) ^ γ)` with Metropolis
transition-probability exponent `γ`, guarded at `‖βOld‖ = 0`. -/
noncomputable def rffAcceptProb (γ : ℝ) (βOld βNew : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  if ‖βOld‖ = 0 then 1 else min 1 ((‖βNew‖ / ‖βOld‖) ^ γ)

/-- Unfolding of `rffAcceptProb`. -/
lemma rffAcceptProb_def (γ : ℝ) (βOld βNew : EuclideanSpace ℂ (Fin 2)) : rffAcceptProb γ βOld
    βNew = if ‖βOld‖ = 0 then 1 else min 1 ((‖βNew‖ / ‖βOld‖) ^ γ) := by rfl

/-- `rffAcceptProb` is nonnegative. -/
lemma rffAcceptProb_nonneg (γ : ℝ) (βOld βNew : EuclideanSpace ℂ (Fin 2)) :
    0 ≤ rffAcceptProb γ βOld βNew := by
  rw [rffAcceptProb_def]; split_ifs <;> [exact zero_le_one;
    exact le_min zero_le_one (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) γ)]

/-- `rffAcceptProb` is at most `1`. -/
lemma rffAcceptProb_le_one (γ : ℝ) (βOld βNew : EuclideanSpace ℂ (Fin 2)) :
    rffAcceptProb γ βOld βNew ≤ 1 := by
  rw [rffAcceptProb_def]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

/-- When `βOld ≠ 0`, `rffAcceptProb` equals `min 1 (‖βNew‖ ^ γ / ‖βOld‖ ^ γ)`. -/
lemma rffAcceptProb_of_ne_zero (γ : ℝ) {βOld : EuclideanSpace ℂ (Fin 2)}
    (hOld : βOld ≠ 0) (βNew : EuclideanSpace ℂ (Fin 2)) :
    rffAcceptProb γ βOld βNew = min 1 (‖βNew‖ ^ γ / ‖βOld‖ ^ γ) := by
  rw [rffAcceptProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h (norm_ne_zero_iff.mpr hOld),
    Real.div_rpow (norm_nonneg _) (norm_nonneg _) γ]

/-- For nonzero amplitudes, `rffAcceptProb` matches the Gibbs Metropolis ratio for energy
`v ↦ -Real.log ‖v‖` and inverse temperature `γ`. -/
lemma rffAcceptProb_eq_min_exp_negLog (γ : ℝ) {βOld βNew : EuclideanSpace ℂ (Fin 2)}
    (hOld : βOld ≠ 0) (hNew : βNew ≠ 0) : rffAcceptProb γ βOld βNew =
      min 1 (Real.exp (-(γ * ((-Real.log ‖βNew‖) - (-Real.log ‖βOld‖))))) := by
  have hO := norm_pos_iff.mpr hOld; have hN := norm_pos_iff.mpr hNew
  rw [rffAcceptProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hO.ne',
    Real.rpow_def_of_pos (div_pos hN hO) γ, Real.log_div hN.ne' hO.ne']; congr 2; ring

/-- Off-diagonal entries of `ProbabilityTheory.Kernel.metropolisPMF` at inverse temperature `γ`
and energy `z ↦ -Real.log ‖amp z‖` equal proposal mass times `rffAcceptProb`. -/
theorem metropolisPMF_eq_of_negLogNorm {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (κ₀ : Kernel X X) [IsMarkovKernel κ₀] (γ : ℝ)
    (amp : X → EuclideanSpace ℂ (Fin 2)) (hamp : ∀ z : X, amp z ≠ 0) {x y : X} (hyx : y ≠ x) :
    ProbabilityTheory.Kernel.metropolisPMF κ₀ γ (fun z ↦ -Real.log ‖amp z‖) x y =
      κ₀ x {y} * ENNReal.ofReal (rffAcceptProb γ (amp x) (amp y)) := by
  rw [ProbabilityTheory.Kernel.metropolisPMF_apply_of_ne κ₀ γ _ hyx,
    rffAcceptProb_eq_min_exp_negLog γ (hamp x) (hamp y)]

/-- Closed-form unique empirical loss coefficient minimizer from the block linear system,
with Sobolev frequency-rescaling hyperparameter `γ`. -/
noncomputable def empiricalLossMinCoeffs {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Fin K → EuclideanSpace ℂ (Fin 2) :=
  ofBetaPairVec ((empiricalLossSystemMatrix lam eta γ ω x)⁻¹ *ᵥ empiricalLossSystemRhs ω x u)

/-- Unfolding of `empiricalLossMinCoeffs`. -/
lemma empiricalLossMinCoeffs_def {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    empiricalLossMinCoeffs lam eta γ ω x u = ofBetaPairVec ((empiricalLossSystemMatrix lam eta γ
      ω x)⁻¹ *ᵥ empiricalLossSystemRhs ω x u) := by rfl

/-- When `0 < lam`, `0 ≤ eta`, and `0 ≤ γ`, `empiricalLossMinCoeffs` minimizes `empiricalLoss`. -/
theorem isEmpiricalLossMinimizer_empiricalLossMinCoeffs {N K : ℕ} {lam eta γ : ℝ}
    (hlam : 0 < lam) (heta : 0 ≤ eta) (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsEmpiricalLossMinimizer lam eta γ ω x u (empiricalLossMinCoeffs lam eta γ ω x u) := by
  obtain ⟨β₀, hβ₀, _⟩ := existsUnique_empiricalLossMinimizer hlam heta hγ ω x u
  exact (by rw [← ofBetaPairVec_betaPairVec β₀, empiricalLossMinCoeffs_def,
    empiricalLossMinimizer_eq_inv_mulVec hlam heta hγ ω x u β₀ hβ₀] :
    β₀ = empiricalLossMinCoeffs lam eta γ ω x u) ▸ hβ₀

/-- When `0 < lam`, `0 ≤ eta`, and `0 ≤ γ`, any minimizer equals `empiricalLossMinCoeffs`. -/
theorem eq_empiricalLossMinCoeffs_of_isEmpiricalLossMinimizer {N K : ℕ} {lam eta γ : ℝ}
    (hlam : 0 < lam) (heta : 0 ≤ eta) (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    {β : Fin K → EuclideanSpace ℂ (Fin 2)} (hmin : IsEmpiricalLossMinimizer lam eta γ ω x u β) :
    β = empiricalLossMinCoeffs lam eta γ ω x u := by
  rw [← ofBetaPairVec_betaPairVec β, empiricalLossMinCoeffs_def,
    empiricalLossMinimizer_eq_inv_mulVec hlam heta hγ ω x u β hmin]

/-- Canonical embedding of an integer frequency pair `(m, n) ∈ ℤ × ℤ` into `ℝ²`. -/
noncomputable def intPairToVec (z : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)]

/-- Embed a `Fin K`-indexed tuple of integer frequency pairs into `Fin K → ℝ²`. -/
noncomputable def freqsFromIntPairs {K : ℕ} (ω : Fin K → ℤ × ℤ) :
    Fin K → EuclideanSpace ℝ (Fin 2) := fun k ↦ intPairToVec (ω k)

/-- Componentwise rounding of a scaled proposal vector `σ r` to `ℤ × ℤ`. -/
noncomputable def roundScaledVec (σ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℤ × ℤ :=
  (round (σ * r 0), round (σ * r 1))

private lemma measurable_round_mul (σ : ℝ) : Measurable (fun t : ℝ ↦ round (σ * t)) := by
  rcases le_total 0 σ with hσ | hσ
  · exact Monotone.measurable fun a b hab ↦ by
      simp only [round_eq]; exact Int.floor_mono (by nlinarith)
  · exact Antitone.measurable fun a b hab ↦ by
      simp only [round_eq]; exact Int.floor_mono (by nlinarith)

/-- Single-frequency discrete rounded Gaussian proposal measure on `ℤ × ℤ` formed by scaling
independent standard normal coordinates by `σ` and rounding. -/
noncomputable def rffGaussianProposalMeasure (σ : ℝ) : Measure (ℤ × ℤ) :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
    fun p : ℝ × ℝ ↦ roundScaledVec σ (WithLp.toLp 2 ![p.1, p.2])

private lemma isProbabilityMeasure_rffGaussianProposalMeasure (σ : ℝ) :
    IsProbabilityMeasure (rffGaussianProposalMeasure σ) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ roundScaledVec σ (WithLp.toLp 2 ![p.1, p.2])) := by
    have heq : (fun p : ℝ × ℝ ↦ roundScaledVec σ (WithLp.toLp 2 ![p.1, p.2])) =
        fun p : ℝ × ℝ ↦ (round (σ * p.1), round (σ * p.2)) := by
      ext p <;> simp [roundScaledVec]
    rw [heq]
    exact ((measurable_round_mul σ).comp measurable_fst).prodMk
      ((measurable_round_mul σ).comp measurable_snd)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Single-frequency discrete rounded Gaussian proposal PMF on `ℤ × ℤ`. -/
noncomputable def rffGaussianProposalStepPMF (σ : ℝ) : PMF (ℤ × ℤ) :=
  @Measure.toPMF (ℤ × ℤ) _ _ _ (rffGaussianProposalMeasure σ)
    (isProbabilityMeasure_rffGaussianProposalMeasure σ)

/-- Pointwise evaluation of `rffGaussianProposalStepPMF`. -/
lemma rffGaussianProposalStepPMF_apply (σ : ℝ) (z : ℤ × ℤ) :
    rffGaussianProposalStepPMF σ z = rffGaussianProposalMeasure σ {z} :=
  @Measure.toPMF_apply _ _ _ _ (rffGaussianProposalMeasure σ)
    (isProbabilityMeasure_rffGaussianProposalMeasure σ) z

/-- Independent `K`-frequency rounded Gaussian proposal PMF on `Fin K → ℤ × ℤ` via `PMF.pi`. -/
noncomputable def rffGaussianProposalPMF (K : ℕ) (σ : ℝ) : PMF (Fin K → ℤ × ℤ) :=
  PMF.pi fun _ : Fin K ↦ rffGaussianProposalStepPMF σ

/-- Pointwise evaluation of `rffGaussianProposalPMF`. -/
lemma rffGaussianProposalPMF_apply (K : ℕ) (σ : ℝ) (r : Fin K → ℤ × ℤ) :
    rffGaussianProposalPMF K σ r = ∏ k : Fin K, rffGaussianProposalMeasure σ {r k} := by
  simp [rffGaussianProposalPMF, PMF.pi_apply, rffGaussianProposalStepPMF_apply]

/-- Initial joint Markov state `(0, argmin empiricalLoss(0))` of Algorithm 1 (`main.tex` lines
202–203), using Sobolev frequency-rescaling hyperparameter `γSob`. -/
noncomputable def rffInitialState {N : ℕ} (K : ℕ) (lam eta γSob : ℝ)
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2)) :=
  (0, empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs 0) x u)

/-- Unfolding of `rffInitialState`. -/
lemma rffInitialState_def {N : ℕ} (K : ℕ) (lam eta γSob : ℝ)
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    rffInitialState K lam eta γSob x u =
      ((0 : Fin K → ℤ × ℤ),
        empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs 0) x u) := by
  rfl

/-- The initial amplitude tuple `(rffInitialState K lam eta γSob x u).2` uniquely minimizes
`empiricalLoss` (with Sobolev frequency-rescaling `γSob`) at the initial frequencies `0`. -/
theorem rffInitialState_snd_isUniqueMinimizer {N : ℕ} (K : ℕ) {lam eta γSob : ℝ} (hlam : 0 < lam)
    (heta : 0 ≤ eta) (hγ : 0 ≤ γSob) (x u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    IsEmpiricalLossMinimizer lam eta γSob
        (freqsFromIntPairs (rffInitialState K lam eta γSob x u).1) x u
        (rffInitialState K lam eta γSob x u).2 ∧
      ∀ β', IsEmpiricalLossMinimizer lam eta γSob
          (freqsFromIntPairs (rffInitialState K lam eta γSob x u).1) x u β' →
        β' = (rffInitialState K lam eta γSob x u).2 :=
  ⟨isEmpiricalLossMinimizer_empiricalLossMinCoeffs hlam heta hγ _ x u,
    fun _ hβ' ↦ eq_empiricalLossMinCoeffs_of_isEmpiricalLossMinimizer hlam heta hγ _ x u hβ'⟩

/-- Bernoulli coin-flip PMF on `Bool` accepting `true` with probability `max 0 p` for `p ≤ 1`. -/
noncomputable def rffCoinPMF (p : ℝ) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ cond b (ENNReal.ofReal p) (1 - ENNReal.ofReal p))
    (by rw [Fintype.sum_bool]; exact add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr hp1))

/-- Evaluation of `rffCoinPMF` at `true`. -/
@[simp, grind =] lemma rffCoinPMF_true (p : ℝ) (hp1 : p ≤ 1) :
    rffCoinPMF p hp1 true = ENNReal.ofReal p := by simp [rffCoinPMF]

/-- Evaluation of `rffCoinPMF` at `false`. -/
@[simp, grind =] lemma rffCoinPMF_false (p : ℝ) (hp1 : p ≤ 1) :
    rffCoinPMF p hp1 false = 1 - ENNReal.ofReal p := by simp [rffCoinPMF]

/-- Product Bernoulli coin-flip PMF over `Fin K` for independent per-coordinate acceptance. -/
noncomputable def rffProdCoinPMF :
    ∀ {K : ℕ} (p : Fin K → ℝ), (∀ k, p k ≤ 1) → PMF (Fin K → Bool)
  | 0, _, _ => PMF.pure Fin.elim0
  | _ + 1, p, hp => (rffCoinPMF (p 0) (hp 0)).bind fun b ↦
      (rffProdCoinPMF (p ∘ Fin.succ) (fun k ↦ hp k.succ)).map (Fin.cons b)

/-- Single-frequency Metropolis transition PMF on joint state `s = (ω, β)` updating coordinate
`k : Fin K` of both `ω` and `β` using proposal PMF `prop` on `ℤ × ℤ`, Sobolev frequency-rescaling
hyperparameter `γSob`, and Metropolis transition exponent `γMet`. -/
noncomputable def rffSingleFreqStepPMF {N K : ℕ} (lam eta γSob γMet : ℝ) (prop : PMF (ℤ × ℤ))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (s : (Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))) (k : Fin K) :
    PMF ((Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))) :=
  prop.bind fun r ↦
    let ω' := Function.update s.1 k (s.1 k + r)
    let β' := empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs ω') x u
    (rffCoinPMF (rffAcceptProb γMet (s.2 k) (β' k))
      (rffAcceptProb_le_one _ _ _)).map fun accept ↦
        if accept then (ω', Function.update s.2 k (β' k)) else s

/-- Unfolding of `rffSingleFreqStepPMF`. -/
lemma rffSingleFreqStepPMF_def {N K : ℕ} (lam eta γSob γMet : ℝ) (prop : PMF (ℤ × ℤ))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (s : (Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))) (k : Fin K) :
    rffSingleFreqStepPMF lam eta γSob γMet prop x u s k = prop.bind fun r ↦
      let ω' := Function.update s.1 k (s.1 k + r)
      let β' := empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs ω') x u
      (rffCoinPMF (rffAcceptProb γMet (s.2 k) (β' k))
        (rffAcceptProb_le_one _ _ _)).map fun accept ↦
          if accept then (ω', Function.update s.2 k (β' k)) else s := by rfl

/-- Off-diagonal transition probability of `rffSingleFreqStepPMF` to
`(Function.update s.1 k (s.1 k + r₀), Function.update s.2 k (β₀' k))` with `r₀ ≠ 0`, using
Sobolev rescaling `γSob` for `β₀'` and Metropolis exponent `γMet` for acceptance. -/
theorem rffSingleFreqStepPMF_apply_update_ne {N K : ℕ} (lam eta γSob γMet : ℝ)
    (prop : PMF (ℤ × ℤ)) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (s : (Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))) (k : Fin K)
    {r₀ : ℤ × ℤ} (hr₀ : r₀ ≠ 0) :
    let ω₀' := Function.update s.1 k (s.1 k + r₀)
    let β₀' := empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs ω₀') x u
    rffSingleFreqStepPMF lam eta γSob γMet prop x u s k
        (ω₀', Function.update s.2 k (β₀' k)) =
      prop r₀ * ENNReal.ofReal (rffAcceptProb γMet (s.2 k) (β₀' k)) := by
  classical
  set ω₀' := Function.update s.1 k (s.1 k + r₀)
  set β₀' := empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs ω₀') x u
  have hne_fst : ω₀' ≠ s.1 := fun heq ↦
    hr₀ (by simpa [ω₀', Function.update_self] using congr_fun heq k)
  dsimp only
  rw [rffSingleFreqStepPMF_def, PMF.bind_apply, tsum_eq_single r₀]
  · rw [PMF.map_apply, tsum_bool]
    dsimp only [ω₀', β₀']
    simp only [Bool.false_eq_true, ↓reduceIte, rffCoinPMF_true]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h) hne_fst, zero_add]
  · intro r hr; rw [PMF.map_apply, tsum_bool]
    have hneq_fst : ω₀' ≠ Function.update s.1 k (s.1 k + r) := fun heq ↦
      hr (by simpa [ω₀', Function.update_self] using (congr_fun heq k).symm)
    dsimp only [ω₀', β₀']
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h) hne_fst,
      ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h) hneq_fst, add_zero, mul_zero]

/-- Full `K`-coordinate Metropolis sweep PMF on joint state `s = (ω, β)` (`main.tex` lines
207–215): proposes `ω + r`, computes `β' := argmin empiricalLoss(ω + r)` once per sweep with
Sobolev frequency-rescaling hyperparameter `γSob`, compares `rffAcceptProb γMet (s.2 k) (β' k)`
with Metropolis exponent `γMet`, and jointly updates accepted coordinates `(ω_k, β_k)`. -/
noncomputable def rffSweepStepPMF {N K : ℕ} (lam eta γSob γMet : ℝ)
    (propAll : PMF (Fin K → ℤ × ℤ)) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (s : (Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))) :
    PMF ((Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))) :=
  propAll.bind fun r ↦
    let β' := empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs (s.1 + r)) x u
    (rffProdCoinPMF (fun k ↦ rffAcceptProb γMet (s.2 k) (β' k))
      (fun _k ↦ rffAcceptProb_le_one _ _ _)).map fun accept ↦
        (fun k ↦ if accept k then (s.1 + r) k else s.1 k,
          fun k ↦ if accept k then β' k else s.2 k)

/-- Unfolding of `rffSweepStepPMF`. -/
lemma rffSweepStepPMF_def {N K : ℕ} (lam eta γSob γMet : ℝ) (propAll : PMF (Fin K → ℤ × ℤ))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (s : (Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))) :
    rffSweepStepPMF lam eta γSob γMet propAll x u s = propAll.bind fun r ↦
      let β' := empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs (s.1 + r)) x u
      (rffProdCoinPMF (fun k ↦ rffAcceptProb γMet (s.2 k) (β' k))
        (fun _k ↦ rffAcceptProb_le_one _ _ _)).map fun accept ↦
          (fun k ↦ if accept k then (s.1 + r) k else s.1 k,
            fun k ↦ if accept k then β' k else s.2 k) := by rfl

/-- Every state `s'` in the support of `rffSweepStepPMF ... s` satisfies coordinatewise
`(s'.1 k, s'.2 k) = ((s.1 + r) k, β' k)` or `(s.1 k, s.2 k)` for some `r ∈ propAll.support`,
where `β'` minimizes the empirical loss with Sobolev rescaling `γSob`. -/
theorem rffSweepStepPMF_support_mem {N K : ℕ} (lam eta γSob γMet : ℝ)
    (propAll : PMF (Fin K → ℤ × ℤ)) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    {s s' : (Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))}
    (hs' : s' ∈ (rffSweepStepPMF lam eta γSob γMet propAll x u s).support) :
    ∃ r ∈ propAll.support,
      let β' := empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs (s.1 + r)) x u
      ∀ k : Fin K, (s'.1 k = (s.1 + r) k ∧ s'.2 k = β' k) ∨
        (s'.1 k = s.1 k ∧ s'.2 k = s.2 k) := by
  rw [rffSweepStepPMF_def, PMF.support_bind, Set.mem_iUnion₂] at hs'
  rcases hs' with ⟨r, hr, hs'⟩
  rw [PMF.support_map, Set.mem_image] at hs'
  rcases hs' with ⟨accept, _, rfl⟩
  refine ⟨r, hr, fun k ↦ ?_⟩
  by_cases h : accept k <;> simp [h]

private lemma rffProdCoinPMF_finOne (p : Fin 1 → ℝ) (hp : ∀ k, p k ≤ 1) :
    rffProdCoinPMF p hp = (rffCoinPMF (p 0) (hp 0)).map (fun b _ ↦ b) := by
  ext f
  rw [rffProdCoinPMF, rffProdCoinPMF, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun b ↦ ?_
  rw [PMF.map_apply, tsum_eq_single Fin.elim0]
  · have heq : Fin.cons (α := fun _ : Fin 1 ↦ Bool) b Fin.elim0 = fun _ : Fin 1 ↦ b :=
      funext fun k ↦ by fin_cases k; rfl
    simp only [PMF.pure_apply, ite_true, heq, mul_boole]
    split_ifs <;> rfl
  · intro g hg; exact absurd (Subsingleton.elim g Fin.elim0) hg

private lemma pmf_pi_finOne {α : Type*} (prop : PMF α) :
    PMF.pi (fun _ : Fin 1 ↦ prop) = prop.map (fun r₀ _ ↦ r₀) := by
  ext r; rw [PMF.pi_apply, Fin.prod_univ_one, PMF.map_apply, tsum_eq_single (r 0)]
  · split_ifs with h
    · rfl
    · exfalso; exact h (funext fun k ↦ by fin_cases k; rfl)
  · intro r₀ hr₀
    split_ifs with h
    · exfalso; exact hr₀ (congr_fun h 0).symm
    · rfl

/-- For `K = 1` with independent proposal `PMF.pi (fun _ ↦ prop)`, `rffSweepStepPMF` equals
`rffSingleFreqStepPMF` at coordinate `0` (with decoupled `γSob` and `γMet`). -/
theorem rffSweepStepPMF_finOne_eq_rffSingleFreqStepPMF {N : ℕ} (lam eta γSob γMet : ℝ)
    (prop : PMF (ℤ × ℤ)) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (s : (Fin 1 → ℤ × ℤ) × (Fin 1 → EuclideanSpace ℂ (Fin 2))) :
    rffSweepStepPMF lam eta γSob γMet (PMF.pi fun _ : Fin 1 ↦ prop) x u s =
      rffSingleFreqStepPMF lam eta γSob γMet prop x u s 0 := by
  rw [rffSweepStepPMF_def, rffSingleFreqStepPMF_def, pmf_pi_finOne, PMF.bind_map]
  congr 1; funext r₀
  have hupd : Function.update s.1 0 (s.1 0 + r₀) = s.1 + fun _ : Fin 1 ↦ r₀ :=
    funext fun k ↦ by fin_cases k; simp
  dsimp only [Function.comp_def]
  rw [← hupd, rffProdCoinPMF_finOne, PMF.map_comp]
  congr 1; funext b; cases b
  · exact Prod.ext (funext fun k ↦ by fin_cases k; simp) (funext fun k ↦ by fin_cases k; simp)
  · exact Prod.ext (funext fun k ↦ by fin_cases k; simp [hupd])
      (funext fun k ↦ by fin_cases k; simp [hupd])

/-- `B`-sweep adaptive RFF Metropolis Markov chain on `(ω, β)`, initialized at
`rffInitialState` (using Sobolev rescaling `γSob`) and iterated via `rffSweepStepPMF` (using
Sobolev rescaling `γSob` and Metropolis exponent `γMet`). -/
noncomputable def rffSweepChainPMF {N K : ℕ} (lam eta γSob γMet : ℝ)
    (propAll : PMF (Fin K → ℤ × ℤ)) (x u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ℕ → PMF ((Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2)))
  | 0 => PMF.pure (rffInitialState K lam eta γSob x u)
  | B + 1 => (rffSweepChainPMF lam eta γSob γMet propAll x u B).bind
      (rffSweepStepPMF lam eta γSob γMet propAll x u)

/-- Unfolding of `rffSweepChainPMF` at `B = 0`. -/
lemma rffSweepChainPMF_zero {N K : ℕ} (lam eta γSob γMet : ℝ) (propAll : PMF (Fin K → ℤ × ℤ))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    rffSweepChainPMF lam eta γSob γMet propAll x u 0 =
      PMF.pure (rffInitialState K lam eta γSob x u) := by rfl

/-- Transition recurrence of `rffSweepChainPMF` at `B + 1`. -/
lemma rffSweepChainPMF_succ {N K : ℕ} (lam eta γSob γMet : ℝ) (propAll : PMF (Fin K → ℤ × ℤ))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (B : ℕ) :
    rffSweepChainPMF lam eta γSob γMet propAll x u (B + 1) =
      (rffSweepChainPMF lam eta γSob γMet propAll x u B).bind
        (rffSweepStepPMF lam eta γSob γMet propAll x u) := by rfl

/-- Post-loop final state distribution of Algorithm 1 (`main.tex` line 217): runs
`rffSweepChainPMF` with Sobolev rescaling `γSob` and Metropolis exponent `γMet`, then solves
`β ← argmin empiricalLoss(ω)` (with Sobolev rescaling `γSob`) for the terminal frequency `ω`. -/
noncomputable def rffFinalStatePMF {N K : ℕ} (lam eta γSob γMet : ℝ)
    (propAll : PMF (Fin K → ℤ × ℤ)) (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (B : ℕ) :
    PMF ((Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))) :=
  (rffSweepChainPMF lam eta γSob γMet propAll x u B).map
    fun s ↦ (s.1, empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs s.1) x u)

/-- Unfolding of `rffFinalStatePMF`. -/
lemma rffFinalStatePMF_def {N K : ℕ} (lam eta γSob γMet : ℝ) (propAll : PMF (Fin K → ℤ × ℤ))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (B : ℕ) :
    rffFinalStatePMF lam eta γSob γMet propAll x u B =
      (rffSweepChainPMF lam eta γSob γMet propAll x u B).map
        fun s ↦ (s.1, empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs s.1) x u) := by rfl

/-- Algorithm 1 Markov chain driven by the `K`-dimensional rounded Gaussian proposal
`rffGaussianProposalPMF K σ`, with Sobolev rescaling `γSob` and Metropolis exponent `γMet`. -/
noncomputable def rffGaussianChainPMF {N K : ℕ} (lam eta γSob γMet σ : ℝ)
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (B : ℕ) :
    PMF ((Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))) :=
  rffSweepChainPMF lam eta γSob γMet (rffGaussianProposalPMF K σ) x u B

/-- Post-loop final state distribution of Algorithm 1 with rounded Gaussian proposals, Sobolev
rescaling `γSob`, and Metropolis exponent `γMet`. -/
noncomputable def rffGaussianFinalStatePMF {N K : ℕ} (lam eta γSob γMet σ : ℝ)
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (B : ℕ) :
    PMF ((Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))) :=
  rffFinalStatePMF lam eta γSob γMet (rffGaussianProposalPMF K σ) x u B

/-- Final random Fourier feature spatial interpolant produced by the Metropolis RFF sampler,
using Sobolev frequency-rescaling hyperparameter `γSob`. -/
noncomputable def rffOutputModel {N K : ℕ} (lam eta γSob : ℝ)
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (ω : Fin K → ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
  fourierFeatureEval (freqsFromIntPairs ω)
    (empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs ω) x u)

/-- Unfolding of `rffOutputModel`. -/
lemma rffOutputModel_def {N K : ℕ} (lam eta γSob : ℝ)
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (ω : Fin K → ℤ × ℤ) :
    rffOutputModel lam eta γSob x u ω = fourierFeatureEval (freqsFromIntPairs ω)
      (empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs ω) x u) := by rfl

/-- RFF output coefficients uniquely minimize `empiricalLoss` (with Sobolev rescaling `γSob`)
for `0 < lam`, `0 ≤ eta`, `0 ≤ γSob`. -/
theorem rffOutputCoeffs_isUniqueMinimizer {N K : ℕ} {lam eta γSob : ℝ} (hlam : 0 < lam)
    (heta : 0 ≤ eta) (hγ : 0 ≤ γSob) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (ω : Fin K → ℤ × ℤ) :
    IsEmpiricalLossMinimizer lam eta γSob (freqsFromIntPairs ω) x u
        (empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs ω) x u) ∧
      ∀ β', IsEmpiricalLossMinimizer lam eta γSob (freqsFromIntPairs ω) x u β' →
        β' = empiricalLossMinCoeffs lam eta γSob (freqsFromIntPairs ω) x u :=
  ⟨isEmpiricalLossMinimizer_empiricalLossMinCoeffs hlam heta hγ (freqsFromIntPairs ω) x u,
    fun _ hβ' ↦ eq_empiricalLossMinCoeffs_of_isEmpiricalLossMinimizer hlam heta hγ _ x u hβ'⟩

/-- Every state `s` in the support of `rffFinalStatePMF` has amplitude vector `s.2` uniquely
minimizing `empiricalLoss` (with Sobolev rescaling `γSob`) at `s.1` and realizes `rffOutputModel`,
for any Metropolis exponent `γMet`. -/
theorem rffFinalStatePMF_support_isUniqueMinimizer {N K : ℕ} {lam eta γSob : ℝ} (hlam : 0 < lam)
    (heta : 0 ≤ eta) (hγ : 0 ≤ γSob) (γMet : ℝ) (propAll : PMF (Fin K → ℤ × ℤ))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (B : ℕ)
    {s : (Fin K → ℤ × ℤ) × (Fin K → EuclideanSpace ℂ (Fin 2))}
    (hs : s ∈ (rffFinalStatePMF lam eta γSob γMet propAll x u B).support) :
    (IsEmpiricalLossMinimizer lam eta γSob (freqsFromIntPairs s.1) x u s.2 ∧
      ∀ β', IsEmpiricalLossMinimizer lam eta γSob (freqsFromIntPairs s.1) x u β' → β' = s.2) ∧
      fourierFeatureEval (freqsFromIntPairs s.1) s.2 = rffOutputModel lam eta γSob x u s.1 := by
  rw [rffFinalStatePMF_def, PMF.support_map, Set.mem_image] at hs
  rcases hs with ⟨s₀, _, rfl⟩
  exact ⟨rffOutputCoeffs_isUniqueMinimizer hlam heta hγ x u s₀.1, rfl⟩

/-- Default number of Fourier frequencies `K = 400`. -/
def defaultRFFFreqCount : ℕ := 400

/-- Default number of Metropolis sweeps `B = 500`. -/
def defaultRFFSteps : ℕ := 500

/-- Default periodicity vector `τ = (4 · 10^6, 4 · 10^6)`. -/
noncomputable def defaultRFFPeriod : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(4e6 : ℝ), (4e6 : ℝ)]

/-- Asymptotically optimal Metropolis exponent `γMet = 3 d - 2` (`γ` in `main.tex` line 222)
in `d` dimensions. -/
def optimalMetropolisExponent (d : ℕ) : ℝ := 3 * (d : ℝ) - 2

/-- Asymptotically optimal random-walk Metropolis proposal variance `σ = 2.4^2 / d`. -/
noncomputable def optimalProposalScale (d : ℕ) : ℝ := (2.4 : ℝ) ^ 2 / (d : ℝ)

/-- In dimension `d = 2`, optimal hyperparameters equal `4` and `2.88`. -/
lemma optimalRFFHyperparams_two :
    optimalMetropolisExponent 2 = 4 ∧ optimalProposalScale 2 = 2.88 := by
  rw [optimalMetropolisExponent, optimalProposalScale]; norm_num

/-- For `d ≥ 1`, `optimalMetropolisExponent d` and `optimalProposalScale d` are positive. -/
lemma optimalRFFHyperparams_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < optimalMetropolisExponent d ∧ 0 < optimalProposalScale d := by
  have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  rw [optimalMetropolisExponent, optimalProposalScale]; exact ⟨by linarith, by positivity⟩

end RandomFourierFeaturesAlgorithm

section InverseDistanceWeighting

/-- Inverse distance weight `dist(x₀, y) ^ (-p)` for the IDW interpolation family. -/
noncomputable def idwWeight (p : ℝ) (x₀ y : EuclideanSpace ℝ (Fin 2)) : ℝ := (dist x₀ y) ^ (-p)

/-- Unfolding of `idwWeight`. -/
lemma idwWeight_def (p : ℝ) (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    idwWeight p x₀ y = (dist x₀ y) ^ (-p) := by rfl

/-- `idwWeight` is nonnegative. -/
lemma idwWeight_nonneg (p : ℝ) (x₀ y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ idwWeight p x₀ y :=
  Real.rpow_nonneg dist_nonneg (-p)

/-- `idwWeight` is positive whenever `x₀ ≠ y`. -/
lemma idwWeight_pos_of_ne (p : ℝ) {x₀ y : EuclideanSpace ℝ (Fin 2)} (hne : x₀ ≠ y) :
    0 < idwWeight p x₀ y := Real.rpow_pos_of_pos (dist_pos.mpr hne) (-p)

/-- At `p = 0`, `idwWeight 0 x₀ y = 1`. -/
@[simp, grind =] lemma idwWeight_zero_exp (x₀ y : EuclideanSpace ℝ (Fin 2)) :
    idwWeight 0 x₀ y = 1 := by simp [idwWeight_def]

/-- Inverse distance weighting (IDW) spatial interpolant `f_D^p(y)`, with singularity removal
at observed sites `y = x n` by averaging observations at `y`. -/
noncomputable def idwInterpolant {N : ℕ} (p : ℝ) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let same := Finset.univ.filter (fun n : Fin N ↦ x n = y)
  if same.Nonempty then (same.card : ℝ)⁻¹ • ∑ n ∈ same, u n
  else (∑ n : Fin N, idwWeight p (x n) y)⁻¹ • ∑ n : Fin N, idwWeight p (x n) y • u n

/-- Unfolding of `idwInterpolant`. -/
lemma idwInterpolant_def {N : ℕ} (p : ℝ) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 2)) : idwInterpolant p x u y =
      let same := Finset.univ.filter (fun n : Fin N ↦ x n = y)
      if same.Nonempty then (same.card : ℝ)⁻¹ • ∑ n ∈ same, u n
      else (∑ n : Fin N, idwWeight p (x n) y)⁻¹ • ∑ n : Fin N, idwWeight p (x n) y • u n := by rfl

/-- Outside `Set.range x`, `idwInterpolant` is the normalized IDW weighted sum. -/
lemma idwInterpolant_of_not_mem_range {N : ℕ} (p : ℝ) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∉ Set.range x) : idwInterpolant p x u y =
      (∑ n : Fin N, idwWeight p (x n) y)⁻¹ • ∑ n : Fin N, idwWeight p (x n) y • u n := by
  rw [idwInterpolant_def]; simp [show ¬(Finset.univ.filter fun n : Fin N ↦ x n = y).Nonempty
    from fun ⟨n, hn⟩ ↦ hy ⟨n, (Finset.mem_filter.mp hn).2⟩]

/-- Exact interpolation at observed station sites when stations `x` are distinct. -/
theorem idwInterpolant_at_site {N : ℕ} (p : ℝ) {x : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hx : Function.Injective x) (u : Fin N → EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    idwInterpolant p x u (x n) = u n := by
  rw [idwInterpolant_def]
  simp [show Finset.univ.filter (fun m : Fin N ↦ x m = x n) = {n} by ext m; simp [hx.eq_iff]]

/-- Away from sample sites, `p = 0` reduces `idwInterpolant` to the arithmetic mean. -/
theorem idwInterpolant_zero_eq_mean {N : ℕ} (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∉ Set.range x) :
    idwInterpolant 0 x u y = (N : ℝ)⁻¹ • ∑ n : Fin N, u n := by
  rw [idwInterpolant_of_not_mem_range 0 x u hy]; simp

/-- For `0 < N`, `idwInterpolant p x u y` lies in every convex set containing all `u n`. -/
theorem idwInterpolant_mem_of_convex {N : ℕ} (hN : 0 < N) (p : ℝ)
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2))
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : Convex ℝ s) (hu : ∀ n : Fin N, u n ∈ s) :
    idwInterpolant p x u y ∈ s := by
  rw [idwInterpolant_def]
  by_cases hsame : (Finset.univ.filter (fun n : Fin N ↦ x n = y)).Nonempty
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsame h, Finset.smul_sum]
    have hc : (0 : ℝ) < (Finset.univ.filter (fun n : Fin N ↦ x n = y)).card :=
      Nat.cast_pos.mpr hsame.card_pos
    exact hs.sum_mem (fun _ _ ↦ inv_nonneg.mpr hc.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']) (fun n _ ↦ hu n)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsame, Finset.smul_sum]; simp_rw [smul_smul]
    have hpos (n : Fin N) : 0 < idwWeight p (x n) y :=
      idwWeight_pos_of_ne p fun heq ↦ hsame ⟨n, by simp [heq]⟩
    have hspos : 0 < ∑ n : Fin N, idwWeight p (x n) y := Finset.sum_pos
      (fun n _ ↦ hpos n) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
    exact hs.sum_mem (fun n _ ↦ mul_nonneg (inv_nonneg.mpr hspos.le) (hpos n).le)
      (by rw [← Finset.mul_sum, inv_mul_cancel₀ hspos.ne']) (fun n _ ↦ hu n)

/-- Coordinate bounds for IDW: for `0 < N`, every interpolated coordinate lies between the
minimum and maximum observed coordinates. -/
theorem idwInterpolant_coord_bounds {N : ℕ} (hN : 0 < N) (p : ℝ)
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
        (fun n ↦ u n i) ≤ idwInterpolant p x u y i ∧
      idwInterpolant p x u y i ≤ Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) (fun n ↦ u n i) := by
  have hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  set m := Finset.univ.inf' hne (fun n ↦ u n i); set M := Finset.univ.sup' hne (fun n ↦ u n i)
  have hlo : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | m ≤ v i} := fun v₁ hv₁ v₂ hv₂ a b ha hb
      hab ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv₁ hv₂ ⊢
    nlinarith [show m = a * m + b * m by rw [← add_mul, hab, one_mul]]
  have hhi : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | v i ≤ M} := fun v₁ hv₁ v₂ hv₂ a b ha hb
      hab ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv₁ hv₂ ⊢
    nlinarith [show M = a * M + b * M by rw [← add_mul, hab, one_mul]]
  exact ⟨idwInterpolant_mem_of_convex hN p x u y hlo fun n ↦ Finset.inf'_le (fun k ↦ u k i)
      (Finset.mem_univ n), idwInterpolant_mem_of_convex hN p x u y hhi fun n ↦ Finset.le_sup'
      (fun k ↦ u k i) (Finset.mem_univ n)⟩

/-- Norm bound for IDW: interpolated wind speed never exceeds the maximum observed speed. -/
theorem idwInterpolant_norm_le {N : ℕ} (hN : 0 < N) (p : ℝ)
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖idwInterpolant p x u y‖ ≤ Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) (fun n ↦ ‖u n‖) :=
  mem_closedBall_zero_iff.mp (idwInterpolant_mem_of_convex hN p x u y (convex_closedBall 0
    (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) fun n ↦ ‖u n‖))
    fun n ↦ mem_closedBall_zero_iff.mpr (Finset.le_sup' (fun k ↦ ‖u k‖) (Finset.mem_univ n)))

/-- Nearest-neighbor limit of IDW: if `y ∉ Set.range x` and `n₀` is the unique strictly closest
station to `y`, then `idwInterpolant p x u y → u n₀` as `p → ∞`. -/
theorem tendsto_idwInterpolant_atTop {N : ℕ} (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∉ Set.range x) (n₀ : Fin N)
    (huniq : ∀ n : Fin N, n ≠ n₀ → dist (x n₀) y < dist (x n) y) :
    Tendsto (fun p : ℝ ↦ idwInterpolant p x u y) atTop (𝓝 (u n₀)) := by
  have hd₀ : 0 < dist (x n₀) y := dist_pos.mpr fun h ↦ hy ⟨n₀, h⟩
  let q : Fin N → ℝ := fun n ↦ dist (x n₀) y / dist (x n) y
  have hq_lim (n : Fin N) : Tendsto (fun p : ℝ ↦ (q n) ^ p) atTop
      (𝓝 (if n = n₀ then (1 : ℝ) else 0)) := by
    by_cases hn : n = n₀
    · subst hn; simp [q, div_self hd₀.ne']
    · simp only [hn, ↓reduceIte]; have hd_n := huniq n hn; have hq0 : 0 ≤ q n := by positivity
      exact tendsto_rpow_atTop_of_base_lt_one (q n) (by linarith)
        ((div_lt_one (lt_trans hd₀ hd_n)).mpr hd_n)
  have hrew (p : ℝ) : idwInterpolant p x u y =
      (∑ n : Fin N, (q n) ^ p)⁻¹ • ∑ n : Fin N, (q n) ^ p • u n := by
    rw [idwInterpolant_of_not_mem_range p x u hy]
    set s := (dist (x n₀) y) ^ p; have hs : 0 < s := Real.rpow_pos_of_pos hd₀ p
    have hq_eq (n : Fin N) : (q n) ^ p = s * idwWeight p (x n) y := by
      have hd_n : 0 < dist (x n) y := dist_pos.mpr fun h ↦ hy ⟨n, h⟩
      rw [idwWeight_def, Real.rpow_neg hd_n.le, Real.div_rpow hd₀.le hd_n.le, div_eq_mul_inv]
    simp_rw [hq_eq, ← Finset.mul_sum, mul_smul, ← Finset.smul_sum, smul_smul, _root_.mul_inv_rev,
      mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  simp_rw [hrew]
  simpa using ((tendsto_finsetSum Finset.univ fun n _ ↦ hq_lim n).inv₀
    (by simp : (∑ n : Fin N, if n = n₀ then (1 : ℝ) else 0) ≠ 0)).smul
    (tendsto_finsetSum Finset.univ fun n _ ↦ (hq_lim n).smul_const (u n))

end InverseDistanceWeighting

section KrigingInterpolationAndOptimality

/-- Spatial covariance matrix `C_{m,n} = C(dist(x_m, x_n))` induced by covariogram `C`. -/
noncomputable def krigingCovMatrix {N : ℕ} (C : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦ C (dist (x m) (x n))

/-- Entrywise formula for `krigingCovMatrix`. -/
@[simp, grind =] lemma krigingCovMatrix_apply {N : ℕ} (C : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (m n : Fin N) :
    krigingCovMatrix C x m n = C (dist (x m) (x n)) := by rfl

/-- `krigingCovMatrix` is symmetric for any covariogram `C`. -/
theorem krigingCovMatrix_isSymm {N : ℕ} (C : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (krigingCovMatrix C x).IsSymm := by ext m n; simp [dist_comm]

/-- Spatial cross-covariance vector `c_n(y) = C(dist(x_n, y))`. -/
noncomputable def krigingCovVec {N : ℕ} (C : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 2)) : Fin N → ℝ := fun n ↦ C (dist (x n) y)

/-- Entrywise formula for `krigingCovVec`. -/
@[simp, grind =] lemma krigingCovVec_apply {N : ℕ} (C : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    krigingCovVec C x y n = C (dist (x n) y) := by rfl

/-- At site `x n`, `krigingCovVec C x (x n)` is the `n`-th column of `krigingCovMatrix`. -/
lemma krigingCovVec_eq_col {N : ℕ} (C : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (n : Fin N) : krigingCovVec C x (x n) = (krigingCovMatrix C x).col n := by ext m; simp

/-- Kriging predictor `f_D(y) = μ_D(y) + ∑ n, (C⁻¹ *ᵥ c(y))_n • (u_n - μ_D(x_n))`. -/
noncomputable def krigingInterpolant {N : ℕ} (C : ℝ → ℝ)
    (μD : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  μD y + ∑ n : Fin N, ((krigingCovMatrix C x)⁻¹ *ᵥ krigingCovVec C x y) n • (u n - μD (x n))

/-- Unfolding of `krigingInterpolant`. -/
lemma krigingInterpolant_def {N : ℕ} (C : ℝ → ℝ)
    (μD : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) :
    krigingInterpolant C μD x u y = μD y + ∑ n : Fin N,
      ((krigingCovMatrix C x)⁻¹ *ᵥ krigingCovVec C x y) n • (u n - μD (x n)) := by rfl

/-- Coordinatewise formula `μ_D(y)_i + ε_i ⬝ᵥ (C⁻¹ *ᵥ c(y))` for `krigingInterpolant`. -/
@[simp, grind =] lemma krigingInterpolant_apply {N : ℕ} (C : ℝ → ℝ)
    (μD : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    krigingInterpolant C μD x u y i = μD y i + (fun n ↦ u n i - μD (x n) i) ⬝ᵥ
      ((krigingCovMatrix C x)⁻¹ *ᵥ krigingCovVec C x y) := by
  rw [krigingInterpolant_def]; simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- Each coordinate of `krigingInterpolant` equals `μ_D(y)_i` plus zero-trend
`ProbabilityTheory.krigingMean` on the residuals `u_n - μ_D(x_n)`. -/
theorem krigingInterpolant_apply_eq_krigingMean_zeroTrend {N : ℕ} (C : ℝ → ℝ)
    (μD : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    krigingInterpolant C μD x u y i = μD y i + ProbabilityTheory.krigingMean
      (krigingCovMatrix C x) (0 : Matrix (Fin N) (Fin 0) ℝ) (fun n ↦ u n i - μD (x n) i)
      0 (krigingCovVec C x y) := by
  rw [krigingInterpolant_apply, ProbabilityTheory.krigingMean_def,
    ProbabilityTheory.krigingDualWeights_def]
  simp only [Matrix.zero_mulVec, sub_zero, dotProduct_zero, zero_add]; congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (krigingCovMatrix_isSymm C x).inv.eq,
    dotProduct_comm]

/-- When `μD` is simultaneously fitted as the GLS linear trend estimator on a design basis
`f : ℝ² → ℝ^M` (`F.row n = f (x n)`), `krigingInterpolant` equals
`ProbabilityTheory.krigingMean`. -/
theorem krigingInterpolant_apply_eq_universalKriging {N M : ℕ} (C : ℝ → ℝ)
    (F : Matrix (Fin N) (Fin M) ℝ) (f : EuclideanSpace ℝ (Fin 2) → (Fin M → ℝ))
    (μD : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2)) (hF : ∀ n : Fin N, F.row n = f (x n))
    (hμD : ∀ z i, μD z i =
      ProbabilityTheory.glsEstimator (krigingCovMatrix C x) F (fun n ↦ u n i) ⬝ᵥ f z)
    (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    krigingInterpolant C μD x u y i = ProbabilityTheory.krigingMean (krigingCovMatrix C x) F
        (fun n ↦ u n i) (f y) (krigingCovVec C x y) := by
  set Ψ := krigingCovMatrix C x; set obs : Fin N → ℝ := fun n ↦ u n i
  have hres : (fun n ↦ u n i - μD (x n) i) =
      obs - F *ᵥ ProbabilityTheory.glsEstimator Ψ F obs := by
    ext n; change u n i - μD (x n) i = obs n - (F *ᵥ ProbabilityTheory.glsEstimator Ψ F obs) n
    rw [hμD (x n) i, ← hF n, Matrix.mulVec, dotProduct_comm]; rfl
  rw [krigingInterpolant_apply, hμD y i, ProbabilityTheory.krigingMean_def,
    ProbabilityTheory.krigingDualWeights_def, ← hres]; congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (krigingCovMatrix_isSymm C x).inv.eq,
    dotProduct_comm]

/-- When `krigingCovMatrix C x` is positive definite, `krigingInterpolant` reproduces `u n` at
station `x n`. -/
theorem krigingInterpolant_at_site {N : ℕ} {C : ℝ → ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin 2)} (hC : (krigingCovMatrix C x).PosDef)
    (μD : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    krigingInterpolant C μD x u (x n) = u n := by
  ext i; rw [krigingInterpolant_apply_eq_krigingMean_zeroTrend, krigingCovVec_eq_col]
  rw [← (by ext k; exact Fin.elim0 k : (0 : Matrix (Fin N) (Fin 0) ℝ).row n = 0),
    ProbabilityTheory.krigingMean_col_eq hC _ (fun m ↦ u m i - μD (x m) i) n]; ring

/-- Empirical second-moment covariance matrix `∫ ε_m ε_n dP` of `L²(Ω)` random variables. -/
noncomputable def l2CovMatrix {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : Fin N → Ω → ℝ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun m n ↦ ∫ ω, ε m ω * ε n ω ∂P

/-- Entrywise evaluation of `l2CovMatrix`. -/
@[simp, grind =] lemma l2CovMatrix_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : Fin N → Ω → ℝ) (m n : Fin N) : l2CovMatrix P ε m n = ∫ ω, ε m ω * ε n ω ∂P := by rfl

/-- Cross-covariance vector `∫ ε_n εTarget dP` of `L²(Ω)` random variables. -/
noncomputable def l2CovVec {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : Fin N → Ω → ℝ) (εTarget : Ω → ℝ) : Fin N → ℝ := fun n ↦ ∫ ω, ε n ω * εTarget ω ∂P

/-- Entrywise evaluation of `l2CovVec`. -/
@[simp, grind =] lemma l2CovVec_apply {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : Fin N → Ω → ℝ) (εTarget : Ω → ℝ) (n : Fin N) :
    l2CovVec P ε εTarget n = ∫ ω, ε n ω * εTarget ω ∂P := by rfl

/-- Expected squared prediction error `∫ (εTarget - ∑ n, w_n ε_n)^2 dP`. -/
noncomputable def l2PredSqErr {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : Fin N → Ω → ℝ) (εTarget : Ω → ℝ) (w : Fin N → ℝ) : ℝ :=
  ∫ ω, (εTarget ω - ∑ n : Fin N, w n * ε n ω) ^ 2 ∂P

/-- Unfolding of `l2PredSqErr`. -/
lemma l2PredSqErr_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ε : Fin N → Ω → ℝ)
    (εTarget : Ω → ℝ) (w : Fin N → ℝ) : l2PredSqErr P ε εTarget w =
      ∫ ω, (εTarget ω - ∑ n : Fin N, w n * ε n ω) ^ 2 ∂P := by rfl

/-- `l2CovMatrix` is symmetric. -/
lemma l2CovMatrix_isSymm {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : Fin N → Ω → ℝ) : (l2CovMatrix P ε).IsSymm := by ext m n; simp [mul_comm]

private lemma l2PredSqErr_quadForm {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Fin N → Ω → ℝ} (hε : ∀ n, MemLp (ε n) 2 P) (h : Fin N → ℝ) :
    ∫ ω, (∑ n : Fin N, h n * ε n ω) ^ 2 ∂P = h ⬝ᵥ (l2CovMatrix P ε *ᵥ h) := by
  have hint (m n : Fin N) : Integrable (fun ω ↦ h m * h n * (ε m ω * ε n ω)) P :=
    ((hε m).integrable_mul (hε n)).const_mul _
  rw [show (fun ω ↦ (∑ n : Fin N, h n * ε n ω) ^ 2) = fun ω ↦ ∑ m : Fin N, ∑ n : Fin N,
        h m * h n * (ε m ω * ε n ω) from funext fun ω ↦ by
      simp only [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring,
    integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint m n]
  simp only [dotProduct, Matrix.mulVec, l2CovMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [integral_finsetSum _ fun n _ ↦ hint m n]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [integral_const_mul]; ring

private lemma l2PredSqErr_diff {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Fin N → Ω → ℝ} (hε : ∀ n, MemLp (ε n) 2 P) {εTarget : Ω → ℝ} (hT : MemLp εTarget 2 P)
    (w h : Fin N → ℝ) : l2PredSqErr P ε εTarget (w + h) - l2PredSqErr P ε εTarget w =
      h ⬝ᵥ (l2CovMatrix P ε *ᵥ h) + 2 * (h ⬝ᵥ (l2CovMatrix P ε *ᵥ w - l2CovVec P ε εTarget)) := by
  let r : Ω → ℝ := fun ω ↦ εTarget ω - ∑ n : Fin N, w n * ε n ω
  let d : Ω → ℝ := fun ω ↦ ∑ n : Fin N, h n * ε n ω
  have hr_lp : MemLp r 2 P := hT.sub (memLp_finsetSum _ fun n _ ↦ (hε n).const_mul (w n))
  have hd_lp : MemLp d 2 P := memLp_finsetSum _ fun n _ ↦ (hε n).const_mul (h n)
  have hrd : Integrable (fun ω ↦ (-2) * (r ω * d ω)) P := (hr_lp.integrable_mul hd_lp).const_mul _
  have hexp : (fun ω ↦ (εTarget ω - ∑ n : Fin N, (w + h) n * ε n ω) ^ 2) =
      fun ω ↦ (r ω ^ 2 + (-2) * (r ω * d ω)) + d ω ^ 2 := by
    ext ω; have hs : ∑ n : Fin N, (w + h) n * ε n ω = (∑ n : Fin N, w n * ε n ω) + d ω := by
      simp only [d, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hs]; dsimp only [r]; ring
  have hcross : ∫ ω, r ω * d ω ∂P = h ⬝ᵥ (l2CovVec P ε εTarget - l2CovMatrix P ε *ᵥ w) := by
    rw [show (fun ω ↦ r ω * d ω) = fun ω ↦ ∑ n : Fin N, h n * (r ω * ε n ω) by
        ext ω; simp only [d, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring,
      integral_finsetSum _ (f := fun n ω ↦ h n * (r ω * ε n ω))
        fun n _ ↦ (hr_lp.integrable_mul (hε n)).const_mul _]
    simp only [dotProduct, Pi.sub_apply, Matrix.mulVec, l2CovVec_apply, l2CovMatrix_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [integral_const_mul]; congr 1
    have hrexp : (fun ω ↦ r ω * ε n ω) =
        fun ω ↦ ε n ω * εTarget ω - ∑ m : Fin N, w m * (ε n ω * ε m ω) := by
      ext ω; simp only [r, sub_mul, Finset.sum_mul]
      exact congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun m _ ↦ by ring)
    have hintm (m : Fin N) : Integrable (fun ω ↦ w m * (ε n ω * ε m ω)) P :=
      ((hε n).integrable_mul (hε m)).const_mul _
    rw [hrexp, integral_sub (f := fun ω ↦ ε n ω * εTarget ω) ((hε n).integrable_mul hT)
        (integrable_finsetSum _ fun m _ ↦ hintm m),
      integral_finsetSum _ (f := fun m ω ↦ w m * (ε n ω * ε m ω)) fun m _ ↦ hintm m]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_const_mul, mul_comm]
  rw [l2PredSqErr_def, l2PredSqErr_def, hexp,
    integral_add (f := fun ω ↦ r ω ^ 2 + (-2) * (r ω * d ω)) (g := fun ω ↦ d ω ^ 2)
      (hr_lp.integrable_sq.add hrd) hd_lp.integrable_sq,
    integral_add (f := fun ω ↦ r ω ^ 2) (g := fun ω ↦ (-2) * (r ω * d ω))
      hr_lp.integrable_sq hrd,
    integral_const_mul, l2PredSqErr_quadForm hε h, hcross]
  simp only [dotProduct_sub]; ring

/-- `l2CovMatrix` is positive semidefinite for any `L²(Ω)` family `ε`. -/
theorem l2CovMatrix_posSemidef {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Fin N → Ω → ℝ} (hε : ∀ n, MemLp (ε n) 2 P) : (l2CovMatrix P ε).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (l2CovMatrix_isSymm P ε) fun h ↦ ?_
  rw [star_trivial, ← l2PredSqErr_quadForm hε h]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Normal-equation optimality characterization: weights `w` minimize `l2PredSqErr` if and only
if `l2CovMatrix P ε *ᵥ w = l2CovVec P ε εTarget`. -/
theorem krigingWeights_isMin_iff {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Fin N → Ω → ℝ} (hε : ∀ n, MemLp (ε n) 2 P) {εTarget : Ω → ℝ} (hT : MemLp εTarget 2 P)
    (w : Fin N → ℝ) :
    (∀ w' : Fin N → ℝ, l2PredSqErr P ε εTarget w ≤ l2PredSqErr P ε εTarget w') ↔
      l2CovMatrix P ε *ᵥ w = l2CovVec P ε εTarget := by
  have hPSD := l2CovMatrix_posSemidef hε; constructor
  · intro hmin; set r := l2CovMatrix P ε *ᵥ w - l2CovVec P ε εTarget
    set a := r ⬝ᵥ (l2CovMatrix P ε *ᵥ r); set b := r ⬝ᵥ r
    have ha : 0 ≤ a := hPSD.dotProduct_mulVec_nonneg r
    have hb_eq : b = ∑ n : Fin N, (r n) ^ 2 := by simp only [b, dotProduct, sq]
    have hb : 0 ≤ b := hb_eq ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpoly (t : ℝ) : 0 ≤ a * t ^ 2 - 2 * b * t := by
      have ht := sub_nonneg.mpr (hmin (w + (-t) • r))
      rw [l2PredSqErr_diff hε hT w ((-t) • r)] at ht
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at ht
      linarith
    have hb_le : b ≤ 0 := by
      by_contra hpos; push Not at hpos; have ht := hpoly (b / (a + 1))
      rw [show a * (b / (a + 1)) ^ 2 - 2 * b * (b / (a + 1)) =
          -(b ^ 2 * (a + 2) / (a + 1) ^ 2) by field_simp; ring] at ht
      exact absurd ht (not_le_of_gt (neg_lt_zero.mpr (div_pos (mul_pos (sq_pos_of_pos hpos)
        (by linarith)) (sq_pos_of_pos (by linarith)))))
    have hb0 : b = 0 := le_antisymm hb_le hb
    rw [hb_eq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hb0
    exact sub_eq_zero.mp (funext fun n ↦ sq_eq_zero_iff.mp (hb0 n (Finset.mem_univ n)))
  · intro hsol w'
    rw [show w' = w + (w' - w) by abel, ← sub_nonneg,
      l2PredSqErr_diff hε hT w (w' - w), hsol, sub_self, dotProduct_zero, mul_zero, add_zero]
    exact hPSD.dotProduct_mulVec_nonneg (w' - w)

/-- Unique global optimality of `(l2CovMatrix P ε)⁻¹ *ᵥ l2CovVec P ε εTarget` when `l2CovMatrix`
is positive definite. -/
theorem krigingWeights_unique {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Fin N → Ω → ℝ} (hε : ∀ n, MemLp (ε n) 2 P) (hPD : (l2CovMatrix P ε).PosDef)
    {εTarget : Ω → ℝ} (hT : MemLp εTarget 2 P) :
    ∃! w : Fin N → ℝ, ∀ w' : Fin N → ℝ,
      l2PredSqErr P ε εTarget w ≤ l2PredSqErr P ε εTarget w' := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  simp_rw [krigingWeights_isMin_iff hε hT]
  refine ⟨(l2CovMatrix P ε)⁻¹ *ᵥ l2CovVec P ε εTarget, ?_, fun w hw ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul _ hdet, ← Matrix.mulVec_mulVec, hw]

end KrigingInterpolationAndOptimality

section RandomForestNeuralNetAndCombo

/-- Multi-index exponents `(a, b, c)` of monomials `x^a y^b z^c` with total degree `≤ 3`. -/
def degLeThreeExponents : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 4).filter (fun e ↦ e.1 + e.2.1 + e.2.2 ≤ 3)

/-- There are exactly `20` polynomial monomials of degree at most `3` in `3` variables. -/
theorem card_degLeThreeExponents : degLeThreeExponents.card = 20 := by decide

/-- Polynomial feature map `φ : ℝ³ → ℝ^{degLeThreeExponents}` sending `(x, y, z)` to
`x^a y^b z^c`. -/
def rfPolyFeatureMap (p : ℝ × ℝ × ℝ) (e : degLeThreeExponents) : ℝ :=
  p.1 ^ e.1.1 * p.2.1 ^ e.1.2.1 * p.2.2 ^ e.1.2.2

/-- Canonical `EuclideanSpace ℝ (Fin 20)` representation of the 20 degree-`≤ 3` features. -/
noncomputable def rfPolyFeatureVec (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 20) :=
  WithLp.toLp 2 (fun j : Fin 20 ↦ rfPolyFeatureMap p ((Fintype.equivFinOfCardEq
    (by simpa using card_degLeThreeExponents)).symm j))

/-- Default number of regression trees `M = 200` in the random forest benchmark. -/
def defaultRandomForestTreeCount : ℕ := 200

/-- Random forest ensemble prediction `(M : ℝ)⁻¹ • ∑ m, (forest m).eval w.ofLp` averaging `M`
axis-aligned binary decision trees over `ℝ²⁰`. -/
noncomputable def rfForestEval {M : ℕ}
    (forest : Fin M → BinaryDecisionTree.AxisAlignedTree (Fin 20) ℝ (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 20)) : EuclideanSpace ℝ (Fin 2) :=
  (M : ℝ)⁻¹ • ∑ m : Fin M, (forest m).eval w.ofLp

/-- Unfolding of `rfForestEval`. -/
lemma rfForestEval_def {M : ℕ}
    (forest : Fin M → BinaryDecisionTree.AxisAlignedTree (Fin 20) ℝ (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 20)) :
    rfForestEval forest w = (M : ℝ)⁻¹ • ∑ m : Fin M, (forest m).eval w.ofLp := by rfl

/-- Random forest spatial predictor `rfForestEval forest ∘ rfPolyFeatureVec` combining degree-`≤ 3`
polynomial features of `(x, y, z(x, y))` with an `M`-tree axis-aligned random forest. -/
noncomputable def rfPolyModel {M : ℕ}
    (forest : Fin M → BinaryDecisionTree.AxisAlignedTree (Fin 20) ℝ (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  rfForestEval forest (rfPolyFeatureVec (x 0, x 1, z x))

/-- Unfolding of `rfPolyModel`. -/
lemma rfPolyModel_def {M : ℕ}
    (forest : Fin M → BinaryDecisionTree.AxisAlignedTree (Fin 20) ℝ (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rfPolyModel forest z x = rfForestEval forest (rfPolyFeatureVec (x 0, x 1, z x)) := by rfl

/-- For `0 < M`, `rfForestEval forest w` lies in any convex set containing every tree leaf label
on `BinaryDecisionTree.leafNodes (forest m).depth`. -/
theorem rfForestEval_mem_of_convex {M : ℕ} (hM : 0 < M)
    (forest : Fin M → BinaryDecisionTree.AxisAlignedTree (Fin 20) ℝ (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 20)) {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : Convex ℝ s)
    (hleaves : ∀ (m : Fin M) (ℓ : ℕ),
      ℓ ∈ BinaryDecisionTree.leafNodes (forest m).depth → (forest m).leafLabel ℓ ∈ s) :
    rfForestEval forest w ∈ s := by
  rw [rfForestEval_def, Finset.smul_sum]
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  refine hs.sum_mem (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hMr]) fun m _ ↦ ?_
  rw [(forest m).eval_eq_leafLabel_routedLeaf]
  exact hleaves m _ ((forest m).routedLeaf_mem_leafNodes w.ofLp)

/-- For `0 < M`, `rfPolyModel forest z x` lies in any convex set containing all leaf labels. -/
theorem rfPolyModel_mem_of_convex {M : ℕ} (hM : 0 < M)
    (forest : Fin M → BinaryDecisionTree.AxisAlignedTree (Fin 20) ℝ (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : Convex ℝ s)
    (hleaves : ∀ (m : Fin M) (ℓ : ℕ),
      ℓ ∈ BinaryDecisionTree.leafNodes (forest m).depth → (forest m).leafLabel ℓ ∈ s) :
    rfPolyModel forest z x ∈ s :=
  rfForestEval_mem_of_convex hM forest _ hs hleaves

/-- Coordinatewise bounds for the random forest spatial predictor: for `0 < M`, every predicted
velocity coordinate lies between the minimum and maximum tree leaf labels in that coordinate. -/
theorem rfPolyModel_coord_bounds {M : ℕ} (hM : 0 < M)
    (forest : Fin M → BinaryDecisionTree.AxisAlignedTree (Fin 20) ℝ (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    let hMne : (Finset.univ : Finset (Fin M)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
    let hLne (m : Fin M) : (BinaryDecisionTree.leafNodes (forest m).depth).Nonempty := by
      rw [← Finset.card_pos, BinaryDecisionTree.card_leafNodes]
      exact Nat.two_pow_pos _
    (Finset.univ.inf' hMne fun m ↦ (BinaryDecisionTree.leafNodes (forest m).depth).inf' (hLne m)
        fun ℓ ↦ (forest m).leafLabel ℓ i) ≤ rfPolyModel forest z x i ∧
      rfPolyModel forest z x i ≤ Finset.univ.sup' hMne fun m ↦
        (BinaryDecisionTree.leafNodes (forest m).depth).sup' (hLne m)
          fun ℓ ↦ (forest m).leafLabel ℓ i := by
  intro hMne hLne
  set lo := Finset.univ.inf' hMne fun m ↦
    (BinaryDecisionTree.leafNodes (forest m).depth).inf' (hLne m) fun ℓ ↦ (forest m).leafLabel ℓ i
  set hi := Finset.univ.sup' hMne fun m ↦
    (BinaryDecisionTree.leafNodes (forest m).depth).sup' (hLne m) fun ℓ ↦ (forest m).leafLabel ℓ i
  have hlo_cvx : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | lo ≤ v i} :=
    fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv₁ hv₂ ⊢
      nlinarith [show lo = a * lo + b * lo by rw [← add_mul, hab, one_mul]]
  have hhi_cvx : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | v i ≤ hi} :=
    fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hv₁ hv₂ ⊢
      nlinarith [show hi = a * hi + b * hi by rw [← add_mul, hab, one_mul]]
  refine ⟨rfPolyModel_mem_of_convex hM forest z x hlo_cvx fun m ℓ hℓ ↦ ?_,
      rfPolyModel_mem_of_convex hM forest z x hhi_cvx fun m ℓ hℓ ↦ ?_⟩
  · exact (Finset.inf'_le (f := fun m' ↦ (BinaryDecisionTree.leafNodes (forest m').depth).inf'
      (hLne m') fun ℓ' ↦ (forest m').leafLabel ℓ' i) (Finset.mem_univ m)).trans
      (Finset.inf'_le (f := fun ℓ' ↦ (forest m).leafLabel ℓ' i) hℓ)
  · exact (Finset.le_sup' (f := fun ℓ' ↦ (forest m).leafLabel ℓ' i) hℓ).trans
      (Finset.le_sup' (f := fun m' ↦ (BinaryDecisionTree.leafNodes (forest m').depth).sup'
        (hLne m') fun ℓ' ↦ (forest m').leafLabel ℓ' i) (Finset.mem_univ m))

/-- Norm bound for the random forest predictor: for `0 < M`, the predicted wind speed never
exceeds the maximum norm over all tree leaf labels. -/
theorem rfPolyModel_norm_le {M : ℕ} (hM : 0 < M)
    (forest : Fin M → BinaryDecisionTree.AxisAlignedTree (Fin 20) ℝ (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    let hMne : (Finset.univ : Finset (Fin M)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM)
    let hLne (m : Fin M) : (BinaryDecisionTree.leafNodes (forest m).depth).Nonempty := by
      rw [← Finset.card_pos, BinaryDecisionTree.card_leafNodes]
      exact Nat.two_pow_pos _
    ‖rfPolyModel forest z x‖ ≤ Finset.univ.sup' hMne fun m ↦
      (BinaryDecisionTree.leafNodes (forest m).depth).sup' (hLne m)
        fun ℓ ↦ ‖(forest m).leafLabel ℓ‖ := by
  intro hMne hLne
  set R := Finset.univ.sup' hMne fun m ↦
    (BinaryDecisionTree.leafNodes (forest m).depth).sup' (hLne m) fun ℓ ↦ ‖(forest m).leafLabel ℓ‖
  refine mem_closedBall_zero_iff.mp
    (rfPolyModel_mem_of_convex hM forest z x (convex_closedBall 0 R) fun m ℓ hℓ ↦
      mem_closedBall_zero_iff.mpr ?_)
  exact (Finset.le_sup' (f := fun ℓ' ↦ ‖(forest m).leafLabel ℓ'‖) hℓ).trans
    (Finset.le_sup' (f := fun m' ↦ (BinaryDecisionTree.leafNodes (forest m').depth).sup'
      (hLne m') fun ℓ' ↦ ‖(forest m').leafLabel ℓ'‖) (Finset.mem_univ m))

/-- Feedforward neural network architecture with `3` spatial inputs `(x, y, z)`, `3` hidden layers
of constant width `n`, and `2` wind velocity outputs, built on `NeuralNetwork.ANN`. -/
@[expose] def threeLayerReLUANN (n : ℕ)
    (L₁ : NeuralNetwork.AffineLayer 3 n) (L₂ : NeuralNetwork.AffineLayer n n)
    (L₃ : NeuralNetwork.AffineLayer n n) (L₄ : NeuralNetwork.AffineLayer n 2) :
    NeuralNetwork.ANN :=
  ⟨3, 2, NeuralNetwork.ANNChain.cons L₁
    (NeuralNetwork.ANNChain.cons L₂
      (NeuralNetwork.ANNChain.cons L₃
        (NeuralNetwork.ANNChain.single L₄)))⟩

/-- Unfolding of `threeLayerReLUANN`. -/
lemma threeLayerReLUANN_def (n : ℕ)
    (L₁ : NeuralNetwork.AffineLayer 3 n) (L₂ : NeuralNetwork.AffineLayer n n)
    (L₃ : NeuralNetwork.AffineLayer n n) (L₄ : NeuralNetwork.AffineLayer n 2) :
    threeLayerReLUANN n L₁ L₂ L₃ L₄ =
      ⟨3, 2, NeuralNetwork.ANNChain.cons L₁
        (NeuralNetwork.ANNChain.cons L₂
          (NeuralNetwork.ANNChain.cons L₃
            (NeuralNetwork.ANNChain.single L₄)))⟩ := by rfl

/-- The dimension tuple of `threeLayerReLUANN` is `[3, n, n, n, 2]`. -/
@[simp, grind =]
lemma dims_threeLayerReLUANN (n : ℕ)
    (L₁ : NeuralNetwork.AffineLayer 3 n) (L₂ : NeuralNetwork.AffineLayer n n)
    (L₃ : NeuralNetwork.AffineLayer n n) (L₄ : NeuralNetwork.AffineLayer n 2) :
    (threeLayerReLUANN n L₁ L₂ L₃ L₄).dims = [3, n, n, n, 2] := by rfl

/-- `threeLayerReLUANN` has `3` hidden layers of widths `[n, n, n]`. -/
@[simp, grind =]
lemma hiddenLength_threeLayerReLUANN (n : ℕ)
    (L₁ : NeuralNetwork.AffineLayer 3 n) (L₂ : NeuralNetwork.AffineLayer n n)
    (L₃ : NeuralNetwork.AffineLayer n n) (L₄ : NeuralNetwork.AffineLayer n 2) :
    (threeLayerReLUANN n L₁ L₂ L₃ L₄).hiddenLength = 3 := by rfl

/-- Realization of `threeLayerReLUANN` under `NeuralNetwork.relu` mapping
`EuclideanSpace ℝ (Fin 3)` to `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def threeLayerReLUNet (n : ℕ)
    (L₁ : NeuralNetwork.AffineLayer 3 n) (L₂ : NeuralNetwork.AffineLayer n n)
    (L₃ : NeuralNetwork.AffineLayer n n) (L₄ : NeuralNetwork.AffineLayer n 2)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ((threeLayerReLUANN n L₁ L₂ L₃ L₄).realize NeuralNetwork.relu x.ofLp)

/-- Unfolding of `threeLayerReLUNet`. -/
lemma threeLayerReLUNet_def (n : ℕ)
    (L₁ : NeuralNetwork.AffineLayer 3 n) (L₂ : NeuralNetwork.AffineLayer n n)
    (L₃ : NeuralNetwork.AffineLayer n n) (L₄ : NeuralNetwork.AffineLayer n 2)
    (x : EuclideanSpace ℝ (Fin 3)) :
    threeLayerReLUNet n L₁ L₂ L₃ L₄ x =
      WithLp.toLp 2 ((threeLayerReLUANN n L₁ L₂ L₃ L₄).realize NeuralNetwork.relu x.ofLp) := by rfl

/-- `threeLayerReLUNet` is continuous on `EuclideanSpace ℝ (Fin 3)` by
`NeuralNetwork.ANN.continuous_realize`. -/
theorem continuous_threeLayerReLUNet (n : ℕ)
    (L₁ : NeuralNetwork.AffineLayer 3 n) (L₂ : NeuralNetwork.AffineLayer n n)
    (L₃ : NeuralNetwork.AffineLayer n n) (L₄ : NeuralNetwork.AffineLayer n 2) :
    Continuous (threeLayerReLUNet n L₁ L₂ L₃ L₄) :=
  (PiLp.continuous_toLp 2 _).comp
    (((threeLayerReLUANN n L₁ L₂ L₃ L₄).continuous_realize NeuralNetwork.continuous_relu).comp
      (PiLp.continuous_ofLp 2 _))

/-- When all biases vanish, `threeLayerReLUNet` is positively homogeneous. -/
theorem threeLayerReLUNet_zero_bias_posHomog (n : ℕ)
    (W₁ : Matrix (Fin n) (Fin 3) ℝ) (W₂ : Matrix (Fin n) (Fin n) ℝ)
    (W₃ : Matrix (Fin n) (Fin n) ℝ) (W₄ : Matrix (Fin 2) (Fin n) ℝ)
    {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin 3)) :
    threeLayerReLUNet n ⟨W₁, 0⟩ ⟨W₂, 0⟩ ⟨W₃, 0⟩ ⟨W₄, 0⟩ (c • x) =
      c • threeLayerReLUNet n ⟨W₁, 0⟩ ⟨W₂, 0⟩ ⟨W₃, 0⟩ ⟨W₄, 0⟩ x := by
  have haff {dI dO : ℕ} (W : Matrix (Fin dO) (Fin dI) ℝ) (v : Fin dI → ℝ) :
      (NeuralNetwork.AffineLayer.mk W 0).eval (c • v) =
        c • (NeuralNetwork.AffineLayer.mk W 0).eval v := by
    ext i; simp [NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec_smul]
  have hact {d : ℕ} (v : Fin d → ℝ) :
      NeuralNetwork.multidimAct NeuralNetwork.relu (c • v) =
        c • NeuralNetwork.multidimAct NeuralNetwork.relu v := by
    ext i; simp [NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_mul_of_nonneg hc]
  have hx : (c • x).ofLp = c • x.ofLp := rfl
  ext i
  dsimp only [threeLayerReLUNet, threeLayerReLUANN]
  rw [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, hx, haff W₁, hact, haff W₂, hact,
    haff W₃, hact, haff W₄]
  rfl

/-- Weighted linear combination `∑ j, α_j • f^j(x)` of `m` spatial interpolation models. -/
noncomputable def weightedModelCombo {m : ℕ} (α : Fin m → ℝ)
    (models : Fin m → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := ∑ j : Fin m, α j • models j x

/-- Unfolding of `weightedModelCombo`. -/
lemma weightedModelCombo_def {m : ℕ} (α : Fin m → ℝ)
    (models : Fin m → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    weightedModelCombo α models x = ∑ j : Fin m, α j • models j x := by rfl

/-- Evaluation of `weightedModelCombo` on two models `α₁ f₁ + α₂ f₂`. -/
lemma weightedModelCombo_two (α₁ α₂ : ℝ) (f₁ f₂ : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    weightedModelCombo ![α₁, α₂] ![f₁, f₂] x = α₁ • f₁ x + α₂ • f₂ x := by
  rw [weightedModelCombo_def, Fin.sum_univ_two]; simp

/-- Affine combinations (`∑ j, α_j = 1`) of unbiased models remain unbiased. -/
theorem weightedModelCombo_unbiased {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (α : Fin m → ℝ) (hsum : ∑ j : Fin m, α j = 1)
    (models : Fin m → Ω → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (target : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hint : ∀ j x, Integrable (fun ω ↦ models j ω x) P)
    (hunbiased : ∀ j x, ∫ ω, models j ω x ∂P = target x) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, weightedModelCombo α (fun j ↦ models j ω) x ∂P = target x := by
  simp_rw [weightedModelCombo_def]
  rw [integral_finsetSum Finset.univ (f := fun j ω ↦ α j • models j ω x)
    fun j _ ↦ (hint j x).smul (α j)]
  simp_rw [integral_smul, hunbiased, ← Finset.sum_smul, hsum, one_smul]

/-- Pointwise squared-error convexity for convex combinations (`α ≥ 0`, `∑ α = 1`). -/
theorem weightedModelCombo_sq_err_le {m : ℕ} (α : Fin m → ℝ) (hnonneg : ∀ j, 0 ≤ α j)
    (hsum : ∑ j : Fin m, α j = 1)
    (models : Fin m → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x u : EuclideanSpace ℝ (Fin 2)) :
    ‖weightedModelCombo α models x - u‖ ^ 2 ≤ ∑ j : Fin m, α j * ‖models j x - u‖ ^ 2 := by
  rw [weightedModelCombo_def]
  let w : Fin m → EuclideanSpace ℝ (Fin 2) := fun j ↦ models j x - u
  rw [show (∑ j : Fin m, α j • models j x) - u = ∑ j : Fin m, α j • w j by
    simp only [w, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]]
  set mean := ∑ j : Fin m, α j • w j
  have hcross : ∑ j : Fin m, α j * (2 * ⟪w j, mean⟫_ℝ) = 2 * ‖mean‖ ^ 2 := by
    simp_rw [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
    rw [show ∑ j : Fin m, α j * ⟪w j, mean⟫_ℝ = ⟪mean, mean⟫_ℝ by
      simp_rw [← real_inner_smul_left, ← sum_inner]; rfl, real_inner_self_eq_norm_sq]
  have hnn : 0 ≤ ∑ j : Fin m, α j * ‖w j - mean‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnonneg j) (sq_nonneg _)
  simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hcross, ← Finset.sum_mul, hsum, one_mul] at hnn; linarith

/-- Quality-of-fit convexity: `qualityOfFit` of a convex combination of spatial predictors is
bounded by the convex combination of their individual qualities of fit. -/
theorem qualityOfFit_weightedModelCombo_le {T : Type*} [MeasurableSpace T]
    (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T)) {m : ℕ} (α : Fin m → ℝ)
    (hnonneg : ∀ j, 0 ≤ α j) (hsum : ∑ j : Fin m, α j = 1)
    (fD : Fin m → T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2))
    (hint_combo : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × T ↦
      ‖weightedModelCombo α (fun j ↦ fD j p.2) p.1 - u p.1 p.2‖ ^ 2) ρ)
    (hint_j : ∀ j : Fin m, Integrable (fun p : EuclideanSpace ℝ (Fin 2) × T ↦
      ‖fD j p.2 p.1 - u p.1 p.2‖ ^ 2) ρ) :
    qualityOfFit ρ (fun t ↦ weightedModelCombo α (fun j ↦ fD j t)) u ≤
      ∑ j : Fin m, α j * qualityOfFit ρ (fD j) u := by
  simp_rw [qualityOfFit_def]
  have hm := integral_mono hint_combo (integrable_finsetSum Finset.univ fun j _ ↦
    (hint_j j).const_mul (α j)) fun p ↦
    weightedModelCombo_sq_err_le α hnonneg hsum (fun j ↦ fD j p.2) p.1 (u p.1 p.2)
  rw [integral_finsetSum Finset.univ (f := fun j (p : EuclideanSpace ℝ (Fin 2) × T) ↦
    α j * ‖fD j p.2 p.1 - u p.1 p.2‖ ^ 2) fun j _ ↦ (hint_j j).const_mul (α j)] at hm
  simpa only [integral_const_mul] using hm

end RandomForestNeuralNetAndCombo

end Papers.arxiv_2102_02365
