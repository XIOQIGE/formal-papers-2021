module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2101_01302.ImperfectCSI

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Zhang, Kanapathippillai Cumanan,
   Jeyarajan Thiyagalingam, Yanqun Tang, Wei Wang, Zhiguo Ding, Octavia A. Dobre, "Exploiting
   Deep Learning for Secure Transmission in an Underlay Cognitive Radio Network",
   arXiv:2101.01302 (v1), https://arxiv.org/abs/2101.01302. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Neural Network Power Allocation and Gaussian Likelihood--MSE Equivalence

This module formalizes Section IV (input feature mapping, output power clipping, and Proposition 2),
Section V (the `[8, 100, 100, 1]` feedforward network architecture and output projection), and
Appendix B (Eqs. (42)--(45)) of `arXiv:2101.01302v1`:

1. **Feature Extraction, Output Power Clipping, and `[8, 100, 100, 1]` Architecture**:
   Maps `RobustCRParams` to the `8`-dimensional real input vector `extractFeatures` (reducing to
   zero uncertainty radii under `CRNetworkParams.toRobust`), defines output power projection
   `clipPower` and `clipFeasiblePower` into `perfectFeasible` (including
   `clipFeasiblePower_evalPowerANN_mem`), and constructs the `[8, 100, 100, 1]` ReLU feedforward
   network `makeSectionVPowerANN` together with both the zero-weight witness `sectionVZeroPowerANN`
   and a nontrivial positive-weight `[8, 100, 100, 1]` inference witness
   `sectionVNonzeroPowerANN_witness`.
2. **Gaussian Maximum-Likelihood and Mean-Squared-Error Equivalence**:
   Reuses `Statistics.sampleMSE Finset.univ` (`mseLoss`) and defines `gaussianLikelihood` over a
   batch of `M` samples (`0 < M`), proves strict positivity `gaussianLikelihood_pos` and the exact
   log-likelihood identity `log_gaussianLikelihood_eq`, establishes `proposition2_mle_iff_mse`, and
   verifies `eq42_missing_normalization_counterexample` for the omitted `1 / (sqrt (2 * pi) * σ)`
   factor in Eq. (42).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_01302.extractFeatures`,
  `Papers.arxiv_2101_01302.extractFeatures_def`,
  `Papers.arxiv_2101_01302.extractFeatures_toRobust`,
  `Papers.arxiv_2101_01302.clipPower`,
  `Papers.arxiv_2101_01302.clipPower_def`,
  `Papers.arxiv_2101_01302.clipPower_mem_Icc`,
  `Papers.arxiv_2101_01302.clipFeasiblePower`,
  `Papers.arxiv_2101_01302.clipFeasiblePower_def`,
  `Papers.arxiv_2101_01302.clipFeasiblePower_mem_perfectFeasible`,
  `Papers.arxiv_2101_01302.evalPowerANN`,
  `Papers.arxiv_2101_01302.evalPowerANN_def`,
  `Papers.arxiv_2101_01302.clipFeasiblePower_evalPowerANN_mem`,
  `Papers.arxiv_2101_01302.makeSectionVPowerANN`,
  `Papers.arxiv_2101_01302.makeSectionVPowerANN_def`,
  `Papers.arxiv_2101_01302.inDim_makeSectionVPowerANN`,
  `Papers.arxiv_2101_01302.outDim_makeSectionVPowerANN`,
  `Papers.arxiv_2101_01302.length_makeSectionVPowerANN`,
  `Papers.arxiv_2101_01302.dims_makeSectionVPowerANN`,
  `Papers.arxiv_2101_01302.hiddenDim_makeSectionVPowerANN`,
  `Papers.arxiv_2101_01302.hasPosDims_makeSectionVPowerANN`,
  `Papers.arxiv_2101_01302.sectionVZeroPowerANN`,
  `Papers.arxiv_2101_01302.sectionVZeroPowerANN_def`,
  `Papers.arxiv_2101_01302.inDim_sectionVZeroPowerANN`,
  `Papers.arxiv_2101_01302.outDim_sectionVZeroPowerANN`,
  `Papers.arxiv_2101_01302.evalPowerANN_sectionVZero`,
  `Papers.arxiv_2101_01302.sectionVNonzeroPowerANN_witness`: input features,
  `[8, 100, 100, 1]` architecture, and feasible power clipping.
* `Papers.arxiv_2101_01302.mseLoss`,
  `Papers.arxiv_2101_01302.mseLoss_def`,
  `Papers.arxiv_2101_01302.mseLoss_eq_sampleMSE`,
  `Papers.arxiv_2101_01302.gaussianLikelihood`,
  `Papers.arxiv_2101_01302.gaussianLikelihood_def`,
  `Papers.arxiv_2101_01302.gaussianLikelihood_pos`,
  `Papers.arxiv_2101_01302.log_gaussianLikelihood_eq`,
  `Papers.arxiv_2101_01302.proposition2_mle_iff_mse`,
  `Papers.arxiv_2101_01302.eq42_missing_normalization_counterexample`: Gaussian
  maximum-likelihood and MSE equivalence.

## Source correspondence

* Section IV (`mapping_otimal`, `mapping_neural`, Eqs. (23), (26)) and Section V (`P_s^{NN}`):
  `extractFeatures`, `extractFeatures_toRobust`, `clipPower`, `clipPower_mem_Icc`,
  `clipFeasiblePower`, `clipFeasiblePower_mem_perfectFeasible`, `evalPowerANN`,
  `clipFeasiblePower_evalPowerANN_mem`, `makeSectionVPowerANN`, `sectionVZeroPowerANN`,
  `sectionVNonzeroPowerANN_witness`.
* Section IV (`proposition:likelyhood_proof`, Eq. (27)) and Appendix B
  (`proof_of_proposition`, Eqs. (42)--(45)):
  `mseLoss`, `mseLoss_eq_sampleMSE`, `gaussianLikelihood`, `gaussianLikelihood_pos`,
  `log_gaussianLikelihood_eq`, `proposition2_mle_iff_mse`,
  `eq42_missing_normalization_counterexample`.

## Formalization Notes

* In Appendix B (``, Eq. (42), lines 790--793), the Gaussian likelihood
  product omits the normalizing factor `1 / (sqrt (2 * pi) * σ)` in the first displayed product
  while retaining `M * log (1 / (sqrt (2 * pi) * σ))` in the subsequent log-likelihood
  expansion (Eq. (43), line 797); `gaussianLikelihood` and `log_gaussianLikelihood_eq` include the
  normalizing factor so that the log-likelihood identity holds exact as written, and
  `eq42_missing_normalization_counterexample` exhibits the strict mismatch when the normalizing
  factor is omitted.
-/

@[expose] public section

namespace Papers.arxiv_2101_01302

open PaperLib

/-! ### NN Input Feature Extraction, Output Power Clipping, and `[8, 100, 100, 1]` Architecture -/

/-- Extracts the `8`-dimensional real feature vector
`[‖h_s_hat‖, ‖h_p_hat‖, ‖h_e_hat‖, ‖g_s‖, ‖g_e‖, ε_s, ε_e, ε_p]` from `RobustCRParams`. -/
noncomputable def extractFeatures (p : RobustCRParams) : Fin 8 → ℝ :=
  ![‖p.h_s_hat‖, ‖p.h_p_hat‖, ‖p.h_e_hat‖, ‖p.g_s‖, ‖p.g_e‖, p.ε_s, p.ε_e, p.ε_p]

/-- Definitional unfolding lemma for `extractFeatures`. -/
theorem extractFeatures_def (p : RobustCRParams) :
    extractFeatures p =
      ![‖p.h_s_hat‖, ‖p.h_p_hat‖, ‖p.h_e_hat‖, ‖p.g_s‖, ‖p.g_e‖, p.ε_s, p.ε_e, p.ε_p] := rfl

/-- Under perfect CSI (`CRNetworkParams.toRobust`), `extractFeatures` produces the five channel
magnitudes followed by three zero uncertainty radii. -/
theorem extractFeatures_toRobust (p : CRNetworkParams) :
    extractFeatures p.toRobust =
      ![‖p.h_s‖, ‖p.h_p‖, ‖p.h_e‖, ‖p.g_s‖, ‖p.g_e‖, 0, 0, 0] := by
  rw [extractFeatures_def]
  ext i
  fin_cases i <;> simp

/-- Projects a raw neural-network output power `P_out` onto `[0, P_t]` via
`min (max P_out 0) P_t`. -/
def clipPower (P_t P_out : ℝ) : ℝ :=
  min (max P_out 0) P_t

/-- Definitional unfolding lemma for `clipPower`. -/
theorem clipPower_def (P_t P_out : ℝ) :
    clipPower P_t P_out = min (max P_out 0) P_t := rfl

/-- Whenever `0 ≤ P_t`, the clipped power `clipPower P_t P_out` lies in `Set.Icc 0 P_t`. -/
theorem clipPower_mem_Icc {P_t : ℝ} (hPt : 0 ≤ P_t) (P_out : ℝ) :
    clipPower P_t P_out ∈ Set.Icc 0 P_t := by
  rw [clipPower_def, Set.mem_Icc]
  exact ⟨le_min (le_max_right P_out 0) hPt, min_le_right (max P_out 0) P_t⟩

/-- Projects a raw neural-network output power `P_out` onto `[0, p.maxFeasiblePower]` to enforce
both maximum transmit power and primary interference leakage constraints under perfect CSI. -/
noncomputable def clipFeasiblePower (p : CRNetworkParams) (P_out : ℝ) : ℝ :=
  clipPower p.maxFeasiblePower P_out

/-- Definitional unfolding lemma for `clipFeasiblePower`. -/
theorem clipFeasiblePower_def (p : CRNetworkParams) (P_out : ℝ) :
    clipFeasiblePower p P_out = clipPower p.maxFeasiblePower P_out := rfl

/-- For any `CRNetworkParams`, `clipFeasiblePower p P_out` belongs to `p.perfectFeasible`. -/
theorem clipFeasiblePower_mem_perfectFeasible (p : CRNetworkParams) (P_out : ℝ) :
    clipFeasiblePower p P_out ∈ p.perfectFeasible := by
  rw [clipFeasiblePower_def, p.perfectFeasible_eq_Icc]
  exact clipPower_mem_Icc p.maxFeasiblePower_nonneg P_out

/-- Evaluates a scalar-output ReLU artificial neural network `Φ` (`8` inputs, `1` output) on the
feature vector `extractFeatures p`. -/
noncomputable def evalPowerANN (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 8) (hout : Φ.outDim = 1)
    (p : RobustCRParams) : ℝ :=
  Φ.realizeAt NeuralNetwork.relu hin hout (extractFeatures p) 0

/-- Definitional unfolding lemma for `evalPowerANN`. -/
theorem evalPowerANN_def (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 8) (hout : Φ.outDim = 1)
    (p : RobustCRParams) :
    evalPowerANN Φ hin hout p = Φ.realizeAt NeuralNetwork.relu hin hout (extractFeatures p) 0 := rfl

/-- Post-processing any neural-network inference output `evalPowerANN Φ hin hout p.toRobust` via
`clipFeasiblePower` yields a transmit power inside `p.perfectFeasible`. -/
theorem clipFeasiblePower_evalPowerANN_mem (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 8) (hout : Φ.outDim = 1) (p : CRNetworkParams) :
    clipFeasiblePower p (evalPowerANN Φ hin hout p.toRobust) ∈ p.perfectFeasible :=
  clipFeasiblePower_mem_perfectFeasible p (evalPowerANN Φ hin hout p.toRobust)

/-- Constructs the 3-layer `[8, 100, 100, 1]` feedforward neural network architecture (`8` input
features, two `100`-neuron hidden layers, `1` scalar output). -/
def makeSectionVPowerANN (L₁ : NeuralNetwork.AffineLayer 8 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100) (L₃ : NeuralNetwork.AffineLayer 100 1) :
    NeuralNetwork.ANN :=
  NeuralNetwork.ANN.mk 8 1
    (NeuralNetwork.ANNChain.cons L₁
      (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃)))

/-- Definitional unfolding lemma for `makeSectionVPowerANN`. -/
theorem makeSectionVPowerANN_def (L₁ : NeuralNetwork.AffineLayer 8 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100) (L₃ : NeuralNetwork.AffineLayer 100 1) :
    makeSectionVPowerANN L₁ L₂ L₃ =
      NeuralNetwork.ANN.mk 8 1
        (NeuralNetwork.ANNChain.cons L₁
          (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃))) := rfl

/-- Input dimension of `makeSectionVPowerANN`: `8`. -/
@[simp, grind =]
theorem inDim_makeSectionVPowerANN (L₁ : NeuralNetwork.AffineLayer 8 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100) (L₃ : NeuralNetwork.AffineLayer 100 1) :
    (makeSectionVPowerANN L₁ L₂ L₃).inDim = 8 := rfl

/-- Output dimension of `makeSectionVPowerANN`: `1`. -/
@[simp, grind =]
theorem outDim_makeSectionVPowerANN (L₁ : NeuralNetwork.AffineLayer 8 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100) (L₃ : NeuralNetwork.AffineLayer 100 1) :
    (makeSectionVPowerANN L₁ L₂ L₃).outDim = 1 := rfl

/-- Layer depth of `makeSectionVPowerANN`: `3`. -/
@[simp, grind =]
theorem length_makeSectionVPowerANN (L₁ : NeuralNetwork.AffineLayer 8 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100) (L₃ : NeuralNetwork.AffineLayer 100 1) :
    (makeSectionVPowerANN L₁ L₂ L₃).length = 3 := rfl

/-- Dimension tuple of `makeSectionVPowerANN`: `[8, 100, 100, 1]`. -/
@[simp, grind =]
theorem dims_makeSectionVPowerANN (L₁ : NeuralNetwork.AffineLayer 8 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100) (L₃ : NeuralNetwork.AffineLayer 100 1) :
    (makeSectionVPowerANN L₁ L₂ L₃).dims = [8, 100, 100, 1] := rfl

/-- Hidden-layer widths of `makeSectionVPowerANN`: `[100, 100]`. -/
@[simp, grind =]
theorem hiddenDim_makeSectionVPowerANN (L₁ : NeuralNetwork.AffineLayer 8 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100) (L₃ : NeuralNetwork.AffineLayer 100 1) :
    (makeSectionVPowerANN L₁ L₂ L₃).hiddenDim = [100, 100] := rfl

/-- Every `[8, 100, 100, 1]` network constructed by `makeSectionVPowerANN` has strictly positive
layer dimensions. -/
theorem hasPosDims_makeSectionVPowerANN (L₁ : NeuralNetwork.AffineLayer 8 100)
    (L₂ : NeuralNetwork.AffineLayer 100 100) (L₃ : NeuralNetwork.AffineLayer 100 1) :
    (makeSectionVPowerANN L₁ L₂ L₃).HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, dims_makeSectionVPowerANN]
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> omega

/-- Concrete zero-parameter witness for the `[8, 100, 100, 1]` network architecture. -/
def sectionVZeroPowerANN : NeuralNetwork.ANN :=
  makeSectionVPowerANN ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩

/-- Definitional unfolding lemma for `sectionVZeroPowerANN`. -/
theorem sectionVZeroPowerANN_def :
    sectionVZeroPowerANN = makeSectionVPowerANN ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ := rfl

/-- Input dimension of `sectionVZeroPowerANN`: `8`. -/
@[simp, grind =]
theorem inDim_sectionVZeroPowerANN : sectionVZeroPowerANN.inDim = 8 := rfl

/-- Output dimension of `sectionVZeroPowerANN`: `1`. -/
@[simp, grind =]
theorem outDim_sectionVZeroPowerANN : sectionVZeroPowerANN.outDim = 1 := rfl

/-- Evaluating `sectionVZeroPowerANN` yields `0` for every `RobustCRParams`. -/
theorem evalPowerANN_sectionVZero (p : RobustCRParams) :
    evalPowerANN sectionVZeroPowerANN inDim_sectionVZeroPowerANN
      outDim_sectionVZeroPowerANN p = 0 := by
  rw [evalPowerANN_def]
  have hmem : ∀ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 8) (hout : Φ.outDim = 1),
      Φ = NeuralNetwork.ANN.mk 8 1
        (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 8 100)
          (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 100 100)
            (NeuralNetwork.ANNChain.single (⟨0, 0⟩ : NeuralNetwork.AffineLayer 100 1)))) →
      Φ.realizeAt NeuralNetwork.relu hin hout (extractFeatures p) 0 = 0 := by
    rintro _ hin hout rfl
    rw [Subsingleton.elim hin rfl, Subsingleton.elim hout rfl,
      NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_def]
    simp
  exact hmem sectionVZeroPowerANN inDim_sectionVZeroPowerANN outDim_sectionVZeroPowerANN
    (sectionVZeroPowerANN_def.trans (makeSectionVPowerANN_def _ _ _))

/-- Concrete positive-weight non-vacuity witness for the `[8, 100, 100, 1]` network
architecture evaluating to a strictly positive transmit power on `sectionVImperfectParams`. -/
theorem sectionVNonzeroPowerANN_witness :
    ∃ (L₁ : NeuralNetwork.AffineLayer 8 100) (L₂ : NeuralNetwork.AffineLayer 100 100)
      (L₃ : NeuralNetwork.AffineLayer 100 1),
      L₃.bias 0 = 1 ∧
      0 < evalPowerANN (makeSectionVPowerANN L₁ L₂ L₃)
        (inDim_makeSectionVPowerANN L₁ L₂ L₃)
        (outDim_makeSectionVPowerANN L₁ L₂ L₃) sectionVImperfectParams := by
  let L₁ : NeuralNetwork.AffineLayer 8 100 :=
    ⟨Matrix.of (fun _ _ ↦ 0), fun _ ↦ 1⟩
  let L₂ : NeuralNetwork.AffineLayer 100 100 :=
    ⟨Matrix.of (fun _ _ ↦ 0), fun _ ↦ 1⟩
  let L₃ : NeuralNetwork.AffineLayer 100 1 :=
    ⟨Matrix.of (fun i j ↦ if j.val = 0 then (1 : ℝ) else 0), fun _ ↦ 1⟩
  refine ⟨L₁, L₂, L₃, rfl, ?_⟩
  rw [evalPowerANN_def]
  have hmem : ∀ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 8) (hout : Φ.outDim = 1),
      Φ = NeuralNetwork.ANN.mk 8 1
        (NeuralNetwork.ANNChain.cons L₁
          (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃))) →
      0 < Φ.realizeAt NeuralNetwork.relu hin hout (extractFeatures sectionVImperfectParams) 0 := by
    rintro _ hin hout rfl
    rw [Subsingleton.elim hin rfl, Subsingleton.elim hout rfl,
      NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single]
    simp only [L₁, L₂, L₃, NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Pi.add_apply, zero_mul, Finset.sum_const_zero, zero_add,
      NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def]
    have hsum : (∑ x : Fin 100, (if x.val = 0 then (1 : ℝ) else 0) * max 1 0) = 1 := by
      rw [Finset.sum_eq_single (0 : Fin 100)]
      · simp
      · intro x _ hx
        have hval : x.val ≠ 0 := Fin.val_ne_of_ne hx
        simp [hval]
      · intro hmem0
        exact False.elim (hmem0 (Finset.mem_univ 0))
    rw [hsum]
    norm_num
  exact hmem (makeSectionVPowerANN L₁ L₂ L₃) (inDim_makeSectionVPowerANN L₁ L₂ L₃)
    (outDim_makeSectionVPowerANN L₁ L₂ L₃) (makeSectionVPowerANN_def L₁ L₂ L₃)

/-! ### Gaussian Likelihood and Mean-Squared-Error Equivalence -/

/-- Empirical mean-squared-error loss `Statistics.sampleMSE Finset.univ y P_star` over a nonempty
sample batch (`0 < M`). -/
noncomputable def mseLoss {M : ℕ} (hM : 0 < M) (y P_star : Fin M → ℝ) : ℝ :=
  if h : 0 < M then Statistics.sampleMSE Finset.univ y P_star else False.elim (h hM)

/-- Definitional unfolding lemma for `mseLoss`. -/
theorem mseLoss_def {M : ℕ} (hM : 0 < M) (y P_star : Fin M → ℝ) :
    mseLoss hM y P_star = (∑ m : Fin M, (y m - P_star m) ^ 2) / (M : ℝ) := by
  rw [mseLoss, dite_eq_left hM, Statistics.sampleMSE_def, Finset.card_univ, Fintype.card_fin]

/-- Exact equality between `mseLoss` and `Statistics.sampleMSE Finset.univ` for `0 < M`. -/
theorem mseLoss_eq_sampleMSE {M : ℕ} (hM : 0 < M) (y P_star : Fin M → ℝ) :
    mseLoss hM y P_star = Statistics.sampleMSE Finset.univ y P_star := by
  rw [mseLoss, dite_eq_left hM]

/-- Gaussian likelihood `∏ m, (1 / (√(2π) σ)) * exp (-(y m - P_star m)^2 / (2 σ^2))` for
independent additive Gaussian observations with standard deviation `σ`. -/
noncomputable def gaussianLikelihood {M : ℕ} (σ : ℝ) (y P_star : Fin M → ℝ) : ℝ :=
  ∏ m : Fin M,
    (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((y m - P_star m) ^ 2) / (2 * σ ^ 2))

/-- Definitional unfolding lemma for `gaussianLikelihood`. -/
theorem gaussianLikelihood_def {M : ℕ} (σ : ℝ) (y P_star : Fin M → ℝ) :
    gaussianLikelihood σ y P_star =
      ∏ m : Fin M,
        (1 / (Real.sqrt (2 * Real.pi) * σ)) *
          Real.exp (-((y m - P_star m) ^ 2) / (2 * σ ^ 2)) := rfl

/-- For `0 < σ`, `gaussianLikelihood σ y P_star` is strictly positive. -/
theorem gaussianLikelihood_pos {M : ℕ} {σ : ℝ} (hσ : 0 < σ) (y P_star : Fin M → ℝ) :
    0 < gaussianLikelihood σ y P_star := by
  rw [gaussianLikelihood_def]
  refine Finset.prod_pos fun m _ ↦ ?_
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Exact log-likelihood identity expressing `log (gaussianLikelihood σ y P_star)` as an affine
decreasing function of `mseLoss hM y P_star` for `0 < M` and `0 < σ`. -/
theorem log_gaussianLikelihood_eq {M : ℕ} (hM : 0 < M) {σ : ℝ} (hσ : 0 < σ)
    (y P_star : Fin M → ℝ) :
    Real.log (gaussianLikelihood σ y P_star) =
      (M : ℝ) * Real.log (1 / (Real.sqrt (2 * Real.pi) * σ)) -
        ((M : ℝ) / (2 * σ ^ 2)) * mseLoss hM y P_star := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < 1 / (Real.sqrt (2 * Real.pi) * σ) := by positivity
  rw [gaussianLikelihood_def, Real.log_prod fun m _ ↦ mul_ne_zero hc.ne' (Real.exp_pos _).ne']
  have hterm : ∀ m : Fin M,
      Real.log ((1 / (Real.sqrt (2 * Real.pi) * σ)) *
        Real.exp (-((y m - P_star m) ^ 2) / (2 * σ ^ 2))) =
      Real.log (1 / (Real.sqrt (2 * Real.pi) * σ)) -
        ((y m - P_star m) ^ 2) / (2 * σ ^ 2) := fun m ↦ by
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div, mseLoss_def]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp

/-- Equivalence between maximizing `gaussianLikelihood` and minimizing `mseLoss` for `0 < M` and
`0 < σ`. -/
theorem proposition2_mle_iff_mse {M : ℕ} (hM : 0 < M) {σ : ℝ} (hσ : 0 < σ)
    (y₁ y₂ P_star : Fin M → ℝ) :
    gaussianLikelihood σ y₁ P_star ≤ gaussianLikelihood σ y₂ P_star ↔
      mseLoss hM y₂ P_star ≤ mseLoss hM y₁ P_star := by
  rw [← Real.log_le_log_iff (gaussianLikelihood_pos hσ y₁ P_star)
    (gaussianLikelihood_pos hσ y₂ P_star),
    log_gaussianLikelihood_eq hM hσ y₁ P_star, log_gaussianLikelihood_eq hM hσ y₂ P_star,
    sub_le_sub_iff_left]
  have hk : 0 < (M : ℝ) / (2 * σ ^ 2) := by positivity
  exact mul_le_mul_iff_right₀ hk

/-- Counterexample showing that omitting the Gaussian normalizing factor `1 / (√(2π) σ)` from the
likelihood product falsifies the log-likelihood expansion with the `M * log (1 / (√(2π) σ))` term:
for `M = 1`, `σ = 1`, and `y = P_star = 0`, the unnormalized product equals `1` (so its logarithm
is `0`), whereas `log (1 / √(2π)) < 0`. -/
theorem eq42_missing_normalization_counterexample :
    let hM : 0 < (1 : ℕ) := Nat.zero_lt_one
    let σ : ℝ := 1
    let y : Fin 1 → ℝ := 0
    let P_star : Fin 1 → ℝ := 0
    Real.log (∏ m : Fin 1, Real.exp (-((y m - P_star m) ^ 2) / (2 * σ ^ 2))) ≠
      (1 : ℝ) * Real.log (1 / (Real.sqrt (2 * Real.pi) * σ)) -
        ((1 : ℝ) / (2 * σ ^ 2)) * mseLoss hM y P_star := by
  intro hM σ y P_star
  have hmse0 : mseLoss hM y P_star = 0 := by
    simp [mseLoss_def, y, P_star]
  have hpi : (1 : ℝ) < Real.sqrt (2 * Real.pi) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [Real.two_le_pi]
  have hlog : Real.log (1 / (Real.sqrt (2 * Real.pi) * σ)) < 0 := by
    apply Real.log_neg (by positivity)
    rw [div_lt_one (by positivity)]
    simpa [σ] using hpi
  simp only [y, P_star, Pi.zero_apply, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, Real.exp_zero, Finset.prod_const_one, Real.log_one,
    hmse0, mul_zero, sub_zero, one_mul]
  exact hlog.ne'

end Papers.arxiv_2101_01302
