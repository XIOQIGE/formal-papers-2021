module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Shi Jin, Chao-Kai Wen, Jiajia
   Guo, Michail Matthaiou, Bo Gao, "Model-based Learning Network for 3-D Localization in mmWave
   Communications", arXiv:2103.11122 (v1), https://arxiv.org/abs/2103.11122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2103_11122.ScattererAsymptotics
public import Papers.arxiv_2103_11122.UEAlg1bAsymptotics

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Neural-Network-Assisted WLS and Ensemble Localization Models

Formalization of Section III-B (Black Box NN), Section V-A (NN-WLS residual networks, MSE loss,
positive-definite Sherman–Morrison weighting, NN-WLS/NN-LS estimators), and Section V-B
(ensemble ENN-A-WLS with subtractive clustering, ENN-M-WLS averaging, and ENN-B-WLS with
Woodbury capacitance inversion) from `paper.tex`
(`arXiv:2103.11122v1`).

## Main declarations

* `ueMeasEquiv`, `blackBoxUePred`, `blackBoxScattererPred`, `nnResidualNetEval`,
  `nnUeResidualPred`, `nnScattererResidualPred`: measurement index bridge, Black Box NN, and
  normalized/rescaled `NeuralNetwork.relu`–`Real.sigmoid` residual FC-NNs.
* `nnMseLoss`, `nnMseLoss_eq_sum_sq`, `nnMseLoss_nonneg`, `nnMseLoss_eq_zero_iff`: empirical MSE
  training loss (eq. `loss`).
* `nnWlsCov`, `nnWlsWeight`, `posDef_nnWlsCov`, `posDef_nnWlsWeight`,
  `nnWlsWeight_eq_sherman_morrison`: rank-one nugget covariance weighting and exact
  Sherman–Morrison inverse.
* `nnUeWlsEstimate`, `nnScattererWlsEstimate`, `nnUeScattererPipeline`, `nnUeLsEstimate`,
  `nnScattererLsEstimate`: NN-WLS pipeline, NN-LS estimators, and exact recovery theorems.
* `subtractiveDensity`, `subtractiveSelect`, `ennAWlsUeEstimate`, `ennAWlsScattererEstimate`,
  `ennMWlsEstimate`, `ennBErrorCov`, `inv_nuggetMatrix_ennBErrorCov`, `ennBWlsUeEstimate`,
  `ennBWlsScattererEstimate`: ensemble NN-WLS variants (`paper.tex:867-921, 1312`).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2103_11122

/-! ### 1. Measurement Index Bridge and FC-NN Models (`paper.tex:376, 823-828`) -/

/-- Canonical equivalence between `UEMeasIdx N` and `Fin (4 * N - 2)` for `1 ≤ N`
(`paper.tex:798`, eq. `m`). -/
noncomputable def ueMeasEquiv {N : ℕ} (hN : 1 ≤ N) : UEMeasIdx N ≃ Fin (4 * N - 2) :=
  Fintype.equivFinOfCardEq (card_ueMeasIdx N hN)

/-- Convert a UE measurement vector `UEMeasIdx N → ℝ` into `Fin (4 * N - 2) → ℝ`. -/
noncomputable def ueMeasToFin {N : ℕ} (hN : 1 ≤ N) (m : UEMeasIdx N → ℝ) :
    Fin (4 * N - 2) → ℝ :=
  m ∘ (ueMeasEquiv hN).symm

lemma ueMeasToFin_def {N : ℕ} (hN : 1 ≤ N) (m : UEMeasIdx N → ℝ) :
    ueMeasToFin hN m = m ∘ (ueMeasEquiv hN).symm := by rfl

@[simp]
lemma ueMeasToFin_apply {N : ℕ} (hN : 1 ≤ N) (m : UEMeasIdx N → ℝ) (i : Fin (4 * N - 2)) :
    ueMeasToFin hN m i = m ((ueMeasEquiv hN).symm i) := by rfl

/-- Convert a coordinate vector `Fin (4 * N - 2) → ℝ` back to `UEMeasIdx N → ℝ`. -/
noncomputable def ueMeasOfFin {N : ℕ} (hN : 1 ≤ N) (v : Fin (4 * N - 2) → ℝ) :
    UEMeasIdx N → ℝ :=
  v ∘ ueMeasEquiv hN

lemma ueMeasOfFin_def {N : ℕ} (hN : 1 ≤ N) (v : Fin (4 * N - 2) → ℝ) :
    ueMeasOfFin hN v = v ∘ ueMeasEquiv hN := by rfl

@[simp]
lemma ueMeasOfFin_apply {N : ℕ} (hN : 1 ≤ N) (v : Fin (4 * N - 2) → ℝ) (idx : UEMeasIdx N) :
    ueMeasOfFin hN v idx = v (ueMeasEquiv hN idx) := by rfl

@[simp]
lemma ueMeasOfFin_ueMeasToFin {N : ℕ} (hN : 1 ≤ N) (m : UEMeasIdx N → ℝ) :
    ueMeasOfFin hN (ueMeasToFin hN m) = m := by
  ext idx
  simp

@[simp]
lemma ueMeasToFin_ueMeasOfFin {N : ℕ} (hN : 1 ≤ N) (v : Fin (4 * N - 2) → ℝ) :
    ueMeasToFin hN (ueMeasOfFin hN v) = v := by
  ext i
  simp

theorem continuous_ueMeasToFin {N : ℕ} (hN : 1 ≤ N) : Continuous (ueMeasToFin hN) :=
  continuous_pi fun i => continuous_apply ((ueMeasEquiv hN).symm i)

theorem continuous_ueMeasOfFin {N : ℕ} (hN : 1 ≤ N) : Continuous (ueMeasOfFin hN) :=
  continuous_pi fun idx => continuous_apply (ueMeasEquiv hN idx)

/-- End-to-end Black Box NN for UE 6-D state `[uᵀ, uDotᵀ]ᵀ` (`paper.tex:376`, Fig. `NN(a)`). -/
noncomputable def blackBoxUePred {N : ℕ} (hN : 1 ≤ N) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 4 * N - 2) (hout : Φ.outDim = 6) (m : UEMeasIdx N → ℝ) : Fin 6 → ℝ :=
  Φ.realizeAt a hin hout (ueMeasToFin hN m)

lemma blackBoxUePred_def {N : ℕ} (hN : 1 ≤ N) (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φ.inDim = 4 * N - 2) (hout : Φ.outDim = 6) (m : UEMeasIdx N → ℝ) :
    blackBoxUePred hN Φ a hin hout m = Φ.realizeAt a hin hout (ueMeasToFin hN m) := by rfl

theorem continuous_blackBoxUePred {N : ℕ} (hN : 1 ≤ N) (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Continuous a) (hin : Φ.inDim = 4 * N - 2) (hout : Φ.outDim = 6) :
    Continuous (blackBoxUePred hN Φ a hin hout) := by
  change Continuous fun m => Φ.realizeAt a hin hout (ueMeasToFin hN m)
  exact (Φ.continuous_realizeAt ha hin hout).comp (continuous_ueMeasToFin hN)

/-- End-to-end Black Box NN for 6-D scatterer state `[sᵀ, sDotᵀ]ᵀ` (`paper.tex:376`,
Fig. `NN(a)`). -/
def blackBoxScattererPred (Φs : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φs.inDim = 4) (hout : Φs.outDim = 6) (mS : Fin 4 → ℝ) : Fin 6 → ℝ :=
  Φs.realizeAt a hin hout mS

lemma blackBoxScattererPred_def (Φs : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : Φs.inDim = 4) (hout : Φs.outDim = 6) (mS : Fin 4 → ℝ) :
    blackBoxScattererPred Φs a hin hout mS = Φs.realizeAt a hin hout mS := by rfl

theorem continuous_blackBoxScattererPred (Φs : NeuralNetwork.ANN) {a : ℝ → ℝ}
    (ha : Continuous a) (hin : Φs.inDim = 4) (hout : Φs.outDim = 6) :
    Continuous (blackBoxScattererPred Φs a hin hout) :=
  Φs.continuous_realizeAt ha hin hout

/-- Normalized ReLU-hidden / sigmoid-output FC-NN forward pass prior to output rescaling
(`paper.tex:823-828`). -/
noncomputable def nnResidualNetNorm {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (inScale inShift : Fin d → ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  NeuralNetwork.multidimAct Real.sigmoid
    (Φ.realizeAt NeuralNetwork.relu hin hout (fun i => inScale i * x i + inShift i))

lemma nnResidualNetNorm_def {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (inScale inShift : Fin d → ℝ)
    (x : Fin d → ℝ) :
    nnResidualNetNorm Φ hin hout inScale inShift x =
      NeuralNetwork.multidimAct Real.sigmoid
        (Φ.realizeAt NeuralNetwork.relu hin hout (fun i => inScale i * x i + inShift i)) := by
  rfl

@[simp]
lemma nnResidualNetNorm_apply {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (inScale inShift : Fin d → ℝ)
    (x : Fin d → ℝ) (i : Fin d) :
    nnResidualNetNorm Φ hin hout inScale inShift x i =
      Real.sigmoid
        (Φ.realizeAt NeuralNetwork.relu hin hout (fun j => inScale j * x j + inShift j) i) := by
  rfl

lemma nnResidualNetNorm_mem_Ioo {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (inScale inShift : Fin d → ℝ)
    (x : Fin d → ℝ) (i : Fin d) :
    nnResidualNetNorm Φ hin hout inScale inShift x i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [nnResidualNetNorm_apply]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

theorem continuous_nnResidualNetNorm {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (inScale inShift : Fin d → ℝ) :
    Continuous (nnResidualNetNorm Φ hin hout inScale inShift) := by
  have hnorm : Continuous fun x : Fin d → ℝ => fun i => inScale i * x i + inShift i :=
    continuous_pi fun i => (continuous_const.mul (continuous_apply i)).add continuous_const
  exact (NeuralNetwork.continuous_multidimAct continuous_sigmoid).comp
    ((Φ.continuous_realizeAt NeuralNetwork.continuous_relu hin hout).comp hnorm)

/-- Full NN-WLS residual FC-NN with input normalization, ReLU hidden layers, sigmoid output
layer, and output affine rescaling (`paper.tex:823-828`). -/
noncomputable def nnResidualNetEval {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (inScale inShift outScale outShift : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => outScale i * nnResidualNetNorm Φ hin hout inScale inShift x i + outShift i

lemma nnResidualNetEval_def {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (inScale inShift outScale outShift : Fin d → ℝ) (x : Fin d → ℝ) :
    nnResidualNetEval Φ hin hout inScale inShift outScale outShift x =
      fun i => outScale i * nnResidualNetNorm Φ hin hout inScale inShift x i + outShift i := by
  rfl

@[simp]
lemma nnResidualNetEval_apply {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (inScale inShift outScale outShift : Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    nnResidualNetEval Φ hin hout inScale inShift outScale outShift x i =
      outScale i * nnResidualNetNorm Φ hin hout inScale inShift x i + outShift i := by rfl

theorem continuous_nnResidualNetEval {d : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (inScale inShift outScale outShift : Fin d → ℝ) :
    Continuous (nnResidualNetEval Φ hin hout inScale inShift outScale outShift) := by
  have hc := continuous_nnResidualNetNorm Φ hin hout inScale inShift
  refine continuous_pi fun i => ?_
  change Continuous fun x : Fin d → ℝ =>
    outScale i * nnResidualNetNorm Φ hin hout inScale inShift x i + outShift i
  exact (continuous_const.mul ((continuous_apply i).comp hc)).add continuous_const

/-- UE equation-error residual predictor `\hat{e}(m)` (`paper.tex:805, 823-828`). -/
noncomputable def nnUeResidualPred {N : ℕ} (hN : 1 ≤ N) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 4 * N - 2) (hout : Φ.outDim = 4 * N - 2)
    (inScale inShift outScale outShift : Fin (4 * N - 2) → ℝ)
    (m : UEMeasIdx N → ℝ) : UEMeasIdx N → ℝ :=
  ueMeasOfFin hN
    (nnResidualNetEval Φ hin hout inScale inShift outScale outShift (ueMeasToFin hN m))

lemma nnUeResidualPred_def {N : ℕ} (hN : 1 ≤ N) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 4 * N - 2) (hout : Φ.outDim = 4 * N - 2)
    (inScale inShift outScale outShift : Fin (4 * N - 2) → ℝ)
    (m : UEMeasIdx N → ℝ) :
    nnUeResidualPred hN Φ hin hout inScale inShift outScale outShift m =
      ueMeasOfFin hN
        (nnResidualNetEval Φ hin hout inScale inShift outScale outShift (ueMeasToFin hN m)) := by
  rfl

theorem continuous_nnUeResidualPred {N : ℕ} (hN : 1 ≤ N) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 4 * N - 2) (hout : Φ.outDim = 4 * N - 2)
    (inScale inShift outScale outShift : Fin (4 * N - 2) → ℝ) :
    Continuous (nnUeResidualPred hN Φ hin hout inScale inShift outScale outShift) :=
  (continuous_ueMeasOfFin hN).comp
    ((continuous_nnResidualNetEval Φ hin hout inScale inShift outScale outShift).comp
      (continuous_ueMeasToFin hN))

/-- Scatterer equation-error residual predictor `\hat{e}^s(m^s)` (`paper.tex:845, 858`). -/
noncomputable def nnScattererResidualPred (Φs : NeuralNetwork.ANN)
    (hin : Φs.inDim = 4) (hout : Φs.outDim = 4)
    (inScale inShift outScale outShift : Fin 4 → ℝ) (mS : Fin 4 → ℝ) : Fin 4 → ℝ :=
  nnResidualNetEval Φs hin hout inScale inShift outScale outShift mS

lemma nnScattererResidualPred_def (Φs : NeuralNetwork.ANN)
    (hin : Φs.inDim = 4) (hout : Φs.outDim = 4)
    (inScale inShift outScale outShift : Fin 4 → ℝ) (mS : Fin 4 → ℝ) :
    nnScattererResidualPred Φs hin hout inScale inShift outScale outShift mS =
      nnResidualNetEval Φs hin hout inScale inShift outScale outShift mS := by rfl

theorem continuous_nnScattererResidualPred (Φs : NeuralNetwork.ANN)
    (hin : Φs.inDim = 4) (hout : Φs.outDim = 4)
    (inScale inShift outScale outShift : Fin 4 → ℝ) :
    Continuous (nnScattererResidualPred Φs hin hout inScale inShift outScale outShift) :=
  continuous_nnResidualNetEval Φs hin hout inScale inShift outScale outShift

/-! ### 2. MSE Training Loss (`paper.tex:833`, eq. `loss`) -/

/-- Empirical mean-square-error loss `L(Θ) = T⁻¹ ∑_{t=1}^T ‖ê_t - e_t‖²` (`paper.tex:833`,
eq. `loss`). -/
noncomputable def nnMseLoss {T d : ℕ} (eHats eTrues : Fin T → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, ‖eHats t - eTrues t‖ ^ 2

lemma nnMseLoss_def {T d : ℕ} (eHats eTrues : Fin T → EuclideanSpace ℝ (Fin d)) :
    nnMseLoss eHats eTrues = (T : ℝ)⁻¹ * ∑ t : Fin T, ‖eHats t - eTrues t‖ ^ 2 := by rfl

theorem nnMseLoss_eq_sum_sq {T d : ℕ} (eHats eTrues : Fin T → EuclideanSpace ℝ (Fin d)) :
    nnMseLoss eHats eTrues =
      (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ i : Fin d, (eHats t i - eTrues t i) ^ 2 := by
  rw [nnMseLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem nnMseLoss_nonneg {T d : ℕ} (eHats eTrues : Fin T → EuclideanSpace ℝ (Fin d)) :
    0 ≤ nnMseLoss eHats eTrues := by
  rw [nnMseLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem nnMseLoss_eq_zero_iff {T d : ℕ} (hT : 0 < T)
    (eHats eTrues : Fin T → EuclideanSpace ℝ (Fin d)) :
    nnMseLoss eHats eTrues = 0 ↔ ∀ t : Fin T, eHats t = eTrues t := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [nnMseLoss_def, mul_eq_zero, inv_eq_zero, or_iff_right hT_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

/-! ### 3. NN-WLS Weighting, Sherman–Morrison Inverse, NN-WLS, and NN-LS -/

/-- Rank-one nugget-regularized error covariance matrix `ê êᵀ + ε I`
(`paper.tex:809, 849`). -/
def nnWlsCov {ι : Type*} [DecidableEq ι] (eHat : ι → ℝ) (eps : ℝ) : Matrix ι ι ℝ :=
  ProbabilityTheory.nuggetMatrix (Matrix.vecMulVec eHat eHat) eps

lemma nnWlsCov_def {ι : Type*} [DecidableEq ι] (eHat : ι → ℝ) (eps : ℝ) :
    nnWlsCov eHat eps = ProbabilityTheory.nuggetMatrix (Matrix.vecMulVec eHat eHat) eps := by rfl

lemma nnWlsCov_eq_add {ι : Type*} [DecidableEq ι] (eHat : ι → ℝ) (eps : ℝ) :
    nnWlsCov eHat eps = Matrix.vecMulVec eHat eHat + eps • (1 : Matrix ι ι ℝ) := by
  rw [nnWlsCov_def, ProbabilityTheory.nuggetMatrix_def]

theorem posDef_nnWlsCov {ι : Type*} [Finite ι] [DecidableEq ι] (eHat : ι → ℝ)
    {eps : ℝ} (heps : 0 < eps) : (nnWlsCov eHat eps).PosDef := by
  have := Fintype.ofFinite ι
  rw [nnWlsCov_def]
  exact ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef
    (Matrix.posSemidef_vecMulVec_self_star eHat) heps

theorem isUnit_nnWlsCov {ι : Type*} [Fintype ι] [DecidableEq ι] (eHat : ι → ℝ)
    {eps : ℝ} (heps : 0 < eps) : IsUnit (nnWlsCov eHat eps) :=
  (posDef_nnWlsCov eHat heps).isUnit

/-- NN-WLS weighting matrix `W = (ê êᵀ + ε I)⁻¹` (`paper.tex:809, 849`). -/
noncomputable def nnWlsWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eHat : ι → ℝ) (eps : ℝ) : Matrix ι ι ℝ :=
  (nnWlsCov eHat eps)⁻¹

lemma nnWlsWeight_def {ι : Type*} [Fintype ι] [DecidableEq ι] (eHat : ι → ℝ) (eps : ℝ) :
    nnWlsWeight eHat eps = (nnWlsCov eHat eps)⁻¹ := by rfl

private lemma smul_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem posDef_nnWlsWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (eHat : ι → ℝ)
    {eps : ℝ} (heps : 0 < eps) : (nnWlsWeight eHat eps).PosDef :=
  (posDef_nnWlsCov eHat heps).inv

/-- Exact closed-form Sherman–Morrison inverse `(ê êᵀ + ε I)⁻¹ = ε⁻¹ I - (ε (ε + ‖ê‖²))⁻¹ ê êᵀ`
for `0 < ε`. -/
theorem nnWlsWeight_eq_sherman_morrison {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eHat : ι → ℝ) {eps : ℝ} (heps : 0 < eps) :
    nnWlsWeight eHat eps = eps⁻¹ • (1 : Matrix ι ι ℝ) -
      (eps * (eps + eHat ⬝ᵥ eHat))⁻¹ • Matrix.vecMulVec eHat eHat := by
  let P : Matrix ι ι ℝ := eps • (1 : Matrix ι ι ℝ)
  have hP : P.PosDef := Matrix.PosDef.one.smul heps
  have hPinv : P⁻¹ = eps⁻¹ • (1 : Matrix ι ι ℝ) := smul_one_inv heps.ne'
  have hcov : nnWlsCov eHat eps = P + Matrix.vecMulVec eHat (star eHat) := by
    rw [nnWlsCov_eq_add, add_comm]; simp [P]
  have hsm := hP.inv_add_vecMulVec_self_star eHat
  rw [nnWlsWeight_def, hcov, hsm, hPinv]
  have hdot : (1 : ℝ) + star eHat ⬝ᵥ ((eps⁻¹ • (1 : Matrix ι ι ℝ)) *ᵥ eHat) =
      (eps + eHat ⬝ᵥ eHat) / eps := by
    simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp [heps.ne']
  have hvec : Matrix.vecMulVec ((eps⁻¹ • (1 : Matrix ι ι ℝ)) *ᵥ eHat)
      (star eHat ᵥ* (eps⁻¹ • (1 : Matrix ι ι ℝ))) = (eps⁻¹ ^ 2) • Matrix.vecMulVec eHat eHat := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.smul_mulVec, Matrix.vecMul_smul]; ring
  rw [hdot, hvec, smul_smul]
  have hsum_pos : 0 < eps + eHat ⬝ᵥ eHat :=
    add_pos_of_pos_of_nonneg heps (dotProduct_self_star_nonneg eHat)
  congr 2; field_simp [heps.ne', hsum_pos.ne']

/-- Helper: positive-definite weighting and full-column-rank design imply invertible Gram matrix
`Gᵀ W G`. -/
lemma isUnit_gram_of_posDef {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    {W : Matrix m m ℝ} (hW : W.PosDef) {G : Matrix m p ℝ} (hG : Function.Injective G.mulVec) :
    IsUnit (Gᵀ * W * G) := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hW.conjTranspose_mul_mul_same hG).isUnit

/-- NN-WLS estimator for UE state `x = (G̃ᵀ W G̃)⁻¹ G̃ᵀ W h̃` with `W = (ê êᵀ + ε I)⁻¹`
(`paper.tex:809-813`, Fig. `NN(c)`). -/
noncomputable def nnUeWlsEstimate {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (eHat : UEMeasIdx N → ℝ) (eps : ℝ) (m : UEMeasIdx N → ℝ) : Fin 6 → ℝ :=
  ueWlsStep hN b (nnWlsWeight eHat eps) m

lemma nnUeWlsEstimate_def {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (eHat : UEMeasIdx N → ℝ) (eps : ℝ) (m : UEMeasIdx N → ℝ) :
    nnUeWlsEstimate hN b eHat eps m = ueWlsStep hN b (nnWlsWeight eHat eps) m := by rfl

/-- NN-WLS estimator for 4-D collinear scatterer state (`paper.tex:849-854`, Fig. `NN(c)`). -/
noncomputable def nnScattererWlsEstimate (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (eHatS : Fin 4 → ℝ) (epsS : ℝ) (mS : Fin 4 → ℝ) : Fin 4 → ℝ :=
  scattererWlsStep u uDot bₙ b₁ n_v (nnWlsWeight eHatS epsS) mS

lemma nnScattererWlsEstimate_def (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (eHatS : Fin 4 → ℝ) (epsS : ℝ) (mS : Fin 4 → ℝ) :
    nnScattererWlsEstimate u uDot bₙ b₁ n_v eHatS epsS mS =
      scattererWlsStep u uDot bₙ b₁ n_v (nnWlsWeight eHatS epsS) mS := by rfl

/-- Chained UE-to-scatterer NN-WLS pipeline (`paper.tex:853-854`, Fig. `NN(c)`): estimates UE
state `(û, ûDot)` via `nnUeWlsEstimate`, forms `nVHat = ‖ûDot‖⁻¹ • ûDot`, and solves
`nnScattererWlsEstimate`. -/
noncomputable def nnUeScattererPipeline {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (eHat : UEMeasIdx N → ℝ) (eps : ℝ) (m : UEMeasIdx N → ℝ)
    (eHatS : Fin 4 → ℝ) (epsS : ℝ) (mS : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let xHat := nnUeWlsEstimate hN b eHat eps m
  let uHat := statePos xHat; let uDotHat := stateVel xHat
  nnScattererWlsEstimate uHat uDotHat bₙ b₁ (‖uDotHat‖⁻¹ • uDotHat) eHatS epsS mS

lemma nnUeScattererPipeline_def {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (eHat : UEMeasIdx N → ℝ) (eps : ℝ) (m : UEMeasIdx N → ℝ)
    (eHatS : Fin 4 → ℝ) (epsS : ℝ) (mS : Fin 4 → ℝ) :
    nnUeScattererPipeline hN b bₙ b₁ eHat eps m eHatS epsS mS =
      let xHat := nnUeWlsEstimate hN b eHat eps m
      let uHat := statePos xHat; let uDotHat := stateVel xHat
      nnScattererWlsEstimate uHat uDotHat bₙ b₁ (‖uDotHat‖⁻¹ • uDotHat) eHatS epsS mS := by rfl

/-- Exact noiseless recovery by `nnUeWlsEstimate` for any `eHat` and `0 < eps` whenever `G₀` has
full column rank. -/
theorem nnUeWlsEstimate_exact {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    (eHat : UEMeasIdx N → ℝ) {eps : ℝ} (heps : 0 < eps)
    (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hG : Function.Injective (ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ)).mulVec) :
    nnUeWlsEstimate hN b eHat eps (ueTrueMeasVec hN b u uDot φ θ) = stateVec6 u uDot := by
  rw [nnUeWlsEstimate_def]
  exact ueWlsStep_exact hN b u uDot φ θ (nnWlsWeight eHat eps) hne hdir
    (isUnit_gram_of_posDef (posDef_nnWlsWeight eHat heps) hG)

/-- Exact noiseless recovery across the chained UE-to-scatterer `nnUeScattererPipeline`. -/
theorem nnUeScattererPipeline_exact {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot s bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (sDotMag φS θS : ℝ) (eHat : UEMeasIdx N → ℝ) {eps : ℝ} (heps : 0 < eps)
    (eHatS : Fin 4 → ℝ) {epsS : ℝ} (hepsS : 0 < epsS)
    (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hG : Function.Injective (ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ)).mulVec)
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdirS : s - bₙ = ‖s - bₙ‖ • unitDir φS θS)
    (hGS : let n_v := ‖uDot‖⁻¹ • uDot
      let mS := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φS, θS]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v).mulVec) :
    let n_v := ‖uDot‖⁻¹ • uDot
    let m₀ := ueTrueMeasVec hN b u uDot φ θ
    let mS := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φS, θS]
    nnUeScattererPipeline hN b bₙ b₁ eHat eps m₀ eHatS epsS mS = stateVec4 s sDotMag := by
  intro n_v m₀ mS
  have hue := nnUeWlsEstimate_exact hN b u uDot φ θ eHat heps hne hdir hG
  rw [nnUeScattererPipeline_def]; dsimp only
  rw [hue, statePos_stateVec6, stateVel_stateVec6, nnScattererWlsEstimate_def]
  exact scattererWlsStep_exact hsb hus hdirS
    (isUnit_gram_of_posDef (posDef_nnWlsWeight eHatS hepsS) hGS)

/-- NN-LS estimator for UE state `x = (G̃ᵀ G̃)⁻¹ G̃ᵀ (h̃ - ê)` (`paper.tex:1268-1271`). -/
noncomputable def nnUeLsEstimate {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (eHat m : UEMeasIdx N → ℝ) : Fin 6 → ℝ :=
  wlsEstimate 1 (ueDesignMat hN b m) (ueRhsVec hN b m - eHat)

lemma nnUeLsEstimate_def {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (eHat m : UEMeasIdx N → ℝ) :
    nnUeLsEstimate hN b eHat m = wlsEstimate 1 (ueDesignMat hN b m) (ueRhsVec hN b m - eHat) := by
  rfl

/-- Exact recovery by `nnUeLsEstimate` even for noisy measurements `m` whenever
`ê = ueErrorVec hN b m (stateVec6 u uDot)` and `G(m)` has full column rank (`paper.tex:1297`). -/
theorem nnUeLsEstimate_exact_of_trueResidual {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (m : UEMeasIdx N → ℝ) (hG : IsUnit ((ueDesignMat hN b m)ᵀ * ueDesignMat hN b m)) :
    nnUeLsEstimate hN b (ueErrorVec hN b m (stateVec6 u uDot)) m = stateVec6 u uDot := by
  have hrhs : ueRhsVec hN b m - ueErrorVec hN b m (stateVec6 u uDot) =
      ueDesignMat hN b m *ᵥ stateVec6 u uDot := by rw [ueErrorVec_def]; abel
  have hG1 : IsUnit ((ueDesignMat hN b m)ᵀ * (1 : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) *
      ueDesignMat hN b m) := by simpa only [Matrix.mul_one] using hG
  rw [nnUeLsEstimate_def, hrhs]; exact wlsEstimate_mulVec_exact hG1 (stateVec6 u uDot)

/-- NN-LS estimator for 4-D collinear scatterer state (`paper.tex:1268-1271`). -/
noncomputable def nnScattererLsEstimate (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (eHatS mS : Fin 4 → ℝ) : Fin 4 → ℝ :=
  wlsEstimate 1 (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v)
    (scattererRhsVec u uDot bₙ b₁ mS - eHatS)

lemma nnScattererLsEstimate_def (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (eHatS mS : Fin 4 → ℝ) :
    nnScattererLsEstimate u uDot bₙ b₁ n_v eHatS mS =
      wlsEstimate 1 (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v)
        (scattererRhsVec u uDot bₙ b₁ mS - eHatS) := by rfl

/-- Exact recovery by `nnScattererLsEstimate` even for noisy `mS` whenever `ê^s` matches the
exact collinear equation error (`paper.tex:1268-1271, 1297`). -/
theorem nnScattererLsEstimate_exact_of_trueResidual
    (u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (sDotMag : ℝ) (mS : Fin 4 → ℝ)
    (hGT : IsUnit
      ((scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v)ᵀ *
        (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v))) :
    nnScattererLsEstimate u uDot bₙ b₁ n_v
      (scattererCollinearErrorVec u uDot bₙ b₁ n_v mS (stateVec4 s sDotMag)) mS =
      stateVec4 s sDotMag := by
  have hrhs : scattererRhsVec u uDot bₙ b₁ mS -
      scattererCollinearErrorVec u uDot bₙ b₁ n_v mS (stateVec4 s sDotMag) =
      (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v) *ᵥ stateVec4 s sDotMag := by
    rw [scattererCollinearErrorVec_def]; abel
  have hGT1 : IsUnit
      ((scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v)ᵀ *
        (1 : Matrix (Fin 4) (Fin 4) ℝ) *
        (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v)) := by
    simpa only [Matrix.mul_one] using hGT
  rw [nnScattererLsEstimate_def, hrhs]; exact wlsEstimate_mulVec_exact hGT1 (stateVec4 s sDotMag)

/-! ### 4. Ensemble NN-WLS: ENN-A-WLS, ENN-M-WLS, and ENN-B-WLS -/

/-- Subtractive clustering density `D_p = ∑_j exp(-‖v p - v j‖² / (r_a / 2)²)`
(`paper.tex:905`, eq. `den`). -/
noncomputable def subtractiveDensity {V : Type*} [SeminormedAddCommGroup V] {P : ℕ}
    (r_a : ℝ) (v : Fin P → V) (p : Fin P) : ℝ :=
  ∑ j : Fin P, Real.exp (-(‖v p - v j‖ ^ 2 / (r_a / 2) ^ 2))

lemma subtractiveDensity_def {V : Type*} [SeminormedAddCommGroup V] {P : ℕ}
    (r_a : ℝ) (v : Fin P → V) (p : Fin P) :
    subtractiveDensity r_a v p =
      ∑ j : Fin P, Real.exp (-(‖v p - v j‖ ^ 2 / (r_a / 2) ^ 2)) := by rfl

theorem one_le_subtractiveDensity {V : Type*} [SeminormedAddCommGroup V] {P : ℕ}
    (r_a : ℝ) (v : Fin P → V) (p : Fin P) : 1 ≤ subtractiveDensity r_a v p := by
  rw [subtractiveDensity_def]
  have hterm : Real.exp (-(‖v p - v p‖ ^ 2 / (r_a / 2) ^ 2)) = 1 := by simp
  calc (1 : ℝ) = Real.exp (-(‖v p - v p‖ ^ 2 / (r_a / 2) ^ 2)) := hterm.symm
    _ ≤ ∑ j : Fin P, Real.exp (-(‖v p - v j‖ ^ 2 / (r_a / 2) ^ 2)) :=
        Finset.single_le_sum
          (fun j _ => (Real.exp_pos (-(‖v p - v j‖ ^ 2 / (r_a / 2) ^ 2))).le)
          (Finset.mem_univ p)

theorem subtractiveDensity_pos {V : Type*} [SeminormedAddCommGroup V] {P : ℕ}
    (r_a : ℝ) (v : Fin P → V) (p : Fin P) : 0 < subtractiveDensity r_a v p :=
  lt_of_lt_of_le zero_lt_one (one_le_subtractiveDensity r_a v p)

theorem subtractiveDensity_le_card {V : Type*} [SeminormedAddCommGroup V] {P : ℕ}
    (r_a : ℝ) (v : Fin P → V) (p : Fin P) : subtractiveDensity r_a v p ≤ P := by
  rw [subtractiveDensity_def]
  have hle : ∀ j : Fin P, Real.exp (-(‖v p - v j‖ ^ 2 / (r_a / 2) ^ 2)) ≤ (1 : ℝ) := fun j =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  calc ∑ j : Fin P, Real.exp (-(‖v p - v j‖ ^ 2 / (r_a / 2) ^ 2))
      ≤ ∑ _j : Fin P, (1 : ℝ) := Finset.sum_le_sum fun j _ => hle j
    _ = P := by simp

theorem continuous_subtractiveDensity {V : Type*} [SeminormedAddCommGroup V] {P : ℕ}
    (r_a : ℝ) (p : Fin P) : Continuous (fun v : Fin P → V => subtractiveDensity r_a v p) := by
  have hsum : (fun v : Fin P → V => subtractiveDensity r_a v p) =
      ∑ j : Fin P, fun v : Fin P → V => Real.exp (-(‖v p - v j‖ ^ 2 / (r_a / 2) ^ 2)) := by
    funext v; simp [subtractiveDensity_def]
  rw [hsum]
  refine Finset.sum_induction _ (fun g : (Fin P → V) → ℝ => Continuous g)
    (fun _ _ ha hb => ha.add hb) continuous_const fun j _ => ?_
  have hsub : Continuous (fun v : Fin P → V => v p - v j) :=
    (continuous_apply p).sub (continuous_apply j)
  exact Real.continuous_exp.comp (((hsub.norm.pow 2).div_const ((r_a / 2) ^ 2)).neg)

/-- Select the ensemble candidate maximizing `subtractiveDensity r_a v` (`paper.tex:910`). -/
noncomputable def subtractiveSelect {V : Type*} [SeminormedAddCommGroup V] {P : ℕ}
    (hP : 0 < P) (r_a : ℝ) (v : Fin P → V) : V :=
  v (Classical.choose ((Finset.univ : Finset (Fin P)).exists_max_image
    (subtractiveDensity r_a v) ⟨⟨0, hP⟩, Finset.mem_univ _⟩))

theorem subtractiveSelect_exists {V : Type*} [SeminormedAddCommGroup V] {P : ℕ}
    (hP : 0 < P) (r_a : ℝ) (v : Fin P → V) :
    ∃ pStar : Fin P, subtractiveSelect hP r_a v = v pStar ∧
      ∀ j : Fin P, subtractiveDensity r_a v j ≤ subtractiveDensity r_a v pStar := by
  let h := (Finset.univ : Finset (Fin P)).exists_max_image (subtractiveDensity r_a v)
    ⟨⟨0, hP⟩, Finset.mem_univ _⟩
  exact ⟨Classical.choose h, rfl, fun j => (Classical.choose_spec h).2 j (Finset.mem_univ j)⟩

theorem subtractiveSelect_eq_of_const {V : Type*} [SeminormedAddCommGroup V] {P : ℕ}
    (hP : 0 < P) (r_a : ℝ) {v : Fin P → V} {v₀ : V} (hv : ∀ p : Fin P, v p = v₀) :
    subtractiveSelect hP r_a v = v₀ := by
  obtain ⟨pStar, hp, _⟩ := subtractiveSelect_exists hP r_a v; rw [hp, hv pStar]

/-- ENN-A-WLS estimator for UE state (`paper.tex:893-911`, Fig. `eWLSNET(a)`): runs `P`
parallel NN-WLS branches and selects the maximum-density position and velocity separately via
`subtractiveSelect`. -/
noncomputable def ennAWlsUeEstimate {P N : ℕ} (hP : 0 < P) (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (eHats : Fin P → UEMeasIdx N → ℝ)
    (eps r_a : ℝ) (m : UEMeasIdx N → ℝ) : Fin 6 → ℝ :=
  let xs : Fin P → Fin 6 → ℝ := fun p => nnUeWlsEstimate hN b (eHats p) eps m
  stateVec6 (subtractiveSelect hP r_a fun p => statePos (xs p))
    (subtractiveSelect hP r_a fun p => stateVel (xs p))

lemma ennAWlsUeEstimate_def {P N : ℕ} (hP : 0 < P) (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (eHats : Fin P → UEMeasIdx N → ℝ)
    (eps r_a : ℝ) (m : UEMeasIdx N → ℝ) :
    ennAWlsUeEstimate hP hN b eHats eps r_a m =
      let xs : Fin P → Fin 6 → ℝ := fun p => nnUeWlsEstimate hN b (eHats p) eps m
      stateVec6 (subtractiveSelect hP r_a fun p => statePos (xs p))
        (subtractiveSelect hP r_a fun p => stateVel (xs p)) := by rfl

theorem ennAWlsUeEstimate_exact {P N : ℕ} (hP : 0 < P) (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (eHats : Fin P → UEMeasIdx N → ℝ) {eps : ℝ} (heps : 0 < eps)
    (r_a : ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hG : Function.Injective (ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ)).mulVec) :
    ennAWlsUeEstimate hP hN b eHats eps r_a (ueTrueMeasVec hN b u uDot φ θ) =
      stateVec6 u uDot := by
  have hbranch : ∀ p : Fin P,
      nnUeWlsEstimate hN b (eHats p) eps (ueTrueMeasVec hN b u uDot φ θ) = stateVec6 u uDot :=
    fun p => nnUeWlsEstimate_exact hN b u uDot φ θ (eHats p) heps hne hdir hG
  rw [ennAWlsUeEstimate_def]; dsimp only
  rw [subtractiveSelect_eq_of_const hP r_a (fun p => by rw [hbranch p, statePos_stateVec6]),
    subtractiveSelect_eq_of_const hP r_a (fun p => by rw [hbranch p, stateVel_stateVec6])]

/-- ENN-A-WLS estimator for 4-D collinear scatterer state (`paper.tex:893-911`,
Fig. `eWLSNET(a)`). -/
noncomputable def ennAWlsScattererEstimate {P : ℕ} (hP : 0 < P)
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (eHats : Fin P → Fin 4 → ℝ)
    (epsS r_a : ℝ) (mS : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let xs : Fin P → Fin 4 → ℝ := fun p => nnScattererWlsEstimate u uDot bₙ b₁ n_v (eHats p) epsS mS
  stateVec4 (subtractiveSelect hP r_a fun p => state4Pos (xs p))
    (subtractiveSelect hP r_a fun p => state4VelMag (xs p))

lemma ennAWlsScattererEstimate_def {P : ℕ} (hP : 0 < P)
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (eHats : Fin P → Fin 4 → ℝ)
    (epsS r_a : ℝ) (mS : Fin 4 → ℝ) :
    ennAWlsScattererEstimate hP u uDot bₙ b₁ n_v eHats epsS r_a mS =
      let xs : Fin P → Fin 4 → ℝ :=
        fun p => nnScattererWlsEstimate u uDot bₙ b₁ n_v (eHats p) epsS mS
      stateVec4 (subtractiveSelect hP r_a fun p => state4Pos (xs p))
        (subtractiveSelect hP r_a fun p => state4VelMag (xs p)) := by rfl

theorem ennAWlsScattererEstimate_exact {P : ℕ} (hP : 0 < P)
    (u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (sDotMag φS θS : ℝ)
    (eHats : Fin P → Fin 4 → ℝ) {epsS : ℝ} (hepsS : 0 < epsS) (r_a : ℝ)
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φS θS)
    (hGS : let mS := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φS, θS]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v).mulVec) :
    let mS := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φS, θS]
    ennAWlsScattererEstimate hP u uDot bₙ b₁ n_v eHats epsS r_a mS =
      stateVec4 s sDotMag := by
  intro mS
  have hbranch : ∀ p : Fin P,
      nnScattererWlsEstimate u uDot bₙ b₁ n_v (eHats p) epsS mS = stateVec4 s sDotMag :=
    fun p => scattererWlsStep_exact hsb hus hdir
      (isUnit_gram_of_posDef (posDef_nnWlsWeight (eHats p) hepsS) hGS)
  rw [ennAWlsScattererEstimate_def]; dsimp only
  rw [subtractiveSelect_eq_of_const hP r_a (fun p => by rw [hbranch p, state4Pos_stateVec4]),
    subtractiveSelect_eq_of_const hP r_a (fun p => by rw [hbranch p, state4VelMag_stateVec4])]

/-- Simple ensemble averaging (ENN-M-WLS aggregation, `paper.tex:1312`): `P⁻¹ ∑ p, xs p`. -/
noncomputable def ennMWlsEstimate {V : Type*} [AddCommMonoid V] [Module ℝ V] {P : ℕ}
    (xs : Fin P → V) : V :=
  (P : ℝ)⁻¹ • ∑ p : Fin P, xs p

lemma ennMWlsEstimate_def {V : Type*} [AddCommMonoid V] [Module ℝ V] {P : ℕ}
    (xs : Fin P → V) : ennMWlsEstimate xs = (P : ℝ)⁻¹ • ∑ p : Fin P, xs p := by rfl

theorem ennMWlsEstimate_eq_of_const {V : Type*} [AddCommMonoid V] [Module ℝ V] {P : ℕ}
    (hP : 0 < P) {xs : Fin P → V} {x₀ : V} (hx : ∀ p : Fin P, xs p = x₀) :
    ennMWlsEstimate xs = x₀ := by
  have hP_pos : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr hP).ne'
  rw [ennMWlsEstimate_def]
  simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ P x₀, smul_smul, inv_mul_cancel₀ hP_pos, one_smul]

/-- ENN-M-WLS UE state estimate (`paper.tex:1312`). -/
noncomputable def ennMWlsUeEstimate {P N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (eHats : Fin P → UEMeasIdx N → ℝ)
    (eps : ℝ) (m : UEMeasIdx N → ℝ) : Fin 6 → ℝ :=
  ennMWlsEstimate (fun p => nnUeWlsEstimate hN b (eHats p) eps m)

/-- ENN-M-WLS scatterer state estimate (`paper.tex:1312`). -/
noncomputable def ennMWlsScattererEstimate {P : ℕ}
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (eHats : Fin P → Fin 4 → ℝ)
    (epsS : ℝ) (mS : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ennMWlsEstimate (fun p => nnScattererWlsEstimate u uDot bₙ b₁ n_v (eHats p) epsS mS)

/-- Empirical second-moment error covariance matrix `P⁻¹ ∑_p ê^p (ê^p)ᵀ` used in ENN-B-WLS
(`paper.tex:916`, eq. `bennwls`). -/
noncomputable def ennBErrorCov {P : ℕ} {ι : Type*} (eHats : Fin P → ι → ℝ) : Matrix ι ι ℝ :=
  (P : ℝ)⁻¹ • ∑ p : Fin P, Matrix.vecMulVec (eHats p) (eHats p)

lemma ennBErrorCov_def {P : ℕ} {ι : Type*} (eHats : Fin P → ι → ℝ) :
    ennBErrorCov eHats = (P : ℝ)⁻¹ • ∑ p : Fin P, Matrix.vecMulVec (eHats p) (eHats p) := by rfl

theorem ennBErrorCov_eq_mul_transpose {P : ℕ} {ι : Type*} (eHats : Fin P → ι → ℝ) :
    let E : Matrix ι (Fin P) ℝ := Matrix.of fun i p => eHats p i
    ennBErrorCov eHats = (P : ℝ)⁻¹ • (E * Eᵀ) := by
  intro E; rw [ennBErrorCov_def]; congr 1; ext i j
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, E]

theorem posSemidef_ennBErrorCov {P : ℕ} {ι : Type*} [Finite ι] (eHats : Fin P → ι → ℝ) :
    (ennBErrorCov eHats).PosSemidef := by
  let E : Matrix ι (Fin P) ℝ := Matrix.of fun i p => eHats p i
  rw [ennBErrorCov_eq_mul_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial E]
  exact (Matrix.posSemidef_self_mul_conjTranspose E).smul (inv_nonneg.mpr (Nat.cast_nonneg P))

theorem posDef_nuggetMatrix_ennBErrorCov {P : ℕ} {ι : Type*} [Finite ι] [DecidableEq ι]
    (eHats : Fin P → ι → ℝ) {eps : ℝ} (heps : 0 < eps) :
    (ProbabilityTheory.nuggetMatrix (ennBErrorCov eHats) eps).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef (posSemidef_ennBErrorCov eHats) heps

/-- Exact Woodbury inverse of the regularized ENN-B-WLS covariance matrix
`(P⁻¹ E Eᵀ + ε I)⁻¹ = ε⁻¹ I - ε⁻² E (P I + ε⁻¹ Eᵀ E)⁻¹ Eᵀ` for `0 < P` and `0 < ε`. -/
theorem inv_nuggetMatrix_ennBErrorCov {P : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hP : 0 < P) (eHats : Fin P → ι → ℝ) {eps : ℝ} (heps : 0 < eps) :
    let E : Matrix ι (Fin P) ℝ := Matrix.of fun i p => eHats p i
    (ProbabilityTheory.nuggetMatrix (ennBErrorCov eHats) eps)⁻¹ =
      eps⁻¹ • (1 : Matrix ι ι ℝ) -
        (eps⁻¹ ^ 2) • (E * ((P : ℝ) • (1 : Matrix (Fin P) (Fin P) ℝ) + eps⁻¹ • (Eᵀ * E))⁻¹ *
          Eᵀ) := by
  intro E
  let Pmat : Matrix ι ι ℝ := eps • (1 : Matrix ι ι ℝ)
  have hPmat : Pmat.PosDef := Matrix.PosDef.one.smul heps
  have hPinv : Pmat⁻¹ = eps⁻¹ • (1 : Matrix ι ι ℝ) := smul_one_inv heps.ne'
  have hwood := hPmat.woodbury_inv_add_div_smul_self_mul_conjTranspose (Nat.cast_pos.mpr hP)
    zero_le_one E
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_smul] at hwood
  have hLHS : ProbabilityTheory.nuggetMatrix (ennBErrorCov eHats) eps =
      Pmat + (1 / (P : ℝ)) • (E * Eᴴ) := by
    rw [ProbabilityTheory.nuggetMatrix_def, ennBErrorCov_eq_mul_transpose,
      Matrix.conjTranspose_eq_transpose_of_trivial, one_div, add_comm]
  rw [hLHS, hwood, hPinv, Matrix.conjTranspose_eq_transpose_of_trivial]
  congr 1
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, sq]

/-- Regularized ENN-B-WLS UE estimator using `(ennBErrorCov eHats + eps I)⁻¹`
(`paper.tex:913-920`, eq. `bennwls`, Fig. `eWLSNET(b)`). -/
noncomputable def ennBWlsUeEstimate {P N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (eHats : Fin P → UEMeasIdx N → ℝ)
    (eps : ℝ) (m : UEMeasIdx N → ℝ) : Fin 6 → ℝ :=
  ueWlsStep hN b (ProbabilityTheory.nuggetMatrix (ennBErrorCov eHats) eps)⁻¹ m

/-- Unregularized ENN-B-WLS UE estimator `(ennBErrorCov eHats)⁻¹` (`paper.tex:916`,
eq. `bennwls`). -/
noncomputable def ennBWlsUeEstimateUnreg {P N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (eHats : Fin P → UEMeasIdx N → ℝ)
    (m : UEMeasIdx N → ℝ) : Fin 6 → ℝ :=
  ueWlsStep hN b (ennBErrorCov eHats)⁻¹ m

/-- Regularized ENN-B-WLS scatterer estimator (`paper.tex:916-921`, Fig. `eWLSNET(b)`). -/
noncomputable def ennBWlsScattererEstimate {P : ℕ}
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (eHats : Fin P → Fin 4 → ℝ)
    (epsS : ℝ) (mS : Fin 4 → ℝ) : Fin 4 → ℝ :=
  scattererWlsStep u uDot bₙ b₁ n_v (ProbabilityTheory.nuggetMatrix (ennBErrorCov eHats) epsS)⁻¹ mS

/-- Unregularized ENN-B-WLS scatterer estimator (`paper.tex:916-921`, Fig. `eWLSNET(b)`). -/
noncomputable def ennBWlsScattererEstimateUnreg {P : ℕ}
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (eHats : Fin P → Fin 4 → ℝ)
    (mS : Fin 4 → ℝ) : Fin 4 → ℝ :=
  scattererWlsStep u uDot bₙ b₁ n_v (ennBErrorCov eHats)⁻¹ mS

theorem ennBWlsUeEstimate_exact {P N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (eHats : Fin P → UEMeasIdx N → ℝ) {eps : ℝ} (heps : 0 < eps)
    (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hG : Function.Injective (ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ)).mulVec) :
    ennBWlsUeEstimate hN b eHats eps (ueTrueMeasVec hN b u uDot φ θ) = stateVec6 u uDot :=
  ueWlsStep_exact hN b u uDot φ θ _ hne hdir
    (isUnit_gram_of_posDef (posDef_nuggetMatrix_ennBErrorCov eHats heps).inv hG)

theorem ennBWlsScattererEstimate_exact {P : ℕ}
    (u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (sDotMag φS θS : ℝ)
    (eHats : Fin P → Fin 4 → ℝ) {epsS : ℝ} (hepsS : 0 < epsS)
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φS θS)
    (hGS : let mS := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φS, θS]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v).mulVec) :
    let mS := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φS, θS]
    ennBWlsScattererEstimate u uDot bₙ b₁ n_v eHats epsS mS = stateVec4 s sDotMag :=
  scattererWlsStep_exact hsb hus hdir
    (isUnit_gram_of_posDef (posDef_nuggetMatrix_ennBErrorCov eHats hepsS).inv hGS)

end Papers.arxiv_2103_11122
