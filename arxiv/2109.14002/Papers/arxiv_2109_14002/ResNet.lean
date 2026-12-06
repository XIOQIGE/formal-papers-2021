module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Julianne Chung, Matthias
   Chung, Lars Ruthotto, "slimTrain---A Stochastic Approximation Method for Training Separable
   Deep Neural Networks", arXiv:2109.14002, https://arxiv.org/abs/2109.14002, DOI:
   https://doi.org/10.1137/21m1452512. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Residual Neural Network Feature Extractors and Smoothness

This module formalizes the residual neural network (ResNet) feature extractors from Appendix B
and Sections 4.1–4.2 of Newman, Chung, Chung, and Ruthotto
(`arXiv:2109.14002`):

1. **ResNet weights and dimensions (`ResNetWeights`, `resnetWeightDim`, `resnetWeightOnlyDim`,
   `resnetWeightsEquiv`, `resnetWeightOnlyEmbed`)**: affine input and residual layer weight/bias
   matrices, exact parameter counts for the `peaks` (`528` weights, `8 + 1 = 9` augmented output)
   and `CDR` (`2928` weights, `16 + 1 = 17` augmented output) benchmarks, and Euclidean
   equivalences.
2. **Forward propagation and smoothness (`resnetLayer`, `resnetFeature`, `resnetAugFeature`,
   `resnetLayer_zero_step`, `contDiff_resnetFeature`, `contDiff_resnetFeature_tanh`)**: skip
   connection identity at `h = 0`, joint `ContDiff ℝ k` smoothness, Fréchet differentiability in
   `θ`, continuity of `fderiv`, unconditional real-analytic (`ContDiff ℝ ⊤`, hence `C^∞` smooth)
   regularity for `Real.tanh`, and a concrete `Fin 2` separation witness.

## Main declarations

- `Papers.arxiv_2109_14002.ResNetWeights`,
  `Papers.arxiv_2109_14002.resnetWeightDim`,
  `Papers.arxiv_2109_14002.resnetWeightOnlyDim`,
  `Papers.arxiv_2109_14002.resnetWeightsEquiv`,
  `Papers.arxiv_2109_14002.resnetWeightOnlyEmbed`.
- `Papers.arxiv_2109_14002.resnetLayer`,
  `Papers.arxiv_2109_14002.resnetFeature`,
  `Papers.arxiv_2109_14002.resnetAugFeature`,
  `Papers.arxiv_2109_14002.resnetFeatureWeightOnly`,
  `Papers.arxiv_2109_14002.resnetAugFeatureWeightOnly`.
- `Papers.arxiv_2109_14002.resnetLayer_zero_step`,
  `Papers.arxiv_2109_14002.contDiff_resnetFeature`,
  `Papers.arxiv_2109_14002.contDiff_resnetAugFeature`,
  `Papers.arxiv_2109_14002.differentiable_resnetFeature_theta`,
  `Papers.arxiv_2109_14002.contDiff_resnetFeature_tanh`,
  `Papers.arxiv_2109_14002.exists_resnetFeature_tanh_fin_two_witness`.

## Source correspondence

Corresponds to `slimTrain_arXiv.tex`:
- Section 4.1 (line 427), Section 4.2 (line 476) &
  Appendix B (lines 680–690):
  `ResNetWeights`, `resnetWeightDim`, `resnetWeightOnlyDim`, `resnetWeightOnlyDim_peaks`,
  `resnetWeightOnlyDim_cdr`, `resnetWeightsEquiv`, `resnetWeightOnlyEmbed`, `resnetLayer`,
  `resnetFeature`, `resnetAugFeature`, `toEuclideanLin_resnetAugFeature_eq_add`,
  `resnetLayer_zero_step`, `contDiff_resnetFeature`, `contDiff_resnetAugFeature`,
  `contDiff_resnetFeature_tanh`, `contDiff_resnetAugFeature_tanh`,
  `exists_resnetFeature_tanh_fin_two_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_14002

open Finset Matrix NeuralNetwork
open scoped Matrix InnerProductSpace

/-! ### 1. ResNet Weight Space and Euclidean Equivalences -/

section ResNetWeights

/-- Nonlinear weight and bias matrices of a width-`w`, depth-`d` residual neural network mapping
inputs in `ℝ^{nIn}` to `ℝ^w` via `u_0 = σ(weightIn *ᵥ y + biasIn)` and
`u_{j+1} = u_j + h • σ(weightStep j *ᵥ u_j + biasStep j)`. -/
@[ext]
structure ResNetWeights (nIn w d : ℕ) where
  /-- Input affine weight matrix `K_in ∈ ℝ^{w × nIn}`. -/
  weightIn : Matrix (Fin w) (Fin nIn) ℝ
  /-- Input affine bias vector `b_in ∈ ℝ^w`. -/
  biasIn : Fin w → ℝ
  /-- Step-`j` residual weight matrices `K_j ∈ ℝ^{w × w}` for `j : Fin d`. -/
  weightStep : Fin d → Matrix (Fin w) (Fin w) ℝ
  /-- Step-`j` residual bias vectors `b_j ∈ ℝ^w` for `j : Fin d`. -/
  biasStep : Fin d → Fin w → ℝ

namespace ResNetWeights
variable {nIn w d : ℕ}

/-- Zero ResNet weights and biases. -/
instance instZero : Zero (ResNetWeights nIn w d) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Componentwise addition of ResNet weights and biases. -/
instance instAdd : Add (ResNetWeights nIn w d) :=
  ⟨fun p q ↦ ⟨p.weightIn + q.weightIn, p.biasIn + q.biasIn,
    p.weightStep + q.weightStep, p.biasStep + q.biasStep⟩⟩

/-- Componentwise negation of ResNet weights and biases. -/
instance instNeg : Neg (ResNetWeights nIn w d) :=
  ⟨fun p ↦ ⟨-p.weightIn, -p.biasIn, -p.weightStep, -p.biasStep⟩⟩

/-- Componentwise subtraction of ResNet weights and biases. -/
instance instSub : Sub (ResNetWeights nIn w d) :=
  ⟨fun p q ↦ ⟨p.weightIn - q.weightIn, p.biasIn - q.biasIn,
    p.weightStep - q.weightStep, p.biasStep - q.biasStep⟩⟩

/-- Real scalar multiplication on ResNet weights and biases. -/
instance instSMulReal : SMul ℝ (ResNetWeights nIn w d) :=
  ⟨fun c p ↦ ⟨c • p.weightIn, c • p.biasIn, c • p.weightStep, c • p.biasStep⟩⟩

@[simp, grind =] lemma zero_weightIn : (0 : ResNetWeights nIn w d).weightIn = 0 := by rfl
@[simp, grind =] lemma zero_biasIn : (0 : ResNetWeights nIn w d).biasIn = 0 := by rfl
@[simp, grind =] lemma zero_weightStep : (0 : ResNetWeights nIn w d).weightStep = 0 := by rfl
@[simp, grind =] lemma zero_biasStep : (0 : ResNetWeights nIn w d).biasStep = 0 := by rfl
@[simp, grind =] lemma add_weightIn (p q : ResNetWeights nIn w d) :
    (p + q).weightIn = p.weightIn + q.weightIn := by rfl
@[simp, grind =] lemma add_biasIn (p q : ResNetWeights nIn w d) :
    (p + q).biasIn = p.biasIn + q.biasIn := by rfl
@[simp, grind =] lemma add_weightStep (p q : ResNetWeights nIn w d) :
    (p + q).weightStep = p.weightStep + q.weightStep := by rfl
@[simp, grind =] lemma add_biasStep (p q : ResNetWeights nIn w d) :
    (p + q).biasStep = p.biasStep + q.biasStep := by rfl
@[simp, grind =] lemma neg_weightIn (p : ResNetWeights nIn w d) :
    (-p).weightIn = -p.weightIn := by rfl
@[simp, grind =] lemma neg_biasIn (p : ResNetWeights nIn w d) : (-p).biasIn = -p.biasIn := by rfl
@[simp, grind =] lemma neg_weightStep (p : ResNetWeights nIn w d) :
    (-p).weightStep = -p.weightStep := by rfl
@[simp, grind =] lemma neg_biasStep (p : ResNetWeights nIn w d) :
    (-p).biasStep = -p.biasStep := by rfl
@[simp, grind =] lemma sub_weightIn (p q : ResNetWeights nIn w d) :
    (p - q).weightIn = p.weightIn - q.weightIn := by rfl
@[simp, grind =] lemma sub_biasIn (p q : ResNetWeights nIn w d) :
    (p - q).biasIn = p.biasIn - q.biasIn := by rfl
@[simp, grind =] lemma sub_weightStep (p q : ResNetWeights nIn w d) :
    (p - q).weightStep = p.weightStep - q.weightStep := by rfl
@[simp, grind =] lemma sub_biasStep (p q : ResNetWeights nIn w d) :
    (p - q).biasStep = p.biasStep - q.biasStep := by rfl
@[simp, grind =] lemma smul_weightIn (c : ℝ) (p : ResNetWeights nIn w d) :
    (c • p).weightIn = c • p.weightIn := by rfl
@[simp, grind =] lemma smul_biasIn (c : ℝ) (p : ResNetWeights nIn w d) :
    (c • p).biasIn = c • p.biasIn := by rfl
@[simp, grind =] lemma smul_weightStep (c : ℝ) (p : ResNetWeights nIn w d) :
    (c • p).weightStep = c • p.weightStep := by rfl
@[simp, grind =] lemma smul_biasStep (c : ℝ) (p : ResNetWeights nIn w d) :
    (c • p).biasStep = c • p.biasStep := by rfl

/-- Additive commutative group structure on `ResNetWeights nIn w d`. -/
instance instAddCommGroup : AddCommGroup (ResNetWeights nIn w d) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

/-- Real vector space structure on `ResNetWeights nIn w d`. -/
instance instModuleReal : Module ℝ (ResNetWeights nIn w d) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

/-- Bias-free ResNet weight constructor setting `biasIn = 0` and `biasStep = 0`. -/
def ofWeights (weightIn : Matrix (Fin w) (Fin nIn) ℝ)
    (weightStep : Fin d → Matrix (Fin w) (Fin w) ℝ) : ResNetWeights nIn w d :=
  ⟨weightIn, 0, weightStep, 0⟩

lemma ofWeights_def (weightIn : Matrix (Fin w) (Fin nIn) ℝ)
    (weightStep : Fin d → Matrix (Fin w) (Fin w) ℝ) :
    ofWeights weightIn weightStep = ⟨weightIn, 0, weightStep, 0⟩ := by rfl

@[simp, grind =] lemma weightIn_ofWeights (weightIn : Matrix (Fin w) (Fin nIn) ℝ)
    (weightStep : Fin d → Matrix (Fin w) (Fin w) ℝ) :
    (ofWeights weightIn weightStep).weightIn = weightIn := by rfl
@[simp, grind =] lemma biasIn_ofWeights (weightIn : Matrix (Fin w) (Fin nIn) ℝ)
    (weightStep : Fin d → Matrix (Fin w) (Fin w) ℝ) :
    (ofWeights weightIn weightStep).biasIn = 0 := by rfl
@[simp, grind =] lemma weightStep_ofWeights (weightIn : Matrix (Fin w) (Fin nIn) ℝ)
    (weightStep : Fin d → Matrix (Fin w) (Fin w) ℝ) :
    (ofWeights weightIn weightStep).weightStep = weightStep := by rfl
@[simp, grind =] lemma biasStep_ofWeights (weightIn : Matrix (Fin w) (Fin nIn) ℝ)
    (weightStep : Fin d → Matrix (Fin w) (Fin w) ℝ) :
    (ofWeights weightIn weightStep).biasStep = 0 := by rfl

end ResNetWeights

/-- Total scalar weight and bias dimension `(w * nIn + w) + (d * (w * w) + d * w)` of a biased
width-`w`, depth-`d` ResNet with input dimension `nIn`. -/
def resnetWeightDim (nIn w d : ℕ) : ℕ := (w * nIn + w) + (d * (w * w) + d * w)

theorem resnetWeightDim_def (nIn w d : ℕ) :
    resnetWeightDim nIn w d = (w * nIn + w) + (d * (w * w) + d * w) := by rfl

/-- Bias-free scalar weight count `w * nIn + d * (w * w)` of a width-`w`, depth-`d` ResNet. -/
def resnetWeightOnlyDim (nIn w d : ℕ) : ℕ := w * nIn + d * (w * w)

theorem resnetWeightOnlyDim_def (nIn w d : ℕ) :
    resnetWeightOnlyDim nIn w d = w * nIn + d * (w * w) := by rfl

/-- In the 2D `peaks` benchmark (`nIn = 2`, `w = 8`, `d = 8`), the bias-free ResNet has
`8 * 2 + 8 * (8 * 8) = 528` nonlinear weights and augmented output width `8 + 1 = 9`. -/
theorem resnetWeightOnlyDim_peaks : resnetWeightOnlyDim 2 8 8 = 528 ∧ 8 + 1 = 9 := by decide

/-- Full biased ResNet weight count for `(nIn, w, d) = (2, 8, 8)` equals `600`. -/
theorem resnetWeightDim_peaks : resnetWeightDim 2 8 8 = 600 := by decide

/-- In the 55-parameter CDR surrogate benchmark (`nIn = 55`, `w = 16`, `d = 8`), the bias-free
ResNet has `2928` nonlinear weights and augmented output width `16 + 1 = 17`. -/
theorem resnetWeightOnlyDim_cdr : resnetWeightOnlyDim 55 16 8 = 2928 ∧ 16 + 1 = 17 := by decide

private def equivArrowOfEquiv {α β : Type*} (e : α ≃ β) : (α → ℝ) ≃ₗ[ℝ] (β → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ e.symm

private def finJoinArrowEquiv (a b : ℕ) : ((Fin a → ℝ) × (Fin b → ℝ)) ≃ₗ[ℝ] (Fin (a + b) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) ℝ ℝ).symm ≪≫ₗ
    equivArrowOfEquiv finSumFinEquiv

private def resnetTupleEquiv (nIn w d : ℕ) :
    ResNetWeights nIn w d ≃ₗ[ℝ]
      ((Fin w × Fin nIn → ℝ) × (Fin w → ℝ)) ×
        ((Fin d × (Fin w × Fin w) → ℝ) × (Fin d × Fin w → ℝ)) where
  toFun p := ((fun ij ↦ p.weightIn ij.1 ij.2, p.biasIn),
    (fun jkl ↦ p.weightStep jkl.1 jkl.2.1 jkl.2.2, fun ji ↦ p.biasStep ji.1 ji.2))
  invFun t := ⟨Matrix.of fun i l ↦ t.1.1 (i, l), t.1.2,
    fun j ↦ Matrix.of fun i l ↦ t.2.1 (j, (i, l)), fun j i ↦ t.2.2 (j, i)⟩
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  left_inv p := by cases p; rfl
  right_inv _ := rfl

/-- Canonical `ℝ`-linear equivalence identifying `ResNetWeights nIn w d` with
`EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))`. -/
noncomputable def resnetWeightsEquiv (nIn w d : ℕ) :
    ResNetWeights nIn w d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) :=
  resnetTupleEquiv nIn w d ≪≫ₗ
    LinearEquiv.prodCongr
      (LinearEquiv.prodCongr (equivArrowOfEquiv finProdFinEquiv)
        (LinearEquiv.refl ℝ (Fin w → ℝ)) ≪≫ₗ finJoinArrowEquiv (w * nIn) w)
      (LinearEquiv.prodCongr
          (equivArrowOfEquiv ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
            finProdFinEquiv))
          (equivArrowOfEquiv finProdFinEquiv) ≪≫ₗ
        finJoinArrowEquiv (d * (w * w)) (d * w)) ≪≫ₗ
    finJoinArrowEquiv (w * nIn + w) (d * (w * w) + d * w) ≪≫ₗ
    (WithLp.linearEquiv 2 ℝ (Fin (resnetWeightDim nIn w d) → ℝ)).symm

@[grind =] theorem resnetWeightsEquiv_symm_apply_eq {nIn w d : ℕ} (p : ResNetWeights nIn w d) :
    (resnetWeightsEquiv nIn w d).symm (resnetWeightsEquiv nIn w d p) = p :=
  (resnetWeightsEquiv nIn w d).symm_apply_apply p

@[grind =] theorem resnetWeightsEquiv_apply_symm {nIn w d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))) :
    resnetWeightsEquiv nIn w d ((resnetWeightsEquiv nIn w d).symm θ) = θ :=
  (resnetWeightsEquiv nIn w d).apply_symm_apply θ

/-- Canonical `ℝ`-linear equivalence between bias-free ResNet weight pairs `(weightIn, weightStep)`
and `EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d))`. -/
noncomputable def resnetWeightOnlyEquiv (nIn w d : ℕ) :
    (Matrix (Fin w) (Fin nIn) ℝ × (Fin d → Matrix (Fin w) (Fin w) ℝ)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d)) :=
  { toFun := fun Kw ↦ (fun ij ↦ Kw.1 ij.1 ij.2, fun jkl ↦ Kw.2 jkl.1 jkl.2.1 jkl.2.2)
    invFun := fun t ↦
      (Matrix.of fun i l ↦ t.1 (i, l), fun j ↦ Matrix.of fun i l ↦ t.2 (j, (i, l)))
    map_add' := fun _ _ ↦ by ext <;> rfl
    map_smul' := fun _ _ ↦ by ext <;> rfl
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl } ≪≫ₗ
  LinearEquiv.prodCongr
    (equivArrowOfEquiv finProdFinEquiv)
    (equivArrowOfEquiv ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)) ≪≫ₗ
  finJoinArrowEquiv (w * nIn) (d * (w * w)) ≪≫ₗ
  (WithLp.linearEquiv 2 ℝ (Fin (resnetWeightOnlyDim nIn w d) → ℝ)).symm

/-- Linear embedding of bias-free Euclidean weight vectors
`EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d))` into
`EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))`. -/
noncomputable def resnetWeightOnlyEmbed (nIn w d : ℕ) :
    EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) :=
  (resnetWeightsEquiv nIn w d).toLinearMap ∘ₗ
    { toFun := fun Kw ↦ ResNetWeights.ofWeights Kw.1 Kw.2
      map_add' := fun a b ↦ by ext <;> simp [ResNetWeights.ofWeights]
      map_smul' := fun c a ↦ by ext <;> simp [ResNetWeights.ofWeights] } ∘ₗ
    (resnetWeightOnlyEquiv nIn w d).symm.toLinearMap

/-- The bias-free weight embedding `resnetWeightOnlyEmbed` is injective. -/
theorem resnetWeightOnlyEmbed_injective (nIn w d : ℕ) :
    Function.Injective (resnetWeightOnlyEmbed nIn w d) := by
  intro u v huv
  have h1 := (resnetWeightsEquiv nIn w d).injective huv
  exact (resnetWeightOnlyEquiv nIn w d).symm.injective
    (Prod.ext (congrArg ResNetWeights.weightIn h1) (congrArg ResNetWeights.weightStep h1))

end ResNetWeights

/-! ### 2. ResNet Forward Propagation, Skip-Connection Identity, and Smoothness -/

section ResNetForwardAndSmoothness

section ForwardDefs
variable (σ : ℝ → ℝ) (h : ℝ) {nIn w d : ℕ}

/-- Auxiliary bounded-index recursion computing the `j`-th layer feature vector `u_j ∈ ℝ^w`. -/
def resnetStateUpTo (p : ResNetWeights nIn w d) (y : Fin nIn → ℝ) : (j : ℕ) → j ≤ d → Fin w → ℝ
  | 0, _ => multidimAct σ (p.weightIn *ᵥ y + p.biasIn)
  | j + 1, hj =>
      let u := resnetStateUpTo p y j (Nat.le_of_succ_le hj)
      u + h • multidimAct σ (p.weightStep ⟨j, hj⟩ *ᵥ u + p.biasStep ⟨j, hj⟩)

/-- Layerwise forward state `u_j : Fin w → ℝ` for `j : Fin (d + 1)` of a width-`w`, depth-`d`
ResNet with activation `σ` and step size `h`. -/
def resnetLayer (p : ResNetWeights nIn w d) (y : Fin nIn → ℝ) (j : Fin (d + 1)) : Fin w → ℝ :=
  resnetStateUpTo σ h p y j.val j.is_le

theorem resnetLayer_def (p : ResNetWeights nIn w d) (y : Fin nIn → ℝ) (j : Fin (d + 1)) :
    resnetLayer σ h p y j = resnetStateUpTo σ h p y j.val j.is_le := by rfl

/-- Initial ResNet state: `u_0 = σ.(K_in *ᵥ y + b_in)`. -/
@[simp, grind =] theorem resnetLayer_zero (p : ResNetWeights nIn w d) (y : Fin nIn → ℝ) :
    resnetLayer σ h p y 0 = multidimAct σ (p.weightIn *ᵥ y + p.biasIn) := by rfl

/-- Residual Euler step: `u_{j+1} = u_j + h • σ.(K_j *ᵥ u_j + b_j)` for `j : Fin d`. -/
@[simp, grind =] theorem resnetLayer_succ (p : ResNetWeights nIn w d) (y : Fin nIn → ℝ)
    (j : Fin d) :
    resnetLayer σ h p y j.succ = resnetLayer σ h p y j.castSucc +
      h • multidimAct σ (p.weightStep j *ᵥ resnetLayer σ h p y j.castSucc + p.biasStep j) := by
  simp only [resnetLayer, Fin.val_succ, resnetStateUpTo, Fin.eta]; rfl

/-- Euclidean ResNet feature extractor `F(y, θ) = u_d ∈ EuclideanSpace ℝ (Fin w)`. -/
noncomputable def resnetFeature (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))) : EuclideanSpace ℝ (Fin w) :=
  WithLp.toLp 2 (resnetLayer σ h ((resnetWeightsEquiv nIn w d).symm θ) y.ofLp (Fin.last d))

theorem resnetFeature_def (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))) : resnetFeature σ h y θ =
      WithLp.toLp 2 (resnetLayer σ h ((resnetWeightsEquiv nIn w d).symm θ) y.ofLp (Fin.last d)) :=
  by rfl

@[simp, grind =] theorem ofLp_resnetFeature (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))) :
    (resnetFeature σ h y θ).ofLp =
      resnetLayer σ h ((resnetWeightsEquiv nIn w d).symm θ) y.ofLp (Fin.last d) := by rfl

/-- Bias-augmented Euclidean ResNet feature extractor appending `1` in coordinate `Fin.last w`. -/
noncomputable def resnetAugFeature (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))) : EuclideanSpace ℝ (Fin (w + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (resnetFeature σ h y θ).ofLp (1 : ℝ))

theorem resnetAugFeature_def (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))) : resnetAugFeature σ h y θ =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (resnetFeature σ h y θ).ofLp (1 : ℝ)) := by rfl

@[simp, grind =] theorem resnetAugFeature_castSucc (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))) (i : Fin w) :
    resnetAugFeature σ h y θ i.castSucc = resnetFeature σ h y θ i :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) (1 : ℝ) (resnetFeature σ h y θ).ofLp i

@[simp, grind =] theorem resnetAugFeature_last (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))) :
    resnetAugFeature σ h y θ (Fin.last w) = 1 :=
  Fin.snoc_last (α := fun _ ↦ ℝ) (1 : ℝ) (resnetFeature σ h y θ).ofLp

/-- Bias-free Euclidean ResNet feature extractor on `Fin (resnetWeightOnlyDim nIn w d)`. -/
noncomputable def resnetFeatureWeightOnly (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d))) : EuclideanSpace ℝ (Fin w) :=
  resnetFeature σ h y (resnetWeightOnlyEmbed nIn w d θ)

theorem resnetFeatureWeightOnly_def (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d))) :
    resnetFeatureWeightOnly σ h y θ = resnetFeature σ h y (resnetWeightOnlyEmbed nIn w d θ) := by
  rfl

/-- Bias-free augmented Euclidean ResNet feature extractor mapping `(y, θ)` to
`EuclideanSpace ℝ (Fin (w + 1))`. -/
noncomputable def resnetAugFeatureWeightOnly (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d))) : EuclideanSpace ℝ (Fin (w + 1)) :=
  resnetAugFeature σ h y (resnetWeightOnlyEmbed nIn w d θ)

theorem resnetAugFeatureWeightOnly_def (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d))) :
    resnetAugFeatureWeightOnly σ h y θ =
      resnetAugFeature σ h y (resnetWeightOnlyEmbed nIn w d θ) := by rfl

/-- Applying an augmented output matrix `W : Matrix nTarget (Fin (w + 1)) ℝ` to
`resnetAugFeature σ h y θ` decomposes into its first `w` columns plus its `(w + 1)`-st bias column.
-/
theorem toEuclideanLin_resnetAugFeature_eq_add {nTarget : Type*}
    (W : Matrix nTarget (Fin (w + 1)) ℝ) (y : EuclideanSpace ℝ (Fin nIn))
    (θ : EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))) (r : nTarget) :
    (W.toEuclideanLin (resnetAugFeature σ h y θ)) r =
      ((W.submatrix id Fin.castSucc).toEuclideanLin (resnetFeature σ h y θ)) r +
        W r (Fin.last w) := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    resnetAugFeature_castSucc, resnetAugFeature_last, mul_one, Matrix.submatrix_apply, id_eq]

end ForwardDefs

private lemma resnetStateUpTo_zero_step (σ : ℝ → ℝ) {nIn w d : ℕ}
    (p : ResNetWeights nIn w d) (y : Fin nIn → ℝ) :
    ∀ (j : ℕ) (hj : j ≤ d),
      resnetStateUpTo σ 0 p y j hj = multidimAct σ (p.weightIn *ᵥ y + p.biasIn)
  | 0, _ => rfl
  | j + 1, hj => by
      simp [resnetStateUpTo, resnetStateUpTo_zero_step σ p y j (Nat.le_of_succ_le hj)]

/-- Skip-connection identity at `h = 0`: every layer `u_j` equals `u_0` regardless of depth `d`. -/
@[simp, grind =] theorem resnetLayer_zero_step (σ : ℝ → ℝ) {nIn w d : ℕ}
    (p : ResNetWeights nIn w d) (y : Fin nIn → ℝ) (j : Fin (d + 1)) :
    resnetLayer σ 0 p y j = resnetLayer σ 0 p y 0 :=
  resnetStateUpTo_zero_step σ p y j.val j.is_le

/-- At step size `h = 0`, `resnetFeature σ 0 y θ` reduces to the single-layer input feature `u_0`.
-/
@[simp, grind =] theorem resnetFeature_zero_step (σ : ℝ → ℝ) {nIn w d : ℕ}
    (y : EuclideanSpace ℝ (Fin nIn)) (θ : EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))) :
    resnetFeature σ 0 y θ = WithLp.toLp 2 (multidimAct σ
      (((resnetWeightsEquiv nIn w d).symm θ).weightIn *ᵥ y.ofLp +
        ((resnetWeightsEquiv nIn w d).symm θ).biasIn)) := by simp [resnetFeature]

private lemma contDiff_linear_from_finEuclidean {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} (L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] F) : ContDiff ℝ k ⇑L := by
  rw [← LinearMap.coe_toContinuousLinearMap' L]
  exact (LinearMap.toContinuousLinearMap L).contDiff

private def weightInLM {nIn w d : ℕ} (i : Fin w) (l : Fin nIn) : ResNetWeights nIn w d →ₗ[ℝ] ℝ :=
  { toFun := fun p ↦ p.weightIn i l, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private def biasInLM {nIn w d : ℕ} (i : Fin w) : ResNetWeights nIn w d →ₗ[ℝ] ℝ :=
  { toFun := fun p ↦ p.biasIn i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private def weightStepLM {nIn w d : ℕ} (j : Fin d) (i l : Fin w) : ResNetWeights nIn w d →ₗ[ℝ] ℝ :=
  { toFun := fun p ↦ p.weightStep j i l, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private def biasStepLM {nIn w d : ℕ} (j : Fin d) (i : Fin w) : ResNetWeights nIn w d →ₗ[ℝ] ℝ :=
  { toFun := fun p ↦ p.biasStep j i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma contDiff_resnetStateUpTo {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (h : ℝ) (nIn w d : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ d), ContDiff ℝ k
      (fun z : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
        resnetStateUpTo σ h ((resnetWeightsEquiv nIn w d).symm z.2) z.1.ofLp m hm)
  | 0, _ => by
      refine (contDiff_multidimAct hσ).comp (contDiff_pi.mpr fun i ↦ ?_)
      have hsum : ContDiff ℝ k
          (fun z : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
            ∑ l : Fin nIn, ((resnetWeightsEquiv nIn w d).symm z.2).weightIn i l * z.1 l) :=
        ContDiff.sum fun l _ ↦
          ((contDiff_linear_from_finEuclidean
              (weightInLM i l ∘ₗ (resnetWeightsEquiv nIn w d).symm.toLinearMap)).comp
            contDiff_snd).mul ((contDiff_piLp_apply (p := 2)).comp contDiff_fst)
      exact hsum.add ((contDiff_linear_from_finEuclidean
        (biasInLM i ∘ₗ (resnetWeightsEquiv nIn w d).symm.toLinearMap)).comp contDiff_snd)
  | m + 1, hm => by
      have ih := contDiff_resnetStateUpTo hσ h nIn w d m (Nat.le_of_succ_le hm)
      have hpre : ContDiff ℝ k
          (fun z : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
            ((resnetWeightsEquiv nIn w d).symm z.2).weightStep ⟨m, hm⟩ *ᵥ
              resnetStateUpTo σ h ((resnetWeightsEquiv nIn w d).symm z.2) z.1.ofLp m
                (Nat.le_of_succ_le hm) +
            ((resnetWeightsEquiv nIn w d).symm z.2).biasStep ⟨m, hm⟩) := by
        refine contDiff_pi.mpr fun i ↦ ?_
        have hsum : ContDiff ℝ k
            (fun z : EuclideanSpace ℝ (Fin nIn) ×
                EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
              ∑ l : Fin w, ((resnetWeightsEquiv nIn w d).symm z.2).weightStep ⟨m, hm⟩ i l *
                resnetStateUpTo σ h ((resnetWeightsEquiv nIn w d).symm z.2) z.1.ofLp m
                  (Nat.le_of_succ_le hm) l) :=
          ContDiff.sum fun l _ ↦
            ((contDiff_linear_from_finEuclidean
                (weightStepLM ⟨m, hm⟩ i l ∘ₗ (resnetWeightsEquiv nIn w d).symm.toLinearMap)).comp
              contDiff_snd).mul ((contDiff_apply ℝ (fun _ : Fin w ↦ ℝ) l).comp ih)
        exact hsum.add ((contDiff_linear_from_finEuclidean
          (biasStepLM ⟨m, hm⟩ i ∘ₗ
            (resnetWeightsEquiv nIn w d).symm.toLinearMap)).comp contDiff_snd)
      exact ih.add (((contDiff_multidimAct hσ).comp hpre).const_smul h)

/-- If `σ : ℝ → ℝ` is `ContDiff ℝ k`, then `(y, θ) ↦ resnetFeature σ h y θ` is `ContDiff ℝ k`. -/
theorem contDiff_resnetFeature {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (h : ℝ) {nIn w d : ℕ} :
    ContDiff ℝ k
      (fun z : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
        resnetFeature σ h z.1 z.2) :=
  (PiLp.contDiff_toLp (p := 2)).comp (contDiff_resnetStateUpTo hσ h nIn w d d le_rfl)

/-- If `σ : ℝ → ℝ` is `ContDiff ℝ k`, then `(y, θ) ↦ resnetAugFeature σ h y θ` is `ContDiff ℝ k`.
-/
theorem contDiff_resnetAugFeature {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (h : ℝ) {nIn w d : ℕ} :
    ContDiff ℝ k
      (fun z : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
        resnetAugFeature σ h z.1 z.2) := by
  refine (contDiff_piLp 2).mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hc : (fun z : EuclideanSpace ℝ (Fin nIn) ×
          EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
        resnetAugFeature σ h z.1 z.2 (Fin.last w)) = fun _ ↦ (1 : ℝ) := by
      ext z; exact resnetAugFeature_last σ h z.1 z.2
    rw [hc]; exact contDiff_const
  · have hj : (fun z : EuclideanSpace ℝ (Fin nIn) ×
          EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
        resnetAugFeature σ h z.1 z.2 j.castSucc) =
      ((fun f : EuclideanSpace ℝ (Fin w) ↦ f j) ∘
        fun z : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
          resnetFeature σ h z.1 z.2) := by ext z; exact resnetAugFeature_castSucc σ h z.1 z.2 j
    rw [hj]; exact (contDiff_piLp_apply (p := 2) (i := j)).comp (contDiff_resnetFeature hσ h)

/-- Joint `ContDiff ℝ k` smoothness of `(y, θ) ↦ resnetFeatureWeightOnly σ h y θ`. -/
theorem contDiff_resnetFeatureWeightOnly {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (h : ℝ) {nIn w d : ℕ} :
    ContDiff ℝ k
      (fun z : EuclideanSpace ℝ (Fin nIn) ×
          EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d)) ↦
        resnetFeatureWeightOnly σ h z.1 z.2) := by
  have hemb := contDiff_linear_from_finEuclidean (k := k) (resnetWeightOnlyEmbed nIn w d)
  have hmap : ContDiff ℝ k (fun z : EuclideanSpace ℝ (Fin nIn) ×
      EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d)) ↦
    (z.1, resnetWeightOnlyEmbed nIn w d z.2)) := contDiff_fst.prodMk (hemb.comp contDiff_snd)
  simpa only [Function.comp_def, resnetFeatureWeightOnly_def] using
    (contDiff_resnetFeature hσ h).comp hmap

/-- Joint `ContDiff ℝ k` smoothness of `(y, θ) ↦ resnetAugFeatureWeightOnly σ h y θ`. -/
theorem contDiff_resnetAugFeatureWeightOnly {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (h : ℝ) {nIn w d : ℕ} :
    ContDiff ℝ k
      (fun z : EuclideanSpace ℝ (Fin nIn) ×
          EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d)) ↦
        resnetAugFeatureWeightOnly σ h z.1 z.2) := by
  have hemb := contDiff_linear_from_finEuclidean (k := k) (resnetWeightOnlyEmbed nIn w d)
  have hmap : ContDiff ℝ k (fun z : EuclideanSpace ℝ (Fin nIn) ×
      EuclideanSpace ℝ (Fin (resnetWeightOnlyDim nIn w d)) ↦
    (z.1, resnetWeightOnlyEmbed nIn w d z.2)) := contDiff_fst.prodMk (hemb.comp contDiff_snd)
  simpa only [Function.comp_def, resnetAugFeatureWeightOnly_def] using
    (contDiff_resnetAugFeature hσ h).comp hmap

private lemma ne_zero_of_one_le_withTop {k : WithTop ℕ∞} (hk : 1 ≤ k) : k ≠ 0 := by
  rintro rfl; exact not_le_of_gt zero_lt_one hk

/-- For any `C^1` activation (`1 ≤ k`), `θ ↦ resnetFeature σ h y θ` is Fréchet differentiable
everywhere for every input `y`. -/
theorem differentiable_resnetFeature_theta {k : WithTop ℕ∞} (hk : 1 ≤ k) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (h : ℝ) {nIn w d : ℕ} (y : EuclideanSpace ℝ (Fin nIn)) :
    Differentiable ℝ (resnetFeature (w := w) (d := d) σ h y) :=
  ((contDiff_resnetFeature hσ h).comp (contDiff_const.prodMk contDiff_id)).differentiable
    (ne_zero_of_one_le_withTop hk)

/-- For any `C^1` activation (`1 ≤ k`), `θ ↦ resnetAugFeature σ h y θ` is Fréchet differentiable
everywhere for every input `y`. -/
theorem differentiable_resnetAugFeature_theta {k : WithTop ℕ∞} (hk : 1 ≤ k) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (h : ℝ) {nIn w d : ℕ} (y : EuclideanSpace ℝ (Fin nIn)) :
    Differentiable ℝ (resnetAugFeature (w := w) (d := d) σ h y) :=
  ((contDiff_resnetAugFeature hσ h).comp (contDiff_const.prodMk contDiff_id)).differentiable
    (ne_zero_of_one_le_withTop hk)

/-- For any `C^1` activation (`1 ≤ k`), `(y, θ) ↦ fderiv ℝ (resnetFeature σ h y) θ` is continuous.
-/
theorem continuous_fderiv_resnetFeature_theta {k : WithTop ℕ∞} (hk : 1 ≤ k) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (h : ℝ) {nIn w d : ℕ} :
    Continuous
      (fun z : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
        fderiv ℝ (resnetFeature (w := w) (d := d) σ h z.1) z.2) := by
  have hne := ne_zero_of_one_le_withTop hk
  have hjoint := contDiff_resnetFeature hσ h (nIn := nIn) (w := w) (d := d)
  have hfderiv : Continuous
      (fun z : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin nIn) ×
            EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
          resnetFeature σ h p.1 p.2) z).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nIn))
            (EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d))))) :=
    (ContinuousLinearMap.compL ℝ
      (EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)))
      (EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)))
      (EuclideanSpace ℝ (Fin w)) |>.flip
        (ContinuousLinearMap.inr ℝ _ _)).continuous.comp (hjoint.continuous_fderiv hne)
  refine hfderiv.congr fun z ↦ ?_
  have hd := (hjoint.differentiable hne z).hasFDerivAt
  have hinr : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦ (z.1, θ))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin nIn))
        (EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)))) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  exact (hd.comp z.2 hinr).fderiv.symm

/-- Unconditional real-analytic (`ContDiff ℝ ⊤`, hence `C^∞` smooth) joint regularity of
`Real.tanh`-activated ResNets. -/
theorem contDiff_resnetFeature_tanh (h : ℝ) {nIn w d : ℕ} :
    ContDiff ℝ ⊤
      (fun z : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
        resnetFeature Real.tanh h z.1 z.2) :=
  contDiff_resnetFeature contDiff_tanh h

/-- Unconditional real-analytic (`ContDiff ℝ ⊤`, hence `C^∞` smooth) joint regularity of
bias-augmented `Real.tanh`-ResNets. -/
theorem contDiff_resnetAugFeature_tanh (h : ℝ) {nIn w d : ℕ} :
    ContDiff ℝ ⊤
      (fun z : EuclideanSpace ℝ (Fin nIn) × EuclideanSpace ℝ (Fin (resnetWeightDim nIn w d)) ↦
        resnetAugFeature Real.tanh h z.1 z.2) :=
  contDiff_resnetAugFeature contDiff_tanh h

/-- Unconditional Fréchet differentiability of `θ ↦ resnetFeature Real.tanh h y θ`. -/
theorem differentiable_resnetFeature_tanh (h : ℝ) {nIn w d : ℕ}
    (y : EuclideanSpace ℝ (Fin nIn)) :
    Differentiable ℝ (resnetFeature (w := w) (d := d) Real.tanh h y) :=
  differentiable_resnetFeature_theta le_top contDiff_tanh h y

/-- Unconditional Fréchet differentiability of `θ ↦ resnetAugFeature Real.tanh h y θ`. -/
theorem differentiable_resnetAugFeature_tanh (h : ℝ) {nIn w d : ℕ}
    (y : EuclideanSpace ℝ (Fin nIn)) :
    Differentiable ℝ (resnetAugFeature (w := w) (d := d) Real.tanh h y) :=
  differentiable_resnetAugFeature_theta le_top contDiff_tanh h y

end ResNetForwardAndSmoothness

/-! ### 3. Concrete `Fin 2` `Real.tanh`-ResNet Witness -/

section ResNetWitness

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have hexp : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  exact div_pos (by linarith) (Real.cosh_pos x)

/-- Concrete `[Nontrivial]` `Fin 2` `Real.tanh`-ResNet witness (`nIn = 2`, `w = 2`, `d = 1`):
exhibits weights `θ` and distinct inputs `y₁ ≠ y₂` where `resnetFeature Real.tanh 1 · θ`
separates `y₁` from `y₂` and the residual skip step `h = 1` strictly differs from `h = 0`. -/
theorem exists_resnetFeature_tanh_fin_two_witness :
    ∃ (θ : EuclideanSpace ℝ (Fin (resnetWeightDim 2 2 1)))
      (y₁ y₂ : EuclideanSpace ℝ (Fin 2)),
      y₁ ≠ y₂ ∧ resnetFeature Real.tanh 1 y₁ θ ≠ resnetFeature Real.tanh 1 y₂ θ ∧
        resnetFeature Real.tanh 1 y₁ θ ≠ resnetFeature Real.tanh 0 y₁ θ := by
  let p : ResNetWeights 2 2 1 := ⟨1, 0, fun _ ↦ 1, fun _ ↦ 0⟩
  let θ := resnetWeightsEquiv 2 2 1 p
  let y₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y₂ : EuclideanSpace ℝ (Fin 2) := 0
  have ht1 : 0 < Real.tanh 1 := tanh_pos_of_pos one_pos
  have htt : 0 < Real.tanh (Real.tanh 1) := tanh_pos_of_pos ht1
  have heval1 : resnetFeature Real.tanh 1 y₁ θ 0 = Real.tanh 1 + Real.tanh (Real.tanh 1) := by
    change resnetLayer Real.tanh 1 ((resnetWeightsEquiv 2 2 1).symm θ) y₁.ofLp (Fin.last 1) 0 = _
    rw [resnetWeightsEquiv_symm_apply_eq]
    have hlast : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
    have hc0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    rw [hlast, resnetLayer_succ, hc0, resnetLayer_zero]; simp [p, y₁, Matrix.one_mulVec]
  refine ⟨θ, y₁, y₂, ?_, ?_, ?_⟩
  · intro hy
    have h0 : y₁ 0 = y₂ 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hy
    norm_num [y₁, y₂] at h0
  · intro hfeat
    have h0 : resnetFeature Real.tanh 1 y₁ θ 0 = resnetFeature Real.tanh 1 y₂ θ 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hfeat
    have heval2 : resnetFeature Real.tanh 1 y₂ θ 0 = 0 := by
      change resnetLayer Real.tanh 1 ((resnetWeightsEquiv 2 2 1).symm θ) y₂.ofLp (Fin.last 1) 0 = _
      rw [resnetWeightsEquiv_symm_apply_eq]
      have hlast : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
      have hc0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      rw [hlast, resnetLayer_succ, hc0, resnetLayer_zero]
      have hu0 : multidimAct Real.tanh ((0 : Fin 2 → ℝ)) = 0 := by ext i; simp
      simp [p, y₂, hu0]
    linarith
  · intro hstep
    have h0 : resnetFeature Real.tanh 1 y₁ θ 0 = resnetFeature Real.tanh 0 y₁ θ 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hstep
    have heval0 : resnetFeature Real.tanh 0 y₁ θ 0 = Real.tanh 1 := by
      rw [resnetFeature_zero_step, resnetWeightsEquiv_symm_apply_eq]
      change multidimAct Real.tanh (p.weightIn *ᵥ y₁.ofLp + p.biasIn) 0 = _
      simp [p, y₁, Matrix.one_mulVec]
    linarith

end ResNetWitness

end Papers.arxiv_2109_14002
