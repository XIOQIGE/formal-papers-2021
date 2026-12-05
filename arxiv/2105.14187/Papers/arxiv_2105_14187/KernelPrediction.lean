module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mirasierra, Martina Mammarella,
   Fabrizio Dabbene, Teodoro Alamo, "Prediction error quantification through probabilistic
   scaling -- EXTENDED VERSION", arXiv:2105.14187, https://arxiv.org/abs/2105.14187. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2105_14187.FiniteFamilies

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Kernel Central Prediction and Parzen Uncertainty Quantification

This module formalizes Section 5 (`Kernel Central Prediction and Uncertainty Quantification`) of
Mirasierra, Mammarella, Dabbene, and Alamo (`arXiv:2105.14187`):

1. **Weighted ridge regression objective (`Section 5`, lines 433–434)**:
   For training samples $\{(x_i, y_i)\}_{i=1}^M$, feature map
   $\varphi : E \to \mathbb{R}^{n_\theta}$, positive-definite regularizer $\Sigma_\theta \succ 0$
   (e.g., $\Sigma_\theta = \tau I$ with $\tau > 0$), and weights $\Gamma(x, x_i) \ge 0$,
   $$J(\theta; x) = \theta^\top \Sigma_\theta \theta +
   \sum_{i=1}^M (y_i - \theta^\top \varphi(x_i))^2 \Gamma(x, x_i).$$
2. **Primal normal equations, strict convexity, and unique minimizer (`Section 5`, lines 436–441)**:
   $A(x) = \Sigma_\theta + \sum_{i=1}^M \Gamma(x, x_i)\varphi(x_i)\varphi(x_i)^\top \succ 0$,
   $J(\cdot; x)$ is strictly convex on $\mathbb{R}^{n_\theta}$, and $\theta_c(x) =
   A(x)^{-1}\sum_{i=1}^M \Gamma(x, x_i) y_i \varphi(x_i)$ satisfies
   $J(\theta; x) - J(\theta_c(x); x) = (\theta - \theta_c(x))^\top A(x) (\theta - \theta_c(x))$
   and uniquely minimizes $J(\cdot; x)$.
3. **Dual kernel formulation, measurability, and primal–dual equivalence (`Section 5`, line 443)**:
   With $k(x_a, x_b) = \varphi(x_a)^\top \Sigma_\theta^{-1} \varphi(x_b)$, $K_{ij} = k(x_i, x_j)$,
   and $W(x) = \mathrm{diag}(\Gamma(x, x_1), \dots, \Gamma(x, x_M))$, $I_M + W(x) K$ is invertible,
   $\alpha(x) = (I_M + W(x) K)^{-1} W(x) y$ recovers $T(x) = \sum_i \alpha_i(x) k(x, x_i)$ and
   $\hat{y}_i(x) = \sum_j \alpha_j(x) k(x_i, x_j)$, and Borel measurability of $k(\cdot, x_i)$ and
   $\Gamma(\cdot, x_i)$ yields Borel measurability of $\alpha$, $T$, $\hat{y}_i$, and
   $\hat{\sigma}$.
4. **Parzen conditional variance estimator (`\eqref{equ:Parzen}` and `\eqref{eq:Parzen:Kernel}`)**:
   $\hat{\sigma}^2(x) = \frac{\sum_{i=1}^M (y_i - \hat{y}_i(x))^2 \Gamma(x, x_i)}
   {\sum_{i=1}^M \Gamma(x, x_i)}$, $\hat{\sigma}(x) = \sqrt{\hat{\sigma}^2(x)}$, positivity under
   non-interpolation, and integration with `Theorem 1` (`theorem_families`).

## Main declarations & source correspondence (`main.tex`, Section 5)

- Ridge objective, $\Sigma_\theta = \tau I$, & exponential weights (lines 433–434):
  `weightedRidgeLoss`, `weightedRidgeLoss_def`, `posDef_smul_one_of_pos`, `exponentialKernelWeight`,
  `exponentialKernelWeight_def`, `exponentialKernelWeight_pos`,
  `exponentialKernelWeight_antitone_norm`, `measurable_exponentialKernelWeight`.
- Primal system, strict convexity, & unique minimizer (lines 436–441): `primalSystemMatrix`,
  `primalSystemMatrix_def`, `primalSystemRhs`, `primalSystemRhs_def`,
  `primalSystemMatrix_posDef`, `primalCentralWeights`, `primalCentralWeights_def`,
  `primalCentralPredictor`, `primalCentralPredictor_def`,
  `primalSystemMatrix_mulVec_primalCentralWeights`, `weightedRidgeLoss_sub_min_eq`,
  `strictConvexOn_weightedRidgeLoss`, `primalCentralWeights_isMin`, `primalCentralWeights_unique`.
- Dual kernel formulation, measurability, & primal–dual equivalence (line 443): `gramMatrix`,
  `gramMatrix_def`, `weightDiag`, `weightDiag_def`, `dualKernelSystemMatrix`,
  `dualKernelSystemMatrix_def`, `isUnit_dualKernelSystemMatrix`, `dualKernelAlpha`,
  `dualKernelAlpha_def`, `kernelCentralPredictor`, `kernelCentralPredictor_def`,
  `kernelLocalPrediction`, `kernelLocalPrediction_def`, `measurable_dualKernelAlpha`,
  `measurable_kernelCentralPredictor`, `measurable_kernelLocalPrediction`,
  `primalCentralPredictor_eq_kernelCentralPredictor`,
  `primalLocalPrediction_eq_kernelLocalPrediction`.
- Parzen estimator & kernel finite-family guarantees (`\eqref{equ:Parzen}`,
  `\eqref{eq:Parzen:Kernel}`, lines 326, 446–447): `parzenVarianceEst`, `parzenVarianceEst_def`,
  `parzenScaleEst`, `parzenScaleEst_def`, `parzenVarianceEst_nonneg`, `parzenScaleEst_pos`,
  `measurable_parzenScaleEst`, `kernel_finite_family_guarantee`,
  `kernel_finite_family_guarantee_of_noninterp`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Matrix

namespace Papers.arxiv_2105_14187

/-! ### Weighted ridge objective and primal normal equations (`Section 5`, lines 433–441) -/

section PrimalRidge

private lemma finsupp_sum_eq_dotProduct_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ((Finsupp.equivFunOnFinite.symm v).sum fun i xi ↦
      (Finsupp.equivFunOnFinite.symm v).sum fun j xj ↦ star xi * A i j * xj) =
    dotProduct v (A.mulVec v) := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, star_trivial, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  ring

private lemma posSemidef_dotProduct_mulVec_nonneg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (v : Fin n → ℝ) :
    0 ≤ dotProduct v (A.mulVec v) := by
  have h := hA.2 (Finsupp.equivFunOnFinite.symm v)
  rwa [finsupp_sum_eq_dotProduct_mulVec] at h

private lemma posDef_dotProduct_mulVec_pos {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v (A.mulVec v) := by
  have hne : (Finsupp.equivFunOnFinite.symm v : Fin n →₀ ℝ) ≠ 0 := by
    intro h
    apply hv
    ext i
    simpa [Finsupp.equivFunOnFinite_symm_apply_apply] using DFunLike.congr_fun h i
  have h := hA.2 hne
  rwa [finsupp_sum_eq_dotProduct_mulVec] at h

/-- Weighted ridge regression objective
$J(\theta; x) = \theta^\top \Sigma_\theta \theta +
\sum_{i=1}^M (y_i - \theta^\top \varphi(x_i))^2 \Gamma(x, x_i)$ (`Section 5`, line 433). -/
def weightedRidgeLoss {E : Type*} {M nθ : ℕ}
    (regMat : Matrix (Fin nθ) (Fin nθ) ℝ) (φ : E → (Fin nθ → ℝ))
    (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ)
    (x : E) (θ : Fin nθ → ℝ) : ℝ :=
  dotProduct θ (regMat.mulVec θ) +
    ∑ i : Fin M, (yData i - dotProduct θ (φ (xData i))) ^ 2 * Γ x (xData i)

/-- Definitional unfolding of `weightedRidgeLoss`. -/
lemma weightedRidgeLoss_def {E : Type*} {M nθ : ℕ}
    (regMat : Matrix (Fin nθ) (Fin nθ) ℝ) (φ : E → (Fin nθ → ℝ))
    (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ)
    (x : E) (θ : Fin nθ → ℝ) :
    weightedRidgeLoss regMat φ Γ xData yData x θ =
      dotProduct θ (regMat.mulVec θ) +
        ∑ i : Fin M, (yData i - dotProduct θ (φ (xData i))) ^ 2 * Γ x (xData i) :=
  rfl

/-- Isotropic diagonal regularizer $\Sigma_\theta = \tau I_{n_\theta}$ with $\tau > 0$ is
symmetric positive definite (`Section 5`, line 434). -/
theorem posDef_smul_one_of_pos {nθ : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    (τ • (1 : Matrix (Fin nθ) (Fin nθ) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hτ

/-- Exponential distance weighting function $\Gamma(x, z) = \exp(-\lambda \|x - z\|)$
(`Section 5`, line 434). -/
noncomputable def exponentialKernelWeight {E : Type*} [SeminormedAddCommGroup E]
    (lam : ℝ) (x z : E) : ℝ :=
  Real.exp (-lam * ‖x - z‖)

/-- Definitional unfolding of `exponentialKernelWeight`. -/
lemma exponentialKernelWeight_def {E : Type*} [SeminormedAddCommGroup E]
    (lam : ℝ) (x z : E) :
    exponentialKernelWeight lam x z = Real.exp (-lam * ‖x - z‖) :=
  rfl

/-- Strict positivity of `exponentialKernelWeight` for all `lam`, `x`, `z`. -/
theorem exponentialKernelWeight_pos {E : Type*} [SeminormedAddCommGroup E]
    (lam : ℝ) (x z : E) :
    0 < exponentialKernelWeight lam x z :=
  Real.exp_pos _

/-- Antitonicity of `exponentialKernelWeight` in the distance `‖x - z‖` for `0 ≤ lam`. -/
theorem exponentialKernelWeight_antitone_norm {E : Type*} [SeminormedAddCommGroup E]
    {lam : ℝ} (hlam : 0 ≤ lam) {x₁ z₁ x₂ z₂ : E} (hnorm : ‖x₁ - z₁‖ ≤ ‖x₂ - z₂‖) :
    exponentialKernelWeight lam x₂ z₂ ≤ exponentialKernelWeight lam x₁ z₁ := by
  rw [exponentialKernelWeight_def, exponentialKernelWeight_def, Real.exp_le_exp, neg_mul, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hnorm hlam)

/-- Borel measurability of `x ↦ exponentialKernelWeight lam x z` on any seminormed additive
commutative group with `OpensMeasurableSpace`. -/
theorem measurable_exponentialKernelWeight {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (lam : ℝ) (z : E) :
    Measurable (fun x : E ↦ exponentialKernelWeight lam x z) :=
  (Real.continuous_exp.comp
    ((continuous_id.sub continuous_const).norm.const_mul (-lam))).measurable

/-- Primal normal-equation matrix
$A(x) = \Sigma_\theta + \sum_{i=1}^M \Gamma(x, x_i)\varphi(x_i)\varphi(x_i)^\top$. -/
def primalSystemMatrix {E : Type*} {M nθ : ℕ}
    (regMat : Matrix (Fin nθ) (Fin nθ) ℝ) (φ : E → (Fin nθ → ℝ))
    (Γ : E → E → ℝ) (xData : Fin M → E) (x : E) :
    Matrix (Fin nθ) (Fin nθ) ℝ :=
  regMat + ∑ i : Fin M, Γ x (xData i) • Matrix.vecMulVec (φ (xData i)) (φ (xData i))

/-- Definitional unfolding of `primalSystemMatrix`. -/
lemma primalSystemMatrix_def {E : Type*} {M nθ : ℕ}
    (regMat : Matrix (Fin nθ) (Fin nθ) ℝ) (φ : E → (Fin nθ → ℝ))
    (Γ : E → E → ℝ) (xData : Fin M → E) (x : E) :
    primalSystemMatrix regMat φ Γ xData x =
      regMat + ∑ i : Fin M, Γ x (xData i) • Matrix.vecMulVec (φ (xData i)) (φ (xData i)) :=
  rfl

/-- Primal normal-equation right-hand side
$b(x) = \sum_{i=1}^M \Gamma(x, x_i) y_i \varphi(x_i)$. -/
def primalSystemRhs {E : Type*} {M nθ : ℕ}
    (φ : E → (Fin nθ → ℝ)) (Γ : E → E → ℝ)
    (xData : Fin M → E) (yData : Fin M → ℝ) (x : E) :
    Fin nθ → ℝ :=
  ∑ i : Fin M, (Γ x (xData i) * yData i) • φ (xData i)

/-- Definitional unfolding of `primalSystemRhs`. -/
lemma primalSystemRhs_def {E : Type*} {M nθ : ℕ}
    (φ : E → (Fin nθ → ℝ)) (Γ : E → E → ℝ)
    (xData : Fin M → E) (yData : Fin M → ℝ) (x : E) :
    primalSystemRhs φ Γ xData yData x =
      ∑ i : Fin M, (Γ x (xData i) * yData i) • φ (xData i) :=
  rfl

/-- Rank-one outer product `w • Matrix.vecMulVec u u` is positive semidefinite for `0 ≤ w`. -/
private lemma posSemidef_smul_vecMulVec_self {n : ℕ} {w : ℝ} (hw : 0 ≤ w) (u : Fin n → ℝ) :
    (w • Matrix.vecMulVec u u).PosSemidef := by
  refine ⟨by ext a b; simp [Matrix.vecMulVec_apply, mul_comm], fun v ↦ ?_⟩
  rw [Finsupp.sum_fintype _ _ (by simp)]
  have hdot :
      (∑ i : Fin n, v.sum fun j xj ↦ star (v i) * (w • Matrix.vecMulVec u u) i j * xj) =
      w * (∑ i : Fin n, v i * u i) ^ 2 := by
    simp only [star_trivial, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, sq]
    have hinner : ∀ i : Fin n,
        (v.sum fun j xj ↦ v i * (w * (u i * u j)) * xj) =
          w * (v i * u i) * ∑ j : Fin n, v j * u j := fun i ↦ by
      rw [Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  rw [hdot]
  exact mul_nonneg hw (sq_nonneg _)

/-- When `regMat.PosDef` and `∀ i, 0 ≤ Γ x (xData i)`, the primal normal-equation matrix
`primalSystemMatrix regMat φ Γ xData x` is symmetric positive definite. -/
theorem primalSystemMatrix_posDef {E : Type*} {M nθ : ℕ}
    {regMat : Matrix (Fin nθ) (Fin nθ) ℝ} (hReg : regMat.PosDef)
    (φ : E → (Fin nθ → ℝ)) {Γ : E → E → ℝ} (xData : Fin M → E) (x : E)
    (hΓ : ∀ i : Fin M, 0 ≤ Γ x (xData i)) :
    (primalSystemMatrix regMat φ Γ xData x).PosDef := by
  rw [primalSystemMatrix]
  exact hReg.add_posSemidef
    (posSemidef_sum Finset.univ fun i _ ↦ posSemidef_smul_vecMulVec_self (hΓ i) (φ (xData i)))

/-- Primal central weight vector $\theta_c(x) = A(x)^{-1} b(x)$ (`Section 5`, line 436). -/
noncomputable def primalCentralWeights {E : Type*} {M nθ : ℕ}
    (regMat : Matrix (Fin nθ) (Fin nθ) ℝ) (φ : E → (Fin nθ → ℝ))
    (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ) (x : E) : Fin nθ → ℝ :=
  (primalSystemMatrix regMat φ Γ xData x)⁻¹.mulVec (primalSystemRhs φ Γ xData yData x)

/-- Definitional unfolding of `primalCentralWeights`. -/
lemma primalCentralWeights_def {E : Type*} {M nθ : ℕ}
    (regMat : Matrix (Fin nθ) (Fin nθ) ℝ) (φ : E → (Fin nθ → ℝ))
    (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ) (x : E) :
    primalCentralWeights regMat φ Γ xData yData x =
      (primalSystemMatrix regMat φ Γ xData x)⁻¹.mulVec (primalSystemRhs φ Γ xData yData x) :=
  rfl

/-- Primal central predictor $T(x) = \theta_c(x)^\top \varphi(x)$ (`Section 5`, line 436). -/
noncomputable def primalCentralPredictor {E : Type*} {M nθ : ℕ}
    (regMat : Matrix (Fin nθ) (Fin nθ) ℝ) (φ : E → (Fin nθ → ℝ))
    (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ) (x : E) : ℝ :=
  dotProduct (primalCentralWeights regMat φ Γ xData yData x) (φ x)

/-- Definitional unfolding of `primalCentralPredictor`. -/
lemma primalCentralPredictor_def {E : Type*} {M nθ : ℕ}
    (regMat : Matrix (Fin nθ) (Fin nθ) ℝ) (φ : E → (Fin nθ → ℝ))
    (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ) (x : E) :
    primalCentralPredictor regMat φ Γ xData yData x =
      dotProduct (primalCentralWeights regMat φ Γ xData yData x) (φ x) :=
  rfl

/-- Under `regMat.PosDef` and `∀ i, 0 ≤ Γ x (xData i)`, `primalCentralWeights` solves the normal
equation `primalSystemMatrix ... *ᵥ primalCentralWeights ... = primalSystemRhs ...`. -/
theorem primalSystemMatrix_mulVec_primalCentralWeights {E : Type*} {M nθ : ℕ}
    {regMat : Matrix (Fin nθ) (Fin nθ) ℝ} (hReg : regMat.PosDef)
    (φ : E → (Fin nθ → ℝ)) {Γ : E → E → ℝ} (xData : Fin M → E) (yData : Fin M → ℝ) (x : E)
    (hΓ : ∀ i : Fin M, 0 ≤ Γ x (xData i)) :
    (primalSystemMatrix regMat φ Γ xData x).mulVec (primalCentralWeights regMat φ Γ xData yData x) =
      primalSystemRhs φ Γ xData yData x := by
  have hunit : IsUnit (primalSystemMatrix regMat φ Γ xData x).det :=
    isUnit_iff_ne_zero.mpr (primalSystemMatrix_posDef hReg φ xData x hΓ).det_pos.ne'
  rw [primalCentralWeights, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

private lemma dotProduct_primalSystemMatrix_self {E : Type*} {M nθ : ℕ}
    (regMat : Matrix (Fin nθ) (Fin nθ) ℝ) (φ : E → (Fin nθ → ℝ))
    (Γ : E → E → ℝ) (xData : Fin M → E) (x : E) (θ : Fin nθ → ℝ) :
    dotProduct θ ((primalSystemMatrix regMat φ Γ xData x).mulVec θ) =
      dotProduct θ (regMat.mulVec θ) +
        ∑ i : Fin M, (dotProduct θ (φ (xData i))) ^ 2 * Γ x (xData i) := by
  rw [primalSystemMatrix, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.vecMulVec_mulVec, dotProduct_smul]
  simp only [op_smul_eq_smul, smul_eq_mul, dotProduct_comm (φ (xData i)) θ]
  ring

private lemma dotProduct_primalSystemRhs {E : Type*} {M nθ : ℕ}
    (φ : E → (Fin nθ → ℝ)) (Γ : E → E → ℝ)
    (xData : Fin M → E) (yData : Fin M → ℝ) (x : E) (θ : Fin nθ → ℝ) :
    dotProduct θ (primalSystemRhs φ Γ xData yData x) =
      ∑ i : Fin M, yData i * dotProduct θ (φ (xData i)) * Γ x (xData i) := by
  rw [primalSystemRhs, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, smul_eq_mul]; ring

private lemma weightedRidgeLoss_expand {E : Type*} {M nθ : ℕ}
    (regMat : Matrix (Fin nθ) (Fin nθ) ℝ) (φ : E → (Fin nθ → ℝ))
    (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ)
    (x : E) (θ : Fin nθ → ℝ) :
    weightedRidgeLoss regMat φ Γ xData yData x θ =
      dotProduct θ ((primalSystemMatrix regMat φ Γ xData x).mulVec θ) -
        2 * dotProduct θ (primalSystemRhs φ Γ xData yData x) +
        ∑ i : Fin M, yData i ^ 2 * Γ x (xData i) := by
  rw [weightedRidgeLoss_def, dotProduct_primalSystemMatrix_self, dotProduct_primalSystemRhs]
  have hsum :
      ∑ i : Fin M, (yData i - dotProduct θ (φ (xData i))) ^ 2 * Γ x (xData i) =
        (∑ i : Fin M, (dotProduct θ (φ (xData i))) ^ 2 * Γ x (xData i)) -
          2 * (∑ i : Fin M, yData i * dotProduct θ (φ (xData i)) * Γ x (xData i)) +
          ∑ i : Fin M, yData i ^ 2 * Γ x (xData i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

/-- **Exact quadratic expansion around any normal-equation solution (`Section 5`, line 441)**:
if `primalSystemMatrix ... *ᵥ θc = primalSystemRhs ...` and `regMat.IsSymm`, then
`weightedRidgeLoss ... x θ - weightedRidgeLoss ... x θc =
  dotProduct (θ - θc) ((primalSystemMatrix ...).mulVec (θ - θc))`. -/
theorem weightedRidgeLoss_sub_min_eq {E : Type*} {M nθ : ℕ}
    {regMat : Matrix (Fin nθ) (Fin nθ) ℝ} (hReg_symm : regMat.IsSymm)
    (φ : E → (Fin nθ → ℝ)) (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ)
    (x : E) {θc : Fin nθ → ℝ}
    (hnormal : (primalSystemMatrix regMat φ Γ xData x).mulVec θc =
      primalSystemRhs φ Γ xData yData x)
    (θ : Fin nθ → ℝ) :
    weightedRidgeLoss regMat φ Γ xData yData x θ - weightedRidgeLoss regMat φ Γ xData yData x θc =
      dotProduct (θ - θc) ((primalSystemMatrix regMat φ Γ xData x).mulVec (θ - θc)) := by
  set A := primalSystemMatrix regMat φ Γ xData x
  have hA_symm : A.IsSymm := by
    ext a b
    simp [A, primalSystemMatrix, hReg_symm.apply a b, Matrix.sum_apply, Matrix.vecMulVec_apply,
      mul_comm]
  have hsymm_dot : dotProduct θc (A.mulVec θ) = dotProduct θ (A.mulVec θc) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hA_symm.eq]
  have hquad :
      dotProduct (θ - θc) (A.mulVec (θ - θc)) =
        dotProduct θ (A.mulVec θ) - 2 * dotProduct θ (A.mulVec θc) +
          dotProduct θc (A.mulVec θc) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm_dot]
    ring
  rw [weightedRidgeLoss_expand, weightedRidgeLoss_expand]
  change dotProduct θ (A.mulVec θ) - 2 * dotProduct θ (primalSystemRhs φ Γ xData yData x) +
      (∑ i : Fin M, yData i ^ 2 * Γ x (xData i)) -
    (dotProduct θc (A.mulVec θc) - 2 * dotProduct θc (primalSystemRhs φ Γ xData yData x) +
      ∑ i : Fin M, yData i ^ 2 * Γ x (xData i)) =
    dotProduct (θ - θc) (A.mulVec (θ - θc))
  rw [← hnormal, hquad]
  ring

/-- **Strict convexity of the weighted ridge objective (`Section 5`, line 441)**: whenever
`regMat.PosDef` and `∀ i, 0 ≤ Γ x (xData i)`, `weightedRidgeLoss regMat φ Γ xData yData x` is
strictly convex on `Set.univ`. -/
theorem strictConvexOn_weightedRidgeLoss {E : Type*} {M nθ : ℕ}
    {regMat : Matrix (Fin nθ) (Fin nθ) ℝ} (hReg : regMat.PosDef)
    (φ : E → (Fin nθ → ℝ)) {Γ : E → E → ℝ} (xData : Fin M → E) (yData : Fin M → ℝ) (x : E)
    (hΓ : ∀ i : Fin M, 0 ≤ Γ x (xData i)) :
    StrictConvexOn ℝ Set.univ (weightedRidgeLoss regMat φ Γ xData yData x) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hA : (primalSystemMatrix regMat φ Γ xData x).PosDef :=
    primalSystemMatrix_posDef hReg φ xData x hΓ
  set A := primalSystemMatrix regMat φ Γ xData x
  set rhs := primalSystemRhs φ Γ xData yData x
  set C := ∑ i : Fin M, yData i ^ 2 * Γ x (xData i)
  have hsymm : dotProduct θ₂ (A.mulVec θ₁) = dotProduct θ₁ (A.mulVec θ₂) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      hA.isHermitian.isSymm.eq]
  have hid :
      a * weightedRidgeLoss regMat φ Γ xData yData x θ₁ +
        b * weightedRidgeLoss regMat φ Γ xData yData x θ₂ -
        weightedRidgeLoss regMat φ Γ xData yData x (a • θ₁ + b • θ₂) =
      a * b * dotProduct (θ₁ - θ₂) (A.mulVec (θ₁ - θ₂)) := by
    rw [weightedRidgeLoss_expand, weightedRidgeLoss_expand, weightedRidgeLoss_expand]
    change a * (dotProduct θ₁ (A.mulVec θ₁) - 2 * dotProduct θ₁ rhs + C) +
      b * (dotProduct θ₂ (A.mulVec θ₂) - 2 * dotProduct θ₂ rhs + C) -
      (dotProduct (a • θ₁ + b • θ₂) (A.mulVec (a • θ₁ + b • θ₂)) -
        2 * dotProduct (a • θ₁ + b • θ₂) rhs + C) =
      a * b * dotProduct (θ₁ - θ₂) (A.mulVec (θ₁ - θ₂))
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul,
      add_dotProduct, smul_dotProduct, smul_dotProduct,
      Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm]
    simp only [smul_eq_mul]
    have ha1 : 1 - a = b := by linarith
    have hb1 : 1 - b = a := by linarith
    calc _ = (a + b - 1) * C + a * (1 - a) * dotProduct θ₁ (A.mulVec θ₁) -
          2 * a * b * dotProduct θ₁ (A.mulVec θ₂) +
          b * (1 - b) * dotProduct θ₂ (A.mulVec θ₂) := by ring
      _ = a * b * (dotProduct θ₁ (A.mulVec θ₁) - dotProduct θ₁ (A.mulVec θ₂) -
            (dotProduct θ₁ (A.mulVec θ₂) - dotProduct θ₂ (A.mulVec θ₂))) := by
          rw [hab, ha1, hb1]; ring
  have hpos : 0 < a * b * dotProduct (θ₁ - θ₂) (A.mulVec (θ₁ - θ₂)) :=
    mul_pos (mul_pos ha hb) (posDef_dotProduct_mulVec_pos hA (sub_ne_zero.mpr hne))
  simp only [smul_eq_mul]
  linarith

/-- **Global optimality (`Section 5`, line 436)**: `primalCentralWeights` is a global minimizer
of `weightedRidgeLoss regMat φ Γ xData yData x` over all `θ : Fin nθ → ℝ`. -/
theorem primalCentralWeights_isMin {E : Type*} {M nθ : ℕ}
    {regMat : Matrix (Fin nθ) (Fin nθ) ℝ} (hReg : regMat.PosDef)
    (φ : E → (Fin nθ → ℝ)) {Γ : E → E → ℝ} (xData : Fin M → E) (yData : Fin M → ℝ) (x : E)
    (hΓ : ∀ i : Fin M, 0 ≤ Γ x (xData i)) (θ : Fin nθ → ℝ) :
    weightedRidgeLoss regMat φ Γ xData yData x (primalCentralWeights regMat φ Γ xData yData x) ≤
      weightedRidgeLoss regMat φ Γ xData yData x θ := by
  have hA : (primalSystemMatrix regMat φ Γ xData x).PosDef :=
    primalSystemMatrix_posDef hReg φ xData x hΓ
  have hnormal := primalSystemMatrix_mulVec_primalCentralWeights hReg φ xData yData x hΓ
  have hexp := weightedRidgeLoss_sub_min_eq hReg.isHermitian.isSymm φ Γ xData yData x hnormal θ
  have hnonneg : 0 ≤ dotProduct (θ - primalCentralWeights regMat φ Γ xData yData x)
      ((primalSystemMatrix regMat φ Γ xData x).mulVec
        (θ - primalCentralWeights regMat φ Γ xData yData x)) :=
    posSemidef_dotProduct_mulVec_nonneg hA.posSemidef _
  linarith

/-- **Uniqueness of the global minimizer (`Section 5`, line 436)**: any `θ` achieving loss at most
`weightedRidgeLoss ... x (primalCentralWeights ...)` equals `primalCentralWeights ...`. -/
theorem primalCentralWeights_unique {E : Type*} {M nθ : ℕ}
    {regMat : Matrix (Fin nθ) (Fin nθ) ℝ} (hReg : regMat.PosDef)
    (φ : E → (Fin nθ → ℝ)) {Γ : E → E → ℝ} (xData : Fin M → E) (yData : Fin M → ℝ) (x : E)
    (hΓ : ∀ i : Fin M, 0 ≤ Γ x (xData i)) {θ : Fin nθ → ℝ}
    (hle : weightedRidgeLoss regMat φ Γ xData yData x θ ≤
      weightedRidgeLoss regMat φ Γ xData yData x (primalCentralWeights regMat φ Γ xData yData x)) :
    θ = primalCentralWeights regMat φ Γ xData yData x := by
  by_contra hne
  have hdiff : θ - primalCentralWeights regMat φ Γ xData yData x ≠ 0 := sub_ne_zero.mpr hne
  have hA : (primalSystemMatrix regMat φ Γ xData x).PosDef :=
    primalSystemMatrix_posDef hReg φ xData x hΓ
  have hnormal := primalSystemMatrix_mulVec_primalCentralWeights hReg φ xData yData x hΓ
  have hexp := weightedRidgeLoss_sub_min_eq hReg.isHermitian.isSymm φ Γ xData yData x hnormal θ
  have hpos : 0 < dotProduct (θ - primalCentralWeights regMat φ Γ xData yData x)
      ((primalSystemMatrix regMat φ Γ xData x).mulVec
        (θ - primalCentralWeights regMat φ Γ xData yData x)) :=
    posDef_dotProduct_mulVec_pos hA hdiff
  linarith

end PrimalRidge

/-! ### Dual kernel formulation and primal–dual equivalence (`Section 5`, line 443) -/

section DualKernel

/-- Kernel Gram matrix $K_{ij} = k(x_i, x_j)$ on training covariates `xData : Fin M → E`. -/
def gramMatrix {E : Type*} {M : ℕ} (k : E → E → ℝ) (xData : Fin M → E) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j : Fin M ↦ k (xData i) (xData j)

/-- Definitional unfolding of `gramMatrix`. -/
lemma gramMatrix_def {E : Type*} {M : ℕ} (k : E → E → ℝ) (xData : Fin M → E) :
    gramMatrix k xData = Matrix.of fun i j : Fin M ↦ k (xData i) (xData j) :=
  rfl

/-- Diagonal weighting matrix $W(x) = \mathrm{diag}(\Gamma(x, x_1), \dots, \Gamma(x, x_M))$. -/
def weightDiag {E : Type*} {M : ℕ} (Γ : E → E → ℝ) (xData : Fin M → E) (x : E) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i : Fin M ↦ Γ x (xData i)

/-- Definitional unfolding of `weightDiag`. -/
lemma weightDiag_def {E : Type*} {M : ℕ} (Γ : E → E → ℝ) (xData : Fin M → E) (x : E) :
    weightDiag Γ xData x = Matrix.diagonal fun i : Fin M ↦ Γ x (xData i) :=
  rfl

/-- Dual kernel linear system matrix $I_M + W(x) K$ (`Section 5`, line 443). -/
def dualKernelSystemMatrix {E : Type*} {M : ℕ}
    (k : E → E → ℝ) (Γ : E → E → ℝ) (xData : Fin M → E) (x : E) :
    Matrix (Fin M) (Fin M) ℝ :=
  1 + weightDiag Γ xData x * gramMatrix k xData

/-- Definitional unfolding of `dualKernelSystemMatrix`. -/
lemma dualKernelSystemMatrix_def {E : Type*} {M : ℕ}
    (k : E → E → ℝ) (Γ : E → E → ℝ) (xData : Fin M → E) (x : E) :
    dualKernelSystemMatrix k Γ xData x =
      1 + weightDiag Γ xData x * gramMatrix k xData :=
  rfl

/-- Whenever `gramMatrix k xData` is positive semidefinite and `∀ i, 0 ≤ Γ x (xData i)`, the dual
kernel system matrix `I_M + W(x) K` is invertible (`IsUnit`). -/
theorem isUnit_dualKernelSystemMatrix {E : Type*} {M : ℕ}
    {k : E → E → ℝ} {Γ : E → E → ℝ} {xData : Fin M → E} {x : E}
    (hK : (gramMatrix k xData).PosSemidef) (hΓ : ∀ i : Fin M, 0 ≤ Γ x (xData i)) :
    IsUnit (dualKernelSystemMatrix k Γ xData x) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hker : ∀ v : Fin M → ℝ, (dualKernelSystemMatrix k Γ xData x).mulVec v = 0 → v = 0 := by
    intro v hv
    set K := gramMatrix k xData
    set W := weightDiag Γ xData x
    have hv_eq : v = -W.mulVec (K.mulVec v) := by
      rw [dualKernelSystemMatrix, Matrix.add_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec] at hv
      exact eq_neg_of_add_eq_zero_left hv
    have hKv_nonneg : 0 ≤ dotProduct v (K.mulVec v) :=
      posSemidef_dotProduct_mulVec_nonneg hK v
    have hdot_neg :
        dotProduct v (K.mulVec v) = -∑ i : Fin M, Γ x (xData i) * (K.mulVec v i) ^ 2 := by
      calc dotProduct v (K.mulVec v) = dotProduct (-W.mulVec (K.mulVec v)) (K.mulVec v) := by
            nth_rw 1 [hv_eq]
        _ = -dotProduct (W.mulVec (K.mulVec v)) (K.mulVec v) := neg_dotProduct _ _
        _ = -∑ i : Fin M, Γ x (xData i) * (K.mulVec v i) ^ 2 := by
            congr 1
            simp only [dotProduct, W, weightDiag, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    have hsum_nonneg : 0 ≤ ∑ i : Fin M, Γ x (xData i) * (K.mulVec v i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΓ i) (sq_nonneg _)
    have hsum_zero : ∑ i : Fin M, Γ x (xData i) * (K.mulVec v i) ^ 2 = 0 := by linarith
    have hterm_zero : ∀ i : Fin M, Γ x (xData i) * (K.mulVec v i) = 0 := by
      intro i
      have hsq_zero : Γ x (xData i) * (K.mulVec v i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hΓ j) (sq_nonneg _)).mp
          hsum_zero i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hsq_zero with hΓi | hKvi
      · simp [hΓi]
      · simp [sq_eq_zero_iff.mp hKvi]
    have hWKv : W.mulVec (K.mulVec v) = 0 := by
      ext i
      simp [W, weightDiag, Matrix.mulVec_diagonal, hterm_zero i]
    rw [hv_eq, hWKv, neg_zero]
  intro v₁ v₂ h12
  have hsub : (dualKernelSystemMatrix k Γ xData x).mulVec (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, h12, sub_self]
  exact sub_eq_zero.mp (hker (v₁ - v₂) hsub)

/-- Dual kernel coefficient vector $\alpha(x) = (I_M + W(x) K)^{-1} W(x) y$. -/
noncomputable def dualKernelAlpha {E : Type*} {M : ℕ}
    (k : E → E → ℝ) (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ) (x : E) :
    Fin M → ℝ :=
  (dualKernelSystemMatrix k Γ xData x)⁻¹.mulVec (fun i : Fin M ↦ Γ x (xData i) * yData i)

/-- Definitional unfolding of `dualKernelAlpha`. -/
lemma dualKernelAlpha_def {E : Type*} {M : ℕ}
    (k : E → E → ℝ) (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ) (x : E) :
    dualKernelAlpha k Γ xData yData x =
      (dualKernelSystemMatrix k Γ xData x)⁻¹.mulVec (fun i : Fin M ↦ Γ x (xData i) * yData i) :=
  rfl

/-- Dual kernel central predictor $T(x) = \sum_{i=1}^M \alpha_i(x) k(x, x_i)$ (`Section 5`,
line 443). -/
noncomputable def kernelCentralPredictor {E : Type*} {M : ℕ}
    (k : E → E → ℝ) (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ) (x : E) : ℝ :=
  ∑ i : Fin M, dualKernelAlpha k Γ xData yData x i * k x (xData i)

/-- Definitional unfolding of `kernelCentralPredictor`. -/
lemma kernelCentralPredictor_def {E : Type*} {M : ℕ}
    (k : E → E → ℝ) (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ) (x : E) :
    kernelCentralPredictor k Γ xData yData x =
      ∑ i : Fin M, dualKernelAlpha k Γ xData yData x i * k x (xData i) :=
  rfl

/-- Dual kernel local prediction $\hat{y}_i(x) = \sum_{j=1}^M \alpha_j(x) k(x_i, x_j)$
(`Section 5`, line 439, 443). -/
noncomputable def kernelLocalPrediction {E : Type*} {M : ℕ}
    (k : E → E → ℝ) (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ)
    (x : E) (i : Fin M) : ℝ :=
  ∑ j : Fin M, dualKernelAlpha k Γ xData yData x j * k (xData i) (xData j)

/-- Definitional unfolding of `kernelLocalPrediction`. -/
lemma kernelLocalPrediction_def {E : Type*} {M : ℕ}
    (k : E → E → ℝ) (Γ : E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ)
    (x : E) (i : Fin M) :
    kernelLocalPrediction k Γ xData yData x i =
      ∑ j : Fin M, dualKernelAlpha k Γ xData yData x j * k (xData i) (xData j) :=
  rfl

private lemma measurable_matrix_det {E : Type*} [MeasurableSpace E] {n : ℕ}
    {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, Measurable (fun x : E ↦ A x i j)) :
    Measurable (fun x : E ↦ (A x).det) := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_fun_sum Finset.univ fun σ _ ↦
    (Finset.measurable_fun_prod Finset.univ fun i _ ↦ hA (σ i) i).const_mul _

private lemma measurable_matrix_adjugate {E : Type*} [MeasurableSpace E] {n : ℕ}
    {A : E → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, Measurable (fun x : E ↦ A x i j)) (i j : Fin n) :
    Measurable (fun x : E ↦ (A x).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  refine measurable_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact measurable_const
  · simp only [Matrix.updateRow_ne hr]
    exact hA r c

/-- Borel measurability of the dual kernel coefficient vector $\alpha_i(x)$ (`Section 5`, line 443)
from measurability of the localization weights $\Gamma(\cdot, x_j)$. -/
theorem measurable_dualKernelAlpha {E : Type*} [MeasurableSpace E] {M : ℕ}
    {k Γ : E → E → ℝ} {xData : Fin M → E} {yData : Fin M → ℝ}
    (hΓ : ∀ i : Fin M, Measurable (fun x : E ↦ Γ x (xData i))) (i : Fin M) :
    Measurable (fun x : E ↦ dualKernelAlpha k Γ xData yData x i) := by
  have hsys : ∀ r c : Fin M, Measurable (fun x : E ↦ dualKernelSystemMatrix k Γ xData x r c) := by
    intro r c
    have hentry :
        (fun x : E ↦ dualKernelSystemMatrix k Γ xData x r c) =
        fun x : E ↦ (1 : Matrix (Fin M) (Fin M) ℝ) r c + Γ x (xData r) * k (xData r) (xData c) := by
      ext x
      simp [dualKernelSystemMatrix, weightDiag, gramMatrix, Matrix.diagonal_mul]
    rw [hentry]
    exact measurable_const.add ((hΓ r).mul_const _)
  have hinv : ∀ r c : Fin M,
      Measurable (fun x : E ↦ (dualKernelSystemMatrix k Γ xData x)⁻¹ r c) := by
    intro r c
    have hentry :
        (fun x : E ↦ (dualKernelSystemMatrix k Γ xData x)⁻¹ r c) =
        fun x : E ↦ (dualKernelSystemMatrix k Γ xData x).det⁻¹ *
          (dualKernelSystemMatrix k Γ xData x).adjugate r c := by
      ext x
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
    rw [hentry]
    exact (measurable_matrix_det hsys).inv.mul (measurable_matrix_adjugate hsys r c)
  simp only [dualKernelAlpha, Matrix.mulVec, dotProduct]
  exact Finset.measurable_fun_sum Finset.univ fun j _ ↦
    (hinv i j).mul ((hΓ j).mul_const _)

/-- Borel measurability of the kernel central predictor $T(x)$ (`Section 5`, line 443) from
measurability of $k(\cdot, x_i)$ and $\Gamma(\cdot, x_i)$. -/
theorem measurable_kernelCentralPredictor {E : Type*} [MeasurableSpace E] {M : ℕ}
    {k Γ : E → E → ℝ} {xData : Fin M → E} {yData : Fin M → ℝ}
    (hk : ∀ i : Fin M, Measurable (fun x : E ↦ k x (xData i)))
    (hΓ : ∀ i : Fin M, Measurable (fun x : E ↦ Γ x (xData i))) :
    Measurable (kernelCentralPredictor k Γ xData yData) :=
  Finset.measurable_fun_sum Finset.univ fun i _ ↦ (measurable_dualKernelAlpha hΓ i).mul (hk i)

/-- Borel measurability of the kernel local prediction $\hat{y}_i(x)$ (`Section 5`, line 439, 443)
from measurability of the localization weights $\Gamma(\cdot, x_j)$. -/
theorem measurable_kernelLocalPrediction {E : Type*} [MeasurableSpace E] {M : ℕ}
    {k Γ : E → E → ℝ} {xData : Fin M → E} {yData : Fin M → ℝ}
    (hΓ : ∀ i : Fin M, Measurable (fun x : E ↦ Γ x (xData i))) (i : Fin M) :
    Measurable (fun x : E ↦ kernelLocalPrediction k Γ xData yData x i) :=
  Finset.measurable_fun_sum Finset.univ fun j _ ↦
    (measurable_dualKernelAlpha hΓ j).mul_const _

private lemma gramMatrix_posSemidef_of_featureMap {E : Type*} {M nθ : ℕ}
    {regMat : Matrix (Fin nθ) (Fin nθ) ℝ} (hReg : regMat.PosDef)
    (φ : E → (Fin nθ → ℝ)) (xData : Fin M → E) :
    (gramMatrix (fun x_a x_b ↦ dotProduct (φ x_a) (regMat⁻¹.mulVec (φ x_b))) xData).PosSemidef := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [gramMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      hReg.inv.isHermitian.isSymm.eq]
  · rw [Finsupp.sum_fintype _ _ (by intro; simp)]
    set k := fun x_a x_b ↦ dotProduct (φ x_a) (regMat⁻¹.mulVec (φ x_b))
    have hquad :
        (∑ i : Fin M, v.sum fun j xj ↦ star (v i) * (gramMatrix k xData) i j * xj) =
        dotProduct (∑ i : Fin M, v i • φ (xData i))
          (regMat⁻¹.mulVec (∑ j : Fin M, v j • φ (xData j))) := by
      rw [gramMatrix]
      simp only [Matrix.of_apply, star_trivial]
      have hv_sum : ∀ i : Fin M,
          (v.sum fun j xj ↦ v i * k (xData i) (xData j) * xj) =
            ∑ j : Fin M, v i * k (xData i) (xData j) * v j :=
        fun i ↦ Finsupp.sum_fintype _ _ (by intro; simp)
      simp_rw [hv_sum]
      have hLHS :
          (∑ i : Fin M, ∑ j : Fin M, v i * k (xData i) (xData j) * v j) =
          ∑ i : Fin M, ∑ j : Fin M, ∑ p : Fin nθ, ∑ q : Fin nθ,
            v i * (φ (xData i) p * (regMat⁻¹ p q * φ (xData j) q)) * v j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [k, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      have hRHS :
          dotProduct (∑ i : Fin M, v i • φ (xData i))
            (regMat⁻¹.mulVec (∑ j : Fin M, v j • φ (xData j))) =
          ∑ p : Fin nθ, ∑ q : Fin nθ, ∑ i : Fin M, ∑ j : Fin M,
            v i * (φ (xData i) p * (regMat⁻¹ p q * φ (xData j) q)) * v j := by
        simp only [dotProduct, Matrix.mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hLHS, hRHS]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin nθ)))
        (t := (Finset.univ : Finset (Fin M)))]
    rw [hquad]
    exact posSemidef_dotProduct_mulVec_nonneg hReg.inv.posSemidef _

private lemma dual_weights_solve_primal_normal {E : Type*} {M nθ : ℕ}
    {regMat : Matrix (Fin nθ) (Fin nθ) ℝ} (hReg : regMat.PosDef)
    (φ : E → (Fin nθ → ℝ)) {Γ : E → E → ℝ} (xData : Fin M → E) (yData : Fin M → ℝ) (x : E)
    (hΓ : ∀ i : Fin M, 0 ≤ Γ x (xData i)) :
    let k : E → E → ℝ := fun x_a x_b ↦ dotProduct (φ x_a) (regMat⁻¹.mulVec (φ x_b))
    let θ_dual : Fin nθ → ℝ :=
      regMat⁻¹.mulVec (∑ i : Fin M, dualKernelAlpha k Γ xData yData x i • φ (xData i))
    primalCentralWeights regMat φ Γ xData yData x = θ_dual ∧
      ∀ z : E, dotProduct θ_dual (φ z) =
        ∑ i : Fin M, dualKernelAlpha k Γ xData yData x i * k z (xData i) := by
  intro k θ_dual
  have hunit_dual : IsUnit (dualKernelSystemMatrix k Γ xData x) :=
    isUnit_dualKernelSystemMatrix (gramMatrix_posSemidef_of_featureMap hReg φ xData) hΓ
  have hdet_dual : IsUnit (dualKernelSystemMatrix k Γ xData x).det := by
    obtain ⟨B, hAB⟩ := isUnit_iff_exists_inv.mp hunit_dual
    exact isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hAB, Matrix.det_one]⟩
  have hα_eq : (dualKernelSystemMatrix k Γ xData x).mulVec (dualKernelAlpha k Γ xData yData x) =
      fun i : Fin M ↦ Γ x (xData i) * yData i := by
    rw [dualKernelAlpha, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_dual,
      Matrix.one_mulVec]
  have hdot_z : ∀ z : E, dotProduct θ_dual (φ z) =
      ∑ i : Fin M, dualKernelAlpha k Γ xData yData x i * k z (xData i) := by
    intro z
    have hsymm_inv :
        dotProduct (regMat⁻¹.mulVec (∑ i : Fin M,
          dualKernelAlpha k Γ xData yData x i • φ (xData i)))
          (φ z) =
        dotProduct (∑ i : Fin M, dualKernelAlpha k Γ xData yData x i • φ (xData i))
          (regMat⁻¹.mulVec (φ z)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hReg.inv.isHermitian.isSymm.eq, dotProduct_comm]
    rw [show θ_dual = regMat⁻¹.mulVec _ from rfl, hsymm_inv, sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hReg.inv.isHermitian.isSymm.eq, dotProduct_comm]
  refine ⟨?_, hdot_z⟩
  refine (primalCentralWeights_unique hReg φ xData yData x hΓ ?_).symm
  have hnormal_dual : (primalSystemMatrix regMat φ Γ xData x).mulVec θ_dual =
      primalSystemRhs φ Γ xData yData x := by
    rw [primalSystemMatrix, Matrix.add_mulVec, Matrix.sum_mulVec]
    have hRegθ : regMat.mulVec θ_dual =
        ∑ i : Fin M, dualKernelAlpha k Γ xData yData x i • φ (xData i) := by
      rw [show θ_dual = regMat⁻¹.mulVec _ from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hReg.det_pos.ne'), Matrix.one_mulVec]
    rw [hRegθ, ← Finset.sum_add_distrib, primalSystemRhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
      dotProduct_comm (φ (xData i)) θ_dual, hdot_z (xData i)]
    have hαi := congr_fun hα_eq i
    simp only [dualKernelSystemMatrix, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      weightDiag, Matrix.mulVec_diagonal, Pi.add_apply] at hαi
    have hKi : (gramMatrix k xData).mulVec (dualKernelAlpha k Γ xData yData x) i =
        ∑ j : Fin M, dualKernelAlpha k Γ xData yData x j * k (xData i) (xData j) := by
      simp only [gramMatrix, Matrix.mulVec, Matrix.of_apply, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hKi] at hαi
    rw [← add_smul, hαi]
  have hexp := weightedRidgeLoss_sub_min_eq hReg.isHermitian.isSymm φ Γ xData yData x hnormal_dual
    (primalCentralWeights regMat φ Γ xData yData x)
  have hnonneg : 0 ≤ dotProduct (primalCentralWeights regMat φ Γ xData yData x - θ_dual)
      ((primalSystemMatrix regMat φ Γ xData x).mulVec
        (primalCentralWeights regMat φ Γ xData yData x - θ_dual)) :=
    posSemidef_dotProduct_mulVec_nonneg (primalSystemMatrix_posDef hReg φ xData x hΓ).posSemidef _
  linarith

/-- **Primal–dual central predictor equivalence (`Section 5`, line 443)**: for kernel
`k x_a x_b = dotProduct (φ x_a) (regMat⁻¹.mulVec (φ x_b))`, the primal central predictor
`primalCentralPredictor regMat φ Γ xData yData x` equals the kernel central predictor
`kernelCentralPredictor k Γ xData yData x`. -/
theorem primalCentralPredictor_eq_kernelCentralPredictor {E : Type*} {M nθ : ℕ}
    {regMat : Matrix (Fin nθ) (Fin nθ) ℝ} (hReg : regMat.PosDef)
    (φ : E → (Fin nθ → ℝ)) {Γ : E → E → ℝ} (xData : Fin M → E) (yData : Fin M → ℝ) (x : E)
    (hΓ : ∀ i : Fin M, 0 ≤ Γ x (xData i)) :
    primalCentralPredictor regMat φ Γ xData yData x =
      kernelCentralPredictor (fun x_a x_b ↦ dotProduct (φ x_a) (regMat⁻¹.mulVec (φ x_b)))
        Γ xData yData x := by
  obtain ⟨hθ, hdot⟩ := dual_weights_solve_primal_normal hReg φ xData yData x hΓ
  rw [primalCentralPredictor, hθ, hdot x, kernelCentralPredictor]

/-- **Primal–dual local estimation equivalence (`Section 5`, line 439, 443)**: for every
training index `i : Fin M`, `dotProduct (primalCentralWeights ... x) (φ (xData i))` equals
`kernelLocalPrediction k Γ xData yData x i`. -/
theorem primalLocalPrediction_eq_kernelLocalPrediction {E : Type*} {M nθ : ℕ}
    {regMat : Matrix (Fin nθ) (Fin nθ) ℝ} (hReg : regMat.PosDef)
    (φ : E → (Fin nθ → ℝ)) {Γ : E → E → ℝ} (xData : Fin M → E) (yData : Fin M → ℝ)
    (x : E) (i : Fin M) (hΓ : ∀ j : Fin M, 0 ≤ Γ x (xData j)) :
    dotProduct (primalCentralWeights regMat φ Γ xData yData x) (φ (xData i)) =
      kernelLocalPrediction (fun x_a x_b ↦ dotProduct (φ x_a) (regMat⁻¹.mulVec (φ x_b)))
        Γ xData yData x i := by
  obtain ⟨hθ, hdot⟩ := dual_weights_solve_primal_normal hReg φ xData yData x hΓ
  rw [hθ, hdot (xData i), kernelLocalPrediction]

end DualKernel

/-! ### Parzen variance estimator and finite-family kernel guarantee (`Section 5`, eq. 7–8) -/

section ParzenAndKernelFamilies

/-- Parzen conditional variance estimator
$\hat{\sigma}^2(x) = \frac{\sum_{i=1}^M (y_i - \hat{y}_i(x))^2 \Gamma(x, x_i)}
{\sum_{i=1}^M \Gamma(x, x_i)}$ (`Equation \eqref{equ:Parzen}` and `\eqref{eq:Parzen:Kernel}`). -/
noncomputable def parzenVarianceEst {E : Type*} {M : ℕ} (Γ : E → E → ℝ)
    (xData : Fin M → E) (yData : Fin M → ℝ) (yHat : E → Fin M → ℝ) (x : E) : ℝ :=
  (∑ i : Fin M, (yData i - yHat x i) ^ 2 * Γ x (xData i)) / (∑ i : Fin M, Γ x (xData i))

/-- Definitional unfolding of `parzenVarianceEst`. -/
lemma parzenVarianceEst_def {E : Type*} {M : ℕ} (Γ : E → E → ℝ)
    (xData : Fin M → E) (yData : Fin M → ℝ) (yHat : E → Fin M → ℝ) (x : E) :
    parzenVarianceEst Γ xData yData yHat x =
      (∑ i : Fin M, (yData i - yHat x i) ^ 2 * Γ x (xData i)) / (∑ i : Fin M, Γ x (xData i)) :=
  rfl

/-- Parzen conditional scale estimator $\hat{\sigma}(x) = \sqrt{\hat{\sigma}^2(x)}$. -/
noncomputable def parzenScaleEst {E : Type*} {M : ℕ} (Γ : E → E → ℝ)
    (xData : Fin M → E) (yData : Fin M → ℝ) (yHat : E → Fin M → ℝ) (x : E) : ℝ :=
  Real.sqrt (parzenVarianceEst Γ xData yData yHat x)

/-- Definitional unfolding of `parzenScaleEst`. -/
lemma parzenScaleEst_def {E : Type*} {M : ℕ} (Γ : E → E → ℝ)
    (xData : Fin M → E) (yData : Fin M → ℝ) (yHat : E → Fin M → ℝ) (x : E) :
    parzenScaleEst Γ xData yData yHat x =
      Real.sqrt (parzenVarianceEst Γ xData yData yHat x) :=
  rfl

/-- Nonnegativity of `parzenVarianceEst` for nonnegative weights `Γ`. -/
theorem parzenVarianceEst_nonneg {E : Type*} {M : ℕ} {Γ : E → E → ℝ}
    (xData : Fin M → E) (yData : Fin M → ℝ) (yHat : E → Fin M → ℝ) (x : E)
    (hΓ : ∀ i : Fin M, 0 ≤ Γ x (xData i)) :
    0 ≤ parzenVarianceEst Γ xData yData yHat x := by
  rw [parzenVarianceEst]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hΓ i))
    (Finset.sum_nonneg fun i _ ↦ hΓ i)

/-- Strict positivity of `parzenScaleEst` whenever weights are nonnegative with positive sum and at
least one positively weighted datum has nonzero residual `yData i ≠ yHat x i`. -/
theorem parzenScaleEst_pos {E : Type*} {M : ℕ} {Γ : E → E → ℝ}
    {xData : Fin M → E} {yData : Fin M → ℝ} {yHat : E → Fin M → ℝ} {x : E}
    (hΓ : ∀ i : Fin M, 0 ≤ Γ x (xData i)) (hΓ_sum : 0 < ∑ i : Fin M, Γ x (xData i))
    (hres : ∃ i : Fin M, 0 < Γ x (xData i) ∧ yData i ≠ yHat x i) :
    0 < parzenScaleEst Γ xData yData yHat x := by
  rw [parzenScaleEst, Real.sqrt_pos, parzenVarianceEst]
  refine div_pos ?_ hΓ_sum
  obtain ⟨i₀, hΓi₀, hne⟩ := hres
  exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hΓi₀)
    (Finset.single_le_sum (f := fun i : Fin M ↦ (yData i - yHat x i) ^ 2 * Γ x (xData i))
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (hΓ i)) (Finset.mem_univ i₀))

/-- Borel measurability of the Parzen conditional scale estimator $\hat{\sigma}(x)$
(`Equation \eqref{equ:Parzen}` and `\eqref{eq:Parzen:Kernel}`). -/
theorem measurable_parzenScaleEst {E : Type*} [MeasurableSpace E] {M : ℕ}
    {Γ : E → E → ℝ} {xData : Fin M → E} {yData : Fin M → ℝ} {yHat : E → Fin M → ℝ}
    (hΓ : ∀ i : Fin M, Measurable (fun x : E ↦ Γ x (xData i)))
    (hyHat : ∀ i : Fin M, Measurable (fun x : E ↦ yHat x i)) :
    Measurable (parzenScaleEst Γ xData yData yHat) :=
  ((Finset.measurable_fun_sum Finset.univ fun i _ ↦
      ((measurable_const.sub (hyHat i)).pow_const 2).mul (hΓ i)).div
    (Finset.measurable_fun_sum Finset.univ fun i _ ↦ hΓ i)).sqrt

/-- **End-to-end kernel finite-family probabilistic guarantee (`Section 5`, line 447)**: for a
nonempty finite family `{(k j, Γ j)}_{j : ι}` of measurable kernels and weighting functions with
positive Parzen scale estimators, drawing
`N ≥ finiteFamilySampleComplexity ε δ (Fintype.card ι)` samples with `r = sampleRank ε N ≥ 1`
guarantees that with probability at least `1 - δ`, every family member `j : ι` satisfies
`P_W.real {w | γ_bar_j * σ_hat_j w.1 < |w.2 - T_j w.1|} ≤ ε`. -/
theorem kernel_finite_family_guarantee {E Ω ι : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W] {M : ℕ}
    (k : ι → E → E → ℝ) (Γ : ι → E → E → ℝ) (xData : Fin M → E) (yData : Fin M → ℝ)
    (hk_meas : ∀ j : ι, ∀ i : Fin M, Measurable (fun x : E ↦ k j x (xData i)))
    (hΓ_meas : ∀ j : ι, ∀ i : Fin M, Measurable (fun x : E ↦ Γ j x (xData i)))
    (hσ_pos : ∀ j : ι, ∀ x : E, 0 <
      parzenScaleEst (Γ j) xData yData (kernelLocalPrediction (k j) (Γ j) xData yData) x)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : finiteFamilySampleComplexity ε δ (Fintype.card ι) ≤ (N : ℝ))
    (hr1 : 1 ≤ sampleRank ε N) {W : Fin N → Ω → E × ℝ}
    (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    P.real {ω : Ω | ∃ j : ι, ε < P_W.real
        {w : E × ℝ |
          conditionedScalingFactor
              (kernelCentralPredictor (k j) (Γ j) xData yData)
              (parzenScaleEst (Γ j) xData yData (kernelLocalPrediction (k j) (Γ j) xData yData))
              (sampleRank ε N) N (fun i ↦ W i ω) *
            parzenScaleEst (Γ j) xData yData (kernelLocalPrediction (k j) (Γ j) xData yData) w.1 <
            |w.2 - kernelCentralPredictor (k j) (Γ j) xData yData w.1|}} ≤ δ :=
  theorem_families_sample_complexity
    (fun j ↦ measurable_kernelCentralPredictor (hk_meas j) (hΓ_meas j))
    (fun j ↦ measurable_parzenScaleEst (hΓ_meas j)
      (measurable_kernelLocalPrediction (hΓ_meas j)))
    hσ_pos hε0 hε1 hδ0 hδ1 hN hr1 hW_indep hW_law

/-- **Kernel finite-family guarantee under positive weights and non-interpolation (`Section 5`,
line 447)**: when `0 < M`, all weights `Γ j x (xData i)` are strictly positive, and no query point
`x` is interpolated on all `M` training points, the Parzen scale estimator is everywhere positive
and the finite-family sample complexity bound holds directly. -/
theorem kernel_finite_family_guarantee_of_noninterp {E Ω ι : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {M : ℕ} (hM : 0 < M) (k : ι → E → E → ℝ) (Γ : ι → E → E → ℝ)
    (xData : Fin M → E) (yData : Fin M → ℝ)
    (hk_meas : ∀ j : ι, ∀ i : Fin M, Measurable (fun x : E ↦ k j x (xData i)))
    (hΓ_meas : ∀ j : ι, ∀ i : Fin M, Measurable (fun x : E ↦ Γ j x (xData i)))
    (hΓ_pos : ∀ j : ι, ∀ x : E, ∀ i : Fin M, 0 < Γ j x (xData i))
    (hnoninterp : ∀ j : ι, ∀ x : E, ∃ i : Fin M,
      yData i ≠ kernelLocalPrediction (k j) (Γ j) xData yData x i)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : finiteFamilySampleComplexity ε δ (Fintype.card ι) ≤ (N : ℝ))
    (hr1 : 1 ≤ sampleRank ε N) {W : Fin N → Ω → E × ℝ}
    (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    P.real {ω : Ω | ∃ j : ι, ε < P_W.real
        {w : E × ℝ |
          conditionedScalingFactor
              (kernelCentralPredictor (k j) (Γ j) xData yData)
              (parzenScaleEst (Γ j) xData yData (kernelLocalPrediction (k j) (Γ j) xData yData))
              (sampleRank ε N) N (fun i ↦ W i ω) *
            parzenScaleEst (Γ j) xData yData (kernelLocalPrediction (k j) (Γ j) xData yData) w.1 <
            |w.2 - kernelCentralPredictor (k j) (Γ j) xData yData w.1|}} ≤ δ := by
  refine kernel_finite_family_guarantee k Γ xData yData hk_meas hΓ_meas ?_
    hε0 hε1 hδ0 hδ1 hN hr1 hW_indep hW_law
  intro j x
  obtain ⟨i₀, hne⟩ := hnoninterp j x
  refine parzenScaleEst_pos (fun i ↦ (hΓ_pos j x i).le) ?_ ⟨i₀, hΓ_pos j x i₀, hne⟩
  exact lt_of_lt_of_le (hΓ_pos j x ⟨0, hM⟩)
    (Finset.single_le_sum (fun i _ ↦ (hΓ_pos j x i).le) (Finset.mem_univ (Fin.mk 0 hM)))

end ParzenAndKernelFamilies

end Papers.arxiv_2105_14187
