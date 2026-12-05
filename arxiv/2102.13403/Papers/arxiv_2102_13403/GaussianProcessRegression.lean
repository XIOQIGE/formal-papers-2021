module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwu Guo, Andrea Manzoni, Maurice Amendt,
   Paolo Conti, Jan S. Hesthaven, "Multi-fidelity regression using artificial neural networks:
   efficient approximation of parameter-dependent output quantities", arXiv:2102.13403 (v1),
   https://arxiv.org/abs/2102.13403, DOI: https://doi.org/10.1016/j.cma.2021.114378. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import PaperLib.Statistics.GaussianProcess.Posterior

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Neural Networks and Single-Fidelity Gaussian Process Regression

Formalization of Section 2.1 (artificial neural networks and regularized MSE training) and
Section 2.2 (single-fidelity Gaussian process regression) of Mengwu Guo, Andrea Manzoni,
Maurice Amendt, Paolo Conti, and Jan S. Hesthaven, *Multi-fidelity regression using artificial
neural networks: efficient approximation of parameter-dependent output quantities*
(`arXiv:2102.13403 (v1)`).

## Main declarations

* `NeuralNetwork.AffineLayer.weightSqNorm`, `NeuralNetwork.ANNChain.weightSqNorm`,
  `NeuralNetwork.ANN.weightSqNorm`, `NeuralNetwork.regularizedMseCost`: layerwise recurrences,
  squared Frobenius weight norms (excluding biases), and regularized MSE objective for feedforward
  neural networks.
* `ProbabilityTheory.kernelGramMatrix`, `ProbabilityTheory.kernelCrossVec`,
  `ProbabilityTheory.gprNoiseMatrix`, `ProbabilityTheory.gprPosteriorMean`,
  `ProbabilityTheory.gprPosteriorCov`, `ProbabilityTheory.gprPosteriorLaw`,
  `ProbabilityTheory.exists_nontrivial_gpr_stochastic_witness`: single-fidelity Gaussian process
  regression Gram/noise matrices, posterior mean and covariance kernel (with bridges to
  `PaperLib.Statistics.GaussianProcess.Posterior`), canonical posterior Gaussian process law,
  orthogonal Gaussian conditioning / minimum-MSE optimality, noiseless exact interpolation, and
  stochastic joint-hypothesis witness.

## Source correspondence

From `main.tex` (`arXiv:2102.13403 (v1)`, `\label{ANN}`):

* Section 2.1, Eq. (1): `NeuralNetwork.AffineLayer.eval_eq_sum`,
  `NeuralNetwork.ANNChain.realize_single_apply`, `NeuralNetwork.ANNChain.realize_cons_apply`.
* Section 2.1, Eq. (2): `NeuralNetwork.AffineLayer.weightSqNorm`,
  `NeuralNetwork.ANNChain.weightSqNorm`, `NeuralNetwork.ANN.weightSqNorm`,
  `NeuralNetwork.regularizedMseCost`, `NeuralNetwork.regularizedMseCost_nonneg`,
  `NeuralNetwork.regularizedMseCost_eq_zero_iff`, `NeuralNetwork.mse_lt_regularizedMseCost`.
* Section 2.2 Single-fidelity GPR, Eqs. (3)–(5): `ProbabilityTheory.kernelGramMatrix`,
  `ProbabilityTheory.kernelCrossVec`, `ProbabilityTheory.kernelCrossVec_eq_gpCrossCov`,
  `ProbabilityTheory.gprNoiseMatrix`, `ProbabilityTheory.posSemidef_kernelGramMatrix`,
  `ProbabilityTheory.posDef_gprNoiseMatrix`, `ProbabilityTheory.isUnit_gprNoiseMatrix`,
  `ProbabilityTheory.isGaussianProcess_noisyObs`, `ProbabilityTheory.integral_noisyObs_eq_zero`,
  `ProbabilityTheory.covariance_noisyObs`, `ProbabilityTheory.gprPosteriorMean`,
  `ProbabilityTheory.gprPosteriorMean_eq_simpleKrigingMean`,
  `ProbabilityTheory.gprPosteriorMean_eq_gpPosteriorMean`, `ProbabilityTheory.gprPosteriorCov`,
  `ProbabilityTheory.gprPosteriorCov_eq_gpPosteriorCov`,
  `ProbabilityTheory.isCovarianceKernel_gprPosteriorCov`, `ProbabilityTheory.gprPosteriorLaw`,
  `ProbabilityTheory.isGaussianProcess_gprPosteriorLaw`,
  `ProbabilityTheory.integral_gprPosteriorLaw`, `ProbabilityTheory.covariance_gprPosteriorLaw`,
  `ProbabilityTheory.covariance_gprResidual_obs_eq_zero`,
  `ProbabilityTheory.indepFun_gprResidual_obs`, `ProbabilityTheory.integral_gprResidual_eq_zero`,
  `ProbabilityTheory.covariance_gprResidual`, `ProbabilityTheory.mse_gprPosteriorMean_le`,
  `ProbabilityTheory.mse_gprPosteriorMean_eq_iff`,
  `ProbabilityTheory.gprPosteriorMean_noiseless_eq`,
  `ProbabilityTheory.gprPosteriorCov_noiseless_eq_zero`,
  `ProbabilityTheory.exists_nontrivial_gpr_stochastic_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_13403

open _root_.NeuralNetwork _root_.ProbabilityTheory

/-! ### Section 2.1: Feedforward Neural Networks and Regularized MSE Cost -/

namespace NeuralNetwork

section LayerRecurrences

/-- Entrywise coordinate form of `AffineLayer.eval`:
$(L(\mathbf{x}))_i = b_i + \sum_{j=0}^{m-1} W_{ij} x_j$. -/
theorem AffineLayer.eval_eq_sum {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) (i : Fin n) :
    L.eval x i = L.bias i + ∑ j : Fin m, L.weight i j * x j := by
  rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, add_comm]

/-- Single-layer unactivated output evaluation of `ANNChain.realize`:
for $L = 0$ hidden layers, $y_i(\mathbf{x}) = b_i^1 + \sum_j W_{ij}^1 x_j$. -/
theorem ANNChain.realize_single_apply {m n : ℕ} (L : AffineLayer m n) (ϕ : ℝ → ℝ)
    (x : Fin m → ℝ) (i : Fin n) :
    (ANNChain.single L).realize ϕ x i = L.bias i + ∑ j : Fin m, L.weight i j * x j := by
  rw [ANNChain.realize_single, AffineLayer.eval_eq_sum L]

/-- Inductive layer recurrence for `ANNChain.realize`: prepending affine layer `head` applies
`head` and coordinatewise activation `ϕ`, feeding $x_j^1(\mathbf{x}) = \phi(z_j^1(\mathbf{x}))$
into `tail.realize ϕ`. -/
theorem ANNChain.realize_cons_apply {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (ϕ : ℝ → ℝ) (x : Fin m → ℝ) (i : Fin n) :
    (ANNChain.cons head tail).realize ϕ x i =
      tail.realize ϕ (fun j ↦ ϕ (head.bias j + ∑ r : Fin m, head.weight j r * x r)) i := by
  rw [ANNChain.realize_cons]; congr 1; ext j;
    rw [multidimAct_apply, AffineLayer.eval_eq_sum head]

end LayerRecurrences

section WeightSqNorm

/-- Squared $L^2$ Frobenius norm of the weight matrix of a single `AffineLayer` (excluding bias). -/
def AffineLayer.weightSqNorm {m n : ℕ} (L : AffineLayer m n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, (L.weight i j) ^ 2

lemma AffineLayer.weightSqNorm_def {m n : ℕ} (L : AffineLayer m n) :
    AffineLayer.weightSqNorm L = ∑ i : Fin n, ∑ j : Fin m, (L.weight i j) ^ 2 := rfl

@[simp, grind =]
lemma AffineLayer.weightSqNorm_mk {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) :
    AffineLayer.weightSqNorm (AffineLayer.mk W b) = ∑ i : Fin n, ∑ j : Fin m, (W i j) ^ 2 := rfl

@[simp, grind =]
lemma AffineLayer.weightSqNorm_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (L : AffineLayer m n) :
    AffineLayer.weightSqNorm (L.cast hm hn) = AffineLayer.weightSqNorm L := by
  subst hm; subst hn; rfl

/-- Nonnegativity of `AffineLayer.weightSqNorm`. -/
theorem AffineLayer.weightSqNorm_nonneg {m n : ℕ} (L : AffineLayer m n) :
    0 ≤ AffineLayer.weightSqNorm L :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Vanishing of `AffineLayer.weightSqNorm` characterizes identically zero weights. -/
theorem AffineLayer.weightSqNorm_eq_zero_iff {m n : ℕ} (L : AffineLayer m n) :
    AffineLayer.weightSqNorm L = 0 ↔ L.weight = 0 := by
  rw [weightSqNorm_def]
  constructor
  · intro h
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∑ j : Fin m, L.weight i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · intro h
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [h]

/-- `AffineLayer.weightSqNorm` does not depend on the bias vector. -/
theorem AffineLayer.weightSqNorm_bias_invariant {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (b₁ b₂ : Fin n → ℝ) :
    AffineLayer.weightSqNorm (AffineLayer.mk W b₁) =
      AffineLayer.weightSqNorm (AffineLayer.mk W b₂) := rfl

/-- Total squared $L^2$ norm $\|\mathbf{W}\|_2^2$ of all weight matrices in an `ANNChain`,
excluding biases. -/
def ANNChain.weightSqNorm : {m n : ℕ} → ANNChain m n → ℝ
  | _, _, ANNChain.single L => AffineLayer.weightSqNorm L
  | _, _, ANNChain.cons head tail =>
      AffineLayer.weightSqNorm head + ANNChain.weightSqNorm tail

lemma ANNChain.weightSqNorm_def {m n : ℕ} (c : ANNChain m n) :
    ANNChain.weightSqNorm c = match c with
      | ANNChain.single L => AffineLayer.weightSqNorm L
      | ANNChain.cons head tail =>
          AffineLayer.weightSqNorm head + ANNChain.weightSqNorm tail := by
  cases c <;> rfl

@[simp, grind =]
lemma ANNChain.weightSqNorm_single {m n : ℕ} (L : AffineLayer m n) :
    ANNChain.weightSqNorm (ANNChain.single L) = AffineLayer.weightSqNorm L := rfl

@[simp, grind =]
lemma ANNChain.weightSqNorm_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    ANNChain.weightSqNorm (ANNChain.cons head tail) =
      AffineLayer.weightSqNorm head + ANNChain.weightSqNorm tail := rfl

@[simp, grind =]
lemma ANNChain.weightSqNorm_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : ANNChain m n) :
    ANNChain.weightSqNorm (c.cast hm hn) = ANNChain.weightSqNorm c := by
  subst hm; subst hn; rfl

/-- Nonnegativity of `ANNChain.weightSqNorm`. -/
theorem ANNChain.weightSqNorm_nonneg {m n : ℕ} (c : ANNChain m n) :
    0 ≤ ANNChain.weightSqNorm c := by
  induction c with
  | single L => exact AffineLayer.weightSqNorm_nonneg L
  | cons head tail ih => exact add_nonneg (AffineLayer.weightSqNorm_nonneg head) ih

/-- Vanishing of `ANNChain.weightSqNorm` characterizes zero weight matrices at every layer. -/
theorem ANNChain.weightSqNorm_eq_zero_iff {m n : ℕ} (c : ANNChain m n) :
    ANNChain.weightSqNorm c = 0 ↔ ∀ j, (c.layerAt j).weight = 0 := by
  induction c with
  | single L =>
    rw [weightSqNorm_single, AffineLayer.weightSqNorm_eq_zero_iff]
    constructor
    · intro h j
      cases j with
      | zero => exact h
      | succ j' =>
        ext i k
        exact Fin.elim0 (Fin.cast (ANNChain.dimAt_eq_zero_of_gt (ANNChain.single L) (by simp)) i)
    · intro h; exact h 0
  | cons head tail ih =>
    rw [weightSqNorm_cons,
      add_eq_zero_iff_of_nonneg (AffineLayer.weightSqNorm_nonneg head)
        (ANNChain.weightSqNorm_nonneg tail),
      AffineLayer.weightSqNorm_eq_zero_iff, ih]
    constructor
    · rintro ⟨hhead, htail⟩ j
      cases j with
      | zero => exact hhead
      | succ j' => exact htail j'
    · intro h; exact ⟨h 0, fun j ↦ h (j + 1)⟩

/-- Total squared $L^2$ weight norm $\|\mathbf{W}\|_2^2$ of a bundled `ANN`, excluding biases. -/
def ANN.weightSqNorm (Φ : ANN) : ℝ := ANNChain.weightSqNorm Φ.chain

lemma ANN.weightSqNorm_def (Φ : ANN) : ANN.weightSqNorm Φ = ANNChain.weightSqNorm Φ.chain := rfl

@[simp, grind =]
lemma ANN.weightSqNorm_mk (m n : ℕ) (c : ANNChain m n) :
    ANN.weightSqNorm (ANN.mk m n c) = ANNChain.weightSqNorm c := rfl

@[simp, grind =]
lemma ANN.weightSqNorm_single {m n : ℕ} (L : AffineLayer m n) :
    ANN.weightSqNorm (ANN.single L) = AffineLayer.weightSqNorm L := rfl

/-- Nonnegativity of `ANN.weightSqNorm`. -/
theorem ANN.weightSqNorm_nonneg (Φ : ANN) : 0 ≤ ANN.weightSqNorm Φ :=
  ANNChain.weightSqNorm_nonneg Φ.chain

/-- Vanishing of `ANN.weightSqNorm` characterizes zero weight matrices at every layer. -/
theorem ANN.weightSqNorm_eq_zero_iff (Φ : ANN) :
    ANN.weightSqNorm Φ = 0 ↔ ∀ j, (Φ.layerAt j).weight = 0 :=
  ANNChain.weightSqNorm_eq_zero_iff Φ.chain

end WeightSqNorm

section RegularizedCost

/-- Regularized empirical mean squared error cost function
$\frac{1}{N}\sum_{k=1}^N \|\mathbf{y}^{(k)} - \mathbf{f}^{\mathrm{NN}}(\mathbf{x}^{(k)})\|_2^2 +
\lambda \|\mathbf{W}\|_2^2$. -/
noncomputable def regularizedMseCost {ι : Type*} [Fintype ι] {dIn dOut : ℕ}
    (x : ι → Fin dIn → ℝ) (y : ι → Fin dOut → ℝ) (ϕ : ℝ → ℝ) (lam : ℝ)
    (c : ANNChain dIn dOut) : ℝ :=
  ((∑ k : ι, ∑ i : Fin dOut, (y k i - c.realize ϕ (x k) i) ^ 2) / (Fintype.card ι : ℝ)) +
    lam * ANNChain.weightSqNorm c

lemma regularizedMseCost_def {ι : Type*} [Fintype ι] {dIn dOut : ℕ}
    (x : ι → Fin dIn → ℝ) (y : ι → Fin dOut → ℝ) (ϕ : ℝ → ℝ) (lam : ℝ)
    (c : ANNChain dIn dOut) :
    regularizedMseCost x y ϕ lam c =
      ((∑ k : ι, ∑ i : Fin dOut, (y k i - c.realize ϕ (x k) i) ^ 2) / (Fintype.card ι : ℝ)) +
        lam * ANNChain.weightSqNorm c := rfl

/-- Nonnegativity of `regularizedMseCost` whenever the regularization parameter satisfies `0 ≤ lam`.
-/
theorem regularizedMseCost_nonneg {ι : Type*} [Fintype ι] {dIn dOut : ℕ}
    (x : ι → Fin dIn → ℝ) (y : ι → Fin dOut → ℝ) (ϕ : ℝ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (c : ANNChain dIn dOut) :
    0 ≤ regularizedMseCost x y ϕ lam c := by
  rw [regularizedMseCost_def]
  have hmse : 0 ≤ (∑ k : ι, ∑ i : Fin dOut, (y k i - c.realize ϕ (x k) i) ^ 2) /
      (Fintype.card ι : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Nat.cast_nonneg _)
  exact add_nonneg hmse (mul_nonneg hlam (ANNChain.weightSqNorm_nonneg c))

/-- For a nonempty dataset and `0 ≤ lam`, `regularizedMseCost` vanishes if and only if the network
interpolates all training targets and the penalty term `lam * ANNChain.weightSqNorm c` vanishes. -/
theorem regularizedMseCost_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] {dIn dOut : ℕ}
    (x : ι → Fin dIn → ℝ) (y : ι → Fin dOut → ℝ) (ϕ : ℝ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (c : ANNChain dIn dOut) :
    regularizedMseCost x y ϕ lam c = 0 ↔
      (∀ k : ι, c.realize ϕ (x k) = y k) ∧ (lam = 0 ∨ ANNChain.weightSqNorm c = 0) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_nn : 0 ≤ ∑ k : ι, ∑ i : Fin dOut, (y k i - c.realize ϕ (x k) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmse_nn : 0 ≤ (∑ k : ι, ∑ i : Fin dOut, (y k i - c.realize ϕ (x k) i) ^ 2) /
      (Fintype.card ι : ℝ) := div_nonneg hsum_nn hcard.le
  have hpen_nn : 0 ≤ lam * ANNChain.weightSqNorm c :=
    mul_nonneg hlam (ANNChain.weightSqNorm_nonneg c)
  rw [regularizedMseCost_def, add_eq_zero_iff_of_nonneg hmse_nn hpen_nn,
    div_eq_zero_iff, or_iff_left hcard.ne', mul_eq_zero]
  refine and_congr ?_ Iff.rfl
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h k; ext i
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (h k (Finset.mem_univ k)) i (Finset.mem_univ i)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hk)).symm
  · intro h k _
    exact Finset.sum_eq_zero fun i _ ↦ by simp [h k]

/-- When `0 < lam` and `c.weightSqNorm ≠ 0`, the regularized MSE cost strictly exceeds the
unregularized empirical MSE. -/
theorem mse_lt_regularizedMseCost {ι : Type*} [Fintype ι] {dIn dOut : ℕ}
    (x : ι → Fin dIn → ℝ) (y : ι → Fin dOut → ℝ) (ϕ : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {c : ANNChain dIn dOut} (hc : ANNChain.weightSqNorm c ≠ 0) :
    (∑ k : ι, ∑ i : Fin dOut, (y k i - c.realize ϕ (x k) i) ^ 2) / (Fintype.card ι : ℝ) <
      regularizedMseCost x y ϕ lam c := by
  have hpos : 0 < lam * ANNChain.weightSqNorm c :=
    mul_pos hlam (lt_of_le_of_ne (ANNChain.weightSqNorm_nonneg c) (Ne.symm hc))
  rw [regularizedMseCost_def]; linarith

end RegularizedCost

end NeuralNetwork

/-! ### Section 2.2: Single-Fidelity Gaussian Process Regression -/

namespace ProbabilityTheory

open scoped Matrix
open MeasureTheory Finset

section SingleFidelityGPR

/-- Kernel Gram matrix $\kappa(\mathbf{X}, \mathbf{X})$ with entries
$\kappa(\mathbf{X}_i, \mathbf{X}_j)$ for $i, j \in n$, defined directly as
`ProbabilityTheory.gpGramMatrix`. -/
def kernelGramMatrix {T n : Type*} (κ : T → T → ℝ) (X : n → T) : Matrix n n ℝ :=
  gpGramMatrix κ X

lemma kernelGramMatrix_def {T n : Type*} (κ : T → T → ℝ) (X : n → T) :
    kernelGramMatrix κ X = Matrix.of fun i j ↦ κ (X i) (X j) :=
  gpGramMatrix_def κ X

@[simp, grind =]
lemma kernelGramMatrix_apply {T n : Type*} (κ : T → T → ℝ) (X : n → T) (i j : n) :
    kernelGramMatrix κ X i j = κ (X i) (X j) :=
  gpGramMatrix_apply κ X i j

lemma kernelGramMatrix_eq_gpGramMatrix {T n : Type*} (κ : T → T → ℝ) (X : n → T) :
    kernelGramMatrix κ X = gpGramMatrix κ X := rfl

/-- Cross-covariance vector $\kappa(\mathbf{s}, \mathbf{X})$ with entries
$\kappa(\mathbf{s}, \mathbf{X}_i)$ for $i \in n$. -/
def kernelCrossVec {T n : Type*} (κ : T → T → ℝ) (X : n → T) (s : T) : n → ℝ :=
  gpCrossCov (fun a b ↦ κ b a) X s

lemma kernelCrossVec_def {T n : Type*} (κ : T → T → ℝ) (X : n → T) (s : T) :
    kernelCrossVec κ X s = fun i ↦ κ s (X i) :=
  gpCrossCov_def (fun a b ↦ κ b a) X s

@[simp, grind =]
lemma kernelCrossVec_apply {T n : Type*} (κ : T → T → ℝ) (X : n → T) (s : T) (i : n) :
    kernelCrossVec κ X s i = κ s (X i) :=
  gpCrossCov_apply (fun a b ↦ κ b a) X s i

/-- For any symmetric kernel `κ`, `kernelCrossVec κ X s` coincides with `gpCrossCov κ X s`. -/
lemma kernelCrossVec_eq_gpCrossCov {T n : Type*} {κ : T → T → ℝ}
    (hκ : ∀ s t, κ s t = κ t s) (X : n → T) (s : T) :
    kernelCrossVec κ X s = gpCrossCov κ X s := by
  ext i; rw [kernelCrossVec_apply, gpCrossCov_apply, hκ s (X i)]

/-- Single-fidelity noisy observation covariance matrix
$\mathbf{K}_y = \kappa(\mathbf{X}, \mathbf{X}) + \chi^2 \mathbf{I}_N$. -/
def gprNoiseMatrix {T n : Type*} [DecidableEq n] (κ : T → T → ℝ) (X : n → T) (χ : ℝ) :
    Matrix n n ℝ :=
  nuggetMatrix (gpGramMatrix κ X) (χ ^ 2)

lemma gprNoiseMatrix_def {T n : Type*} [DecidableEq n] (κ : T → T → ℝ) (X : n → T) (χ : ℝ) :
    gprNoiseMatrix κ X χ = nuggetMatrix (kernelGramMatrix κ X) (χ ^ 2) := rfl

@[simp, grind =]
lemma gprNoiseMatrix_apply {T n : Type*} [DecidableEq n] (κ : T → T → ℝ) (X : n → T) (χ : ℝ)
    (i j : n) :
    gprNoiseMatrix κ X χ i j = κ (X i) (X j) + χ ^ 2 * (1 : Matrix n n ℝ) i j := by
  rw [gprNoiseMatrix_def, nuggetMatrix_apply, kernelGramMatrix_apply]

@[simp, grind =]
lemma gprNoiseMatrix_zero {T n : Type*} [DecidableEq n] (κ : T → T → ℝ) (X : n → T) :
    gprNoiseMatrix κ X 0 = kernelGramMatrix κ X := by
  rw [gprNoiseMatrix_def, zero_pow two_ne_zero, nuggetMatrix_zero]

/-- For any covariance kernel `κ` and any finite (possibly non-injective) design `X : n → T`, the
Gram matrix `kernelGramMatrix κ X` is positive semidefinite. -/
theorem posSemidef_kernelGramMatrix {T n : Type*} {κ : T → T → ℝ}
    (hκ : IsCovarianceKernel κ) (X : n → T) :
    (kernelGramMatrix κ X).PosSemidef :=
  posSemidef_gpGramMatrix hκ X

/-- Symmetry of `kernelGramMatrix κ X` when `κ` is a covariance kernel. -/
theorem isSymm_kernelGramMatrix {T n : Type*} {κ : T → T → ℝ}
    (hκ : IsCovarianceKernel κ) (X : n → T) :
    (kernelGramMatrix κ X).IsSymm :=
  isSymm_gpGramMatrix hκ.symm X

/-- Symmetry of `gprNoiseMatrix κ X χ` when `κ` is a covariance kernel. -/
theorem isSymm_gprNoiseMatrix {T n : Type*} [DecidableEq n] {κ : T → T → ℝ}
    (hκ : IsCovarianceKernel κ) (X : n → T) (χ : ℝ) :
    (gprNoiseMatrix κ X χ).IsSymm :=
  isSymm_nuggetMatrix (isSymm_kernelGramMatrix hκ X) (χ ^ 2)

/-- For any covariance kernel `κ`, any design `X : n → T`, and nonzero noise level `χ ≠ 0`, the
noisy observation covariance matrix `gprNoiseMatrix κ X χ` is positive definite. -/
theorem posDef_gprNoiseMatrix {T n : Type*} [DecidableEq n] {κ : T → T → ℝ}
    (hκ : IsCovarianceKernel κ) (X : n → T) {χ : ℝ} (hχ : χ ≠ 0) :
    (gprNoiseMatrix κ X χ).PosDef :=
  posDef_nuggetMatrix_gpGramMatrix hκ X hχ

/-- For any covariance kernel `κ`, any design `X : n → T`, and nonzero noise level `χ ≠ 0`, the
noisy observation covariance matrix `gprNoiseMatrix κ X χ` is invertible. -/
theorem isUnit_gprNoiseMatrix {T n : Type*} [Fintype n] [DecidableEq n] {κ : T → T → ℝ}
    (hκ : IsCovarianceKernel κ) (X : n → T) {χ : ℝ} (hχ : χ ≠ 0) :
    IsUnit (gprNoiseMatrix κ X χ) :=
  isUnit_nuggetMatrix_gpGramMatrix hκ X hχ

section ObservationModel

private lemma memLp_two_of_isGaussianProcess {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P) (t : T) :
    MemLp (f t) 2 P :=
  (hf.hasGaussianLaw_eval t).memLp_two

/-- If `f : T → Ω → ℝ` and `ε : n → Ω → ℝ` are independent Gaussian processes on `(Ω, P)`, then
for any design `X : n → T`, the noisy observation process `i ↦ f (X i) + ε i` is a Gaussian
process. -/
theorem isGaussianProcess_noisyObs {T n Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P)
    {ε : n → Ω → ℝ} (hε : IsGaussianProcess ε P)
    (hindep : IndepFun (fun ω t ↦ f t ω) (fun ω i ↦ ε i ω) P)
    (X : n → T) :
    IsGaussianProcess (fun i ω ↦ f (X i) ω + ε i ω) P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  classical
  refine ⟨fun I ↦ ?_⟩
  have hfI : HasGaussianLaw (fun ω (i : I) ↦ f (X i) ω) P :=
    (hf.comp_right X).hasGaussianLaw I
  have hεI : HasGaussianLaw (fun ω (i : I) ↦ ε i ω) P := hε.hasGaussianLaw I
  have hindI : IndepFun (fun ω (i : I) ↦ f (X i) ω) (fun ω (i : I) ↦ ε i ω) P := by
    have hcomp : (fun ω (i : I) ↦ f (X i) ω) =
        (fun (g : T → ℝ) (i : I) ↦ g (X i)) ∘ (fun ω t ↦ f t ω) := rfl
    have hcomp2 : (fun ω (i : I) ↦ ε i ω) =
        (fun (g : n → ℝ) (i : I) ↦ g i) ∘ (fun ω i ↦ ε i ω) := rfl
    rw [hcomp, hcomp2]
    exact hindep.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (X i.1))
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
  have hjoint := hindI.hasGaussianLaw (hX := hfI) (hY := hεI)
  have hsum : (fun ω (i : I) ↦ f (X i) ω + ε i ω) =
      (fun ω (i : I) ↦ f (X i) ω) + (fun ω (i : I) ↦ ε i ω) := rfl
  simpa [Finset.restrict_def, hsum] using hjoint.add

/-- Expected value of noisy observations `yObs i ω = f (X i) ω + ε i ω` is `0` when both `f` and
`ε` have zero mean. -/
theorem integral_noisyObs_eq_zero {T n Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P)
    (hf_mean : ∀ t, ∫ ω, f t ω ∂P = 0)
    {ε : n → Ω → ℝ} (hε : IsGaussianProcess ε P)
    (hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (X : n → T) (i : n) :
    ∫ ω, f (X i) ω + ε i ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  rw [integral_add (hf.hasGaussianLaw_eval (X i)).integrable (hε.hasGaussianLaw_eval i).integrable,
    hf_mean (X i), hε_mean i, add_zero]

/-- Prior covariance of noisy observations `yObs i ω = f (X i) ω + ε i ω` under independent noise
equals `gprNoiseMatrix κ X χ i j`. -/
theorem covariance_noisyObs {T n Ω : Type*} [DecidableEq n] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P)
    {κ : T → T → ℝ} (hf_cov : ∀ s t, cov[f s, f t; P] = κ s t)
    {ε : n → Ω → ℝ} (hε : IsGaussianProcess ε P) {χ : ℝ}
    (hε_cov : ∀ i j, cov[ε i, ε j; P] = χ ^ 2 * (1 : Matrix n n ℝ) i j)
    (hindep : IndepFun (fun ω t ↦ f t ω) (fun ω i ↦ ε i ω) P)
    (X : n → T) (i j : n) :
    cov[fun ω ↦ f (X i) ω + ε i ω, fun ω ↦ f (X j) ω + ε j ω; P] =
      gprNoiseMatrix κ X χ i j := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hf_i : MemLp (f (X i)) 2 P := memLp_two_of_isGaussianProcess hf (X i)
  have hf_j : MemLp (f (X j)) 2 P := memLp_two_of_isGaussianProcess hf (X j)
  have hε_i : MemLp (ε i) 2 P := memLp_two_of_isGaussianProcess hε i
  have hε_j : MemLp (ε j) 2 P := memLp_two_of_isGaussianProcess hε j
  have hind_ij : IndepFun (f (X i)) (ε j) P :=
    hindep.comp (measurable_pi_apply (X i)) (measurable_pi_apply j)
  have hind_ji : IndepFun (f (X j)) (ε i) P :=
    hindep.comp (measurable_pi_apply (X j)) (measurable_pi_apply i)
  have hcov_ij : cov[f (X i), ε j; P] = 0 := hind_ij.covariance_eq_zero hf_i hε_j
  have hcov_ji : cov[ε i, f (X j); P] = 0 := by
    rw [covariance_comm]; exact hind_ji.covariance_eq_zero hf_j hε_i
  change cov[f (X i) + ε i, f (X j) + ε j; P] = _
  rw [covariance_add_left hf_i hε_i (hf_j.add hε_j), covariance_add_right hf_i hf_j hε_j,
    covariance_add_right hε_i hf_j hε_j, hcov_ij, hcov_ji, hf_cov (X i) (X j), hε_cov i j,
    add_zero, zero_add, gprNoiseMatrix_apply]

end ObservationModel

section PosteriorFormulas

/-- Single-fidelity GPR posterior predictive mean
$m^*(\mathbf{s}) = \kappa(\mathbf{s}, \mathbf{X}) \mathbf{K}_y^{-1} \mathbf{y}$. -/
noncomputable def gprPosteriorMean {T n : Type*} [Fintype n] [DecidableEq n]
    (κ : T → T → ℝ) (X : n → T) (y : n → ℝ) (χ : ℝ) (s : T) : ℝ :=
  dotProduct (kernelCrossVec κ X s) ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ y)

lemma gprPosteriorMean_def {T n : Type*} [Fintype n] [DecidableEq n]
    (κ : T → T → ℝ) (X : n → T) (y : n → ℝ) (χ : ℝ) (s : T) :
    gprPosteriorMean κ X y χ s =
      dotProduct (kernelCrossVec κ X s) ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ y) := rfl

@[simp, grind =]
lemma gprPosteriorMean_zero {T n : Type*} [Fintype n] [DecidableEq n]
    (κ : T → T → ℝ) (X : n → T) (χ : ℝ) (s : T) :
    gprPosteriorMean κ X 0 χ s = 0 := by
  simp [gprPosteriorMean_def]

/-- Bridge from `gprPosteriorMean` to `simpleKrigingMean` with zero prior mean under symmetry
of `gprNoiseMatrix κ X χ`. -/
theorem gprPosteriorMean_eq_simpleKrigingMean {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} {X : n → T} {χ : ℝ} (hsym : (gprNoiseMatrix κ X χ).IsSymm)
    (y : n → ℝ) (s : T) :
    gprPosteriorMean κ X y χ s =
      simpleKrigingMean (gprNoiseMatrix κ X χ) (kernelCrossVec κ X s) y 0 := by
  have hinv_sym : ((gprNoiseMatrix κ X χ)⁻¹)ᵀ = (gprNoiseMatrix κ X χ)⁻¹ := hsym.inv.eq
  rw [gprPosteriorMean_def, simpleKrigingMean_def, zero_smul, sub_zero, zero_add, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv_sym]

/-- Exact bridge from `gprPosteriorMean` to `PaperLib`'s zero-mean `gpPosteriorMean` when `κ`
is symmetric. -/
theorem gprPosteriorMean_eq_gpPosteriorMean {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} (hκ : ∀ s t, κ s t = κ t s) (X : n → T) (y : n → ℝ) (χ : ℝ) (s : T) :
    gprPosteriorMean κ X y χ s = gpPosteriorMean 0 κ X χ y s := by
  have hy : (y - fun i ↦ (0 : T → ℝ) (X i)) = y := by ext i; simp
  rw [gprPosteriorMean_def, gpPosteriorMean_apply, kernelCrossVec_eq_gpCrossCov hκ X s,
    gprNoiseMatrix_def, kernelGramMatrix_eq_gpGramMatrix, hy, Pi.zero_apply, zero_add]

/-- Single-fidelity GPR posterior predictive covariance
$c^*(\mathbf{s}, \mathbf{s}') = \kappa(\mathbf{s}, \mathbf{s}') -
\kappa(\mathbf{s}, \mathbf{X}) \mathbf{K}_y^{-1} \kappa(\mathbf{X}, \mathbf{s}')$. -/
noncomputable def gprPosteriorCov {T n : Type*} [Fintype n] [DecidableEq n]
    (κ : T → T → ℝ) (X : n → T) (χ : ℝ) (s s' : T) : ℝ :=
  κ s s' - dotProduct (kernelCrossVec κ X s) ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s')

lemma gprPosteriorCov_def {T n : Type*} [Fintype n] [DecidableEq n]
    (κ : T → T → ℝ) (X : n → T) (χ : ℝ) (s s' : T) :
    gprPosteriorCov κ X χ s s' =
      κ s s' -
        dotProduct (kernelCrossVec κ X s) ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s') :=
  rfl

/-- Exact bridge from `gprPosteriorCov` to `PaperLib`'s `gpPosteriorCov` when `κ` is
symmetric. -/
theorem gprPosteriorCov_eq_gpPosteriorCov {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} (hκ : ∀ s t, κ s t = κ t s) (X : n → T) (χ : ℝ) (s s' : T) :
    gprPosteriorCov κ X χ s s' = gpPosteriorCov κ X χ s s' := by
  rw [gprPosteriorCov_def, gpPosteriorCov_apply, kernelCrossVec_eq_gpCrossCov hκ X s,
    kernelCrossVec_eq_gpCrossCov hκ X s', gprNoiseMatrix_def, kernelGramMatrix_eq_gpGramMatrix]

private lemma gprPosteriorCov_quad_eq {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} (hκ : IsCovarianceKernel κ) (X : n → T) (χ : ℝ)
    (I : Finset T) (c : I → ℝ) :
    let K := gprNoiseMatrix κ X χ
    let B : Matrix n I ℝ := Matrix.of fun i j ↦ κ (X i) j.1
    let u : n → ℝ := K⁻¹ *ᵥ (B *ᵥ c)
    star c ⬝ᵥ ((Matrix.of fun i j : I ↦ gprPosteriorCov κ X χ i.1 j.1) *ᵥ c) =
      c ⬝ᵥ ((Matrix.of fun i j : I ↦ κ i.1 j.1) *ᵥ c) - u ⬝ᵥ (B *ᵥ c) := by
  classical
  intro K B u
  let KInv := K⁻¹
  let A : Matrix I I ℝ := Matrix.of fun i j ↦ κ i.1 j.1
  have hPost_eq : (Matrix.of fun i j : I ↦ gprPosteriorCov κ X χ i.1 j.1) = A - Bᵀ * KInv * B := by
    ext i j
    rw [Matrix.of_apply, gprPosteriorCov_def, Matrix.sub_apply]
    change κ i.1 j.1 -
      dotProduct (kernelCrossVec κ X i.1) (KInv *ᵥ kernelCrossVec κ X j.1) =
      A i j - (Bᵀ * KInv * B) i j
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      kernelCrossVec_apply, B, Matrix.of_apply]
    calc
      (∑ k : n, κ i.1 (X k) * ∑ l : n, KInv k l * κ j.1 (X l))
          = ∑ k : n, ∑ l : n, κ i.1 (X k) * (KInv k l * κ j.1 (X l)) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
      _ = ∑ l : n, ∑ k : n, κ i.1 (X k) * (KInv k l * κ j.1 (X l)) := Finset.sum_comm
      _ = ∑ l : n, (∑ k : n, κ (X k) i.1 * KInv k l) * κ (X l) j.1 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hκ.symm i.1 (X k), hκ.symm j.1 (X l)]; ring
  rw [hPost_eq, star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h_eq : c ⬝ᵥ (Bᵀ *ᵥ u) = u ⬝ᵥ (B *ᵥ c) := by
    rw [dotProduct_comm, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
      Matrix.dotProduct_mulVec]
  change c ⬝ᵥ (A *ᵥ c) - c ⬝ᵥ (Bᵀ *ᵥ u) = c ⬝ᵥ (A *ᵥ c) - u ⬝ᵥ (B *ᵥ c)
  rw [h_eq]

private lemma gprPosteriorCov_prior_quad {T n : Type*} [Fintype n] [DecidableEq T]
    {κ : T → T → ℝ} (hκ : IsCovarianceKernel κ) (X : n → T) (I : Finset T)
    (u : n → ℝ) (c : I → ℝ) :
    let B : Matrix n I ℝ := Matrix.of fun i j ↦ κ (X i) j.1
    let A : Matrix I I ℝ := Matrix.of fun i j ↦ κ i.1 j.1
    let idx : Finset T := Finset.univ.image X ∪ I
    let v : idx → ℝ := fun t ↦
      (∑ i : n, if X i = t.1 then -u i else 0) + (if ht : t.1 ∈ I then c ⟨t.1, ht⟩ else 0)
    star v ⬝ᵥ ((Matrix.of fun s t : idx ↦ κ s.1 t.1) *ᵥ v) =
      u ⬝ᵥ (kernelGramMatrix κ X *ᵥ u) - 2 * (u ⬝ᵥ (B *ᵥ c)) + c ⬝ᵥ (A *ᵥ c) := by
  intro B A idx v
  have hsum_v (g : T → ℝ) :
      (∑ t : idx, v t * g t.1) = (∑ i : n, (-u i) * g (X i)) + (∑ j : I, c j * g j.1) := by
    have hsplit : (∑ t : idx, v t * g t.1) =
        (∑ t : idx, (∑ i : n, if X i = t.1 then (-u i) * g t.1 else 0)) +
        (∑ t : idx, if ht : t.1 ∈ I then c ⟨t.1, ht⟩ * g t.1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [v]; split_ifs with ht <;> simp [add_mul, Finset.sum_mul]
    rw [hsplit]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_mem : X i ∈ idx :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ i))
      rw [Finset.sum_eq_single ⟨X i, hi_mem⟩]
      · simp
      · intro t _ ht; simp [show X i ≠ t.1 from fun h ↦ ht (Subtype.ext h.symm)]
      · intro hi_not; exact False.elim (hi_not (Finset.mem_univ _))
    · have hleft : (∑ t : idx, if ht : t.1 ∈ I then c ⟨t.1, ht⟩ * g t.1 else 0) =
          ∑ t ∈ idx, if ht : t ∈ I then c ⟨t, ht⟩ * g t else 0 :=
        Finset.sum_coe_sort idx (fun t ↦ if ht : t ∈ I then c ⟨t, ht⟩ * g t else 0)
      have hright : (∑ j : I, c j * g j.1) =
          ∑ j ∈ I, if hj : j ∈ I then c ⟨j, hj⟩ * g j else 0 := by
        rw [← Finset.sum_coe_sort I (fun j ↦ if hj : j ∈ I then c ⟨j, hj⟩ * g j else 0)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [j.2]
      rw [hleft, hright, ← Finset.sum_sdiff (Finset.subset_union_right : I ⊆ idx)]
      have hdiff_zero :
          (∑ t ∈ idx \ I, if ht : t ∈ I then c ⟨t, ht⟩ * g t else 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by simp [(Finset.mem_sdiff.mp ht).2]
      rw [hdiff_zero, zero_add]
  have hstep1 : star v ⬝ᵥ ((Matrix.of fun s t : idx ↦ κ s.1 t.1) *ᵥ v) =
      ∑ s : idx, v s * ∑ t : idx, v t * κ s.1 t.1 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun s _ ↦ congrArg (v s * ·)
      (Finset.sum_congr rfl fun t _ ↦ mul_comm _ _)
  rw [hstep1]
  have hinner : ∀ s : idx, (∑ t : idx, v t * κ s.1 t.1) =
      (∑ i : n, (-u i) * κ s.1 (X i)) + (∑ j : I, c j * κ s.1 j.1) :=
    fun s ↦ hsum_v (fun t ↦ κ s.1 t)
  simp_rw [hinner]
  have hsplit2 :
      (∑ s : idx, v s * ((∑ i : n, (-u i) * κ s.1 (X i)) + (∑ j : I, c j * κ s.1 j.1))) =
      (∑ i : n, (-u i) * ∑ s : idx, v s * κ s.1 (X i)) +
      (∑ j : I, c j * ∑ s : idx, v s * κ s.1 j.1) := by
    have h1 : ∀ s : idx, v s * ((∑ i : n, (-u i) * κ s.1 (X i)) + (∑ j : I, c j * κ s.1 j.1)) =
        (∑ i : n, (-u i) * (v s * κ s.1 (X i))) + (∑ j : I, c j * (v s * κ s.1 j.1)) := by
      intro s; rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset idx)) (t := (Finset.univ : Finset n)),
      Finset.sum_comm (s := (Finset.univ : Finset idx)) (t := (Finset.univ : Finset I))]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsplit2]
  have hsym_x : ∀ i : n, (∑ s : idx, v s * κ s.1 (X i)) =
      (∑ k : n, (-u k) * κ (X k) (X i)) + (∑ j : I, c j * κ j.1 (X i)) := fun i ↦ by
    simpa [hκ.symm] using hsum_v (fun s ↦ κ s (X i))
  have hsym_j : ∀ j : I, (∑ s : idx, v s * κ s.1 j.1) =
      (∑ i : n, (-u i) * κ (X i) j.1) + (∑ l : I, c l * κ l.1 j.1) := fun j ↦ by
    simpa [hκ.symm] using hsum_v (fun s ↦ κ s j.1)
  simp_rw [hsym_x, hsym_j]
  have hG_eq : (∑ i : n, (-u i) * ∑ k : n, (-u k) * κ (X k) (X i)) =
      u ⬝ᵥ (kernelGramMatrix κ X *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, kernelGramMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hA_eq : (∑ j : I, c j * ∑ l : I, c l * κ l.1 j.1) = c ⬝ᵥ (A *ᵥ c) := by
    simp only [dotProduct, Matrix.mulVec, A, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hB_eq1 : (∑ i : n, (-u i) * ∑ j : I, c j * κ j.1 (X i)) = -(u ⬝ᵥ (B *ᵥ c)) := by
    simp only [dotProduct, Matrix.mulVec, B, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hκ.symm j.1 (X i), mul_comm]
  have hB_eq2 : (∑ j : I, c j * ∑ i : n, (-u i) * κ (X i) j.1) = -(u ⬝ᵥ (B *ᵥ c)) := by
    simp only [dotProduct, Matrix.mulVec, B, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    simp_rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [mul_add, Finset.sum_add_distrib, hG_eq, hA_eq, hB_eq1, hB_eq2]; ring

/-- The GPR posterior predictive covariance `gprPosteriorCov κ X χ` is a valid covariance kernel
whenever `κ` is a covariance kernel and `gprNoiseMatrix κ X χ` is positive definite. -/
theorem isCovarianceKernel_gprPosteriorCov {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} (hκ : IsCovarianceKernel κ) {X : n → T} {χ : ℝ}
    (hKy : (gprNoiseMatrix κ X χ).PosDef) :
    IsCovarianceKernel (gprPosteriorCov κ X χ) := by
  classical
  intro I
  let K := gprNoiseMatrix κ X χ
  let B : Matrix n I ℝ := Matrix.of fun i j ↦ κ (X i) j.1
  have hK_mul_KInv : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hKy.det_pos.ne'.isUnit
  have hHerm : (Matrix.of fun i j : I ↦ gprPosteriorCov κ X χ i.1 j.1).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp only [Matrix.of_apply, star_trivial]
    rw [gprPosteriorCov_eq_gpPosteriorCov hκ.symm, gpPosteriorCov_symm hκ.symm,
      ← gprPosteriorCov_eq_gpPosteriorCov hκ.symm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun c ↦ ?_
  let u : n → ℝ := K⁻¹ *ᵥ (B *ᵥ c)
  have hKu : K *ᵥ u = B *ᵥ c := by
    rw [show u = K⁻¹ *ᵥ (B *ᵥ c) from rfl, Matrix.mulVec_mulVec, hK_mul_KInv, Matrix.one_mulVec]
  let idx : Finset T := Finset.univ.image X ∪ I
  let v : idx → ℝ := fun t ↦
    (∑ i : n, if X i = t.1 then -u i else 0) + (if ht : t.1 ∈ I then c ⟨t.1, ht⟩ else 0)
  have hGram : 0 ≤ star v ⬝ᵥ ((Matrix.of fun s t : idx ↦ κ s.1 t.1) *ᵥ v) :=
    (hκ idx).dotProduct_mulVec_nonneg v
  have hQuad := gprPosteriorCov_prior_quad hκ X I u c
  dsimp only at hQuad
  have hDiff : u ⬝ᵥ (kernelGramMatrix κ X *ᵥ u) ≤ u ⬝ᵥ (K *ᵥ u) := by
    have hK_eq : K *ᵥ u = kernelGramMatrix κ X *ᵥ u + χ ^ 2 • u := by
      ext i
      simp [K, gprNoiseMatrix_apply, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib,
        Matrix.one_apply]
    have hdot_le : u ⬝ᵥ (χ ^ 2 • u) = χ ^ 2 * (u ⬝ᵥ u) := by simp [dotProduct_smul]
    have hu_self_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    have hnn : 0 ≤ χ ^ 2 * (u ⬝ᵥ u) := mul_nonneg (sq_nonneg χ) hu_self_nn
    rw [hK_eq, dotProduct_add, hdot_le]; linarith
  have hTarget := gprPosteriorCov_quad_eq hκ X χ I c
  dsimp only at hTarget
  have hQuad_K : u ⬝ᵥ (K *ᵥ u) = u ⬝ᵥ (B *ᵥ c) := by rw [hKu]
  rw [hTarget]; linarith

/-- Canonical posterior Gaussian process law
$\mathrm{GP}(m^*(\cdot), c^*(\cdot, \cdot))$ constructed via `gaussianProcessLaw`. -/
noncomputable def gprPosteriorLaw {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} (hκ : IsCovarianceKernel κ) {X : n → T} (y : n → ℝ) {χ : ℝ}
    (hKy : (gprNoiseMatrix κ X χ).PosDef) : Measure (T → ℝ) :=
  gaussianProcessLaw (gprPosteriorMean κ X y χ) (gprPosteriorCov κ X χ)
    (isCovarianceKernel_gprPosteriorCov hκ hKy)

/-- Definitional unfolding of `gprPosteriorLaw` in terms of `gaussianProcessLaw`. -/
theorem gprPosteriorLaw_def {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} (hκ : IsCovarianceKernel κ) {X : n → T} (y : n → ℝ) {χ : ℝ}
    (hKy : (gprNoiseMatrix κ X χ).PosDef) :
    gprPosteriorLaw hκ y hKy =
      gaussianProcessLaw (gprPosteriorMean κ X y χ) (gprPosteriorCov κ X χ)
        (isCovarianceKernel_gprPosteriorCov hκ hKy) := rfl

/-- The coordinate process on `gprPosteriorLaw` is a Gaussian process. -/
theorem isGaussianProcess_gprPosteriorLaw {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} (hκ : IsCovarianceKernel κ) {X : n → T} (y : n → ℝ) {χ : ℝ}
    (hKy : (gprNoiseMatrix κ X χ).PosDef) :
    IsGaussianProcess (fun s (ω : T → ℝ) ↦ ω s) (gprPosteriorLaw hκ y hKy) :=
  isGaussianProcess_eval_gaussianProcessLaw _ _ _

/-- The mean of coordinate `s` under `gprPosteriorLaw` equals `gprPosteriorMean κ X y χ s`. -/
theorem integral_gprPosteriorLaw {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} (hκ : IsCovarianceKernel κ) {X : n → T} (y : n → ℝ) {χ : ℝ}
    (hKy : (gprNoiseMatrix κ X χ).PosDef) (s : T) :
    ∫ ω, ω s ∂gprPosteriorLaw hκ y hKy = gprPosteriorMean κ X y χ s :=
  integral_eval_gaussianProcessLaw _ _ _ s

/-- The covariance between coordinates `s` and `s'` under `gprPosteriorLaw` equals
`gprPosteriorCov κ X χ s s'`. -/
theorem covariance_gprPosteriorLaw {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} (hκ : IsCovarianceKernel κ) {X : n → T} (y : n → ℝ) {χ : ℝ}
    (hKy : (gprNoiseMatrix κ X χ).PosDef) (s s' : T) :
    cov[fun ω ↦ ω s, fun ω ↦ ω s'; gprPosteriorLaw hκ y hKy] =
      gprPosteriorCov κ X χ s s' :=
  covariance_eval_gaussianProcessLaw _ _ _ s s'

end PosteriorFormulas

section OrthogonalConditioning

private lemma gprPosteriorMean_eq_sum_weights {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} {X : n → T} {χ : ℝ}
    (hsym : (gprNoiseMatrix κ X χ).IsSymm) (y : n → ℝ) (s : T) :
    gprPosteriorMean κ X y χ s =
      ∑ i : n, ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s) i * y i := by
  have hinv_sym : ((gprNoiseMatrix κ X χ)⁻¹)ᵀ = (gprNoiseMatrix κ X χ)⁻¹ := hsym.inv.eq
  rw [gprPosteriorMean_def, dotProduct_comm]
  calc
    ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ y) ⬝ᵥ kernelCrossVec κ X s
        = (y ᵥ* ((gprNoiseMatrix κ X χ)⁻¹)ᵀ) ⬝ᵥ kernelCrossVec κ X s := by
      rw [← Matrix.vecMul_transpose]
    _ = y ⬝ᵥ (((gprNoiseMatrix κ X χ)⁻¹)ᵀ *ᵥ kernelCrossVec κ X s) := by
      rw [Matrix.dotProduct_mulVec]
    _ = y ⬝ᵥ ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s) := by rw [hinv_sym]
    _ = ∑ i : n, ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s) i * y i := by
      rw [dotProduct_comm]; rfl

/-- Orthogonality of the GPR innovation/residual process
`r s ω = f s ω - gprPosteriorMean κ X (fun i ↦ yObs i ω) χ s` to every observation
`yObs i` under `f ~ GP(0, κ)` and independent centered noise `ε`. -/
theorem covariance_gprResidual_obs_eq_zero {T n Ω : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P)
    {κ : T → T → ℝ} (hf_cov : ∀ s t, cov[f s, f t; P] = κ s t)
    {ε : n → Ω → ℝ} (hε : IsGaussianProcess ε P) {χ : ℝ}
    (hε_cov : ∀ i j, cov[ε i, ε j; P] = χ ^ 2 * (1 : Matrix n n ℝ) i j)
    (hindep : IndepFun (fun ω t ↦ f t ω) (fun ω i ↦ ε i ω) P)
    (X : n → T) (hKy : (gprNoiseMatrix κ X χ).PosDef) (s : T) (i : n) :
    cov[fun ω ↦ f s ω - gprPosteriorMean κ X (fun j ↦ f (X j) ω + ε j ω) χ s,
      fun ω ↦ f (X i) ω + ε i ω; P] = 0 := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let yObs : n → Ω → ℝ := fun j ω ↦ f (X j) ω + ε j ω
  have hy_mem : ∀ j, MemLp (yObs j) 2 P := fun j ↦
    (memLp_two_of_isGaussianProcess hf (X j)).add (memLp_two_of_isGaussianProcess hε j)
  have hf_mem : MemLp (f s) 2 P := memLp_two_of_isGaussianProcess hf s
  let w : n → ℝ := (gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s
  have hmean_eq : (fun ω ↦ gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s) =
      fun ω ↦ ∑ j : n, w j * yObs j ω := by
    ext ω; exact gprPosteriorMean_eq_sum_weights hKy.isHermitian.isSymm (fun j ↦ yObs j ω) s
  have hsum_mem : MemLp (fun ω ↦ ∑ j : n, w j * yObs j ω) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hy_mem j).const_mul (w j)
  have hcov_fy : cov[f s, yObs i; P] = κ s (X i) := by
    have hind_si : IndepFun (f s) (ε i) P :=
      hindep.comp (measurable_pi_apply s) (measurable_pi_apply i)
    have hcov_fε : cov[f s, ε i; P] = 0 :=
      hind_si.covariance_eq_zero hf_mem (memLp_two_of_isGaussianProcess hε i)
    change cov[f s, f (X i) + ε i; P] = _
    rw [covariance_add_right hf_mem (memLp_two_of_isGaussianProcess hf (X i))
      (memLp_two_of_isGaussianProcess hε i), hf_cov s (X i), hcov_fε, add_zero]
  have hr_eq : (fun ω ↦ f s ω - gprPosteriorMean κ X (fun j ↦ f (X j) ω + ε j ω) χ s) =
      fun ω ↦ f s ω - ∑ j : n, w j * yObs j ω := by
    ext ω; exact congrArg (f s ω - ·) (congrFun hmean_eq ω)
  rw [hr_eq, covariance_fun_sub_left hf_mem hsum_mem (hy_mem i),
    covariance_fun_sum_left (fun j ↦ (hy_mem j).const_mul (w j)) (hy_mem i)]
  have hterm : ∀ j : n, cov[fun ω ↦ w j * yObs j ω, yObs i; P] =
      w j * gprNoiseMatrix κ X χ j i := fun j ↦ by
    rw [covariance_const_mul_left, covariance_noisyObs hf hf_cov hε hε_cov hindep X j i]
  simp_rw [hterm]
  have hK_inv : (gprNoiseMatrix κ X χ) * (gprNoiseMatrix κ X χ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hKy.det_pos.ne'.isUnit
  have hK_sym : (gprNoiseMatrix κ X χ)ᵀ = gprNoiseMatrix κ X χ := hKy.isHermitian.isSymm.eq
  have hsum_eq : (∑ j : n, w j * gprNoiseMatrix κ X χ j i) = κ s (X i) := by
    have hmul : (gprNoiseMatrix κ X χ) *ᵥ w = kernelCrossVec κ X s := by
      rw [show w = (gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s from rfl,
        Matrix.mulVec_mulVec, hK_inv, Matrix.one_mulVec]
    have hi := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct, kernelCrossVec_apply] at hi
    calc
      (∑ j : n, w j * gprNoiseMatrix κ X χ j i)
          = ∑ j : n, gprNoiseMatrix κ X χ i j * w j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hji : gprNoiseMatrix κ X χ j i = gprNoiseMatrix κ X χ i j := by
          simpa using congrFun (congrFun hK_sym i) j
        rw [hji, mul_comm]
      _ = κ s (X i) := hi
  change cov[f s, yObs i; P] - (∑ j : n, w j * gprNoiseMatrix κ X χ j i) = 0
  rw [hcov_fy, hsum_eq, sub_self]

private lemma isGaussianProcess_sumElim {T n Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P)
    {ε : n → Ω → ℝ} (hε : IsGaussianProcess ε P)
    (hindep : IndepFun (fun ω t ↦ f t ω) (fun ω i ↦ ε i ω) P) :
    IsGaussianProcess (Sum.elim f ε) P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  classical
  refine ⟨fun I ↦ ?_⟩
  let IT : Finset T := I.preimage Sum.inl Sum.inl_injective.injOn
  let In : Finset n := I.preimage Sum.inr Sum.inr_injective.injOn
  have hindI : IndepFun (fun ω (t : IT) ↦ f t.1 ω) (fun ω (i : In) ↦ ε i.1 ω) P := by
    have h1 : (fun ω (t : IT) ↦ f t.1 ω) =
        (fun (g : T → ℝ) (t : IT) ↦ g t.1) ∘ (fun ω t ↦ f t ω) := rfl
    have h2 : (fun ω (i : In) ↦ ε i.1 ω) =
        (fun (g : n → ℝ) (i : In) ↦ g i.1) ∘ (fun ω i ↦ ε i ω) := rfl
    rw [h1, h2]
    exact hindep.comp (Measurable.of_eval fun t ↦ measurable_pi_apply t.1)
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
  let Lmap : (IT → ℝ) × (In → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun p x := match hx : x.1 with
        | Sum.inl t => p.1 ⟨t, Finset.mem_preimage.mpr (hx ▸ x.2)⟩
        | Sum.inr i => p.2 ⟨i, Finset.mem_preimage.mpr (hx ▸ x.2)⟩
      map_add' p q := by ext ⟨x, hx⟩; cases x <;> rfl
      map_smul' c p := by ext ⟨x, hx⟩; cases x <;> rfl }
  let L : (IT → ℝ) × (In → ℝ) →L[ℝ] (I → ℝ) :=
    { toLinearMap := Lmap
      cont := continuous_pi fun x ↦ by
        cases hx : x.1 with
        | inl t =>
          have heq : (fun p : (IT → ℝ) × (In → ℝ) ↦ Lmap.toFun p x) =
              fun p ↦ p.1 ⟨t, Finset.mem_preimage.mpr (hx ▸ x.2)⟩ := by
            ext p; dsimp [Lmap]; split <;> rename_i h
            · cases h.symm.trans hx; rfl
            · exact False.elim (Sum.inl_ne_inr (hx.symm.trans h))
          rw [heq]; exact (continuous_apply _).comp continuous_fst
        | inr i =>
          have heq : (fun p : (IT → ℝ) × (In → ℝ) ↦ Lmap.toFun p x) =
              fun p ↦ p.2 ⟨i, Finset.mem_preimage.mpr (hx ▸ x.2)⟩ := by
            ext p; dsimp [Lmap]; split <;> rename_i h
            · exact False.elim (Sum.inr_ne_inl (hx.symm.trans h))
            · cases h.symm.trans hx; rfl
          rw [heq]; exact (continuous_apply _).comp continuous_snd }
  have hcomp : (fun ω ↦ I.restrict (Sum.elim f ε · ω)) =
      L ∘ (fun ω ↦ (fun (t : IT) ↦ f t.1 ω, fun (i : In) ↦ ε i.1 ω)) := by
    ext ω ⟨x, hx⟩; cases x <;> rfl
  rw [hcomp]
  exact (hindI.hasGaussianLaw (hX := hf.hasGaussianLaw IT) (hY := hε.hasGaussianLaw In)).map L

/-- Joint Gaussianity of the innovation residual process and noisy observations implies full
stochastic independence between the residual process `s ↦ f s - m*(s)` and the observation vector
`yObs`. -/
theorem indepFun_gprResidual_obs {T n Ω : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P)
    {κ : T → T → ℝ} (hf_cov : ∀ s t, cov[f s, f t; P] = κ s t)
    {ε : n → Ω → ℝ} (hε : IsGaussianProcess ε P) {χ : ℝ}
    (hε_cov : ∀ i j, cov[ε i, ε j; P] = χ ^ 2 * (1 : Matrix n n ℝ) i j)
    (hindep : IndepFun (fun ω t ↦ f t ω) (fun ω i ↦ ε i ω) P)
    (X : n → T) (hKy : (gprNoiseMatrix κ X χ).PosDef) :
    IndepFun
      (fun ω s ↦ f s ω - gprPosteriorMean κ X (fun j ↦ f (X j) ω + ε j ω) χ s)
      (fun ω i ↦ f (X i) ω + ε i ω) P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  classical
  let yObs : n → Ω → ℝ := fun j ω ↦ f (X j) ω + ε j ω
  let r : T → Ω → ℝ := fun s ω ↦ f s ω - gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s
  have hZ : IsGaussianProcess (Sum.elim f ε) P := isGaussianProcess_sumElim hf hε hindep
  have hJoint : IsGaussianProcess (Sum.elim r yObs) P := by
    refine hZ.of_isGaussianProcess fun u ↦ ?_
    cases u with
    | inl s =>
      let J : Finset (T ⊕ n) :=
        insert (Sum.inl s) (Finset.univ.image (fun j : n ↦ Sum.inl (X j)) ∪
          Finset.univ.image (fun j : n ↦ Sum.inr j))
      let w : n → ℝ := (gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s
      have hin_L : ∀ j : n, Sum.inl (X j) ∈ J := fun j ↦
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      have hin_R : ∀ j : n, Sum.inr j ∈ J := fun j ↦
        Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      let L : (J → ℝ) →L[ℝ] ℝ :=
        { toFun z := z ⟨Sum.inl s, Finset.mem_insert_self _ _⟩ -
            ∑ j : n, w j * (z ⟨Sum.inl (X j), hin_L j⟩ + z ⟨Sum.inr j, hin_R j⟩)
          map_add' z₁ z₂ := by
            simp only [Pi.add_apply]
            have hs : ∑ j : n, w j * ((z₁ ⟨Sum.inl (X j), hin_L j⟩ +
                z₂ ⟨Sum.inl (X j), hin_L j⟩) + (z₁ ⟨Sum.inr j, hin_R j⟩ +
                z₂ ⟨Sum.inr j, hin_R j⟩)) =
                (∑ j : n, w j * (z₁ ⟨Sum.inl (X j), hin_L j⟩ + z₁ ⟨Sum.inr j, hin_R j⟩)) +
                (∑ j : n, w j * (z₂ ⟨Sum.inl (X j), hin_L j⟩ + z₂ ⟨Sum.inr j, hin_R j⟩)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hs]; ring
          map_smul' c z := by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hs : ∑ j : n, w j * (c * z ⟨Sum.inl (X j), hin_L j⟩ +
                c * z ⟨Sum.inr j, hin_R j⟩) =
                c * ∑ j : n, w j * (z ⟨Sum.inl (X j), hin_L j⟩ + z ⟨Sum.inr j, hin_R j⟩) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hs]; ring }
      refine ⟨J, L, fun ω ↦ ?_⟩
      change r s ω = L (J.restrict (Sum.elim f ε · ω))
      simp only [r, L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Finset.restrict_def, Sum.elim_inl, Sum.elim_inr]
      rw [gprPosteriorMean_eq_sum_weights hKy.isHermitian.isSymm (fun j ↦ yObs j ω) s]
    | inr i =>
      let J : Finset (T ⊕ n) := {Sum.inl (X i), Sum.inr i}
      let L : (J → ℝ) →L[ℝ] ℝ :=
        { toFun z := z ⟨Sum.inl (X i), by simp [J]⟩ + z ⟨Sum.inr i, by simp [J]⟩
          map_add' z₁ z₂ := by simp only [Pi.add_apply]; ring
          map_smul' c z := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      refine ⟨J, L, fun ω ↦ ?_⟩
      simp [L, yObs]
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero hJoint ?_ ?_ ?_
  · intro s
    have hmean_eq : (fun ω ↦ gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s) =
        fun ω ↦ ∑ j : n, ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s) j * yObs j ω := by
      ext ω; exact gprPosteriorMean_eq_sum_weights hKy.isHermitian.isSymm (fun j ↦ yObs j ω) s
    have hr_eq : (fun ω ↦ r s ω) = fun ω ↦ f s ω -
        ∑ j : n, ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s) j * yObs j ω := by
      ext ω; exact congrArg (f s ω - ·) (congrFun hmean_eq ω)
    change AEMeasurable (fun ω ↦ r s ω) P
    rw [hr_eq]
    have hsum_ae : AEMeasurable
        (fun ω ↦ ∑ j : n, ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s) j * yObs j ω) P := by
      have hfin : AEMeasurable
          (∑ j : n, fun ω ↦ ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s) j * yObs j ω) P :=
        Finset.aemeasurable_sum Finset.univ
          fun j _ ↦ ((hf.aemeasurable (X j)).add (hε.aemeasurable j)).const_mul _
      convert hfin using 1
      ext ω; simp [Finset.sum_apply]
    exact (hf.aemeasurable s).sub hsum_ae
  · intro i
    exact (hf.aemeasurable (X i)).add (hε.aemeasurable i)
  · intro s i
    exact covariance_gprResidual_obs_eq_zero hf hf_cov hε hε_cov hindep X hKy s i

/-- The innovation residual `r s ω = f s ω - gprPosteriorMean κ X (fun i ↦ yObs i ω) χ s` has
expectation `0`. -/
theorem integral_gprResidual_eq_zero {T n Ω : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P)
    (hf_mean : ∀ t, ∫ ω, f t ω ∂P = 0)
    (κ : T → T → ℝ)
    {ε : n → Ω → ℝ} (hε : IsGaussianProcess ε P)
    (hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (X : n → T) {χ : ℝ} (hKy : (gprNoiseMatrix κ X χ).PosDef) (s : T) :
    ∫ ω, f s ω - gprPosteriorMean κ X (fun j ↦ f (X j) ω + ε j ω) χ s ∂P = 0 := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let yObs : n → Ω → ℝ := fun j ω ↦ f (X j) ω + ε j ω
  let w : n → ℝ := (gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s
  have hmean_eq : (fun ω ↦ gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s) =
      fun ω ↦ ∑ j : n, w j * yObs j ω := by
    ext ω; exact gprPosteriorMean_eq_sum_weights hKy.isHermitian.isSymm (fun j ↦ yObs j ω) s
  have hy_int : ∀ j, Integrable (fun ω ↦ w j * yObs j ω) P := fun j ↦
    ((hf.hasGaussianLaw_eval (X j)).integrable.add
      (hε.hasGaussianLaw_eval j).integrable).const_mul _
  have hr_eq : (fun ω ↦ f s ω - gprPosteriorMean κ X (fun j ↦ f (X j) ω + ε j ω) χ s) =
      fun ω ↦ f s ω - ∑ j : n, w j * yObs j ω := by
    ext ω; exact congrArg (f s ω - ·) (congrFun hmean_eq ω)
  rw [hr_eq, integral_sub (hf.hasGaussianLaw_eval s).integrable
      (integrable_finsetSum _ fun j _ ↦ hy_int j),
    hf_mean s, integral_finsetSum _ fun j _ ↦ hy_int j]
  have hterm : ∀ j : n, ∫ ω, w j * yObs j ω ∂P = 0 := fun j ↦ by
    rw [integral_const_mul, integral_noisyObs_eq_zero hf hf_mean hε hε_mean X j, mul_zero]
  simp [hterm]

/-- Covariance of the innovation residual `r s ω = f s ω - m*(s)` equals
`gprPosteriorCov κ X χ s s'`. -/
theorem covariance_gprResidual {T n Ω : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P)
    {κ : T → T → ℝ} (hf_cov : ∀ s t, cov[f s, f t; P] = κ s t)
    {ε : n → Ω → ℝ} (hε : IsGaussianProcess ε P) {χ : ℝ}
    (hε_cov : ∀ i j, cov[ε i, ε j; P] = χ ^ 2 * (1 : Matrix n n ℝ) i j)
    (hindep : IndepFun (fun ω t ↦ f t ω) (fun ω i ↦ ε i ω) P)
    (X : n → T) (hKy : (gprNoiseMatrix κ X χ).PosDef) (s s' : T) :
    cov[fun ω ↦ f s ω - gprPosteriorMean κ X (fun j ↦ f (X j) ω + ε j ω) χ s,
      fun ω ↦ f s' ω - gprPosteriorMean κ X (fun j ↦ f (X j) ω + ε j ω) χ s'; P] =
      gprPosteriorCov κ X χ s s' := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hκ_symm : ∀ a b : T, κ a b = κ b a := fun a b ↦ by
    rw [← hf_cov a b, ← hf_cov b a, covariance_comm]
  let yObs : n → Ω → ℝ := fun j ω ↦ f (X j) ω + ε j ω
  let w : n → ℝ := (gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s
  let w' : n → ℝ := (gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s'
  have hy_mem : ∀ j, MemLp (yObs j) 2 P := fun j ↦
    (memLp_two_of_isGaussianProcess hf (X j)).add (memLp_two_of_isGaussianProcess hε j)
  have hf_mem : MemLp (f s) 2 P := memLp_two_of_isGaussianProcess hf s
  have hf'_mem : MemLp (f s') 2 P := memLp_two_of_isGaussianProcess hf s'
  have hm'_eq : (fun ω ↦ gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s') =
      fun ω ↦ ∑ j : n, w' j * yObs j ω := by
    ext ω; exact gprPosteriorMean_eq_sum_weights hKy.isHermitian.isSymm (fun j ↦ yObs j ω) s'
  have hm'_mem : MemLp (fun ω ↦ gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s') 2 P := by
    rw [hm'_eq]; exact memLp_finsetSum Finset.univ fun j _ ↦ (hy_mem j).const_mul (w' j)
  have hm_eq : (fun ω ↦ gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s) =
      fun ω ↦ ∑ j : n, w j * yObs j ω := by
    ext ω; exact gprPosteriorMean_eq_sum_weights hKy.isHermitian.isSymm (fun j ↦ yObs j ω) s
  have hm_mem : MemLp (fun ω ↦ gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s) 2 P := by
    rw [hm_eq]; exact memLp_finsetSum Finset.univ fun j _ ↦ (hy_mem j).const_mul (w j)
  let r : T → Ω → ℝ := fun t ω ↦ f t ω - gprPosteriorMean κ X (fun j ↦ yObs j ω) χ t
  have hr_mem : MemLp (r s) 2 P := hf_mem.sub hm_mem
  have hcov_rm' : cov[r s, fun ω ↦ gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s'; P] = 0 := by
    rw [hm'_eq, covariance_fun_sum_right (fun j ↦ (hy_mem j).const_mul (w' j)) hr_mem]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [covariance_const_mul_right,
      covariance_gprResidual_obs_eq_zero hf hf_cov hε hε_cov hindep X hKy s j, mul_zero]
  have hcov_r_eq : cov[r s, r s'; P] = cov[r s, f s'; P] := by
    change cov[r s, fun ω ↦ f s' ω - gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s'; P] = _
    rw [covariance_fun_sub_right hr_mem hf'_mem hm'_mem, hcov_rm', sub_zero]
  have hcov_yf' : ∀ j : n, cov[yObs j, f s'; P] = κ (X j) s' := fun j ↦ by
    have hind_js' : IndepFun (ε j) (f s') P :=
      (hindep.comp (measurable_pi_apply s') (measurable_pi_apply j)).symm
    have hcov_εf : cov[ε j, f s'; P] = 0 :=
      hind_js'.covariance_eq_zero (memLp_two_of_isGaussianProcess hε j) hf'_mem
    change cov[f (X j) + ε j, f s'; P] = _
    rw [covariance_add_left (memLp_two_of_isGaussianProcess hf (X j))
      (memLp_two_of_isGaussianProcess hε j) hf'_mem, hf_cov (X j) s', hcov_εf, add_zero]
  have hr_sub : r s = fun ω ↦ f s ω - ∑ j : n, w j * yObs j ω := by
    ext ω; exact congrArg (f s ω - ·) (congrFun hm_eq ω)
  rw [show cov[fun ω ↦ f s ω - gprPosteriorMean κ X (fun j ↦ f (X j) ω + ε j ω) χ s,
      fun ω ↦ f s' ω - gprPosteriorMean κ X (fun j ↦ f (X j) ω + ε j ω) χ s'; P] =
      cov[r s, r s'; P] from rfl, hcov_r_eq, hr_sub,
    covariance_fun_sub_left hf_mem (memLp_finsetSum Finset.univ fun j _ ↦
      (hy_mem j).const_mul (w j)) hf'_mem,
    covariance_fun_sum_left (fun j ↦ (hy_mem j).const_mul (w j)) hf'_mem, hf_cov s s',
    gprPosteriorCov_def]
  congr 1
  have hsym_inv : ((gprNoiseMatrix κ X χ)⁻¹)ᵀ = (gprNoiseMatrix κ X χ)⁻¹ :=
    hKy.isHermitian.isSymm.inv.eq
  have hdot : dotProduct (kernelCrossVec κ X s)
      ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s') =
      ∑ j : n, w j * κ (X j) s' := by
    rw [dotProduct_comm]
    calc
      ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s') ⬝ᵥ kernelCrossVec κ X s
          = (kernelCrossVec κ X s' ᵥ* ((gprNoiseMatrix κ X χ)⁻¹)ᵀ) ⬝ᵥ kernelCrossVec κ X s := by
        rw [← Matrix.vecMul_transpose]
      _ = kernelCrossVec κ X s' ⬝ᵥ
            (((gprNoiseMatrix κ X χ)⁻¹)ᵀ *ᵥ kernelCrossVec κ X s) := by
        rw [Matrix.dotProduct_mulVec]
      _ = kernelCrossVec κ X s' ⬝ᵥ w := by rw [hsym_inv]
      _ = ∑ j : n, w j * κ (X j) s' := by
        simp only [dotProduct, kernelCrossVec_apply]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hκ_symm s' (X j), mul_comm]
  rw [hdot]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, hcov_yf' j]

private lemma gprResidual_add_linear_mse_eq {T n Ω : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P)
    (hf_mean : ∀ t, ∫ ω, f t ω ∂P = 0)
    {κ : T → T → ℝ} (hf_cov : ∀ s t, cov[f s, f t; P] = κ s t)
    {ε : n → Ω → ℝ} (hε : IsGaussianProcess ε P)
    (hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0) {χ : ℝ}
    (hε_cov : ∀ i j, cov[ε i, ε j; P] = χ ^ 2 * (1 : Matrix n n ℝ) i j)
    (hindep : IndepFun (fun ω t ↦ f t ω) (fun ω i ↦ ε i ω) P)
    (X : n → T) (hKy : (gprNoiseMatrix κ X χ).PosDef) (s : T) (c : n → ℝ) :
    ∫ ω, (f s ω - dotProduct c (fun i ↦ f (X i) ω + ε i ω)) ^ 2 ∂P =
      (∫ ω, (f s ω - gprPosteriorMean κ X (fun i ↦ f (X i) ω + ε i ω) χ s) ^ 2 ∂P) +
      (((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s - c) ⬝ᵥ
        (gprNoiseMatrix κ X χ *ᵥ
          ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s - c))) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let yObs : n → Ω → ℝ := fun j ω ↦ f (X j) ω + ε j ω
  let w : n → ℝ := (gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s
  let r : Ω → ℝ := fun ω ↦ f s ω - gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s
  let diff : Ω → ℝ := fun ω ↦ ∑ j : n, (w j - c j) * yObs j ω
  have hy_mem : ∀ j, MemLp (yObs j) 2 P := fun j ↦
    (memLp_two_of_isGaussianProcess hf (X j)).add (memLp_two_of_isGaussianProcess hε j)
  have hf_mem : MemLp (f s) 2 P := memLp_two_of_isGaussianProcess hf s
  have hm_eq : (fun ω ↦ gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s) =
      fun ω ↦ ∑ j : n, w j * yObs j ω := by
    ext ω; exact gprPosteriorMean_eq_sum_weights hKy.isHermitian.isSymm (fun j ↦ yObs j ω) s
  have hr_mem : MemLp r 2 P := by
    have hr_sub : r = fun ω ↦ f s ω - ∑ j : n, w j * yObs j ω := by
      ext ω; exact congrArg (f s ω - ·) (congrFun hm_eq ω)
    rw [hr_sub]
    exact hf_mem.sub (memLp_finsetSum Finset.univ fun j _ ↦ (hy_mem j).const_mul (w j))
  have hdiff_mem : MemLp diff 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hy_mem j).const_mul (w j - c j)
  have hdecomp : (fun ω ↦ f s ω - dotProduct c (fun i ↦ yObs i ω)) = fun ω ↦ r ω + diff ω := by
    ext ω; have hmean_ω := congrFun hm_eq ω
    dsimp [r, diff, dotProduct]; rw [hmean_ω]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
  have hr_mean : ∫ ω, r ω ∂P = 0 :=
    integral_gprResidual_eq_zero hf hf_mean κ hε hε_mean X hKy s
  have hdiff_mean : ∫ ω, diff ω ∂P = 0 := by
    rw [show diff = fun ω ↦ ∑ j : n, (w j - c j) * yObs j ω from rfl,
      integral_finsetSum Finset.univ (f := fun j ω ↦ (w j - c j) * yObs j ω) fun j _ ↦
        ((hf.hasGaussianLaw_eval (X j)).integrable.add
          (hε.hasGaussianLaw_eval j).integrable).const_mul _]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, integral_noisyObs_eq_zero hf hf_mean hε hε_mean X j, mul_zero]
  have hcov_zero : cov[r, diff; P] = 0 := by
    dsimp [diff]; rw [covariance_fun_sum_right (fun j ↦ (hy_mem j).const_mul (w j - c j)) hr_mem]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [covariance_const_mul_right,
      covariance_gprResidual_obs_eq_zero hf hf_cov hε hε_cov hindep X hKy s j, mul_zero]
  have hprod_int : ∫ ω, r ω * diff ω ∂P = 0 := by
    have hcov_eq := covariance_eq_sub hr_mem hdiff_mem
    rw [hr_mean, hdiff_mean, mul_zero, sub_zero] at hcov_eq
    exact hcov_eq.symm.trans hcov_zero
  have hr2_int : Integrable (fun ω ↦ r ω ^ 2) P := hr_mem.integrable_sq
  have hdiff2_int : Integrable (fun ω ↦ diff ω ^ 2) P := hdiff_mem.integrable_sq
  have hrdiff_int : Integrable (fun ω ↦ 2 * (r ω * diff ω)) P :=
    (hr_mem.integrable_mul hdiff_mem).const_mul 2
  have hsq : (fun ω ↦ (r ω + diff ω) ^ 2) =
      fun ω ↦ (r ω ^ 2 + 2 * (r ω * diff ω)) + diff ω ^ 2 := by
    ext ω; ring
  have hvar_diff : ∫ ω, diff ω ^ 2 ∂P = (w - c) ⬝ᵥ (gprNoiseMatrix κ X χ *ᵥ (w - c)) := by
    have hvar := variance_of_integral_eq_zero hdiff_mem.aemeasurable hdiff_mean
    rw [← hvar]; dsimp [diff]; rw [variance_fun_sum fun j ↦ (hy_mem j).const_mul (w j - c j)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_noisyObs hf hf_cov hε hε_cov hindep X i j, Pi.sub_apply]
    change (w i - c i) * ((w j - c j) * gprNoiseMatrix κ X χ i j) =
      (w i - c i) * (gprNoiseMatrix κ X χ i j * (w j - c j))
    ring
  have hlhs : (fun ω ↦ (f s ω - dotProduct c (fun i ↦ f (X i) ω + ε i ω)) ^ 2) =
      fun ω ↦ (r ω + diff ω) ^ 2 := by
    ext ω; exact congrArg (· ^ 2) (congrFun hdecomp ω)
  rw [hlhs, hsq, integral_add (f := fun ω ↦ r ω ^ 2 + 2 * (r ω * diff ω))
      (g := fun ω ↦ diff ω ^ 2) (hr2_int.add hrdiff_int) hdiff2_int,
    integral_add (f := fun ω ↦ r ω ^ 2) (g := fun ω ↦ 2 * (r ω * diff ω)) hr2_int hrdiff_int,
    integral_const_mul, hprod_int, mul_zero, add_zero, hvar_diff]

/-- Unique minimum-MSE optimality of the GPR posterior mean among all linear predictors
`c ⬝ᵥ yObs` for `f ~ GP(0, κ)` with independent centered noise `ε`. -/
theorem mse_gprPosteriorMean_le {T n Ω : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P)
    (hf_mean : ∀ t, ∫ ω, f t ω ∂P = 0)
    {κ : T → T → ℝ} (hf_cov : ∀ s t, cov[f s, f t; P] = κ s t)
    {ε : n → Ω → ℝ} (hε : IsGaussianProcess ε P)
    (hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0) {χ : ℝ}
    (hε_cov : ∀ i j, cov[ε i, ε j; P] = χ ^ 2 * (1 : Matrix n n ℝ) i j)
    (hindep : IndepFun (fun ω t ↦ f t ω) (fun ω i ↦ ε i ω) P)
    (X : n → T) (hKy : (gprNoiseMatrix κ X χ).PosDef) (s : T) (c : n → ℝ) :
    ∫ ω, (f s ω - gprPosteriorMean κ X (fun i ↦ f (X i) ω + ε i ω) χ s) ^ 2 ∂P ≤
      ∫ ω, (f s ω - dotProduct c (fun i ↦ f (X i) ω + ε i ω)) ^ 2 ∂P := by
  rw [gprResidual_add_linear_mse_eq hf hf_mean hf_cov hε hε_mean hε_cov hindep X hKy s c]
  have hnn : 0 ≤ star ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s - c) ⬝ᵥ
      (gprNoiseMatrix κ X χ *ᵥ ((gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s - c)) :=
    hKy.posSemidef.dotProduct_mulVec_nonneg _
  rw [star_trivial] at hnn
  linarith

/-- Uniqueness characterization of the GPR posterior mean as the minimum-MSE linear estimator
when `gprNoiseMatrix κ X χ` is positive definite. -/
theorem mse_gprPosteriorMean_eq_iff {T n Ω : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : T → Ω → ℝ} (hf : IsGaussianProcess f P)
    (hf_mean : ∀ t, ∫ ω, f t ω ∂P = 0)
    {κ : T → T → ℝ} (hf_cov : ∀ s t, cov[f s, f t; P] = κ s t)
    {ε : n → Ω → ℝ} (hε : IsGaussianProcess ε P)
    (hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0) {χ : ℝ}
    (hε_cov : ∀ i j, cov[ε i, ε j; P] = χ ^ 2 * (1 : Matrix n n ℝ) i j)
    (hindep : IndepFun (fun ω t ↦ f t ω) (fun ω i ↦ ε i ω) P)
    (X : n → T) (hKy : (gprNoiseMatrix κ X χ).PosDef) (s : T) (c : n → ℝ) :
    (∫ ω, (f s ω - dotProduct c (fun i ↦ f (X i) ω + ε i ω)) ^ 2 ∂P =
      ∫ ω, (f s ω - gprPosteriorMean κ X (fun i ↦ f (X i) ω + ε i ω) χ s) ^ 2 ∂P) ↔
      c = (gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s := by
  rw [gprResidual_add_linear_mse_eq hf hf_mean hf_cov hε hε_mean hε_cov hindep X hKy s c,
    add_eq_left]
  let w : n → ℝ := (gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s
  constructor
  · intro hzero
    by_contra hne
    have hsub_ne : w - c ≠ 0 := fun h ↦ hne (sub_eq_zero.mp h).symm
    have hpos : 0 < star (w - c) ⬝ᵥ (gprNoiseMatrix κ X χ *ᵥ (w - c)) :=
      hKy.dotProduct_mulVec_pos hsub_ne
    rw [star_trivial] at hpos
    linarith
  · intro hcw
    simp [hcw]

end OrthogonalConditioning

section NoiselessInterpolation

/-- In the noiseless regime (`χ = 0`) with a positive-definite kernel Gram matrix,
`gprPosteriorMean` exactly interpolates every training target `y i` at site `X i`. -/
theorem gprPosteriorMean_noiseless_eq {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} (hκ : IsCovarianceKernel κ) {X : n → T}
    (hGram : (kernelGramMatrix κ X).PosDef) (y : n → ℝ) (i : n) :
    gprPosteriorMean κ X y 0 (X i) = y i := by
  rw [gprPosteriorMean_eq_gpPosteriorMean hκ.symm]
  exact gpPosteriorMean_eval_of_posDef 0 hGram y i

/-- In the noiseless regime (`χ = 0`) with a positive-definite kernel Gram matrix, the posterior
covariance `gprPosteriorCov` vanishes at every training site `X i`. -/
theorem gprPosteriorCov_noiseless_eq_zero {T n : Type*} [Fintype n] [DecidableEq n]
    {κ : T → T → ℝ} (hκ : IsCovarianceKernel κ) {X : n → T}
    (hGram : (kernelGramMatrix κ X).PosDef) (i : n) (s' : T) :
    gprPosteriorCov κ X 0 (X i) s' = 0 := by
  have hcol : kernelCrossVec κ X (X i) = kernelGramMatrix κ X *ᵥ Pi.single i 1 := by
    ext j; rw [kernelCrossVec_apply, Matrix.mulVec_single]
    change κ (X i) (X j) = kernelGramMatrix κ X j i * 1
    rw [mul_one, kernelGramMatrix_apply]; exact hκ.symm (X i) (X j)
  rw [gprPosteriorCov_def, gprNoiseMatrix_zero, hcol, dotProduct_comm]
  change κ (X i) s' -
    ((kernelGramMatrix κ X)⁻¹ *ᵥ kernelCrossVec κ X s') ⬝ᵥ
      (kernelGramMatrix κ X *ᵥ Pi.single i 1) = 0
  have hsym : ((kernelGramMatrix κ X)⁻¹)ᵀ = (kernelGramMatrix κ X)⁻¹ :=
    (isSymm_kernelGramMatrix hκ X).inv.eq
  have hinv_mul : (kernelGramMatrix κ X)⁻¹ * (kernelGramMatrix κ X) = 1 :=
    Matrix.nonsing_inv_mul _ hGram.det_pos.ne'.isUnit
  have hdot : ((kernelGramMatrix κ X)⁻¹ *ᵥ kernelCrossVec κ X s') ⬝ᵥ
      (kernelGramMatrix κ X *ᵥ Pi.single i 1) = κ (X i) s' := by
    rw [dotProduct_comm]
    calc
      (kernelGramMatrix κ X *ᵥ Pi.single i 1) ⬝ᵥ
          ((kernelGramMatrix κ X)⁻¹ *ᵥ kernelCrossVec κ X s')
          = ((kernelGramMatrix κ X)⁻¹ *ᵥ kernelCrossVec κ X s') ⬝ᵥ
            (kernelGramMatrix κ X *ᵥ Pi.single i 1) := dotProduct_comm _ _
      _ = (kernelCrossVec κ X s' ᵥ* ((kernelGramMatrix κ X)⁻¹)ᵀ) ⬝ᵥ
            (kernelGramMatrix κ X *ᵥ Pi.single i 1) := by
        rw [← Matrix.vecMul_transpose]
      _ = kernelCrossVec κ X s' ⬝ᵥ
            (((kernelGramMatrix κ X)⁻¹)ᵀ *ᵥ (kernelGramMatrix κ X *ᵥ Pi.single i 1)) := by
        exact (Matrix.dotProduct_mulVec (kernelCrossVec κ X s') (((kernelGramMatrix κ X)⁻¹)ᵀ)
          (kernelGramMatrix κ X *ᵥ Pi.single i 1)).symm
      _ = kernelCrossVec κ X s' ⬝ᵥ
            (((kernelGramMatrix κ X)⁻¹ * kernelGramMatrix κ X) *ᵥ Pi.single i 1) := by
        rw [hsym, Matrix.mulVec_mulVec]
      _ = kernelCrossVec κ X s' ⬝ᵥ Pi.single i 1 := by rw [hinv_mul, Matrix.one_mulVec]
      _ = κ (X i) s' := by
        rw [dotProduct_single, mul_one, kernelCrossVec_apply, hκ.symm s' (X i)]
  rw [hdot, sub_self]

end NoiselessInterpolation

section StochasticWitness

private lemma isGaussianProcess_comp_measurePreserving {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {κ : T → T → ℝ} {hκ : IsCovarianceKernel κ} {π : Ω → T → ℝ}
    (hπ : MeasurePreserving π P (gaussianProcessLaw 0 κ hκ)) :
    IsGaussianProcess (fun t ω ↦ π ω t) P := by
  refine ⟨fun I ↦ ?_⟩
  have hm : AEMeasurable (fun ω ↦ I.restrict (fun t ↦ π ω t)) P :=
    (Finset.measurable_restrict I).comp_aemeasurable hπ.measurable.aemeasurable
  have hmap : P.map (fun ω ↦ I.restrict (fun t ↦ π ω t)) = gaussianProjectiveFamily 0 κ I := by
    change P.map (I.restrict ∘ π) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable
      hπ.measurable.aemeasurable, hπ.map_eq, map_restrict_gaussianProcessLaw]
  have : IsGaussian (P.map (fun ω ↦ I.restrict (fun t ↦ π ω t))) := by
    rw [hmap]; infer_instance
  exact IsGaussian.hasGaussianLaw hm

private lemma integral_comp_measurePreserving {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {κ : T → T → ℝ} {hκ : IsCovarianceKernel κ} {π : Ω → T → ℝ}
    (hπ : MeasurePreserving π P (gaussianProcessLaw 0 κ hκ)) (t : T) :
    ∫ ω, π ω t ∂P = 0 := by
  have hlaw : HasLaw (fun ω ↦ π ω t) (gaussianReal 0 (κ t t).toNNReal) P :=
    (hasLaw_eval_gaussianProcessLaw 0 κ hκ t).comp hπ.hasLaw
  rw [hlaw.integral_eq, integral_id_gaussianReal]

private lemma covariance_comp_measurePreserving {T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {κ : T → T → ℝ} {hκ : IsCovarianceKernel κ} {π : Ω → T → ℝ}
    (hπ : MeasurePreserving π P (gaussianProcessLaw 0 κ hκ)) (s t : T) :
    cov[fun ω ↦ π ω s, fun ω ↦ π ω t; P] = κ s t :=
  (hπ.hasLaw.covariance_fun_comp (f := fun ω' : T → ℝ ↦ ω' s) (g := fun ω' : T → ℝ ↦ ω' t)
    (measurable_pi_apply s).aemeasurable (measurable_pi_apply t).aemeasurable).trans
    (covariance_eval_gaussianProcessLaw 0 κ hκ s t)

/-- Concrete stochastic joint-hypothesis non-vacuity witness on `(ℝ → ℝ) × (Fin 2 → ℝ)`:
constructs a zero-mean Gaussian process `f` with genuinely correlated kernel `κ s t = 1 + s * t`
(`κ 0 1 = 1 ≠ 0`) and independent unit-variance Gaussian noise `ε : Fin 2 → Ω → ℝ` (`χ = 1`) at
`X = ![0, 1]`, verifying all joint hypotheses and conclusions of `isGaussianProcess_noisyObs`,
`integral_noisyObs_eq_zero`, `covariance_noisyObs`, `indepFun_gprResidual_obs`,
`covariance_gprResidual`, `mse_gprPosteriorMean_le`, and `mse_gprPosteriorMean_eq_iff`, together
with nonzero posterior mean (`7 / 5`) and strict posterior variance reduction (`3 / 5 < 2`). -/
theorem exists_nontrivial_gpr_stochastic_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (f : ℝ → Ω → ℝ) (ε : Fin 2 → Ω → ℝ),
      let κ : ℝ → ℝ → ℝ := fun s t ↦ 1 + s * t
      let X : Fin 2 → ℝ := ![0, 1]
      let χ : ℝ := 1
      let yObs : Fin 2 → Ω → ℝ := fun i ω ↦ f (X i) ω + ε i ω
      IsCovarianceKernel κ ∧ κ 0 1 ≠ 0 ∧
      IsGaussianProcess f P ∧ (∀ t, ∫ ω, f t ω ∂P = 0) ∧
      (∀ s t, cov[f s, f t; P] = κ s t) ∧
      IsGaussianProcess ε P ∧ (∀ i, ∫ ω, ε i ω ∂P = 0) ∧
      (∀ i j, cov[ε i, ε j; P] = χ ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      IndepFun (fun ω t ↦ f t ω) (fun ω i ↦ ε i ω) P ∧
      (gprNoiseMatrix κ X χ).PosDef ∧
      IsGaussianProcess yObs P ∧
      (∀ i, ∫ ω, yObs i ω ∂P = 0) ∧
      (∀ i j, cov[yObs i, yObs j; P] = gprNoiseMatrix κ X χ i j) ∧
      IndepFun (fun ω s ↦ f s ω - gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s)
        (fun ω i ↦ yObs i ω) P ∧
      (∀ s s', cov[fun ω ↦ f s ω - gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s,
        fun ω ↦ f s' ω - gprPosteriorMean κ X (fun j ↦ yObs j ω) χ s'; P] =
        gprPosteriorCov κ X χ s s') ∧
      (∀ s c, ∫ ω, (f s ω - gprPosteriorMean κ X (fun i ↦ yObs i ω) χ s) ^ 2 ∂P ≤
        ∫ ω, (f s ω - dotProduct c (fun i ↦ yObs i ω)) ^ 2 ∂P) ∧
      (∀ s c, (∫ ω, (f s ω - dotProduct c (fun i ↦ yObs i ω)) ^ 2 ∂P =
        ∫ ω, (f s ω - gprPosteriorMean κ X (fun i ↦ yObs i ω) χ s) ^ 2 ∂P) ↔
        c = (gprNoiseMatrix κ X χ)⁻¹ *ᵥ kernelCrossVec κ X s) ∧
      gprPosteriorMean κ X ![1, 2] χ 1 = 7 / 5 ∧
      gprPosteriorCov κ X χ 1 1 = 3 / 5 ∧
      gprPosteriorCov κ X χ 1 1 < κ 1 1 := by
  let κ : ℝ → ℝ → ℝ := fun s t ↦ 1 + s * t
  have hκ : IsCovarianceKernel κ := by
    have hinner : IsCovarianceKernel (fun s t : ℝ ↦ s * t) := by
      simpa [mul_comm] using isCovarianceKernel_inner (fun x : ℝ ↦ x)
    exact (isCovarianceKernel_const zero_le_one).add hinner
  let κ_id : Fin 2 → Fin 2 → ℝ := fun i j ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  have hκ_id : IsCovarianceKernel κ_id := fun I ↦ by
    have heq : (Matrix.of fun i j : I ↦ κ_id i.1 j.1) = (1 : Matrix I I ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [κ_id]
      · simp [κ_id, hij, Subtype.coe_ne_coe.mpr hij]
    exact heq ▸ Matrix.PosDef.one.posSemidef
  let Pf : Measure (ℝ → ℝ) := gaussianProcessLaw 0 κ hκ
  let Pε : Measure (Fin 2 → ℝ) := gaussianProcessLaw 0 κ_id hκ_id
  let P : Measure ((ℝ → ℝ) × (Fin 2 → ℝ)) := Pf.prod Pε
  let f : ℝ → (ℝ → ℝ) × (Fin 2 → ℝ) → ℝ := fun t ω ↦ ω.1 t
  let ε : Fin 2 → (ℝ → ℝ) × (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω.2 i
  have hf_gp : IsGaussianProcess f P :=
    isGaussianProcess_comp_measurePreserving measurePreserving_fst
  have hf_mean : ∀ t, ∫ ω, f t ω ∂P = 0 := integral_comp_measurePreserving measurePreserving_fst
  have hf_cov : ∀ s t, cov[f s, f t; P] = κ s t :=
    covariance_comp_measurePreserving measurePreserving_fst
  have hε_gp : IsGaussianProcess ε P :=
    isGaussianProcess_comp_measurePreserving measurePreserving_snd
  have hε_mean : ∀ i, ∫ ω, ε i ω ∂P = 0 := integral_comp_measurePreserving measurePreserving_snd
  have hε_cov : ∀ i j, cov[ε i, ε j; P] = (1 : ℝ) ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j :=
    fun i j ↦ by
      rw [covariance_comp_measurePreserving measurePreserving_snd]; simp [κ_id]
  have hindep : IndepFun (fun ω t ↦ f t ω) (fun ω i ↦ ε i ω) P :=
    indepFun_prod measurable_id measurable_id
  let X : Fin 2 → ℝ := ![0, 1]
  have hKy : (gprNoiseMatrix κ X 1).PosDef := posDef_gprNoiseMatrix hκ X one_ne_zero
  let Kinv : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -1 / 5; -1 / 5, 2 / 5]
  have hmul : gprNoiseMatrix κ X 1 * Kinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gprNoiseMatrix_apply, Kinv, Matrix.mul_apply, Fin.sum_univ_two, κ, X] <;>
      norm_num
  have hKinv_eq : (gprNoiseMatrix κ X 1)⁻¹ = Kinv := by
    calc (gprNoiseMatrix κ X 1)⁻¹
        = (gprNoiseMatrix κ X 1)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (gprNoiseMatrix κ X 1)⁻¹ * (gprNoiseMatrix κ X 1 * Kinv) := by rw [hmul]
      _ = ((gprNoiseMatrix κ X 1)⁻¹ * gprNoiseMatrix κ X 1) * Kinv :=
          (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Kinv := by rw [Matrix.nonsing_inv_mul _ hKy.det_pos.ne'.isUnit]
      _ = Kinv := Matrix.one_mul Kinv
  have hpost_mean : gprPosteriorMean κ X ![1, 2] 1 1 = 7 / 5 := by
    rw [gprPosteriorMean_def, hKinv_eq]
    simp [dotProduct, Matrix.mulVec, kernelCrossVec_apply, Kinv, κ, X, Fin.sum_univ_two]
    norm_num
  have hpost_cov : gprPosteriorCov κ X 1 1 1 = 3 / 5 := by
    rw [gprPosteriorCov_def, hKinv_eq]
    simp [dotProduct, Matrix.mulVec, kernelCrossVec_apply, Kinv, κ, X, Fin.sum_univ_two]
    norm_num
  refine ⟨(ℝ → ℝ) × (Fin 2 → ℝ), inferInstance, inferInstance, P, inferInstance, f, ε,
    hκ, by norm_num [κ], hf_gp, hf_mean, hf_cov, hε_gp, hε_mean, hε_cov, hindep, hKy,
    isGaussianProcess_noisyObs hf_gp hε_gp hindep X,
    integral_noisyObs_eq_zero hf_gp hf_mean hε_gp hε_mean X,
    covariance_noisyObs hf_gp hf_cov hε_gp hε_cov hindep X,
    indepFun_gprResidual_obs hf_gp hf_cov hε_gp hε_cov hindep X hKy,
    covariance_gprResidual hf_gp hf_cov hε_gp hε_cov hindep X hKy,
    mse_gprPosteriorMean_le hf_gp hf_mean hf_cov hε_gp hε_mean hε_cov hindep X hKy,
    mse_gprPosteriorMean_eq_iff hf_gp hf_mean hf_cov hε_gp hε_mean hε_cov hindep X hKy,
    hpost_mean, hpost_cov, by rw [hpost_cov]; norm_num [κ]⟩

end StochasticWitness

end SingleFidelityGPR

end ProbabilityTheory

end Papers.arxiv_2102_13403
