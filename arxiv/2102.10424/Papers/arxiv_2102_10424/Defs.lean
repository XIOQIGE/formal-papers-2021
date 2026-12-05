module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Jingkang Yang, Fangshuo
   Liao, Arindam Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis,
   "GIST: Distributed Training for Large-Scale Graph Convolutional Networks", ICML 2022 /
   arXiv:2102.10424 (updated 2022-03-14), https://arxiv.org/abs/2102.10424. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for GIST: Distributed Training for Large-Scale GCNs

This module formalizes the mathematical objects, architectures, distributed feature-partitioning
algorithm, one-hidden-layer training dynamics, structural assumptions, infinite-width and
subnetwork NTK/GIST-K kernels, and joint probability space for ICML 2022 / `arXiv:2102.10424`.

## Main declarations

- **Graph aggregation and multi-layer GCN / GIST algorithm**:
  `aggMatrix`, `aggSquaredL11`, `transformedFeature`, `gcnLayerForward`, `gcnForward`,
  `subGCNMask`, `subGCNWeights`, `subGCNForward`, `subAggWeights`, `gistEpoch`, `gistAlgorithm`.
- **One-hidden-layer ReLU GCN and GIST dynamics**:
  `gcnOneLayerRaw`, `gcnOneLayerPred`, `maskEntry`, `subGcnPred`, `gistLoss`, `gistGrad`,
  `gistLocalTrajectory`, `gistGlobalIter`, `gistLocalIter`.
- **Structural assumptions and properties**:
  `NonParallel`, `isHermitian_aggMatrix`, `AggMatrixNonzeroMinEig`, `BalancedDegree`,
  `DataBounded`, `TransformedNonParallel`.
- **NTK and GIST-K kernels**:
  `hInf`, `hInfWritten`, `gistKInf`, `hSub`, `gistKSub`, `initWeightFrobSq`.
- **Probability space**:
  `uniformMaskMeasure`, `initThetaMeasure`, `initRademacherMeasure`, `maskSeqMeasure`,
  `gistMeasure`, `KernelGoodEvent`.

## Source correspondence

Corresponds to `example_paper.tex` (ICML 2022 / `arXiv:2102.10424`, updated 2022-03-14):
- Algorithm 1, Equations (1)–(2) (Section 2):
  `gcnLayerForward`, `gcnForward`, `subGCNMask`, `subGCNWeights`, `subGCNForward`, `subAggWeights`,
  `gistEpoch`, `gistAlgorithm`.
- Appendix C.1 & C.2 (Equations (3)–(4)):
  `aggMatrix`, `transformedFeature`, `gcnOneLayerRaw`, `gcnOneLayerPred`, `maskEntry`,
  `subGcnPred`, `gistLoss`, `gistGrad`, `gistLocalTrajectory`, `gistGlobalIter`, `gistLocalIter`.
- Section 4 and Appendix C.2 (Assumptions 1–4, Property 2):
  `NonParallel`, `AggMatrixNonzeroMinEig`, `BalancedDegree`, `DataBounded`,
  `TransformedNonParallel`.
- Appendix C.4 (`\mathbf{H}^\infty`, `\mathbf{G}^\infty`, `\mathbf{H}^{(j)}`,
  `\mathbf{G}^{(j)}`):
  `hInf`, `hInfWritten`, `gistKInf`, `hSub`, `gistKSub`, `uniformMaskMeasure`, `gistMeasure`.

## Formalization Notes

- In Appendix C.4 (`example_paper.tex:1206`), `\mathbf{H}^\infty` is written with an extra factor
  `1 / d_1` that vanishes in the `d_1`-averaged finite-width expectation
  `\mathbb{E}[\mathbf{H}^{(j)}(t, 0, 0)]`; we define `hInf` without `1 / d_1` and keep
  `hInfWritten` to state the mismatch formally in `ErrataCounterexamples`.
- In Appendix C.1 (`example_paper.tex:1090`), the first-layer weight dimension is misprinted as
  `\mathbb{R}^{n \times d_1}` rather than `\mathbb{R}^{d \times d_1}`.
- In Appendix C.4 (`example_paper.tex:1248`), `\boldsymbol{\theta}_{0,r}^{(j)}` is a typo for
  `\boldsymbol{\theta}_{t,0,r}^{(j)} = \boldsymbol{\theta}_{t,r}`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2102_10424

/-! ### 1. Graph Aggregation Matrix and Transformed Features -/

section GraphAggregation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalized self-loop adjacency aggregation matrix `\bar{A} = I + D^{-1/2} A D^{-1/2}`
(`example_paper.tex:1143`), using the Moore–Penrose convention `0⁻¹ = 0` at isolated vertices via
`SimpleGraph.invSqrtDegMatrix`. -/
def aggMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  1 + G.invSqrtDegMatrix * G.adjMatrix ℝ * G.invSqrtDegMatrix

/-- Definitional expansion of `aggMatrix`. -/
theorem aggMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    aggMatrix G = 1 + G.invSqrtDegMatrix * G.adjMatrix ℝ * G.invSqrtDegMatrix := by
  rfl

/-- Pointwise entry of `aggMatrix`. -/
@[simp]
theorem aggMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    aggMatrix G u v =
      (if u = v then 1 else 0) +
        (Real.sqrt (G.degree u))⁻¹ * (if G.Adj u v then 1 else 0) *
          (Real.sqrt (G.degree v))⁻¹ := by
  simp only [aggMatrix, Matrix.add_apply, Matrix.one_apply]
  rw [Matrix.mul_assoc, SimpleGraph.invSqrtDegMatrix_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal, SimpleGraph.adjMatrix_apply, mul_assoc]

/-- The squared aggregation entry sum `‖\bar{A}^2‖_{1,1} = ∑ i j, (\bar{A}^2)_{i j}`. -/
def aggSquaredL11 (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i : V, ∑ j : V, (aggMatrix G * aggMatrix G) i j

/-- Definitional expansion of `aggSquaredL11`. -/
theorem aggSquaredL11_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    aggSquaredL11 G = ∑ i : V, ∑ j : V, (aggMatrix G * aggMatrix G) i j := by
  rfl

/-- Transformed node feature `\hat{x}_i = ∑ i', \bar{A}_{i i'} x_{i'}`
(`example_paper.tex:1092`). -/
def transformedFeature (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (i : V) : EuclideanSpace ℝ (Fin d) :=
  ∑ i' : V, (aggMatrix G i i') • X i'

/-- Definitional expansion of `transformedFeature`. -/
theorem transformedFeature_def (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) :
    transformedFeature G X = fun i ↦ ∑ i' : V, (aggMatrix G i i') • X i' := by
  rfl

/-- Pointwise evaluation of `transformedFeature`. -/
@[simp]
theorem transformedFeature_apply (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    transformedFeature G X i = ∑ i' : V, (aggMatrix G i i') • X i' := by
  rfl

end GraphAggregation

/-! ### 2. Multi-Layer GCN Forward Pass and General GIST Algorithm (`alg:gist`) -/

section MultiLayerGIST

/-- Single GCN layer update `\mathbf{H}_{\ell+1} = \sigma(\bar{\mathbf{A}} \mathbf{H}_\ell
\boldsymbol{\Theta}_\ell)` (`\eqref{gcn_forward}`, `example_paper.tex:264`). -/
def gcnLayerForward {V : Type*} [Fintype V] (A : Matrix V V ℝ) {d₁ d₂ : ℕ} (σ : ℝ → ℝ)
    (H : Matrix V (Fin d₁) ℝ) (W : Matrix (Fin d₁) (Fin d₂) ℝ) :
    Matrix V (Fin d₂) ℝ :=
  Matrix.of fun i j ↦ σ ((A * H * W) i j)

/-- Definitional expansion of `gcnLayerForward`. -/
theorem gcnLayerForward_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) {d₁ d₂ : ℕ}
    (σ : ℝ → ℝ) (H : Matrix V (Fin d₁) ℝ) (W : Matrix (Fin d₁) (Fin d₂) ℝ) :
    gcnLayerForward A σ H W = Matrix.of fun i j ↦ σ ((A * H * W) i j) := by
  rfl

/-- Pointwise entry evaluation of `gcnLayerForward`. -/
@[simp]
theorem gcnLayerForward_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ) {d₁ d₂ : ℕ}
    (σ : ℝ → ℝ) (H : Matrix V (Fin d₁) ℝ) (W : Matrix (Fin d₁) (Fin d₂) ℝ)
    (i : V) (j : Fin d₂) :
    gcnLayerForward A σ H W i j = σ ((A * H * W) i j) := by
  rfl

/-- Recursive multi-layer GCN forward pass computing the layer-`ℓ` node embedding matrix
`\mathbf{H}_\ell` from `H_0 = X` (`example_paper.tex:260-267`). -/
def gcnForward {V : Type*} [Fintype V] (A : Matrix V V ℝ) {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (σ : Fin L → ℝ → ℝ) (X : Matrix V (Fin (dims 0)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) :
    ∀ ℓ : ℕ, (h : ℓ ≤ L) → Matrix V (Fin (dims ⟨ℓ, Nat.lt_succ_of_le h⟩)) ℝ
  | 0, _ => X
  | k + 1, hk =>
    gcnLayerForward A (σ ⟨k, hk⟩)
      (gcnForward A dims σ X Θ k (Nat.le_of_lt hk)) (Θ ⟨k, hk⟩)

/-- Base layer `ℓ = 0` of `gcnForward` equals `X`. -/
@[simp]
theorem gcnForward_zero {V : Type*} (A : Matrix V V ℝ) {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (σ : Fin L → ℝ → ℝ) (X : Matrix V (Fin (dims 0)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (h0 : 0 ≤ L) [Fintype V] :
    gcnForward A dims σ X Θ 0 h0 = X := by
  rfl

/-- Inductive step `ℓ + 1` of `gcnForward`. -/
@[simp]
theorem gcnForward_succ {V : Type*} [Fintype V] (A : Matrix V V ℝ) {L : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ → ℝ) (X : Matrix V (Fin (dims 0)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (k : ℕ) (hk : k + 1 ≤ L) :
    gcnForward A dims σ X Θ (k + 1) hk =
      gcnLayerForward A (σ ⟨k, hk⟩)
        (gcnForward A dims σ X Θ k (Nat.le_of_lt hk)) (Θ ⟨k, hk⟩) := by
  rfl

/-- Indicator of whether neuron `r` at layer `ℓ` belongs to sub-GCN `j` (`subGCNs`,
`example_paper.tex:284-295`). Input layer `ℓ = 0` and output layer `ℓ = L` are left
unpartitioned (active on all workers). -/
def subGCNMask {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (j : Fin m) (ℓ : Fin (L + 1)) (r : Fin (dims ℓ)) : ℝ :=
  if ℓ.val = 0 ∨ ℓ.val = L then 1 else if part ℓ r = j then 1 else 0

/-- Definitional expansion of `subGCNMask`. -/
theorem subGCNMask_def {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (j : Fin m) (ℓ : Fin (L + 1)) (r : Fin (dims ℓ)) :
    subGCNMask dims part j ℓ r =
      if ℓ.val = 0 ∨ ℓ.val = L then 1 else if part ℓ r = j then 1 else 0 := by
  rfl

/-- Sub-GCN masked weight matrix `[\boldsymbol{\Theta}_\ell]_{\mathcal{D}_\ell^{(j)} \times
\mathcal{D}_{\ell+1}^{(j)}}` in ambient coordinates (`example_paper.tex:285`). -/
def subGCNWeights {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (j : Fin m) (ℓ : Fin L) :
    Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ :=
  Matrix.of fun r s ↦
    subGCNMask dims part j ℓ.castSucc r * Θ ℓ r s * subGCNMask dims part j ℓ.succ s

/-- Pointwise evaluation of `subGCNWeights`. -/
@[simp]
theorem subGCNWeights_apply {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (j : Fin m) (ℓ : Fin L) (r : Fin (dims ℓ.castSucc)) (s : Fin (dims ℓ.succ)) :
    subGCNWeights dims part Θ j ℓ r s =
      subGCNMask dims part j ℓ.castSucc r * Θ ℓ r s * subGCNMask dims part j ℓ.succ s := by
  rfl

/-- Sub-GCN forward pass `\eqref{sub_gcn_forward}` (`example_paper.tex:288`) using unpartitioned
inputs `X` and masked sub-GCN weights `subGCNWeights`. -/
def subGCNForward {V : Type*} [Fintype V] (A : Matrix V V ℝ) {L m : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ → ℝ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (X : Matrix V (Fin (dims 0)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (j : Fin m) (ℓ : ℕ) (hℓ : ℓ ≤ L) :
    Matrix V (Fin (dims ⟨ℓ, Nat.lt_succ_of_le hℓ⟩)) ℝ :=
  gcnForward A dims σ X (subGCNWeights dims part Θ j) ℓ hℓ

/-- Definitional expansion of `subGCNForward`. -/
theorem subGCNForward_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) {L m : ℕ}
    (dims : Fin (L + 1) → ℕ) (σ : Fin L → ℝ → ℝ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (X : Matrix V (Fin (dims 0)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (j : Fin m) (ℓ : ℕ) (hℓ : ℓ ≤ L) :
    subGCNForward A dims σ part X Θ j ℓ hℓ =
      gcnForward A dims σ X (subGCNWeights dims part Θ j) ℓ hℓ := by
  rfl

/-- Aggregation operator `subAgg` (`example_paper.tex:251, 323-328`): writes back each
worker's updated sub-GCN block `(r, s)` into the global parameter matrix
`\boldsymbol{\Theta}_\ell`, preserving unallocated cross-worker entries. -/
def subAggWeights {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θloc : Fin m → ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) :
    ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ :=
  fun ℓ ↦ Matrix.of fun r s ↦
    Θ ℓ r s +
      ∑ j : Fin m,
        subGCNMask dims part j ℓ.castSucc r *
          subGCNMask dims part j ℓ.succ s * (Θloc j ℓ r s - Θ ℓ r s)

/-- Pointwise evaluation of `subAggWeights`. -/
@[simp]
theorem subAggWeights_apply {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θloc : Fin m → ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (ℓ : Fin L) (r : Fin (dims ℓ.castSucc)) (s : Fin (dims ℓ.succ)) :
    subAggWeights dims part Θ Θloc ℓ r s =
      Θ ℓ r s +
        ∑ j : Fin m,
          subGCNMask dims part j ℓ.castSucc r *
            subGCNMask dims part j ℓ.succ s * (Θloc j ℓ r s - Θ ℓ r s) := by
  rfl

/-- One outer synchronization round of Algorithm 1 (`\label{alg:gist}`, `example_paper.tex:244-251`)
given a local training operator `subTrain` executing `\zeta` local iterations per worker. -/
def gistEpoch {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (subTrain : Fin m →
      (∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) →
      ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) :
    ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ :=
  subAggWeights dims part Θ fun j ↦
    subTrain j (subGCNWeights dims part Θ j)

/-- Definitional expansion of `gistEpoch`. -/
theorem gistEpoch_def {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (part : ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (subTrain : Fin m →
      (∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) →
      ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) :
    gistEpoch dims part subTrain Θ =
      subAggWeights dims part Θ fun j ↦
        subTrain j (subGCNWeights dims part Θ j) := by
  rfl

/-- Multi-round `GIST` execution (`\label{alg:gist}`, `example_paper.tex:235-254`) iterating
`gistEpoch` for `T` outer synchronization rounds. -/
def gistAlgorithm {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (parts : ℕ → ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (subTrain : ℕ → Fin m →
      (∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) →
      ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θ₀ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) :
    ℕ → ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ
  | 0 => Θ₀
  | t + 1 => gistEpoch dims (parts t) (subTrain t) (gistAlgorithm dims parts subTrain Θ₀ t)

/-- Base step `t = 0` of `gistAlgorithm`. -/
@[simp]
theorem gistAlgorithm_zero {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (parts : ℕ → ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (subTrain : ℕ → Fin m →
      (∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) →
      ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θ₀ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) :
    gistAlgorithm dims parts subTrain Θ₀ 0 = Θ₀ := by
  rfl

/-- Inductive step `t + 1` of `gistAlgorithm`. -/
@[simp]
theorem gistAlgorithm_succ {L m : ℕ} (dims : Fin (L + 1) → ℕ)
    (parts : ℕ → ∀ ℓ : Fin (L + 1), Fin (dims ℓ) → Fin m)
    (subTrain : ℕ → Fin m →
      (∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ) →
      ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (Θ₀ : ∀ ℓ : Fin L, Matrix (Fin (dims ℓ.castSucc)) (Fin (dims ℓ.succ)) ℝ)
    (t : ℕ) :
    gistAlgorithm dims parts subTrain Θ₀ (t + 1) =
      gistEpoch dims (parts t) (subTrain t) (gistAlgorithm dims parts subTrain Θ₀ t) := by
  rfl

end MultiLayerGIST

/-! ### 3. One-Hidden-Layer ReLU GCN and GIST Training Procedure (`\eqref{GIST_procedure}`) -/

section OneHiddenLayer

/-- Unscaled one-hidden-layer ReLU GCN output `\tilde{y}_i = d_1^{-1/2} ∑_{i',r} \bar{A}_{i i'}
a_r \sigma(\langle \hat{x}_{i'}, \theta_r \rangle)` (`example_paper.tex:1094`). -/
def gcnOneLayerRaw {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (a : Fin d₁ → ℝ)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦
    (Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r : Fin d₁,
      aggMatrix G i i' * a r * Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ

/-- Coordinate evaluation of `gcnOneLayerRaw`. -/
@[simp]
theorem gcnOneLayerRaw_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (a : Fin d₁ → ℝ)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (i : V) :
    gcnOneLayerRaw G X a θ i =
      (Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r : Fin d₁,
        aggMatrix G i i' * a r * Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ := by
  rfl

/-- `1/m`-scaled global one-hidden-layer GCN prediction `\hat{y} = f(\Theta, X) =
\frac{1}{m\sqrt{d_1}} \bar{A} \sigma(\bar{A} X \Theta) a` (`example_paper.tex:1257`). -/
def gcnOneLayerPred {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d))
    (a : Fin d₁ → ℝ) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ V :=
  (m : ℝ)⁻¹ • gcnOneLayerRaw G X a θ

/-- Definitional expansion of `gcnOneLayerPred`. -/
theorem gcnOneLayerPred_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d))
    (a : Fin d₁ → ℝ) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    gcnOneLayerPred G m X a θ = (m : ℝ)⁻¹ • gcnOneLayerRaw G X a θ := by
  rfl

/-- Coordinate evaluation of `gcnOneLayerPred`. -/
@[simp]
theorem gcnOneLayerPred_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d))
    (a : Fin d₁ → ℝ) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (i : V) :
    gcnOneLayerPred G m X a θ i =
      (m : ℝ)⁻¹ * ((Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r : Fin d₁,
        aggMatrix G i i' * a r * Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ) := by
  rfl

/-- Binary mask entry `\mathcal{M}_{t,r}^{(j)} = \mathbb{I}\{\hat{m}_{t,r} = j\}`
(`example_paper.tex:1108`). -/
def maskEntry {d₁ m : ℕ} (m_t : Fin d₁ → Fin m) (j : Fin m) (r : Fin d₁) : ℝ :=
  if m_t r = j then 1 else 0

/-- Definitional expansion of `maskEntry`. -/
theorem maskEntry_def {d₁ m : ℕ} (m_t : Fin d₁ → Fin m) (j : Fin m) (r : Fin d₁) :
    maskEntry m_t j r = if m_t r = j then 1 else 0 := by
  rfl

/-- Sub-GCN output `\hat{y}^{(j)} = f_{\mathcal{M}^{(j)}}(\Theta, X)`
(`example_paper.tex:1103`). -/
def subGcnPred {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (a : Fin d₁ → ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦
    (Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r : Fin d₁,
      aggMatrix G i i' * maskEntry m_t j r * a r *
        Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ

/-- Coordinate evaluation of `subGcnPred`. -/
@[simp]
theorem subGcnPred_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (a : Fin d₁ → ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (i : V) :
    subGcnPred G X a m_t j θ i =
      (Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r : Fin d₁,
        aggMatrix G i i' * maskEntry m_t j r * a r *
          Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ := by
  rfl

/-- Subnetwork squared regression loss `L(\Theta) = ‖y - \hat{y}^{(j)}‖_2^2`
(`example_paper.tex:1130`). -/
def gistLoss {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (m_t : Fin d₁ → Fin m)
    (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖y - subGcnPred G X a m_t j θ‖ ^ 2

/-- Definitional expansion of `gistLoss`. -/
theorem gistLoss_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (m_t : Fin d₁ → Fin m)
    (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    gistLoss G X y a m_t j θ = ‖y - subGcnPred G X a m_t j θ‖ ^ 2 := by
  rfl

/-- Explicit subgradient `\partial L(\Theta^{(j)}) / \partial \theta_r`
(`example_paper.tex:1134`). -/
def gistGrad {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (r : Fin d₁) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt d₁)⁻¹ •
    ∑ i : V, ∑ i' : V,
      ((subGcnPred G X a m_t j θ i - y i) * aggMatrix G i i' *
        maskEntry m_t j r * a r *
        (if 0 ≤ ⟪θ r, transformedFeature G X i'⟫_ℝ then 1 else 0)) •
      transformedFeature G X i'

/-- Definitional expansion of `gistGrad`. -/
theorem gistGrad_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (r : Fin d₁) :
    gistGrad G X y a m_t j θ r =
      (Real.sqrt d₁)⁻¹ •
        ∑ i : V, ∑ i' : V,
          ((subGcnPred G X a m_t j θ i - y i) * aggMatrix G i i' *
            maskEntry m_t j r * a r *
            (if 0 ≤ ⟪θ r, transformedFeature G X i'⟫_ℝ then 1 else 0)) •
          transformedFeature G X i' := by
  rfl

/-- Local gradient-descent iterates `\boldsymbol{\theta}_{k}^{(j)}` starting from
`\theta_{\text{init}}` (`example_paper.tex:1122-1123`). -/
def gistLocalTrajectory {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ_init : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin d₁ → EuclideanSpace ℝ (Fin d)
  | 0 => θ_init
  | k + 1 => fun r ↦
      gistLocalTrajectory G X y a η m_t j θ_init k r -
        η • gistGrad G X y a m_t j (gistLocalTrajectory G X y a η m_t j θ_init k) r

/-- Base step `k = 0` of `gistLocalTrajectory`. -/
@[simp]
theorem gistLocalTrajectory_zero {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ_init : Fin d₁ → EuclideanSpace ℝ (Fin d)) [Fintype V] [DecidableEq V] :
    gistLocalTrajectory G X y a η m_t j θ_init 0 = θ_init := by
  rfl

/-- Recursive step `k + 1` of `gistLocalTrajectory`. -/
@[simp]
theorem gistLocalTrajectory_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ_init : Fin d₁ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    gistLocalTrajectory G X y a η m_t j θ_init (k + 1) = fun r ↦
      gistLocalTrajectory G X y a η m_t j θ_init k r -
        η • gistGrad G X y a m_t j (gistLocalTrajectory G X y a η m_t j θ_init k) r := by
  rfl

/-- Global synchronization iterates `\boldsymbol{\theta}_{t,r}` under `\eqref{GIST_procedure}`
(`example_paper.tex:1122-1125`). -/
def gistGlobalIter {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ)
    (m_seq : ℕ → Fin d₁ → Fin m) (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin d₁ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | t + 1 =>
      let θt := gistGlobalIter G X y a η ζ m_seq θ₀ t
      fun r ↦ θt r + ∑ j : Fin m,
        (gistLocalTrajectory G X y a η (m_seq t) j θt ζ r - θt r)

/-- Base step `t = 0` of `gistGlobalIter`. -/
@[simp]
theorem gistGlobalIter_zero {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V)
    (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ) (m_seq : ℕ → Fin d₁ → Fin m)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) [Fintype V] [DecidableEq V] :
    gistGlobalIter G X y a η ζ m_seq θ₀ 0 = θ₀ := by
  rfl

/-- Recursive step `t + 1` of `gistGlobalIter`. -/
@[simp]
theorem gistGlobalIter_succ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ)
    (m_seq : ℕ → Fin d₁ → Fin m) (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gistGlobalIter G X y a η ζ m_seq θ₀ (t + 1) =
      let θt := gistGlobalIter G X y a η ζ m_seq θ₀ t
      fun r ↦ θt r + ∑ j : Fin m,
        (gistLocalTrajectory G X y a η (m_seq t) j θt ζ r - θt r) := by
  rfl

/-- Local iterates `\boldsymbol{\theta}_{t,k,r}^{(j)}` during global round `t`
(`example_paper.tex:1122-1123`). -/
def gistLocalIter {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ)
    (m_seq : ℕ → Fin d₁ → Fin m) (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d))
    (t k : ℕ) (j : Fin m) : Fin d₁ → EuclideanSpace ℝ (Fin d) :=
  gistLocalTrajectory G X y a η (m_seq t) j
    (gistGlobalIter G X y a η ζ m_seq θ₀ t) k

/-- Definitional expansion of `gistLocalIter`. -/
theorem gistLocalIter_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ)
    (m_seq : ℕ → Fin d₁ → Fin m) (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d))
    (t k : ℕ) (j : Fin m) :
    gistLocalIter G X y a η ζ m_seq θ₀ t k j =
      gistLocalTrajectory G X y a η (m_seq t) j
        (gistGlobalIter G X y a η ζ m_seq θ₀ t) k := by
  rfl

/-- Initial local iterate `k = 0` equals the global weight at round `t`. -/
@[simp]
theorem gistLocalIter_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ)
    (m_seq : ℕ → Fin d₁ → Fin m) (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (j : Fin m) :
    gistLocalIter G X y a η ζ m_seq θ₀ t 0 j =
      gistGlobalIter G X y a η ζ m_seq θ₀ t := by
  rfl

end OneHiddenLayer

/-! ### 4. Structural Assumptions and Non-Parallelism Properties -/

section Assumptions

/-- Non-parallelism `u \not\parallel v` (`example_paper.tex:1180, 1185`): neither vector is a
scalar multiple of the other over `ℝ`. -/
def NonParallel {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (u v : E) : Prop :=
  ∀ c : ℝ, u ≠ c • v ∧ v ≠ c • u

/-- Definitional expansion of `NonParallel`. -/
theorem nonParallel_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (u v : E) :
    NonParallel u v ↔ ∀ c : ℝ, u ≠ c • v ∧ v ≠ c • u := by
  rfl

/-- Symmetry (`IsHermitian`) of `aggMatrix G` over `ℝ`. -/
theorem isHermitian_aggMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (aggMatrix G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext u v
  rw [Matrix.transpose_apply, aggMatrix_apply, aggMatrix_apply]
  have hite : (if u = v then (1 : ℝ) else 0) = if v = u then 1 else 0 := by
    by_cases huv : u = v <;> simp [huv, Ne.symm]
  by_cases hadj : G.Adj u v
  · have hadj' : G.Adj v u := hadj.symm
    simp only [hadj, ↓reduceIte, mul_one, hadj', hite]
    ring
  · have hadj' : ¬ G.Adj v u := fun h ↦ hadj h.symm
    simp only [hadj, ↓reduceIte, mul_zero, zero_mul, add_zero, hadj', hite]

/-- Assumption `\label{agg_pd}` (`example_paper.tex:419, 1159`): the minimum eigenvalue of
`\bar{\mathbf{A}}` is nonzero. -/
def AggMatrixNonzeroMinEig {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (isHermitian_aggMatrix G).minEigenvalue ≠ 0

/-- Definitional expansion of `AggMatrixNonzeroMinEig`. -/
theorem aggMatrixNonzeroMinEig_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    AggMatrixNonzeroMinEig G ↔ (isHermitian_aggMatrix G).minEigenvalue ≠ 0 := by
  rfl

/-- Assumption `\label{balanced_degree}` (`example_paper.tex:419, 1172-1175`): there exist
`\epsilon \in (0, 1)` and `p \in \mathbb{Z}_+` such that `(1-\epsilon)^2 p \le D_{ii} \le
(1+\epsilon)^2 p` for all vertices `i`. -/
def BalancedDegree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (p : ℕ) : Prop :=
  0 < ε ∧ ε < 1 ∧ 0 < p ∧
    ∀ v : V, (1 - ε) ^ 2 * (p : ℝ) ≤ (G.degree v : ℝ) ∧
      (G.degree v : ℝ) ≤ (1 + ε) ^ 2 * (p : ℝ)

/-- Definitional expansion of `BalancedDegree`. -/
theorem balancedDegree_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (p : ℕ) :
    BalancedDegree G ε p ↔
      0 < ε ∧ ε < 1 ∧ 0 < p ∧
        ∀ v : V, (1 - ε) ^ 2 * (p : ℝ) ≤ (G.degree v : ℝ) ∧
          (G.degree v : ℝ) ≤ (1 + ε) ^ 2 * (p : ℝ) := by
  rfl

/-- Assumption `\label{data_asump}` (`example_paper.tex:420, 1179-1180`): node features satisfy
`‖x_i‖_2 \le \frac{1-\epsilon}{2}`, scalar targets satisfy `|y_i| \le C`, and distinct input
features are pairwise non-parallel. -/
def DataBounded {V : Type*} {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (ε C : ℝ) : Prop :=
  0 ≤ C ∧
    (∀ v : V, ‖X v‖ ≤ (1 - ε) / 2) ∧
    (∀ v : V, |y v| ≤ C) ∧
    (∀ u v : V, u ≠ v → NonParallel (X u) (X v))

/-- Definitional expansion of `DataBounded`. -/
theorem dataBounded_iff {V : Type*} {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (ε C : ℝ) :
    DataBounded X y ε C ↔
      0 ≤ C ∧
        (∀ v : V, ‖X v‖ ≤ (1 - ε) / 2) ∧
        (∀ v : V, |y v| ≤ C) ∧
        (∀ u v : V, u ≠ v → NonParallel (X u) (X v)) := by
  rfl

/-- Property `\label{none-parallel}` (`example_paper.tex:1183-1186`): distinct transformed node
features `\hat{x}_i` and `\hat{x}_j` are non-parallel. -/
def TransformedNonParallel {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ u v : V, u ≠ v → NonParallel (transformedFeature G X u) (transformedFeature G X v)

/-- Definitional expansion of `TransformedNonParallel`. -/
theorem transformedNonParallel_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) :
    TransformedNonParallel G X ↔
      ∀ u v : V, u ≠ v → NonParallel (transformedFeature G X u) (transformedFeature G X v) := by
  rfl

end Assumptions

/-! ### 5. NTK and GIST-K Kernels and Joint Probability Space -/

section KernelsAndProbability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Repaired infinite-width scaled Gram matrix `\mathbf{H}^\infty` (fixing the spurious `1/d_1`
factor in `example_paper.tex:1206`). -/
def hInf (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    (m : ℝ)⁻¹ * ⟪transformedFeature G X i, transformedFeature G X j⟫_ℝ *
      ∫ θ : EuclideanSpace ℝ (Fin d),
        (if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ ∧
            0 ≤ ⟪transformedFeature G X j, θ⟫_ℝ then (1 : ℝ) else 0)
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))

/-- Definitional expansion of `hInf`. -/
theorem hInf_def (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) :
    hInf G m X =
      Matrix.of fun i j ↦
        (m : ℝ)⁻¹ * ⟪transformedFeature G X i, transformedFeature G X j⟫_ℝ *
          ∫ θ : EuclideanSpace ℝ (Fin d),
            (if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ ∧
                0 ≤ ⟪transformedFeature G X j, θ⟫_ℝ then (1 : ℝ) else 0)
            ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- Pointwise entry evaluation of `hInf`. -/
@[simp]
theorem hInf_apply (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) (i j : V) :
    hInf G m X i j =
      (m : ℝ)⁻¹ * ⟪transformedFeature G X i, transformedFeature G X j⟫_ℝ *
        ∫ θ : EuclideanSpace ℝ (Fin d),
          (if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ ∧
              0 ≤ ⟪transformedFeature G X j, θ⟫_ℝ then (1 : ℝ) else 0)
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- Literal written version of `\mathbf{H}^\infty` with the extraneous `1/d_1` factor from
`example_paper.tex:1206`, retained for Erratum 2 comparison. -/
def hInfWritten (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (d₁ m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) : Matrix V V ℝ :=
  (d₁ : ℝ)⁻¹ • hInf G m X

/-- Definitional expansion of `hInfWritten`. -/
theorem hInfWritten_def (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (d₁ m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) :
    hInfWritten G d₁ m X = (d₁ : ℝ)⁻¹ • hInf G m X := by
  rfl

/-- Infinite-width `GIST-K` kernel matrix `\mathbf{G}^\infty = \bar{\mathbf{A}} \mathbf{H}^\infty
\bar{\mathbf{A}}` (`example_paper.tex:414, 1210`). -/
def gistKInf (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) : Matrix V V ℝ :=
  aggMatrix G * hInf G m X * aggMatrix G

/-- Definitional expansion of `gistKInf`. -/
theorem gistKInf_def (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) :
    gistKInf G m X = aggMatrix G * hInf G m X * aggMatrix G := by
  rfl

/-- Finite-width subnetwork Gram matrix `\mathbf{H}^{(j)}(t, t', k)` (`example_paper.tex:1219`). -/
def hSub (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m)
    (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : Matrix V V ℝ :=
  Matrix.of fun i i' ↦
    (d₁ : ℝ)⁻¹ * ⟪transformedFeature G X i, transformedFeature G X i'⟫_ℝ *
      ∑ r : Fin d₁,
        maskEntry m_t j r *
          (if 0 ≤ ⟪transformedFeature G X i, θ r⟫_ℝ ∧
              0 ≤ ⟪transformedFeature G X i', θ r⟫_ℝ then (1 : ℝ) else 0)

/-- Definitional expansion of `hSub`. -/
theorem hSub_def (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m)
    (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    hSub G X m_t j θ =
      Matrix.of fun i i' ↦
        (d₁ : ℝ)⁻¹ * ⟪transformedFeature G X i, transformedFeature G X i'⟫_ℝ *
          ∑ r : Fin d₁,
            maskEntry m_t j r *
              (if 0 ≤ ⟪transformedFeature G X i, θ r⟫_ℝ ∧
                  0 ≤ ⟪transformedFeature G X i', θ r⟫_ℝ then (1 : ℝ) else 0) := by
  rfl

/-- Pointwise entry evaluation of `hSub`. -/
@[simp]
theorem hSub_apply (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m)
    (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (i i' : V) :
    hSub G X m_t j θ i i' =
      (d₁ : ℝ)⁻¹ * ⟪transformedFeature G X i, transformedFeature G X i'⟫_ℝ *
        ∑ r : Fin d₁,
          maskEntry m_t j r *
            (if 0 ≤ ⟪transformedFeature G X i, θ r⟫_ℝ ∧
                0 ≤ ⟪transformedFeature G X i', θ r⟫_ℝ then (1 : ℝ) else 0) := by
  rfl

/-- Finite-width `GIST-K` matrix `\mathbf{G}^{(j)}(t, t', k) = \bar{\mathbf{A}} \mathbf{H}^{(j)}
\bar{\mathbf{A}}` (`example_paper.tex:1215`). -/
def gistKSub (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m)
    (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : Matrix V V ℝ :=
  aggMatrix G * hSub G X m_t j θ * aggMatrix G

/-- Definitional expansion of `gistKSub`. -/
theorem gistKSub_def (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m)
    (j : Fin m) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    gistKSub G X m_t j θ = aggMatrix G * hSub G X m_t j θ * aggMatrix G := by
  rfl

/-- Frobenius norm squared of the hidden-layer weight matrix `\boldsymbol{\Theta}_0`. -/
def initWeightFrobSq {d d₁ : ℕ} (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ r : Fin d₁, ‖θ r‖ ^ 2

/-- Definitional expansion of `initWeightFrobSq`. -/
theorem initWeightFrobSq_def {d d₁ : ℕ} (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    initWeightFrobSq θ = ∑ r : Fin d₁, ‖θ r‖ ^ 2 := by
  rfl

/-- Uniform categorical distribution on `Fin m` (`example_paper.tex:1107`). -/
def uniformMaskMeasure (m : ℕ) : MeasureTheory.Measure (Fin m) :=
  (m : ENNReal)⁻¹ • MeasureTheory.Measure.count

/-- `uniformMaskMeasure m` is a probability measure whenever `0 < m`. -/
instance instIsProbabilityMeasureUniformMaskMeasure (m : ℕ) [NeZero m] :
    MeasureTheory.IsProbabilityMeasure (uniformMaskMeasure m) where
  measure_univ := by
    rw [uniformMaskMeasure, smul_apply, MeasureTheory.Measure.count_univ,
      ENat.card_eq_coe_natCard, Nat.card_fin]
    simp only [smul_eq_mul, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m))
      (ENNReal.natCast_ne_top m)

/-- Product Gaussian law for initial hidden-layer weights `\boldsymbol{\Theta}_0 \in
\mathbb{R}^{d_1 \times d}` with i.i.d. `\mathcal{N}(0, I_d)` rows. -/
def initThetaMeasure (d d₁ : ℕ) :
    MeasureTheory.Measure (Fin d₁ → EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.Measure.pi fun _ : Fin d₁ ↦
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))

/-- Product Rademacher law for fixed second-layer weights `\mathbf{a} \in \{-1, 1\}^{d_1}`. -/
def initRademacherMeasure (d₁ : ℕ) : MeasureTheory.Measure (Fin d₁ → ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin d₁ ↦ TauCeti.Probability.rademacherMeasure

/-- Product uniform categorical law for the mask sequence `(\mathcal{M}_0, \dots,
\mathcal{M}_{T-1})`. -/
def maskSeqMeasure (m d₁ T : ℕ) :
    MeasureTheory.Measure (Fin T → Fin d₁ → Fin m) :=
  MeasureTheory.Measure.pi fun _ : Fin T ↦
    MeasureTheory.Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m

/-- Joint probability measure over `(\boldsymbol{\Theta}_0, \mathbf{a}, (\mathcal{M}_t)_{t < T})`
for `GIST` training (`example_paper.tex:428, 1098-1115`). -/
def gistMeasure (d d₁ m T : ℕ) :
    MeasureTheory.Measure
      ((Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) :=
  (initThetaMeasure d d₁).prod ((initRademacherMeasure d₁).prod (maskSeqMeasure m d₁ T))

/-- `initThetaMeasure d d₁` is a probability measure. -/
instance instIsProbabilityMeasureInitThetaMeasure (d d₁ : ℕ) :
    MeasureTheory.IsProbabilityMeasure (initThetaMeasure d d₁) := by
  unfold initThetaMeasure; infer_instance

/-- `initRademacherMeasure d₁` is a probability measure. -/
instance instIsProbabilityMeasureInitRademacherMeasure (d₁ : ℕ) :
    MeasureTheory.IsProbabilityMeasure (initRademacherMeasure d₁) := by
  unfold initRademacherMeasure; infer_instance

/-- `maskSeqMeasure m d₁ T` is a probability measure. -/
instance instIsProbabilityMeasureMaskSeqMeasure (m d₁ T : ℕ) [NeZero m] :
    MeasureTheory.IsProbabilityMeasure (maskSeqMeasure m d₁ T) := by
  unfold maskSeqMeasure; infer_instance

/-- `gistMeasure d d₁ m T` is a probability measure. -/
instance instIsProbabilityMeasureGistMeasure (d d₁ m T : ℕ) [NeZero m] :
    MeasureTheory.IsProbabilityMeasure (gistMeasure d d₁ m T) := by
  unfold gistMeasure; infer_instance

/-- Definitional expansion of `uniformMaskMeasure`. -/
theorem uniformMaskMeasure_def (m : ℕ) :
    uniformMaskMeasure m = (m : ENNReal)⁻¹ • MeasureTheory.Measure.count := by
  rfl

/-- Definitional expansion of `initThetaMeasure`. -/
theorem initThetaMeasure_def (d d₁ : ℕ) :
    initThetaMeasure d d₁ =
      MeasureTheory.Measure.pi fun _ : Fin d₁ ↦
        ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- Definitional expansion of `initRademacherMeasure`. -/
theorem initRademacherMeasure_def (d₁ : ℕ) :
    initRademacherMeasure d₁ =
      MeasureTheory.Measure.pi fun _ : Fin d₁ ↦ TauCeti.Probability.rademacherMeasure := by
  rfl

/-- Definitional expansion of `maskSeqMeasure`. -/
theorem maskSeqMeasure_def (m d₁ T : ℕ) :
    maskSeqMeasure m d₁ T =
      MeasureTheory.Measure.pi fun _ : Fin T ↦
        MeasureTheory.Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m := by
  rfl

/-- Definitional expansion of `gistMeasure`. -/
theorem gistMeasure_def (d d₁ m T : ℕ) :
    gistMeasure d d₁ m T =
      (initThetaMeasure d d₁).prod ((initRademacherMeasure d₁).prod (maskSeqMeasure m d₁ T)) := by
  rfl

/-- Kernel approximation event on initial weights `θ` and mask sequence `m_seq`: entrywise
concentration of `\mathbf{H}^{(j)}(t, 0, 0)` within `s` of `\mathbf{H}^\infty`, global flip-count
bound at radius `rTraj`, and subnetwork flip-count bound at radius `rTraj`. -/
def KernelGoodEvent (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (s rTraj : ℝ)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (m_seq : Fin T → Fin d₁ → Fin m) : Prop :=
  (∀ t : Fin T, ∀ j : Fin m, ∀ u v : V,
    |hSub G X (m_seq t) j θ u v - hInf G m X u v| ≤ s) ∧
  (∀ u : V,
    (∑ r : Fin d₁,
      if |⟪transformedFeature G X u, θ r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖
      then (1 : ℝ) else 0) ≤ 4 * (d₁ : ℝ) * rTraj) ∧
  (∀ t : Fin T, ∀ j : Fin m, ∀ u : V,
    (∑ r : Fin d₁,
      maskEntry (m_seq t) j r *
        if |⟪transformedFeature G X u, θ r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖
        then (1 : ℝ) else 0) ≤
      3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)))

/-- Definitional expansion of `KernelGoodEvent`. -/
theorem kernelGoodEvent_iff (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ}
    (X : V → EuclideanSpace ℝ (Fin d)) (s rTraj : ℝ)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (m_seq : Fin T → Fin d₁ → Fin m) :
    KernelGoodEvent G X s rTraj θ m_seq ↔
      (∀ t : Fin T, ∀ j : Fin m, ∀ u v : V,
        |hSub G X (m_seq t) j θ u v - hInf G m X u v| ≤ s) ∧
      (∀ u : V,
        (∑ r : Fin d₁,
          if |⟪transformedFeature G X u, θ r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖
          then (1 : ℝ) else 0) ≤ 4 * (d₁ : ℝ) * rTraj) ∧
      (∀ t : Fin T, ∀ j : Fin m, ∀ u : V,
        (∑ r : Fin d₁,
          maskEntry (m_seq t) j r *
            if |⟪transformedFeature G X u, θ r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖
            then (1 : ℝ) else 0) ≤
          3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ))) := by
  rfl

end KernelsAndProbability

end Papers.arxiv_2102_10424

end
