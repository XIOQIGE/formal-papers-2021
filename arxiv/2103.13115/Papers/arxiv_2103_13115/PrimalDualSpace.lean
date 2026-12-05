module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Cui, Barbara Franci, Sergio
   Grammatico, Uday V. Shanbhag, Mathias Staudigl, "A relaxed-inertial forward-backward-forward
   algorithm for Stochastic Generalized Nash equilibrium seeking", arXiv:2103.13115,
   https://arxiv.org/abs/2103.13115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shisheng Cui, Barbara Franci,
Sergio Grammatico, Uday V. Shanbhag, Mathias Staudigl, "A relaxed-inertial
forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking", arXiv:2103.13115 (v1), https://arxiv.org/abs/2103.13115.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2103_13115.Defs

import Mathlib.Analysis.Matrix.Normed

/-!
# Primal-Dual Product Space, Graph Laplacians, Splitting Operators, and Preconditioning

Defines the primal-dual state space $\mathsf{X} = \mathbb{R}^d \times \mathbb{R}^{mN} \times
\mathbb{R}^{mN}$, communication graph Standing Assumption 5, weighted and tensorized graph
Laplacians $\mathbf{L}$ and $\bar{\mathbf{L}}$, distributed forward and subdifferential splitting
operators $V = V_1 + V_2$ and $T$, diagonal step-size preconditioning operators $\Psi$ and
$\Psi^{-1}$, the warped resolvent $\mathrm{J}_{\Psi^{-1} T}$, and the monotone-inclusion residuals
for Sections II.B, III, and V.A of Shisheng Cui, Barbara Franci, Sergio Grammatico, Uday V.
Shanbhag, and Mathias Staudigl, *"A relaxed-inertial forward-backward-forward algorithm for
Stochastic Generalized Nash equilibrium seeking"* (`arXiv:2103.13115v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2103.13115».CollectiveDualSpace`, `Papers.«arxiv-2103.13115».PrimalDualSpace`,
  `Papers.«arxiv-2103.13115».mkPrimalDual`, `Papers.«arxiv-2103.13115».primalProj`,
  `Papers.«arxiv-2103.13115».auxProj`, `Papers.«arxiv-2103.13115».dualProj`,
  `Papers.«arxiv-2103.13115».collectiveNonnegOrthant`.
- `Papers.«arxiv-2103.13115».commNeighbors`, `Papers.«arxiv-2103.13115».IsStandingAssumption5`,
  `Papers.«arxiv-2103.13115».weightedDegree`, `Papers.«arxiv-2103.13115».maxWeightedDegree`,
  `Papers.«arxiv-2103.13115».weightedLaplacianMatrix`,
  `Papers.«arxiv-2103.13115».weightedLaplacian`, `Papers.«arxiv-2103.13115».tensorizedLaplacian`.
- `Papers.«arxiv-2103.13115».CoupledCompositeGame.blockCouplingMap`,
  `Papers.«arxiv-2103.13115».CoupledCompositeGame.stackedCouplingRhs`,
  `Papers.«arxiv-2103.13115».distributedForwardOp`,
  `Papers.«arxiv-2103.13115».distributedForwardOp1`,
  `Papers.«arxiv-2103.13115».distributedForwardOp2`,
  `Papers.«arxiv-2103.13115».distributedSubdiffOp`,
  `Papers.«arxiv-2103.13115».distributedInclusionOp`,
  `Papers.«arxiv-2103.13115».forwardLipschitzConst`.
- `Papers.«arxiv-2103.13115».AgentStepSizes`, `Papers.«arxiv-2103.13115».precondOp`,
  `Papers.«arxiv-2103.13115».invPrecondOp`, `Papers.«arxiv-2103.13115».warpedResolvent`,
  `Papers.«arxiv-2103.13115».metricResidualPsi`, `Papers.«arxiv-2103.13115».euclResidualPsi`.

## Source correspondence

Anchored to `Fast-main_v8.tex`:
- `\label{ass:graph}` and Section II.B (lines 644–674): `commNeighbors`, `IsStandingAssumption5`,
  `weightedDegree`, `maxWeightedDegree`, `weightedLaplacianMatrix`, `weightedLaplacian`,
  `tensorizedLaplacian`, `PrimalDualSpace`, `distributedForwardOp`, `distributedSubdiffOp`,
  `forwardLipschitzConst`.
- `\label{eq:Psi}` and Section III / V.A (lines 804–807, 821, 1005–1009): `AgentStepSizes`,
  `precondOp`, `invPrecondOp`, `warpedResolvent`, `metricResidualPsi`, `euclResidualPsi`.

## Formalization notes

In Section V.A (lines 1007 and 1049 of `arXiv:2103.13115v1`), $r_\Psi(x)$ is written without the
$\Psi$-subscript on the norm while line 1051 bounds $\frac{1}{2} r_\Psi^2(Z_k)$ using the
$\Psi$-induced norm; both `metricResidualPsi` ($\Psi$-norm) and `euclResidualPsi` (unweighted
Euclidean norm) are formalized here.
-/

public section

namespace Papers.arxiv_2103_13115

open MonotoneOperator Set
open scoped InnerProductSpace NNReal

/-! ### Collective dual space and primal-dual Hilbert space $\mathsf{X}$ -/

section PrimalDualCarrier

/-- Stacked $N$-agent Euclidean multiplier space $\mathbb{R}^{mN} = \prod_{i=1}^N \mathbb{R}^m$ with
$\ell^2$ inner product. -/
abbrev CollectiveDualSpace (N m : ℕ) : Type :=
  PiLp 2 (fun _ : Fin N ↦ CouplingSpace m)

/-- Primal-dual product space $\mathsf{X} = \mathbb{R}^d \times \mathbb{R}^{mN} \times
\mathbb{R}^{mN}$ carrying $\mathbf{x} = (\mathbf{u}, \boldsymbol{\mu}, \boldsymbol{\lambda})$ with
the Euclidean $\ell^2$ product inner product. -/
abbrev PrimalDualSpace {N : ℕ} (d : Fin N → ℕ) (m : ℕ) : Type :=
  WithLp 2 (CollectivePrimalSpace d × WithLp 2 (CollectiveDualSpace N m × CollectiveDualSpace N m))

/-- Bundles $(\mathbf{u}, \boldsymbol{\mu}, \boldsymbol{\lambda})$ into `PrimalDualSpace d m`. -/
def mkPrimalDual {N : ℕ} {d : Fin N → ℕ} {m : ℕ} (u : CollectivePrimalSpace d)
    (mu lam : CollectiveDualSpace N m) : PrimalDualSpace d m :=
  WithLp.toLp 2 (u, WithLp.toLp 2 (mu, lam))

/-- Definitional unfolding of `mkPrimalDual`. -/
theorem mkPrimalDual_def {N : ℕ} {d : Fin N → ℕ} {m : ℕ} (u : CollectivePrimalSpace d)
    (mu lam : CollectiveDualSpace N m) :
    mkPrimalDual u mu lam = WithLp.toLp 2 (u, WithLp.toLp 2 (mu, lam)) := by rfl

/-- Continuous linear projection $\Pi_{\mathbf{u}} : \mathsf{X} \to \mathbb{R}^d$ extracting the
primal strategy profile $\mathbf{u}$. -/
def primalProj {N : ℕ} (d : Fin N → ℕ) (m : ℕ) :
    PrimalDualSpace d m →L[ℝ] CollectivePrimalSpace d :=
  (ContinuousLinearMap.fst ℝ (CollectivePrimalSpace d)
    (WithLp 2 (CollectiveDualSpace N m × CollectiveDualSpace N m))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (CollectivePrimalSpace d)
      (WithLp 2 (CollectiveDualSpace N m × CollectiveDualSpace N m))).toContinuousLinearMap

/-- Continuous linear projection $\Pi_{\boldsymbol{\mu}} : \mathsf{X} \to \mathbb{R}^{mN}$
extracting the auxiliary consensus variable $\boldsymbol{\mu}$. -/
def auxProj {N : ℕ} (d : Fin N → ℕ) (m : ℕ) :
    PrimalDualSpace d m →L[ℝ] CollectiveDualSpace N m :=
  (ContinuousLinearMap.fst ℝ (CollectiveDualSpace N m) (CollectiveDualSpace N m)).comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ (CollectiveDualSpace N m)
      (CollectiveDualSpace N m)).toContinuousLinearMap.comp <|
    (ContinuousLinearMap.snd ℝ (CollectivePrimalSpace d)
      (WithLp 2 (CollectiveDualSpace N m × CollectiveDualSpace N m))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (CollectivePrimalSpace d)
        (WithLp 2 (CollectiveDualSpace N m × CollectiveDualSpace N m))).toContinuousLinearMap

/-- Continuous linear projection $\Pi_{\boldsymbol{\lambda}} : \mathsf{X} \to \mathbb{R}^{mN}$
extracting the dual multiplier profile $\boldsymbol{\lambda}$. -/
def dualProj {N : ℕ} (d : Fin N → ℕ) (m : ℕ) :
    PrimalDualSpace d m →L[ℝ] CollectiveDualSpace N m :=
  (ContinuousLinearMap.snd ℝ (CollectiveDualSpace N m) (CollectiveDualSpace N m)).comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ (CollectiveDualSpace N m)
      (CollectiveDualSpace N m)).toContinuousLinearMap.comp <|
    (ContinuousLinearMap.snd ℝ (CollectivePrimalSpace d)
      (WithLp 2 (CollectiveDualSpace N m × CollectiveDualSpace N m))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (CollectivePrimalSpace d)
        (WithLp 2 (CollectiveDualSpace N m × CollectiveDualSpace N m))).toContinuousLinearMap

section PrimalDualAPI

variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ}

@[simp, grind =]
theorem primalProj_mkPrimalDual (u : CollectivePrimalSpace d) (mu lam : CollectiveDualSpace N m) :
    primalProj d m (mkPrimalDual u mu lam) = u := by rfl

@[simp, grind =]
theorem auxProj_mkPrimalDual (u : CollectivePrimalSpace d) (mu lam : CollectiveDualSpace N m) :
    auxProj d m (mkPrimalDual u mu lam) = mu := by rfl

@[simp, grind =]
theorem dualProj_mkPrimalDual (u : CollectivePrimalSpace d) (mu lam : CollectiveDualSpace N m) :
    dualProj d m (mkPrimalDual u mu lam) = lam := by rfl

@[simp, grind =]
theorem mkPrimalDual_eta (x : PrimalDualSpace d m) :
    mkPrimalDual (primalProj d m x) (auxProj d m x) (dualProj d m x) = x := by rfl

/-- Componentwise extensionality on `PrimalDualSpace d m`. -/
theorem primalDualSpace_ext {x y : PrimalDualSpace d m}
    (hu : primalProj d m x = primalProj d m y)
    (hmu : auxProj d m x = auxProj d m y)
    (hlam : dualProj d m x = dualProj d m y) : x = y := by
  rw [← mkPrimalDual_eta x, ← mkPrimalDual_eta y, hu, hmu, hlam]

@[simp, grind =]
theorem mkPrimalDual_zero :
    mkPrimalDual (0 : CollectivePrimalSpace d) (0 : CollectiveDualSpace N m) 0 = 0 := by rfl

@[simp, grind =]
theorem mkPrimalDual_add (u₁ u₂ : CollectivePrimalSpace d)
    (mu₁ mu₂ lam₁ lam₂ : CollectiveDualSpace N m) :
    mkPrimalDual (u₁ + u₂) (mu₁ + mu₂) (lam₁ + lam₂) =
      mkPrimalDual u₁ mu₁ lam₁ + mkPrimalDual u₂ mu₂ lam₂ := by rfl

@[simp, grind =]
theorem mkPrimalDual_sub (u₁ u₂ : CollectivePrimalSpace d)
    (mu₁ mu₂ lam₁ lam₂ : CollectiveDualSpace N m) :
    mkPrimalDual (u₁ - u₂) (mu₁ - mu₂) (lam₁ - lam₂) =
      mkPrimalDual u₁ mu₁ lam₁ - mkPrimalDual u₂ mu₂ lam₂ := by rfl

@[simp, grind =]
theorem mkPrimalDual_neg (u : CollectivePrimalSpace d) (mu lam : CollectiveDualSpace N m) :
    mkPrimalDual (-u) (-mu) (-lam) = -mkPrimalDual u mu lam := by rfl

@[simp, grind =]
theorem mkPrimalDual_smul (c : ℝ) (u : CollectivePrimalSpace d)
    (mu lam : CollectiveDualSpace N m) :
    mkPrimalDual (c • u) (c • mu) (c • lam) = c • mkPrimalDual u mu lam := by rfl

/-- Euclidean inner-product decomposition on `PrimalDualSpace d m`. -/
theorem inner_primalDualSpace (x y : PrimalDualSpace d m) :
    ⟪x, y⟫_ℝ = ⟪primalProj d m x, primalProj d m y⟫_ℝ +
      ⟪auxProj d m x, auxProj d m y⟫_ℝ + ⟪dualProj d m x, dualProj d m y⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, add_assoc]
  rfl

/-- Squared Euclidean norm decomposition on `PrimalDualSpace d m`. -/
theorem norm_sq_primalDualSpace (x : PrimalDualSpace d m) :
    ‖x‖ ^ 2 = ‖primalProj d m x‖ ^ 2 + ‖auxProj d m x‖ ^ 2 + ‖dualProj d m x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_primalDualSpace, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Stacked nonnegative orthant $\mathbb{R}^{mN}_{\ge 0} = \prod_{i=1}^N \mathbb{R}^m_{\ge 0}$. -/
def collectiveNonnegOrthant (N m : ℕ) : Set (CollectiveDualSpace N m) :=
  {lam | ∀ i : Fin N, lam i ∈ ProperCone.nonnegOrthant (Fin m)}

/-- Definitional unfolding of `collectiveNonnegOrthant`. -/
theorem collectiveNonnegOrthant_def (N m : ℕ) :
    collectiveNonnegOrthant N m =
      {lam | ∀ i : Fin N, lam i ∈ ProperCone.nonnegOrthant (Fin m)} := by rfl

@[simp, grind =]
theorem mem_collectiveNonnegOrthant_iff {lam : CollectiveDualSpace N m} :
    lam ∈ collectiveNonnegOrthant N m ↔ ∀ i : Fin N, lam i ∈ ProperCone.nonnegOrthant (Fin m) := by
  rfl

/-- Consensus embedding $\mathbf{1}_N \otimes \lambda \in \mathbb{R}^{mN}$ repeating $\lambda \in
\mathbb{R}^m$ across all $N$ agents. -/
def consensusDual (N : ℕ) {m : ℕ} (lam : CouplingSpace m) : CollectiveDualSpace N m :=
  WithLp.toLp 2 (fun _ : Fin N ↦ lam)

/-- Definitional unfolding of `consensusDual`. -/
theorem consensusDual_def (N : ℕ) (lam : CouplingSpace m) :
    consensusDual N lam = WithLp.toLp 2 (fun _ : Fin N ↦ lam) := by rfl

@[simp, grind =]
theorem consensusDual_apply (N : ℕ) (lam : CouplingSpace m) (i : Fin N) :
    consensusDual N lam i = lam := by rfl

end PrimalDualAPI

end PrimalDualCarrier

/-! ### Communication graph Standing Assumption 5 and weighted/tensorized Laplacians -/

section CommunicationGraph

variable {N : ℕ}

/-- Communication neighborhood $\mathcal{N}_i^\lambda = \{j \mid w_{i,j} > 0\}$ of agent $i$. -/
def commNeighbors (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : Set (Fin N) :=
  {j | 0 < W i j}

/-- Definitional unfolding of `commNeighbors`. -/
theorem commNeighbors_def (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    commNeighbors W i = {j | 0 < W i j} := by rfl

@[simp, grind =]
theorem mem_commNeighbors_iff {W : Matrix (Fin N) (Fin N) ℝ} {i j : Fin N} :
    j ∈ commNeighbors W i ↔ 0 < W i j := by rfl

/-- **Standing Assumption 5** (`\label{ass:graph}`): the communication adjacency matrix $\mathbf{W}$
is symmetric and irreducible (`Matrix.IsSymm W ∧ Matrix.IsIrreducible W`). -/
def IsStandingAssumption5 (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  W.IsSymm ∧ W.IsIrreducible

/-- Definitional unfolding of `IsStandingAssumption5`. -/
theorem isStandingAssumption5_def (W : Matrix (Fin N) (Fin N) ℝ) :
    IsStandingAssumption5 W = (W.IsSymm ∧ W.IsIrreducible) := by rfl

@[simp, grind =]
theorem isStandingAssumption5_iff {W : Matrix (Fin N) (Fin N) ℝ} :
    IsStandingAssumption5 W ↔ W.IsSymm ∧ W.IsIrreducible := by rfl

/-- Weighted degree $(\mathbf{W}\mathbf{1}_N)_i = \sum_{j=1}^N w_{i,j}$ of agent $i$. -/
def weightedDegree (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, W i j

/-- Definitional unfolding of `weightedDegree`. -/
theorem weightedDegree_def (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    weightedDegree W i = ∑ j : Fin N, W i j := by rfl

/-- Maximum weighted degree $\Delta := \max_{i \in \mathcal{I}} (\mathbf{W}\mathbf{1}_N)_i$ for a
nonempty player set (`[NeZero N]`). -/
def maxWeightedDegree [NeZero N] (W : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (weightedDegree W)

/-- Definitional unfolding of `maxWeightedDegree`. -/
theorem maxWeightedDegree_def [NeZero N] (W : Matrix (Fin N) (Fin N) ℝ) :
    maxWeightedDegree W = Finset.univ.sup' Finset.univ_nonempty (weightedDegree W) := by rfl

/-- Weighted graph Laplacian matrix $\mathbf{L} = \mathrm{diag}\{(\mathbf{W}\mathbf{1}_N)_1, \dots,
(\mathbf{W}\mathbf{1}_N)_N\} - \mathbf{W}$. -/
def weightedLaplacianMatrix (W : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (weightedDegree W) - W

/-- Definitional unfolding of `weightedLaplacianMatrix`. -/
theorem weightedLaplacianMatrix_def (W : Matrix (Fin N) (Fin N) ℝ) :
    weightedLaplacianMatrix W = Matrix.diagonal (weightedDegree W) - W := by rfl

@[simp, grind =]
theorem weightedLaplacianMatrix_apply_same (W : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    weightedLaplacianMatrix W i i = weightedDegree W i - W i i := by
  simp [weightedLaplacianMatrix]

@[simp, grind =]
theorem weightedLaplacianMatrix_apply_of_ne (W : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N}
    (hij : i ≠ j) : weightedLaplacianMatrix W i j = -W i j := by
  simp [weightedLaplacianMatrix, hij]

/-- Continuous linear weighted Laplacian operator $\mathbf{L} : \mathbb{R}^N \to_L \mathbb{R}^N$ on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def weightedLaplacian (W : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin N, weightedLaplacianMatrix W i j * x j)
      map_add' := fun x y ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext i; simp [Finset.mul_sum, mul_left_comm] }

@[simp, grind =]
theorem weightedLaplacian_apply (W : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    weightedLaplacian W x i = ∑ j : Fin N, weightedLaplacianMatrix W i j * x j := by rfl

/-- Edge-difference evaluation formula $(\mathbf{L} x)_i = \sum_j w_{i,j} (x_i - x_j)$. -/
theorem weightedLaplacian_apply_eq_sum_sub (W : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    weightedLaplacian W x i = ∑ j : Fin N, W i j * (x i - x j) := by
  rw [weightedLaplacian_apply]
  have hdiag : (∑ j : Fin N, Matrix.diagonal (weightedDegree W) i j * x j) =
      weightedDegree W i * x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.diagonal_apply_ne' _ hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  simp only [weightedLaplacianMatrix_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hdiag,
    weightedDegree_def, Finset.sum_mul, mul_sub]

/-- Tensorized Laplacian $\bar{\mathbf{L}} = \mathbf{L} \otimes \mathbf{I}_m : \mathbb{R}^{mN} \to_L
\mathbb{R}^{mN}$ acting blockwise on `CollectiveDualSpace N m`. -/
noncomputable def tensorizedLaplacian (W : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) :
    CollectiveDualSpace N m →L[ℝ] CollectiveDualSpace N m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun lam ↦ WithLp.toLp 2
        (fun i ↦ ∑ j : Fin N, weightedLaplacianMatrix W i j • lam j)
      map_add' := fun x y ↦ by
        ext i r; simp [WithLp.ofLp_sum, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i r; simp [WithLp.ofLp_sum, Finset.mul_sum, mul_left_comm] }

@[simp, grind =]
theorem tensorizedLaplacian_apply (W : Matrix (Fin N) (Fin N) ℝ) (m : ℕ)
    (lam : CollectiveDualSpace N m) (i : Fin N) :
    tensorizedLaplacian W m lam i = ∑ j : Fin N, weightedLaplacianMatrix W i j • lam j := by rfl

/-- Edge-difference block formula $(\bar{\mathbf{L}} \boldsymbol{\lambda})_i = \sum_j w_{i,j}
(\lambda_i - \lambda_j)$. -/
theorem tensorizedLaplacian_apply_eq_sum_sub (W : Matrix (Fin N) (Fin N) ℝ) (m : ℕ)
    (lam : CollectiveDualSpace N m) (i : Fin N) :
    tensorizedLaplacian W m lam i = ∑ j : Fin N, W i j • (lam i - lam j) := by
  ext r
  simp only [tensorizedLaplacian_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  let xr : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j ↦ lam j r)
  simpa [xr] using weightedLaplacian_apply_eq_sum_sub W xr i

end CommunicationGraph

/-! ### Distributed splitting operators $V = V_1 + V_2$ and $T$ -/

section SplittingOperators

variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ}

/-- Block-diagonal coupling operator $\mathbf{D} = \mathrm{diag}\{D_1, \dots, D_N\} : \mathbb{R}^d
\to_L \mathbb{R}^{mN}$. -/
noncomputable def CoupledCompositeGame.blockCouplingMap (G : CoupledCompositeGame N d m) :
    CollectivePrimalSpace d →L[ℝ] CollectiveDualSpace N m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ G.couplingBlock i (u i))
      map_add' := fun u v ↦ by ext i r; simp
      map_smul' := fun c u ↦ by ext i r; simp }

@[simp, grind =]
theorem CoupledCompositeGame.blockCouplingMap_apply (G : CoupledCompositeGame N d m)
    (u : CollectivePrimalSpace d) (i : Fin N) :
    G.blockCouplingMap u i = G.couplingBlock i (u i) := by rfl

@[simp, grind =]
theorem CoupledCompositeGame.blockCouplingMap_adjoint_apply (G : CoupledCompositeGame N d m)
    (lam : CollectiveDualSpace N m) (i : Fin N) :
    G.blockCouplingMap.adjoint lam i = (G.couplingBlock i).adjoint (lam i) := by
  apply ext_inner_right ℝ; intro vi
  let v : CollectivePrimalSpace d := G.updateAction 0 i vi
  have hv_inner : ⟪G.blockCouplingMap.adjoint lam, v⟫_ℝ =
      ⟪G.blockCouplingMap.adjoint lam i, vi⟫_ℝ := by
    have h := G.sum_updateAction_sub
      (fun j w ↦ ⟪G.blockCouplingMap.adjoint lam j, w⟫_ℝ) 0 i vi
    rw [PiLp.inner_apply]; simpa [v] using h
  have hv_rhs : ⟪lam, G.blockCouplingMap v⟫_ℝ = ⟪lam i, G.couplingBlock i vi⟫_ℝ := by
    have h := G.sum_updateAction_sub (fun j w ↦ ⟪lam j, G.couplingBlock j w⟫_ℝ) 0 i vi
    rw [PiLp.inner_apply]; simpa [v] using h
  rw [← hv_inner, ContinuousLinearMap.adjoint_inner_left, hv_rhs,
    ContinuousLinearMap.adjoint_inner_left]

/-- Stacked local coupling right-hand side $\bar{b} = (b_1, \dots, b_N)^\top \in \mathbb{R}^{mN}$.
-/
def CoupledCompositeGame.stackedCouplingRhs (G : CoupledCompositeGame N d m) :
    CollectiveDualSpace N m :=
  WithLp.toLp 2 G.couplingRhs

/-- Definitional unfolding of `CoupledCompositeGame.stackedCouplingRhs`. -/
theorem CoupledCompositeGame.stackedCouplingRhs_def (G : CoupledCompositeGame N d m) :
    G.stackedCouplingRhs = WithLp.toLp 2 G.couplingRhs := by rfl

@[simp, grind =]
theorem CoupledCompositeGame.stackedCouplingRhs_apply (G : CoupledCompositeGame N d m) (i : Fin N) :
    G.stackedCouplingRhs i = G.couplingRhs i := by rfl

/-- Distributed single-valued forward operator $V : \mathsf{X} \to \mathsf{X}$ of Section II.B:
$V(\mathbf{u}, \boldsymbol{\mu}, \boldsymbol{\lambda}) = (F(\mathbf{u}) + \mathbf{D}^\top
\boldsymbol{\lambda},\, \bar{\mathbf{L}}\boldsymbol{\lambda},\, \bar{b} +
\bar{\mathbf{L}}(\boldsymbol{\lambda} - \boldsymbol{\mu}) - \mathbf{D}\mathbf{u})$. -/
noncomputable def distributedForwardOp (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) : PrimalDualSpace d m :=
  mkPrimalDual
    (G.pseudogradient (primalProj d m x) + G.blockCouplingMap.adjoint (dualProj d m x))
    (tensorizedLaplacian W m (dualProj d m x))
    (G.stackedCouplingRhs + tensorizedLaplacian W m (dualProj d m x - auxProj d m x) -
      G.blockCouplingMap (primalProj d m x))

/-- Definitional unfolding of `distributedForwardOp`. -/
theorem distributedForwardOp_def (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) :
    distributedForwardOp G W x =
      mkPrimalDual
        (G.pseudogradient (primalProj d m x) + G.blockCouplingMap.adjoint (dualProj d m x))
        (tensorizedLaplacian W m (dualProj d m x))
        (G.stackedCouplingRhs + tensorizedLaplacian W m (dualProj d m x - auxProj d m x) -
          G.blockCouplingMap (primalProj d m x)) := by rfl

@[simp, grind =]
theorem primalProj_distributedForwardOp (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) :
    primalProj d m (distributedForwardOp G W x) =
      G.pseudogradient (primalProj d m x) + G.blockCouplingMap.adjoint (dualProj d m x) := by rfl

@[simp, grind =]
theorem auxProj_distributedForwardOp (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) :
    auxProj d m (distributedForwardOp G W x) = tensorizedLaplacian W m (dualProj d m x) := by rfl

@[simp, grind =]
theorem dualProj_distributedForwardOp (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) :
    dualProj d m (distributedForwardOp G W x) =
      G.stackedCouplingRhs + tensorizedLaplacian W m (dualProj d m x - auxProj d m x) -
        G.blockCouplingMap (primalProj d m x) := by rfl

/-- First monotone part $V_1(\mathbf{x}) = (F(\mathbf{u}), \mathbf{0}_{mN}, \bar{b} +
\bar{\mathbf{L}}\boldsymbol{\lambda})$ in the proof of Lemma 1(i). -/
noncomputable def distributedForwardOp1 (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) : PrimalDualSpace d m :=
  mkPrimalDual (G.pseudogradient (primalProj d m x)) 0
    (G.stackedCouplingRhs + tensorizedLaplacian W m (dualProj d m x))

/-- Definitional unfolding of `distributedForwardOp1`. -/
theorem distributedForwardOp1_def (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) :
    distributedForwardOp1 G W x =
      mkPrimalDual (G.pseudogradient (primalProj d m x)) 0
        (G.stackedCouplingRhs + tensorizedLaplacian W m (dualProj d m x)) := by rfl

@[simp, grind =]
theorem primalProj_distributedForwardOp1 (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) :
    primalProj d m (distributedForwardOp1 G W x) = G.pseudogradient (primalProj d m x) := by rfl

@[simp, grind =]
theorem auxProj_distributedForwardOp1 (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) :
    auxProj d m (distributedForwardOp1 G W x) = 0 := by rfl

@[simp, grind =]
theorem dualProj_distributedForwardOp1 (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) :
    dualProj d m (distributedForwardOp1 G W x) =
      G.stackedCouplingRhs + tensorizedLaplacian W m (dualProj d m x) := by rfl

/-- Skew-symmetric continuous linear part $V_2(\mathbf{x}) = (\mathbf{D}^\top \boldsymbol{\lambda},
\bar{\mathbf{L}}\boldsymbol{\lambda}, -\mathbf{D}\mathbf{u} - \bar{\mathbf{L}}\boldsymbol{\mu})$ in
the proof of Lemma 1(i). -/
noncomputable def distributedForwardOp2 (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) : PrimalDualSpace d m →L[ℝ] PrimalDualSpace d m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkPrimalDual
        (G.blockCouplingMap.adjoint (dualProj d m x))
        (tensorizedLaplacian W m (dualProj d m x))
        (-G.blockCouplingMap (primalProj d m x) - tensorizedLaplacian W m (auxProj d m x))
      map_add' := fun x y ↦ by
        apply primalDualSpace_ext <;> simp; abel
      map_smul' := fun c x ↦ by
        apply primalDualSpace_ext <;> simp [smul_sub] }

@[simp, grind =]
theorem distributedForwardOp2_apply (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) :
    distributedForwardOp2 G W x =
      mkPrimalDual
        (G.blockCouplingMap.adjoint (dualProj d m x))
        (tensorizedLaplacian W m (dualProj d m x))
        (-G.blockCouplingMap (primalProj d m x) - tensorizedLaplacian W m (auxProj d m x)) := by rfl

/-- Splitting identity $V(\mathbf{x}) = V_1(\mathbf{x}) + V_2(\mathbf{x})$. -/
theorem distributedForwardOp_eq_add (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : PrimalDualSpace d m) :
    distributedForwardOp G W x = distributedForwardOp1 G W x + distributedForwardOp2 G W x := by
  apply primalDualSpace_ext <;> simp [map_sub]; abel

/-- Lipschitz constant $\ell_V = \ell + 2\kappa + \|\mathbf{D}\|$ of Lemma 1(i), where $\kappa =
\|\mathbf{L}\|_{\mathrm{op}}$. -/
noncomputable def forwardLipschitzConst (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (ℓ : ℝ≥0) : ℝ≥0 :=
  ℓ + 2 * ‖weightedLaplacian W‖₊ + ‖G.blockCouplingMap‖₊

/-- Definitional unfolding of `forwardLipschitzConst`. -/
theorem forwardLipschitzConst_def (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) (ℓ : ℝ≥0) :
    forwardLipschitzConst G W ℓ = ℓ + 2 * ‖weightedLaplacian W‖₊ + ‖G.blockCouplingMap‖₊ := by rfl

/-- Distributed set-valued subdifferential operator $T : \mathsf{X} \rightrightarrows \mathsf{X}$:
$T(\mathbf{u}, \boldsymbol{\mu}, \boldsymbol{\lambda}) = (\prod_{i=1}^N \partial g_i(u_i)) \times
\{\mathbf{0}_{Nm}\} \times \mathrm{N}_{\mathbb{R}^{mN}_{\ge 0}}(\boldsymbol{\lambda})$. -/
def distributedSubdiffOp (G : CoupledCompositeGame N d m) (x : PrimalDualSpace d m) :
    Set (PrimalDualSpace d m) :=
  {w | (∀ i : Fin N, primalProj d m w i ∈
          TauCeti.subdifferential (innerₗ (AgentSpace d i)) (G.nonsmoothCost i)
            (primalProj d m x i)) ∧
       auxProj d m w = 0 ∧
       dualProj d m w ∈
         VariationalAnalysis.convexNormalCone (collectiveNonnegOrthant N m) (dualProj d m x)}

/-- Definitional unfolding of `distributedSubdiffOp`. -/
theorem distributedSubdiffOp_def (G : CoupledCompositeGame N d m) (x : PrimalDualSpace d m) :
    distributedSubdiffOp G x =
      {w | (∀ i : Fin N, primalProj d m w i ∈
              TauCeti.subdifferential (innerₗ (AgentSpace d i)) (G.nonsmoothCost i)
                (primalProj d m x i)) ∧
           auxProj d m w = 0 ∧
           dualProj d m w ∈
             VariationalAnalysis.convexNormalCone (collectiveNonnegOrthant N m)
               (dualProj d m x)} := by rfl

@[simp, grind =]
theorem mem_distributedSubdiffOp_iff {G : CoupledCompositeGame N d m}
    {x w : PrimalDualSpace d m} :
    w ∈ distributedSubdiffOp G x ↔
      (∀ i : Fin N, primalProj d m w i ∈
        TauCeti.subdifferential (innerₗ (AgentSpace d i)) (G.nonsmoothCost i)
          (primalProj d m x i)) ∧
      auxProj d m w = 0 ∧
      dualProj d m w ∈
        VariationalAnalysis.convexNormalCone (collectiveNonnegOrthant N m) (dualProj d m x) := by
  rfl

/-- Combined monotone-inclusion operator $(V + T)(\mathbf{x})$ on `PrimalDualSpace d m`. -/
noncomputable def distributedInclusionOp (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) : PrimalDualSpace d m → Set (PrimalDualSpace d m) :=
  MonotoneOperator.opAdd (MonotoneOperator.ofFun (distributedForwardOp G W))
    (distributedSubdiffOp G)

/-- Definitional unfolding of `distributedInclusionOp`. -/
theorem distributedInclusionOp_def (G : CoupledCompositeGame N d m)
    (W : Matrix (Fin N) (Fin N) ℝ) :
    distributedInclusionOp G W =
      MonotoneOperator.opAdd (MonotoneOperator.ofFun (distributedForwardOp G W))
        (distributedSubdiffOp G) := by rfl

@[simp, grind =]
theorem zero_mem_distributedInclusionOp_iff {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {x : PrimalDualSpace d m} :
    (0 : PrimalDualSpace d m) ∈ distributedInclusionOp G W x ↔
      -distributedForwardOp G W x ∈ distributedSubdiffOp G x := by
  simp only [distributedInclusionOp_def, MonotoneOperator.mem_opAdd_iff,
    MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun ⟨_, rfl, v, hv, h0⟩ ↦ by rwa [show v = -distributedForwardOp G W x by
      calc v = (distributedForwardOp G W x + v) - distributedForwardOp G W x := by abel
        _ = _ := by rw [h0, zero_sub]] at hv,
    fun h ↦ ⟨_, rfl, _, h, add_neg_cancel _⟩⟩

/-- Characterization of `x ∈ MonotoneOperator.zeroSet (distributedInclusionOp G W)` as
`-distributedForwardOp G W x ∈ distributedSubdiffOp G x`. -/
theorem mem_zeroSet_distributedInclusionOp_iff {G : CoupledCompositeGame N d m}
    {W : Matrix (Fin N) (Fin N) ℝ} {x : PrimalDualSpace d m} :
    x ∈ MonotoneOperator.zeroSet (distributedInclusionOp G W) ↔
      -distributedForwardOp G W x ∈ distributedSubdiffOp G x := by
  simp

end SplittingOperators

/-! ### Agent step sizes, preconditioning $\Psi$ and $\Psi^{-1}$, warped resolvent, and residuals -/

section Preconditioning

/-- Agent-specific positive step sizes $(\gamma_i, \sigma_i, \tau_i)_{i \in \mathcal{I}}$ defining
the block-diagonal preconditioning operator $\Psi = \mathrm{diag}(\boldsymbol{\gamma}^{-1},
\boldsymbol{\sigma}^{-1}, \boldsymbol{\tau}^{-1})$. -/
@[ext]
structure AgentStepSizes (N : ℕ) where
  /-- Primal proximal step size $\gamma_i$ of agent $i$. -/
  γ : Fin N → ℝ
  /-- Auxiliary consensus step size $\sigma_i$ of agent $i$. -/
  σ : Fin N → ℝ
  /-- Dual projection step size $\tau_i$ of agent $i$. -/
  τ : Fin N → ℝ

/-- Strict positivity $\gamma_i > 0$, $\sigma_i > 0$, $\tau_i > 0$ for all $i \in \mathcal{I}$. -/
def AgentStepSizes.IsPositive {N : ℕ} (s : AgentStepSizes N) : Prop :=
  ∀ i : Fin N, 0 < s.γ i ∧ 0 < s.σ i ∧ 0 < s.τ i

/-- Definitional unfolding of `AgentStepSizes.IsPositive`. -/
theorem AgentStepSizes.isPositive_def {N : ℕ} (s : AgentStepSizes N) :
    s.IsPositive = ∀ i : Fin N, 0 < s.γ i ∧ 0 < s.σ i ∧ 0 < s.τ i := by rfl

@[simp, grind =]
theorem AgentStepSizes.isPositive_iff {N : ℕ} {s : AgentStepSizes N} :
    s.IsPositive ↔ ∀ i : Fin N, 0 < s.γ i ∧ 0 < s.σ i ∧ 0 < s.τ i := by rfl

/-- Minimum diagonal entry $\lambda_{\min}(\Psi) = \min_{i \in \mathcal{I}} \{\gamma_i^{-1},
\sigma_i^{-1}, \tau_i^{-1}\}$ of $\Psi$ for `[NeZero N]`. -/
noncomputable def AgentStepSizes.minEigenvalue {N : ℕ} [NeZero N] (s : AgentStepSizes N) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (s.γ i)⁻¹ (min (s.σ i)⁻¹ (s.τ i)⁻¹))

/-- Definitional unfolding of `AgentStepSizes.minEigenvalue`. -/
theorem AgentStepSizes.minEigenvalue_def {N : ℕ} [NeZero N] (s : AgentStepSizes N) :
    s.minEigenvalue =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ min (s.γ i)⁻¹ (min (s.σ i)⁻¹ (s.τ i)⁻¹)) := by
  rfl

/-- Maximum diagonal entry $\lambda_{\max}(\Psi) = \max_{i \in \mathcal{I}} \{\gamma_i^{-1},
\sigma_i^{-1}, \tau_i^{-1}\}$ of $\Psi$ for `[NeZero N]`. -/
noncomputable def AgentStepSizes.maxEigenvalue {N : ℕ} [NeZero N] (s : AgentStepSizes N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (s.γ i)⁻¹ (max (s.σ i)⁻¹ (s.τ i)⁻¹))

/-- Definitional unfolding of `AgentStepSizes.maxEigenvalue`. -/
theorem AgentStepSizes.maxEigenvalue_def {N : ℕ} [NeZero N] (s : AgentStepSizes N) :
    s.maxEigenvalue =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (s.γ i)⁻¹ (max (s.σ i)⁻¹ (s.τ i)⁻¹)) := by
  rfl

/-- Block-diagonal preconditioning operator $\Psi = \mathrm{diag}(\boldsymbol{\gamma}^{-1},
\boldsymbol{\sigma}^{-1}, \boldsymbol{\tau}^{-1})$ on `PrimalDualSpace d m` (`\eqref{eq:Psi}`). -/
noncomputable def precondOp {N : ℕ} (d : Fin N → ℕ) (m : ℕ) (s : AgentStepSizes N) :
    PrimalDualSpace d m →L[ℝ] PrimalDualSpace d m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkPrimalDual
        (WithLp.toLp 2 (fun i ↦ (s.γ i)⁻¹ • primalProj d m x i))
        (WithLp.toLp 2 (fun i ↦ (s.σ i)⁻¹ • auxProj d m x i))
        (WithLp.toLp 2 (fun i ↦ (s.τ i)⁻¹ • dualProj d m x i))
      map_add' := fun x y ↦ by apply primalDualSpace_ext <;> ext i r <;> simp
      map_smul' := fun c x ↦ by apply primalDualSpace_ext <;> ext i r <;> simp [mul_left_comm] }

@[simp, grind =]
theorem primalProj_precondOp {N : ℕ} (d : Fin N → ℕ) (m : ℕ) (s : AgentStepSizes N)
    (x : PrimalDualSpace d m) (i : Fin N) :
    primalProj d m (precondOp d m s x) i = (s.γ i)⁻¹ • primalProj d m x i := by rfl

@[simp, grind =]
theorem auxProj_precondOp {N : ℕ} (d : Fin N → ℕ) (m : ℕ) (s : AgentStepSizes N)
    (x : PrimalDualSpace d m) (i : Fin N) :
    auxProj d m (precondOp d m s x) i = (s.σ i)⁻¹ • auxProj d m x i := by rfl

@[simp, grind =]
theorem dualProj_precondOp {N : ℕ} (d : Fin N → ℕ) (m : ℕ) (s : AgentStepSizes N)
    (x : PrimalDualSpace d m) (i : Fin N) :
    dualProj d m (precondOp d m s x) i = (s.τ i)⁻¹ • dualProj d m x i := by rfl

/-- Inverse block-diagonal preconditioning operator $\Psi^{-1} = \mathrm{diag}(\boldsymbol{\gamma},
\boldsymbol{\sigma}, \boldsymbol{\tau})$ on `PrimalDualSpace d m`. -/
noncomputable def invPrecondOp {N : ℕ} (d : Fin N → ℕ) (m : ℕ) (s : AgentStepSizes N) :
    PrimalDualSpace d m →L[ℝ] PrimalDualSpace d m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkPrimalDual
        (WithLp.toLp 2 (fun i ↦ s.γ i • primalProj d m x i))
        (WithLp.toLp 2 (fun i ↦ s.σ i • auxProj d m x i))
        (WithLp.toLp 2 (fun i ↦ s.τ i • dualProj d m x i))
      map_add' := fun x y ↦ by apply primalDualSpace_ext <;> ext i r <;> simp
      map_smul' := fun c x ↦ by apply primalDualSpace_ext <;> ext i r <;> simp [mul_left_comm] }

@[simp, grind =]
theorem primalProj_invPrecondOp {N : ℕ} (d : Fin N → ℕ) (m : ℕ) (s : AgentStepSizes N)
    (x : PrimalDualSpace d m) (i : Fin N) :
    primalProj d m (invPrecondOp d m s x) i = s.γ i • primalProj d m x i := by rfl

@[simp, grind =]
theorem auxProj_invPrecondOp {N : ℕ} (d : Fin N → ℕ) (m : ℕ) (s : AgentStepSizes N)
    (x : PrimalDualSpace d m) (i : Fin N) :
    auxProj d m (invPrecondOp d m s x) i = s.σ i • auxProj d m x i := by rfl

@[simp, grind =]
theorem dualProj_invPrecondOp {N : ℕ} (d : Fin N → ℕ) (m : ℕ) (s : AgentStepSizes N)
    (x : PrimalDualSpace d m) (i : Fin N) :
    dualProj d m (invPrecondOp d m s x) i = s.τ i • dualProj d m x i := by rfl

/-- Preconditioned Lipschitz constant $\ell_{V,\Psi} = \ell_V / \lambda_{\min}(\Psi)$ of $V$ in the
$\Psi$-induced norm (Section III, line 821). -/
noncomputable def precondLipschitzConst {N : ℕ} [NeZero N] {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ) (ℓ : ℝ≥0)
    (s : AgentStepSizes N) : ℝ :=
  (forwardLipschitzConst G W ℓ : ℝ) / s.minEigenvalue

/-- Definitional unfolding of `precondLipschitzConst`. -/
theorem precondLipschitzConst_def {N : ℕ} [NeZero N] {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ) (ℓ : ℝ≥0)
    (s : AgentStepSizes N) :
    precondLipschitzConst G W ℓ s = (forwardLipschitzConst G W ℓ : ℝ) / s.minEigenvalue := by rfl

/-- Warped resolvent $\mathrm{J}_{\Psi^{-1} T}(z) = (\mathrm{Id} + \Psi^{-1} T)^{-1}(z) =
(\Psi + T)^{-1}(\Psi z)$ on `PrimalDualSpace d m`. -/
noncomputable def warpedResolvent {N : ℕ} {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) (s : AgentStepSizes N) (z : PrimalDualSpace d m) :
    PrimalDualSpace d m :=
  MonotoneOperator.precondResolvent (precondOp d m s) (distributedSubdiffOp G) 1 z

/-- Definitional unfolding of `warpedResolvent`. -/
theorem warpedResolvent_def {N : ℕ} {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) (s : AgentStepSizes N) (z : PrimalDualSpace d m) :
    warpedResolvent G s z =
      MonotoneOperator.precondResolvent (precondOp d m s) (distributedSubdiffOp G) 1 z := by rfl

/-- $\Psi$-norm residual $r_\Psi(x) = \|x - \mathrm{J}_{\Psi^{-1} T}(x - \Psi^{-1} V(x))\|_\Psi$ of
the monotone inclusion $0 \in (V + T)(x)$. -/
noncomputable def metricResidualPsi {N : ℕ} {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ) (s : AgentStepSizes N)
    (x : PrimalDualSpace d m) : ℝ :=
  MonotoneOperator.metricNorm (precondOp d m s)
    (x - warpedResolvent G s (x - invPrecondOp d m s (distributedForwardOp G W x)))

/-- Definitional unfolding of `metricResidualPsi`. -/
theorem metricResidualPsi_def {N : ℕ} {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ) (s : AgentStepSizes N)
    (x : PrimalDualSpace d m) :
    metricResidualPsi G W s x =
      MonotoneOperator.metricNorm (precondOp d m s)
        (x - warpedResolvent G s (x - invPrecondOp d m s (distributedForwardOp G W x))) := by rfl

/-- Unweighted Euclidean residual $\|x - \mathrm{J}_{\Psi^{-1} T}(x - \Psi^{-1} V(x))\|$ matching
the literal notation of Section V.A, line 1007. -/
noncomputable def euclResidualPsi {N : ℕ} {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ) (s : AgentStepSizes N)
    (x : PrimalDualSpace d m) : ℝ :=
  ‖x - warpedResolvent G s (x - invPrecondOp d m s (distributedForwardOp G W x))‖

/-- Definitional unfolding of `euclResidualPsi`. -/
theorem euclResidualPsi_def {N : ℕ} {d : Fin N → ℕ} {m : ℕ}
    (G : CoupledCompositeGame N d m) (W : Matrix (Fin N) (Fin N) ℝ) (s : AgentStepSizes N)
    (x : PrimalDualSpace d m) :
    euclResidualPsi G W s x =
      ‖x - warpedResolvent G s (x - invPrecondOp d m s (distributedForwardOp G W x))‖ := by rfl

end Preconditioning

end Papers.arxiv_2103_13115
