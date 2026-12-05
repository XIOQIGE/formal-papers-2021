module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqing Qi, Fang Li, Shengli Tan, Xiangyun
   Zhang, "Training Generative Adversarial Networks with Adaptive Composite Gradient",
   arXiv:2111.05508 (v1), https://arxiv.org/abs/2111.05508. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.ConvexInterpolation.Classes
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

import PaperLib.Optimization.FirstOrder.AffineSmoothness
import PaperLib.Optimization.FirstOrder.ProximalGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Adaptive Composite Gradient (ACG): Core Definitions and Algorithms

Core definitions, game formulations, orthogonal projection properties, least-squares trajectory
extrapolation, companion-matrix spectral criterion, and the Adaptive Composite Gradient (ACG)
update rules for bilinear and general $n$-player differentiable games from Qi, Li, Tan, and Zhang
(`arXiv:2111.05508v1`).

## Main declarations

* `Papers.arxiv_2111_05508.MultiPlayerGame`, `Papers.arxiv_2111_05508.simultaneousGrad`,
  `Papers.arxiv_2111_05508.gameHessian`, `Papers.arxiv_2111_05508.gameHessianSymm`,
  `Papers.arxiv_2111_05508.gameHessianSkew`, `Papers.arxiv_2111_05508.sgaField`:
  differentiable $n$-player games, simultaneous gradient, game Hessian, generalized Helmholtz
  decomposition, and Symplectic Gradient Adjustment (SGA).
* `Papers.arxiv_2111_05508.bilinearPayoff`, `Papers.arxiv_2111_05508.bilinearZeroSumLoss`,
  `Papers.arxiv_2111_05508.bilinearMultiPlayerGame`,
  `Papers.arxiv_2111_05508.bilinearJointGrad`, `Papers.arxiv_2111_05508.affineBilinearPayoff`:
  zero-sum bilinear and affine bilinear games, `MultiPlayerGame 2` / `GameTheory.zeroSumPayoff`
  bridges, and Hamiltonian Hessian vanishing (`S = 0`).
* `Papers.arxiv_2111_05508.vecProj`, `Papers.arxiv_2111_05508.vecProjCoeff`,
  `Papers.arxiv_2111_05508.proj_eq_smul`: orthogonal vector projection and scalar multiple
  identity.
* `Papers.arxiv_2111_05508.IsLeastSquaresExtrapolationCoeff`,
  `Papers.arxiv_2111_05508.extrapolateStep`, `Papers.arxiv_2111_05508.extrapolateIter`,
  `Papers.arxiv_2111_05508.companionMatrix`,
  `Papers.arxiv_2111_05508.acgBilinearCompositeGrad`, `Papers.arxiv_2111_05508.acgBilinearStep`,
  `Papers.arxiv_2111_05508.acgGeneralCompositeGrad`, `Papers.arxiv_2111_05508.acgGeneralStep`:
  least-squares predictor $\mathcal{F}$, companion matrix $C_k$, and Algorithms 1 and 2.
* `Papers.arxiv_2111_05508.IsSmoothConvexClass`,
  `Papers.arxiv_2111_05508.isSmoothStronglyConvex_coe_iff_bregman`,
  `Papers.arxiv_2111_05508.IsLocalNashFixedPoint`,
  `Papers.arxiv_2111_05508.erratum_localNashFixedPoint_stability_vacuous`: function class
  $\mathscr{F}_L^{1,1}$, canonical `Optimization.IsSmoothStronglyConvex`
  ($\mathscr{F}_{\mu, L}^{1,1}$) bridge, and fixed-point local Nash equilibria.

## Source correspondence

Read against `ACG.tex` (`arXiv:2111.05508v1`):

* `Definition \ref{D1}`, `\eqref{Hess}`: `MultiPlayerGame`, `simultaneousGrad`, `gameHessian`,
  `gameHessianSymm`, `gameHessianSkew`, `gameHessian_eq_symm_add_skew`, `sgaField`.
* `\eqref{eq3}`, `\eqref{f1}`: `bilinearPayoff`, `bilinearZeroSumLoss`,
  `bilinearZeroSumLoss_sum_eq_zero`, `bilinearMultiPlayerGame`,
  `simultaneousGrad_bilinearMultiPlayerGame`, `neg_bilinearZeroSumLoss_eq_zeroSumPayoff`,
  `isNashEquilibrium_bilinearZeroSumLoss_zero`, `bilinearJointGrad`,
  `gameHessianSymm_bilinearJointGrad`, `sgaField_bilinearJointGrad`, `affineBilinearPayoff`,
  `affineBilinearPayoff_sub_equilibrium`.
* `Proposition \ref{p1}`, `\label{A1,A2}`: `vecProj`, `vecProjCoeff`,
  `vecProj_eq_starProjection`, `proj_eq_smul`, `inner_sub_vecProj_eq_zero`.
* Section 3.2, Section 4, `Algorithm \ref{alg1}`, `\eqref{f5}`, `Algorithm \ref{alg2}`:
  `IsLeastSquaresExtrapolationCoeff`, `extrapolateStep`, `extrapolateIter`, `companionMatrix`,
  `companionMatrix_zero_spectralRadius_lt_one`, `acgBilinearCompositeGrad`, `acgBilinearStep`,
  `acgGeneralCompositeGrad`, `acgGeneralStep`.
* `Definition \ref{D2}`, `Definition \ref{D3}`: `IsSmoothConvexClass`,
  `isSmoothConvexClass_of_lipschitz_grad`, `isSmoothStronglyConvex_coe_of_isSmoothConvexClass`,
  `isSmoothStronglyConvex_coe_iff_bregman`, `IsLocalNashFixedPoint`,
  `erratum_localNashFixedPoint_stability_vacuous`.

## Formalization Notes

* Erratum 4 (`ACG.tex` lines 541–543, `Definition \ref{D3}`): the second sentence calls a fixed
  point $W^*$ with $g(W^*) = 0$ stable if $g(W^*) \ge 0$ and unstable if $g(W^*) \le 0$; both
  inequalities hold vacuously for every fixed point
  (`erratum_localNashFixedPoint_stability_vacuous`).
* Erratum 6 (`ACG.tex` line 273, `\eqref{eq3}`): the second player's payoff is printed as
  `\ell_1(w^1, w^2) = -(w^1)^T A w^2` instead of `\ell_2(w^1, w^2) = -(w^1)^T A w^2`;
  `bilinearZeroSumLoss` uses player index `0` for `+\langle w^1, A w^2\rangle` and `1` for
  `-\langle w^1, A w^2\rangle` in accordance with Desideratum D1 (`\ell_1 + \ell_2 = 0`).
-/

public section

namespace Papers.arxiv_2111_05508

noncomputable section

open PaperLib
open scoped Matrix RealInnerProductSpace

/-! ### Multi-player differentiable games and Helmholtz decomposition -/

/-- A differentiable $n$-player game with $n$ players indexed by `Fin n`, where player `i`
controls a parameter vector in `EuclideanSpace ℝ (Fin (dim i))` and seeks to minimize a twice
continuously differentiable loss function `loss i`. -/
structure MultiPlayerGame (n : ℕ) where
  /-- Dimension `d_i` of the parameter space controlled by player `i`. -/
  dim : Fin n → ℕ
  /-- Loss function `\ell_i` of player `i` over the joint strategy profile. -/
  loss : Fin n → (∀ i : Fin n, EuclideanSpace ℝ (Fin (dim i))) → ℝ
  /-- Twice continuous differentiability of every player's loss function. -/
  contDiff_loss : ∀ i : Fin n, ContDiff ℝ 2 (loss i)

/-- Simultaneous gradient vector `g(w) = (\nabla_{w_1} \ell_1(w), \dots, \nabla_{w_n} \ell_n(w))`
of a multi-player game. -/
def simultaneousGrad {n : ℕ} (G : MultiPlayerGame n)
    (w : ∀ i : Fin n, EuclideanSpace ℝ (Fin (G.dim i))) :
    ∀ i : Fin n, EuclideanSpace ℝ (Fin (G.dim i)) :=
  fun i ↦ gradient (fun u ↦ G.loss i (Function.update w i u)) (w i)

/-- Defining formula for `simultaneousGrad`. -/
theorem simultaneousGrad_def {n : ℕ} (G : MultiPlayerGame n)
    (w : ∀ i : Fin n, EuclideanSpace ℝ (Fin (G.dim i))) :
    simultaneousGrad G w =
      fun i ↦ gradient (fun u ↦ G.loss i (Function.update w i u)) (w i) := by
  unfold simultaneousGrad; rfl

/-- Player-`i` component of `simultaneousGrad`. -/
@[simp] theorem simultaneousGrad_apply {n : ℕ} (G : MultiPlayerGame n)
    (w : ∀ i : Fin n, EuclideanSpace ℝ (Fin (G.dim i))) (i : Fin n) :
    simultaneousGrad G w i = gradient (fun u ↦ G.loss i (Function.update w i u)) (w i) := by
  unfold simultaneousGrad; rfl

/-- A global Nash equilibrium of the maximization game `(i, w) ↦ -G.loss i w` is a zero of the
simultaneous gradient `simultaneousGrad G`. -/
theorem simultaneousGrad_eq_zero_of_isNashEquilibrium {n : ℕ} (G : MultiPlayerGame n)
    {wStar : ∀ i : Fin n, EuclideanSpace ℝ (Fin (G.dim i))}
    (hne : GameTheory.IsNashEquilibrium (fun i w ↦ -G.loss i w) wStar) :
    simultaneousGrad G wStar = 0 := by
  funext i
  rw [simultaneousGrad_apply, Pi.zero_apply]
  refine Optimization.gradient_eq_zero_of_isMinOn fun u _ ↦ ?_
  have hi := (GameTheory.isNashEquilibrium_iff.1 hne) i u
  rw [Function.update_eq_self i wStar]
  exact neg_le_neg_iff.1 hi

/-- Game Hessian matrix `H(w) = (\partial g_i(w) / \partial w_j)_{i,j=1}^d` of a vector field
`g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
def gameHessian {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ g w)

/-- Defining formula for `gameHessian`. -/
theorem gameHessian_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    gameHessian g w = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fderiv ℝ g w) := by
  unfold gameHessian; rfl

/-- Symmetric part `S(w) = \frac{1}{2}(H(w) + H(w)^T)` in the generalized Helmholtz decomposition
of the game Hessian. -/
def gameHessianSymm {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (gameHessian g w + (gameHessian g w)ᵀ)

/-- Defining formula for `gameHessianSymm`. -/
theorem gameHessianSymm_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    gameHessianSymm g w = (1 / 2 : ℝ) • (gameHessian g w + (gameHessian g w)ᵀ) := by
  unfold gameHessianSymm; rfl

/-- Skew-symmetric part `A(w) = \frac{1}{2}(H(w) - H(w)^T)` in the generalized Helmholtz
decomposition of the game Hessian. -/
def gameHessianSkew {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (gameHessian g w - (gameHessian g w)ᵀ)

/-- Defining formula for `gameHessianSkew`. -/
theorem gameHessianSkew_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    gameHessianSkew g w = (1 / 2 : ℝ) • (gameHessian g w - (gameHessian g w)ᵀ) := by
  unfold gameHessianSkew; rfl

/-- Generalized Helmholtz decomposition `H(w) = S(w) + A(w)` into symmetric and skew-symmetric
components. -/
theorem gameHessian_eq_symm_add_skew {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    gameHessian g w = gameHessianSymm g w + gameHessianSkew g w := by
  rw [gameHessianSymm_def, gameHessianSkew_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The symmetric part `gameHessianSymm g w` satisfies `S(w)^T = S(w)`. -/
theorem transpose_gameHessianSymm {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    (gameHessianSymm g w)ᵀ = gameHessianSymm g w := by
  rw [gameHessianSymm_def]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- The skew-symmetric part `gameHessianSkew g w` satisfies `A(w)^T = -A(w)`. -/
theorem transpose_gameHessianSkew {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    (gameHessianSkew g w)ᵀ = -gameHessianSkew g w := by
  rw [gameHessianSkew_def]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  ring

/-- Symplectic Gradient Adjustment (SGA) vector field `g_\lambda(w) = g(w) + \lambda A(w)^T g(w)`.
-/
def sgaField {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  g w + lam • Matrix.toEuclideanLin (gameHessianSkew g w)ᵀ (g w)

/-- Defining formula for `sgaField`. -/
theorem sgaField_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    sgaField g lam w = g w + lam • Matrix.toEuclideanLin (gameHessianSkew g w)ᵀ (g w) := by
  unfold sgaField; rfl

/-! ### Bilinear and affine bilinear zero-sum games -/

/-- Bilinear payoff function `V(\theta, \phi) = \theta^T A \phi = \langle \theta, A\phi \rangle`
for `A : Matrix (Fin d) (Fin d) ℝ`. -/
def bilinearPayoff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (theta phi : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪theta, Matrix.toEuclideanLin A phi⟫

/-- Defining formula for `bilinearPayoff`. -/
theorem bilinearPayoff_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (theta phi : EuclideanSpace ℝ (Fin d)) :
    bilinearPayoff A theta phi = ⟪theta, Matrix.toEuclideanLin A phi⟫ := by
  unfold bilinearPayoff; rfl

/-- Adjoint identity `\langle A^T \theta, \phi \rangle = \langle \theta, A \phi \rangle` in
`EuclideanSpace ℝ (Fin d)`. -/
theorem inner_toEuclideanLin_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (theta phi : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin Aᵀ theta, phi⟫ = ⟪theta, Matrix.toEuclideanLin A phi⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Two-player zero-sum loss pair `\ell_1(\theta, \phi) = \theta^T A \phi` and
`\ell_2(\theta, \phi) = -\theta^T A \phi`. -/
def bilinearZeroSumLoss {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin 2)
    (w : Fin 2 → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if i = 0 then bilinearPayoff A (w 0) (w 1) else -bilinearPayoff A (w 0) (w 1)

/-- Defining formula for `bilinearZeroSumLoss`. -/
theorem bilinearZeroSumLoss_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin 2)
    (w : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    bilinearZeroSumLoss A i w =
      if i = 0 then bilinearPayoff A (w 0) (w 1) else -bilinearPayoff A (w 0) (w 1) := by
  unfold bilinearZeroSumLoss; rfl

/-- Zero-sum cancellation `\ell_1 + \ell_2 = 0` holds identically for `bilinearZeroSumLoss`. -/
@[simp] theorem bilinearZeroSumLoss_sum_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    bilinearZeroSumLoss A 0 w + bilinearZeroSumLoss A 1 w = 0 := by
  simp [bilinearZeroSumLoss_def]

/-- Gradient of `theta ↦ bilinearPayoff A theta phi` is `A * phi`. -/
theorem gradient_bilinearPayoff_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (theta phi : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u ↦ bilinearPayoff A u phi) theta = Matrix.toEuclideanLin A phi := by
  have h : (fun u ↦ bilinearPayoff A u phi) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (Matrix.toEuclideanLin A phi)) := by
    ext u
    rw [bilinearPayoff_def, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [h, ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
    (Matrix.toEuclideanLin A phi)).hasFDerivAt (x := theta)).hasGradientAt.gradient,
    LinearIsometryEquiv.symm_apply_apply]

/-- Gradient of `phi ↦ bilinearPayoff A theta phi` is `Aᵀ * theta`. -/
theorem gradient_bilinearPayoff_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (theta phi : EuclideanSpace ℝ (Fin d)) :
    gradient (fun v ↦ bilinearPayoff A theta v) phi = Matrix.toEuclideanLin Aᵀ theta := by
  have h : (fun v ↦ bilinearPayoff A theta v) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (Matrix.toEuclideanLin Aᵀ theta)) := by
    ext v
    rw [bilinearPayoff_def, InnerProductSpace.toDual_apply_apply, inner_toEuclideanLin_transpose]
  rw [h, ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
    (Matrix.toEuclideanLin Aᵀ theta)).hasFDerivAt (x := phi)).hasGradientAt.gradient,
    LinearIsometryEquiv.symm_apply_apply]

/-- Instantiation of `MultiPlayerGame 2` for the zero-sum bilinear game `bilinearZeroSumLoss A`.
-/
@[expose] def bilinearMultiPlayerGame {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    MultiPlayerGame 2 where
  dim := fun _ ↦ d
  loss := bilinearZeroSumLoss A
  contDiff_loss := by
    have h0 : ContDiff ℝ 2
        (fun w : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ bilinearPayoff A (w 0) (w 1)) := by
      have hp0 : ContDiff ℝ 2 (fun w : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ w 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d))
          0).contDiff
      have hp1 : ContDiff ℝ 2
          (fun w : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ Matrix.toEuclideanLin A (w 1)) :=
        ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d))
            1)).contDiff
      simpa only [bilinearPayoff_def] using hp0.inner ℝ hp1
    have hl0 : bilinearZeroSumLoss A 0 = fun w ↦ bilinearPayoff A (w 0) (w 1) := by
      ext w; simp [bilinearZeroSumLoss_def]
    have hl1 : bilinearZeroSumLoss A 1 = fun w ↦ -bilinearPayoff A (w 0) (w 1) := by
      ext w; simp [bilinearZeroSumLoss_def]
    rw [Fin.forall_fin_two, hl0, hl1]
    exact ⟨h0, h0.neg⟩

/-- Evaluation of the simultaneous gradient of `bilinearMultiPlayerGame A` gives
`(A w^2, -A^T w^1)`. -/
theorem simultaneousGrad_bilinearMultiPlayerGame {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    simultaneousGrad (bilinearMultiPlayerGame A) w =
      fun i : Fin 2 ↦ if i = 0 then Matrix.toEuclideanLin A (w 1)
        else -Matrix.toEuclideanLin Aᵀ (w 0) := by
  funext i
  dsimp only [simultaneousGrad]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simp only [↓reduceIte]
    have hgrad : gradient (fun u : EuclideanSpace ℝ (Fin d) ↦ bilinearPayoff A u (w 1)) (w 0) =
        Matrix.toEuclideanLin A (w 1) := gradient_bilinearPayoff_left A (w 0) (w 1)
    refine Eq.trans ?_ hgrad
    congr 1
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hgrad : gradient (fun u : EuclideanSpace ℝ (Fin d) ↦ -bilinearPayoff A (w 0) u) (w 1) =
        -Matrix.toEuclideanLin Aᵀ (w 0) := by
      have h : (fun u ↦ -bilinearPayoff A (w 0) u) =
          ⇑(-InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            (Matrix.toEuclideanLin Aᵀ (w 0))) := by
        ext v
        simp only [neg_apply, InnerProductSpace.toDual_apply_apply, bilinearPayoff_def,
          inner_toEuclideanLin_transpose]
      rw [h, ((-InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (Matrix.toEuclideanLin Aᵀ (w 0))).hasFDerivAt (x := w 1)).hasGradientAt.gradient]
      simp [LinearIsometryEquiv.symm_apply_apply]
    refine Eq.trans ?_ hgrad
    congr 1

/-- Bridge between the sign-flipped two-player losses `-bilinearZeroSumLoss A` and the canonical
`GameTheory.zeroSumPayoff (bilinearPayoff A)`. -/
theorem neg_bilinearZeroSumLoss_eq_zeroSumPayoff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin 2) (theta phi : EuclideanSpace ℝ (Fin d)) :
    -bilinearZeroSumLoss A i ![theta, phi] =
      GameTheory.zeroSumPayoff (bilinearPayoff A) i (GameTheory.twoPlayerProfile theta phi) := by
  fin_cases i <;> simp [bilinearZeroSumLoss_def]

/-- `(0, 0)` is a Nash equilibrium of the zero-sum bilinear game `bilinearZeroSumLoss A`. -/
theorem isNashEquilibrium_bilinearZeroSumLoss_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    GameTheory.IsNashEquilibrium (GameTheory.zeroSumPayoff (bilinearPayoff A))
      (GameTheory.twoPlayerProfile 0 0) := by
  rw [GameTheory.isNashEquilibrium_zeroSumPayoff_iff]
  intro x _ y _
  simp [bilinearPayoff_def]

private def leftSlice {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ w.ofLp (Fin.castAdd d i))

private def rightSlice {d : ℕ} (w : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ w.ofLp (Fin.natAdd d i))

private def bilinearJointGradLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin (d + d)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + d)) where
  toFun w := WithLp.toLp 2 (Fin.addCases
    (fun i ↦ (Matrix.toEuclideanLin A (rightSlice w)).ofLp i)
    (fun i ↦ -(Matrix.toEuclideanLin Aᵀ (leftSlice w)).ofLp i))
  map_add' x y := by
    ext j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp only [Fin.addCases_left, WithLp.ofLp_add, Pi.add_apply]
      have hlin : Matrix.toEuclideanLin A (rightSlice (x + y)) =
          Matrix.toEuclideanLin A (rightSlice x) + Matrix.toEuclideanLin A (rightSlice y) := by
        rw [← map_add]; rfl
      rw [hlin]; rfl
    · simp only [Fin.addCases_right, WithLp.ofLp_add, Pi.add_apply]
      have hlin : Matrix.toEuclideanLin Aᵀ (leftSlice (x + y)) =
          Matrix.toEuclideanLin Aᵀ (leftSlice x) + Matrix.toEuclideanLin Aᵀ (leftSlice y) := by
        rw [← map_add]; rfl
      rw [hlin]
      simp only [WithLp.ofLp_add, Pi.add_apply]
      ring
  map_smul' c x := by
    ext j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp only [RingHom.id_apply, Fin.addCases_left, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hlin : Matrix.toEuclideanLin A (rightSlice (c • x)) =
          c • Matrix.toEuclideanLin A (rightSlice x) := by
        rw [← map_smul]; rfl
      rw [hlin]; rfl
    · simp only [RingHom.id_apply, Fin.addCases_right, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      have hlin : Matrix.toEuclideanLin Aᵀ (leftSlice (c • x)) =
          c • Matrix.toEuclideanLin Aᵀ (leftSlice x) := by
        rw [← map_smul]; rfl
      rw [hlin]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      ring

/-- Simultaneous gradient field `(A w^2, -A^T w^1)` of the zero-sum bilinear game on
`EuclideanSpace ℝ (Fin (d + d))`. -/
def bilinearJointGrad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin (d + d)) :=
  bilinearJointGradLM A w

/-- Defining formula for `bilinearJointGrad`. -/
theorem bilinearJointGrad_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin (d + d))) :
    bilinearJointGrad A w = WithLp.toLp 2 (Fin.addCases
      (fun i ↦ (Matrix.toEuclideanLin A (WithLp.toLp 2 fun k ↦ w.ofLp (Fin.natAdd d k))).ofLp i)
      (fun i ↦ -(Matrix.toEuclideanLin Aᵀ
        (WithLp.toLp 2 fun k ↦ w.ofLp (Fin.castAdd d k))).ofLp i)) := by
  rfl

private lemma gameHessian_bilinearJointGrad_entry {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin (d + d))) (i j : Fin (d + d)) :
    gameHessian (bilinearJointGrad A) w i j =
      (bilinearJointGrad A (EuclideanSpace.basisFun (Fin (d + d)) ℝ j)).ofLp i := by
  have hfd : fderiv ℝ (bilinearJointGrad A) w = (bilinearJointGradLM A).toContinuousLinearMap :=
    (bilinearJointGradLM A).toContinuousLinearMap.hasFDerivAt.fderiv
  rw [gameHessian_def, hfd, LinearMap.toMatrix_apply]
  change ((EuclideanSpace.basisFun (Fin (d + d)) ℝ).repr
      (bilinearJointGrad A ((EuclideanSpace.basisFun (Fin (d + d)) ℝ) j))) i = _
  rw [EuclideanSpace.basisFun_repr]

private lemma addNat_ne_castAdd {d : ℕ} (a b : Fin d) : a.addNat d ≠ Fin.castAdd d b := by
  intro h; have := congrArg Fin.val h; simp at this; omega

private lemma castAdd_ne_addNat {d : ℕ} (a b : Fin d) : Fin.castAdd d a ≠ b.addNat d :=
  (addNat_ne_castAdd b a).symm

private lemma addCases_addNat {α : Sort*} {d : ℕ} (f g : Fin d → α) (k : Fin d) :
    Fin.addCases f g (k.addNat d) = g k := by
  rw [show k.addNat d = Fin.natAdd d k from Fin.ext (add_comm _ _), Fin.addCases_right]

/-- The game Hessian of `bilinearJointGrad A` is skew-symmetric everywhere (`H^T = -H`). -/
theorem transpose_gameHessian_bilinearJointGrad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin (d + d))) :
    (gameHessian (bilinearJointGrad A) w)ᵀ = -gameHessian (bilinearJointGrad A) w := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, gameHessian_bilinearJointGrad_entry,
    gameHessian_bilinearJointGrad_entry]
  refine Fin.addCases (fun i' ↦ Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j)
    (fun i' ↦ Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j) i
  · simp [bilinearJointGrad_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, addNat_ne_castAdd]
  · simp [bilinearJointGrad_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, addNat_ne_castAdd, castAdd_ne_addNat, addCases_addNat]
  · simp [bilinearJointGrad_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, addNat_ne_castAdd, castAdd_ne_addNat, addCases_addNat]
  · simp [bilinearJointGrad_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, castAdd_ne_addNat, addCases_addNat]

/-- The symmetric part `gameHessianSymm` vanishes identically for `bilinearJointGrad A`, showing
that zero-sum bilinear games are Hamiltonian games. -/
@[simp] theorem gameHessianSymm_bilinearJointGrad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin (d + d))) :
    gameHessianSymm (bilinearJointGrad A) w = 0 := by
  rw [gameHessianSymm_def, transpose_gameHessian_bilinearJointGrad, add_neg_cancel, smul_zero]

/-- The skew-symmetric part `gameHessianSkew` of `bilinearJointGrad A` equals the full game
Hessian. -/
@[simp] theorem gameHessianSkew_bilinearJointGrad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin (d + d))) :
    gameHessianSkew (bilinearJointGrad A) w = gameHessian (bilinearJointGrad A) w := by
  have h := gameHessian_eq_symm_add_skew (bilinearJointGrad A) w
  rw [gameHessianSymm_bilinearJointGrad, zero_add] at h
  exact h.symm

/-- Symplectic Gradient Adjustment vector field evaluated on `bilinearJointGrad A`. -/
theorem sgaField_bilinearJointGrad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin (d + d))) :
    sgaField (bilinearJointGrad A) lam w =
      bilinearJointGrad A w -
        lam • Matrix.toEuclideanLin (gameHessian (bilinearJointGrad A) w)
          (bilinearJointGrad A w) := by
  rw [sgaField_def, gameHessianSkew_bilinearJointGrad, transpose_gameHessian_bilinearJointGrad,
    map_neg, LinearMap.neg_apply, smul_neg, sub_eq_add_neg]

/-- Affine bilinear game objective `V(\theta, \phi) = \theta^T A \phi + \theta^T B + C^T \phi`. -/
def affineBilinearPayoff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B C theta phi : EuclideanSpace ℝ (Fin d)) : ℝ :=
  bilinearPayoff A theta phi + ⟪theta, B⟫ + ⟪C, phi⟫

/-- Defining formula for `affineBilinearPayoff`. -/
theorem affineBilinearPayoff_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B C theta phi : EuclideanSpace ℝ (Fin d)) :
    affineBilinearPayoff A B C theta phi =
      bilinearPayoff A theta phi + ⟪theta, B⟫ + ⟪C, phi⟫ := by
  unfold affineBilinearPayoff; rfl

/-- Centering transformation around a local Nash equilibrium `(\theta^*, \phi^*)` satisfying
`A \phi^* + B = 0` and `A^T \theta^* + C = 0`. -/
theorem affineBilinearPayoff_sub_equilibrium {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B C theta phi thetaStar phiStar : EuclideanSpace ℝ (Fin d))
    (h1 : Matrix.toEuclideanLin A phiStar + B = 0)
    (h2 : Matrix.toEuclideanLin Aᵀ thetaStar + C = 0) :
    affineBilinearPayoff A B C theta phi - affineBilinearPayoff A B C thetaStar phiStar =
      bilinearPayoff A (theta - thetaStar) (phi - phiStar) := by
  have hB : B = -Matrix.toEuclideanLin A phiStar := eq_neg_of_add_eq_zero_right h1
  have hC : C = -Matrix.toEuclideanLin Aᵀ thetaStar := eq_neg_of_add_eq_zero_right h2
  have hadj1 := inner_toEuclideanLin_transpose A thetaStar phi
  have hadj2 := inner_toEuclideanLin_transpose A thetaStar phiStar
  simp only [affineBilinearPayoff_def, bilinearPayoff_def, hB, hC, map_sub, inner_sub_left,
    inner_sub_right, inner_neg_left, inner_neg_right]
  linarith

/-! ### Orthogonal vector projection onto a direction -/

/-- Orthogonal projection `vecProj a b` of vector `b` onto the direction of vector `a` in a real
inner product space (`vecProj a b = (\langle a, b\rangle / \|a\|^2) \cdot a`, equal to `0` when
`a = 0`). -/
def vecProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) : E :=
  (⟪a, b⟫ / ‖a‖ ^ 2) • a

/-- Defining formula for `vecProj`. -/
theorem vecProj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) :
    vecProj a b = (⟪a, b⟫ / ‖a‖ ^ 2) • a := by
  unfold vecProj; rfl

/-- Scalar projection coefficient `\gamma = \langle a, b\rangle / \|a\|^2` (`0` when `a = 0`). -/
def vecProjCoeff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) : ℝ :=
  ⟪a, b⟫ / ‖a‖ ^ 2

/-- Defining formula for `vecProjCoeff`. -/
theorem vecProjCoeff_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) :
    vecProjCoeff a b = ⟪a, b⟫ / ‖a‖ ^ 2 := by
  unfold vecProjCoeff; rfl

/-- `vecProj a b` equals `vecProjCoeff a b • a`. -/
theorem vecProj_eq_vecProjCoeff_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : vecProj a b = vecProjCoeff a b • a := by
  rw [vecProj_def, vecProjCoeff_def]

/-- For any two vectors `a, b` in a real inner product space, the orthogonal projection of `b` onto
`a` is a scalar multiple `\gamma • a` for some `\gamma \in ℝ`. -/
theorem proj_eq_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) :
    ∃ gamma : ℝ, vecProj a b = gamma • a :=
  ⟨vecProjCoeff a b, vecProj_eq_vecProjCoeff_smul a b⟩

/-- Orthogonality of the residual `b - vecProj a b` to `a`. -/
theorem inner_sub_vecProj_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : ⟪b - vecProj a b, a⟫ = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hnorm : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
    rw [vecProj_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm, real_inner_comm, sub_self]

/-- Bridge to Mathlib's orthogonal projection onto the 1-dimensional subspace `ℝ ∙ a`:
`vecProj a b = (ℝ ∙ a).starProjection b`. -/
theorem vecProj_eq_starProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : vecProj a b = (ℝ ∙ a).starProjection b := by
  have hmem : vecProj a b ∈ ℝ ∙ a := by
    rw [vecProj_eq_vecProjCoeff_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  have horth : b - vecProj a b ∈ (ℝ ∙ a)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact inner_sub_vecProj_eq_zero a b
  have h1 : (ℝ ∙ a).starProjection (vecProj a b) = vecProj a b :=
    Submodule.starProjection_eq_self_iff.2 hmem
  have h2 : (ℝ ∙ a)ᗮ.starProjection (b - vecProj a b) = b - vecProj a b :=
    Submodule.starProjection_eq_self_iff.2 horth
  rw [Submodule.starProjection_orthogonal_val] at h2
  have h3 : (ℝ ∙ a).starProjection (b - vecProj a b) = 0 := by
    calc
      (ℝ ∙ a).starProjection (b - vecProj a b)
          = (b - vecProj a b) - ((b - vecProj a b) - (ℝ ∙ a).starProjection (b - vecProj a b)) := by
            abel
      _ = 0 := sub_eq_zero.2 h2.symm
  rw [map_sub, h1, sub_eq_zero] at h3
  exact h3.symm

/-! ### Least-squares trajectory extrapolation, companion matrix, and ACG update rules -/

/-- Least-squares optimality condition for the extrapolation coefficient vector `c : Fin q → ℝ`
minimizing `‖∑ i, c_i (W_{t-i-1} - W_{t-i-2}) - (W_t - W_{t-1})‖^2`. -/
def IsLeastSquaresExtrapolationCoeff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {q : ℕ} (W : ℕ → E) (t : ℕ) (c : Fin q → ℝ) : Prop :=
  ∀ c' : Fin q → ℝ,
    ‖(∑ i : Fin q, c i • (W (t - i.val - 1) - W (t - i.val - 2))) - (W t - W (t - 1))‖ ^ 2 ≤
      ‖(∑ i : Fin q, c' i • (W (t - i.val - 1) - W (t - i.val - 2))) - (W t - W (t - 1))‖ ^ 2

/-- Defining formula for `IsLeastSquaresExtrapolationCoeff`. -/
theorem isLeastSquaresExtrapolationCoeff_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {q : ℕ} (W : ℕ → E) (t : ℕ) (c : Fin q → ℝ) :
    IsLeastSquaresExtrapolationCoeff W t c =
      (∀ c' : Fin q → ℝ,
        ‖(∑ i : Fin q, c i • (W (t - i.val - 1) - W (t - i.val - 2))) - (W t - W (t - 1))‖ ^ 2 ≤
          ‖(∑ i : Fin q, c' i • (W (t - i.val - 1) - W (t - i.val - 2))) -
            (W t - W (t - 1))‖ ^ 2) := by
  unfold IsLeastSquaresExtrapolationCoeff; rfl

/-- Unfolding equivalence for `IsLeastSquaresExtrapolationCoeff`. -/
theorem isLeastSquaresExtrapolationCoeff_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {q : ℕ} {W : ℕ → E} {t : ℕ} {c : Fin q → ℝ} :
    IsLeastSquaresExtrapolationCoeff W t c ↔
      ∀ c' : Fin q → ℝ,
        ‖(∑ i : Fin q, c i • (W (t - i.val - 1) - W (t - i.val - 2))) - (W t - W (t - 1))‖ ^ 2 ≤
          ‖(∑ i : Fin q, c' i • (W (t - i.val - 1) - W (t - i.val - 2))) -
            (W t - W (t - 1))‖ ^ 2 :=
  Iff.rfl

/-- One-step least-squares trajectory predictor `\bar{W}_{t+1} = W_t + \sum_{i=0}^{q-1} c_i
(W_{t-i} - W_{t-i-1})`. -/
def extrapolateStep {E : Type*} [AddCommGroup E] [Module ℝ E] {q : ℕ}
    (W : ℕ → E) (c : Fin q → ℝ) (t : ℕ) : E :=
  W t + ∑ i : Fin q, c i • (W (t - i.val) - W (t - i.val - 1))

/-- Defining formula for `extrapolateStep`. -/
theorem extrapolateStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] {q : ℕ}
    (W : ℕ → E) (c : Fin q → ℝ) (t : ℕ) :
    extrapolateStep W c t = W t + ∑ i : Fin q, c i • (W (t - i.val) - W (t - i.val - 1)) := by
  unfold extrapolateStep; rfl

/-- Recursive trajectory predictor sequence extending `W` past step `t` via `c`. -/
def extrapolateSeq {E : Type*} [AddCommGroup E] [Module ℝ E] {q : ℕ}
    (W : ℕ → E) (c : Fin q → ℝ) (t : ℕ) : ℕ → E
  | 0 => W 0
  | n + 1 =>
    if n + 1 ≤ t then W (n + 1)
    else extrapolateSeq W c t n +
      ∑ i : Fin q, c i • (extrapolateSeq W c t (n - i.val) -
        extrapolateSeq W c t (n - i.val - 1))
termination_by n => n

private lemma extrapolateSeq_of_le {E : Type*} [AddCommGroup E] [Module ℝ E] {q : ℕ}
    (W : ℕ → E) (c : Fin q → ℝ) (t : ℕ) {n : ℕ} (hn : n ≤ t) :
    extrapolateSeq W c t n = W n := by
  cases n with
  | zero => rw [extrapolateSeq]
  | succ m =>
    rw [extrapolateSeq, ite_eq_left_iff]
    intro h
    exact absurd hn h

/-- Multi-step trajectory extrapolation operator `\mathcal{F}(W_t, \dots, W_{t-q})` obtained by
iterating the linear predictor `s` steps forward from time `t`. -/
def extrapolateIter {E : Type*} [AddCommGroup E] [Module ℝ E] {q : ℕ}
    (W : ℕ → E) (c : Fin q → ℝ) (t s : ℕ) : E :=
  extrapolateSeq W c t (t + s)

/-- Defining formula for `extrapolateIter`. -/
theorem extrapolateIter_def {E : Type*} [AddCommGroup E] [Module ℝ E] {q : ℕ}
    (W : ℕ → E) (c : Fin q → ℝ) (t s : ℕ) :
    extrapolateIter W c t s = extrapolateSeq W c t (t + s) := by
  unfold extrapolateIter; rfl

/-- Zero-step extrapolation returns the current iterate `W t`. -/
@[simp] theorem extrapolateIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {q : ℕ}
    (W : ℕ → E) (c : Fin q → ℝ) (t : ℕ) :
    extrapolateIter W c t 0 = W t := by
  rw [extrapolateIter_def, add_zero]
  exact extrapolateSeq_of_le W c t le_rfl

/-- One-step extrapolation (`s = 1`) agrees identically with `extrapolateStep W c t`. -/
theorem extrapolateIter_one {E : Type*} [AddCommGroup E] [Module ℝ E] {q : ℕ}
    (W : ℕ → E) (c : Fin q → ℝ) (t : ℕ) :
    extrapolateIter W c t 1 = extrapolateStep W c t := by
  rw [extrapolateIter_def, extrapolateStep_def, extrapolateSeq,
    ite_eq_right_iff.mpr (fun h ↦ by omega), extrapolateSeq_of_le W c t le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extrapolateSeq_of_le W c t (Nat.sub_le t i.val),
    extrapolateSeq_of_le W c t ((Nat.sub_le _ 1).trans (Nat.sub_le t i.val))]

/-- Companion matrix `C \in \mathbb{R}^{q \times q}` of extrapolation coefficients `c : Fin q → ℝ`:
row `0` holds `c`, row `j + 1` holds `1` at column `j`, and remaining entries are `0`. -/
def companionMatrix {q : ℕ} (c : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun i j ↦ if i.val = 0 then c j else if i.val = j.val + 1 then 1 else 0

/-- Defining formula for `companionMatrix`. -/
theorem companionMatrix_def {q : ℕ} (c : Fin q → ℝ) :
    companionMatrix c =
      fun i j ↦ if i.val = 0 then c j else if i.val = j.val + 1 then 1 else 0 := by
  unfold companionMatrix; rfl

/-- Entrywise evaluation of `companionMatrix`. -/
@[simp] theorem companionMatrix_apply {q : ℕ} (c : Fin q → ℝ) (i j : Fin q) :
    companionMatrix c i j = if i.val = 0 then c j else if i.val = j.val + 1 then 1 else 0 := by
  rw [companionMatrix_def]

/-- When `c = 0`, the companion matrix `companionMatrix c` is nilpotent (`C^q = 0`) and has
spectral radius `0 < 1`. -/
theorem companionMatrix_zero_spectralRadius_lt_one (q : ℕ) :
    spectralRadius ℂ ((companionMatrix (0 : Fin q → ℝ)).map (algebraMap ℝ ℂ)) < 1 := by
  let C : Matrix (Fin q) (Fin q) ℂ := (companionMatrix (0 : Fin q → ℝ)).map (algebraMap ℝ ℂ)
  have hpow_entry : ∀ (k : ℕ) (i j : Fin q), (C ^ k) i j =
      if i.val = j.val + k then (1 : ℂ) else 0 := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply, add_zero]
      split_ifs with h1 h2 <;> simp_all [Fin.ext_iff]
    | succ k ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply]
      have hterm : ∀ m : Fin q, C i m * (C ^ k) m j =
          if i.val = m.val + 1 ∧ m.val = j.val + k then (1 : ℂ) else 0 := by
        intro m
        rw [ih m j]
        have hCim : C i m = if i.val = m.val + 1 then (1 : ℂ) else 0 := by
          simp only [C, Matrix.map_apply, companionMatrix_apply, Pi.zero_apply]
          by_cases hi : i.val = 0
          · have hne : i.val ≠ m.val + 1 := by omega
            simp [hi]
          · simp only [hi, ↓reduceIte]; split_ifs <;> simp
        rw [hCim]
        by_cases h1 : i.val = m.val + 1 <;> by_cases h2 : m.val = j.val + k <;> simp [h1, h2]
      simp_rw [hterm]
      by_cases hij : i.val = j.val + (k + 1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
        have hmem : j.val + k < q := by omega
        let m₀ : Fin q := ⟨j.val + k, hmem⟩
        have hm₀ : ∀ m ∈ (Finset.univ : Finset (Fin q)),
            (if i.val = m.val + 1 ∧ m.val = j.val + k then (1 : ℂ) else 0) =
              if m = m₀ then 1 else 0 := by
          intro m _
          by_cases hm : m = m₀
          · subst hm; simp [m₀, hij, add_assoc]
          · have hneq : ¬ (i.val = m.val + 1 ∧ m.val = j.val + k) := fun ⟨_, h⟩ ↦
              hm (Fin.ext h)
            simp [hm, hneq]
        rw [Finset.sum_congr rfl hm₀, Finset.sum_ite_eq']
        simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (by omega : i.val = j.val + (k + 1)) hij
  have hnilp : C ^ q = 0 := by
    ext i j
    rw [hpow_entry q i j, Matrix.zero_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hspec : spectrum ℂ C ⊆ {(0 : ℂ)} := by
    intro lam hlam
    rw [Set.mem_singleton_iff]
    by_contra hlam0
    have hu : IsUnit (lam • (1 : Matrix (Fin q) (Fin q) ℂ) - C) := by
      let S : Matrix (Fin q) (Fin q) ℂ :=
        ∑ k ∈ Finset.range q, (lam⁻¹) ^ (k + 1) • C ^ k
      have hmul : (lam • (1 : Matrix (Fin q) (Fin q) ℂ) - C) * S = 1 := by
        dsimp only [S]
        rw [Matrix.mul_sum]
        have hterm_eq : ∀ k ∈ Finset.range q,
            (lam • (1 : Matrix (Fin q) (Fin q) ℂ) - C) * ((lam⁻¹) ^ (k + 1) • C ^ k) =
              (lam⁻¹) ^ k • C ^ k - (lam⁻¹) ^ (k + 1) • C ^ (k + 1) := by
          intro k _
          rw [sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul,
            ← pow_succ', smul_smul]
          congr 1
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hlam0, one_mul]
        rw [Finset.sum_congr rfl hterm_eq,
          Finset.sum_range_sub' (fun k ↦ (lam⁻¹) ^ k • C ^ k) q,
          hnilp, smul_zero, sub_zero, pow_zero, pow_zero, one_smul]
      exact isUnit_iff_exists_inv.mpr ⟨S, hmul⟩
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hlam
    exact hlam hu
  have hsr : spectralRadius ℂ C = 0 := by
    rw [spectralRadius_eq_of_unital]
    apply le_antisymm _ bot_le
    refine iSup₂_le fun lam hlam ↦ ?_
    have h0 := hspec hlam
    rw [Set.mem_singleton_iff] at h0
    simp [h0]
  rw [hsr]
  exact zero_lt_one

/-- Composite gradient pair `(G_{w^1}, G_{w^2})` for a two-player bilinear game:
`G_{w^i} = g_i(w_t) + (\beta_1 / \alpha)(a_i - b_i) + (\beta_2 / \alpha)\bar{w}^i`,
where `a_i = g_i(w_t) - g_i(w_{t-1})` and `b_i = vecProj (g_i(w_{t-1})) a_i`. -/
def acgBilinearCompositeGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g₁ g₂ : E × E → E) (alpha beta₁ beta₂ : ℝ)
    (wPrev wCurr wBar : E × E) : E × E :=
  let a₁ := g₁ wCurr - g₁ wPrev
  let b₁ := vecProj (g₁ wPrev) a₁
  let a₂ := g₂ wCurr - g₂ wPrev
  let b₂ := vecProj (g₂ wPrev) a₂
  (g₁ wCurr + (beta₁ / alpha) • (a₁ - b₁) + (beta₂ / alpha) • wBar.1,
   g₂ wCurr + (beta₁ / alpha) • (a₂ - b₂) + (beta₂ / alpha) • wBar.2)

/-- Defining formula for `acgBilinearCompositeGrad`. -/
theorem acgBilinearCompositeGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g₁ g₂ : E × E → E) (alpha beta₁ beta₂ : ℝ)
    (wPrev wCurr wBar : E × E) :
    acgBilinearCompositeGrad g₁ g₂ alpha beta₁ beta₂ wPrev wCurr wBar =
      let a₁ := g₁ wCurr - g₁ wPrev
      let b₁ := vecProj (g₁ wPrev) a₁
      let a₂ := g₂ wCurr - g₂ wPrev
      let b₂ := vecProj (g₂ wPrev) a₂
      (g₁ wCurr + (beta₁ / alpha) • (a₁ - b₁) + (beta₂ / alpha) • wBar.1,
       g₂ wCurr + (beta₁ / alpha) • (a₂ - b₂) + (beta₂ / alpha) • wBar.2) := by
  unfold acgBilinearCompositeGrad; rfl

/-- Single update step of two-player bilinear Adaptive Composite Gradient:
when `t % k = 0` and `useComposite` holds (`\rho(C_t) < 1`), updates via the composite gradient
`(w_t^1 - \alpha G_{w^1}, w_t^2 + \alpha G_{w^2})`; otherwise updates via Optimistic Mirror
Descent (OMD) with step parameters `(\alpha, \beta)`. -/
def acgBilinearStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g₁ g₂ : E × E → E) (k : ℕ) (alpha beta beta₁ beta₂ : ℝ)
    (useComposite : Prop) (wPrev wCurr wBar : E × E) (t : ℕ) : E × E := by
  classical
  exact if t % k = 0 ∧ useComposite then
    let G := acgBilinearCompositeGrad g₁ g₂ alpha beta₁ beta₂ wPrev wCurr wBar
    (wCurr.1 - alpha • G.1, wCurr.2 + alpha • G.2)
  else
    (wCurr.1 - alpha • g₁ wCurr + beta • g₁ wPrev,
     wCurr.2 + alpha • g₂ wCurr - beta • g₂ wPrev)

/-- Defining formula for `acgBilinearStep`. -/
theorem acgBilinearStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g₁ g₂ : E × E → E) (k : ℕ) (alpha beta beta₁ beta₂ : ℝ)
    (useComposite : Prop) (wPrev wCurr wBar : E × E) (t : ℕ) :
    acgBilinearStep g₁ g₂ k alpha beta beta₁ beta₂ useComposite wPrev wCurr wBar t = by
      classical
      exact if t % k = 0 ∧ useComposite then
        let G := acgBilinearCompositeGrad g₁ g₂ alpha beta₁ beta₂ wPrev wCurr wBar
        (wCurr.1 - alpha • G.1, wCurr.2 + alpha • G.2)
      else
        (wCurr.1 - alpha • g₁ wCurr + beta • g₁ wPrev,
         wCurr.2 + alpha • g₂ wCurr - beta • g₂ wPrev) := by
  unfold acgBilinearStep; rfl

/-- Composite gradient `G_W = g(W_t) + (\beta_1 / \alpha)(a - b) + (\beta_2 / \alpha)\bar{W}`
for general $n$-player games, where `a = g(W_t) - g(W_{t-1})` and
`b = vecProj (g(W_{t-1})) a`. -/
def acgGeneralCompositeGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (alpha beta₁ beta₂ : ℝ) (wPrev wCurr wBar : E) : E :=
  let a := g wCurr - g wPrev
  let b := vecProj (g wPrev) a
  g wCurr + (beta₁ / alpha) • (a - b) + (beta₂ / alpha) • wBar

/-- Defining formula for `acgGeneralCompositeGrad`. -/
theorem acgGeneralCompositeGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (alpha beta₁ beta₂ : ℝ) (wPrev wCurr wBar : E) :
    acgGeneralCompositeGrad g alpha beta₁ beta₂ wPrev wCurr wBar =
      let a := g wCurr - g wPrev
      let b := vecProj (g wPrev) a
      g wCurr + (beta₁ / alpha) • (a - b) + (beta₂ / alpha) • wBar := by
  unfold acgGeneralCompositeGrad; rfl

/-- Single update step of general $n$-player Adaptive Composite Gradient:
when `t % k = 0` and `useComposite` holds (`\rho(C_t) < 1`), updates via
`W_t - \alpha G_W`; otherwise performs standard gradient descent `W_t - \alpha g(W_t)`. -/
def acgGeneralStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (k : ℕ) (alpha beta₁ beta₂ : ℝ)
    (useComposite : Prop) (wPrev wCurr wBar : E) (t : ℕ) : E := by
  classical
  exact if t % k = 0 ∧ useComposite then
    wCurr - alpha • acgGeneralCompositeGrad g alpha beta₁ beta₂ wPrev wCurr wBar
  else
    wCurr - alpha • g wCurr

/-- Defining formula for `acgGeneralStep`. -/
theorem acgGeneralStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (k : ℕ) (alpha beta₁ beta₂ : ℝ)
    (useComposite : Prop) (wPrev wCurr wBar : E) (t : ℕ) :
    acgGeneralStep g k alpha beta₁ beta₂ useComposite wPrev wCurr wBar t = by
      classical
      exact if t % k = 0 ∧ useComposite then
        wCurr - alpha • acgGeneralCompositeGrad g alpha beta₁ beta₂ wPrev wCurr wBar
      else
        wCurr - alpha • g wCurr := by
  unfold acgGeneralStep; rfl

/-! ### Smooth convex function classes and fixed points -/

/-- The class `\mathscr{F}_L^{1,1}` of convex, continuously differentiable functions
`f : E → ℝ` with `L`-Lipschitz gradient:
`0 \le f(y) - f(x) - \langle \nabla f(x), y - x \rangle \le (L/2)\|x - y\|^2` for all `x, y`. -/
def IsSmoothConvexClass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (f : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
    ∀ x y : E, 0 ≤ f y - f x - ⟪gradient f x, y - x⟫ ∧
      f y - f x - ⟪gradient f x, y - x⟫ ≤ L / 2 * ‖x - y‖ ^ 2

/-- Defining formula for `IsSmoothConvexClass`. -/
theorem isSmoothConvexClass_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (f : E → ℝ) :
    IsSmoothConvexClass L f =
      (ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
        ∀ x y : E, 0 ≤ f y - f x - ⟪gradient f x, y - x⟫ ∧
          f y - f x - ⟪gradient f x, y - x⟫ ≤ L / 2 * ‖x - y‖ ^ 2) := by
  unfold IsSmoothConvexClass; rfl

/-- Any convex differentiable function on a real Hilbert space whose gradient is `L`-Lipschitz
belongs to `IsSmoothConvexClass L f`. -/
theorem isSmoothConvexClass_of_lipschitz_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    IsSmoothConvexClass L f := by
  rw [isSmoothConvexClass_def]
  refine ⟨hconv, hdiff, fun x y ↦ ⟨?_, ?_⟩⟩
  · have h01 := Optimization.isL0L1Smooth_of_lipschitz_grad hconv hdiff hlip le_rfl
    exact h01.bregman_nonneg x y
  · have hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradient f z)) z :=
      fun z ↦ (hdiff z).hasGradientAt.hasFDerivAt
    have hdesc := TauCeti.apply_le_add_inner_add_div_norm_sq hd hlip x y
    rw [norm_sub_rev] at hdesc
    linarith

private lemma convex_comb_diff_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {a b : ℝ}
    (hab : a + b = 1) (x y : E) :
    x - (a • x + b • y) = b • (x - y) ∧ y - (a • x + b • y) = (-a) • (x - y) := by
  constructor
  · calc x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
      _ = b • (x - y) := by module
  · calc y - (a • x + b • y) = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
      _ = (-a) • (x - y) := by module

private lemma convex_comb_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    (hb : 0 ≤ b) (hab : a + b = 1) (x y : E) :
    ‖x - (a • x + b • y)‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 ∧
      ‖y - (a • x + b • y)‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
  obtain ⟨hzx, hzy⟩ := convex_comb_diff_eq hab x y
  constructor
  · rw [hzx, norm_smul, Real.norm_of_nonneg hb, mul_pow]
  · rw [hzy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]

private lemma convex_comb_inner_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (hab : a + b = 1) (v x y : E) :
    a * ⟪v, x - (a • x + b • y)⟫ + b * ⟪v, y - (a • x + b • y)⟫ = 0 := by
  obtain ⟨hzx, hzy⟩ := convex_comb_diff_eq hab x y
  rw [hzx, hzy, inner_smul_right, inner_smul_right]
  ring

private lemma convex_comb_quad_coeff {a b c r : ℝ} (hab : a + b = 1) :
    a * (c / 2 * (b ^ 2 * r)) + b * (c / 2 * (a ^ 2 * r)) = a * b * (c / 2) * r := by
  have hsum : a * b ^ 2 + b * a ^ 2 = a * b * (a + b) := by ring
  calc a * (c / 2 * (b ^ 2 * r)) + b * (c / 2 * (a ^ 2 * r))
      = (a * b ^ 2 + b * a ^ 2) * (c / 2 * r) := by ring
    _ = (a * b * (a + b)) * (c / 2 * r) := by rw [hsum]
    _ = a * b * (c / 2) * r := by rw [hab, mul_one]; ring

private lemma convexOn_of_subgrad_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (h : ∀ y z : E, f y + ⟪gradient f y, z - y⟫ ≤ f z) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z : E := a • x + b • y
  have hx := mul_le_mul_of_nonneg_left (h z x) ha
  have hy := mul_le_mul_of_nonneg_left (h z y) hb
  have hlin : a * ⟪gradient f z, x - z⟫ + b * ⟪gradient f z, y - z⟫ = 0 :=
    convex_comb_inner_zero hab (gradient f z) x y
  have hab_comb : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  change f z ≤ a * f x + b * f y
  linarith

/-- Bridge from `IsSmoothConvexClass L f` (`0 ≤ L`) to the canonical
`Optimization.IsSmoothStronglyConvex 0 (L : WithTop ℝ)` carrier. -/
theorem isSmoothStronglyConvex_coe_of_isSmoothConvexClass {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} (hL : 0 ≤ L) {f : E → ℝ}
    (hf : IsSmoothConvexClass L f) :
    Optimization.IsSmoothStronglyConvex 0 (L : WithTop ℝ) (fun x ↦ (f x : EReal)) := by
  rw [isSmoothConvexClass_def] at hf
  rcases hf with ⟨hconv, hdiff, hquad⟩
  have hg0 : TauCeti.InGamma0 (fun x ↦ (f x : EReal)) :=
    TauCeti.inGamma0_coe_of_convexOn hconv hdiff.continuous
  have hsc0 : VariationalAnalysis.IsStronglyConvexWith 0 (fun x ↦ (f x : EReal)) := by
    rw [VariationalAnalysis.isStronglyConvexWith_zero_iff]
    exact hg0.convex_epigraph
  have hsm : VariationalAnalysis.IsStronglySmoothWith L (fun x ↦ (f x : EReal)) := by
    rw [VariationalAnalysis.isStronglySmoothWith_iff_forall_comb]
    refine ⟨fun x ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, fun x y a b ha hb hab ↦ ?_⟩
    let z : E := a • x + b • y
    obtain ⟨hnorm_x, hnorm_y⟩ := convex_comb_norm_sq hb hab x y
    have hx := mul_le_mul_of_nonneg_left (hquad z x).2 ha
    have hy := mul_le_mul_of_nonneg_left (hquad z y).2 hb
    rw [norm_sub_rev z x, hnorm_x] at hx
    rw [norm_sub_rev z y, hnorm_y] at hy
    have hlin : a * ⟪gradient f z, x - z⟫ + b * ⟪gradient f z, y - z⟫ = 0 :=
      convex_comb_inner_zero hab (gradient f z) x y
    have hab_comb : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
    have hquad_comb : a * (L / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) +
        b * (L / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) = a * b * (L / 2) * ‖x - y‖ ^ 2 :=
      convex_comb_quad_coeff hab
    simp only [EReal.toReal_coe]
    change a * f x + b * f y ≤ f z + a * b * (L / 2) * ‖x - y‖ ^ 2
    linarith
  exact (Optimization.isSmoothStronglyConvex_coe_iff_isStronglySmoothWith hL).2 ⟨hg0, hsc0, hsm⟩

/-- Equivalence between the canonical smooth strongly convex class
`Optimization.IsSmoothStronglyConvex μ (L : WithTop ℝ)` (`0 ≤ μ`, `0 ≤ L`) on a differentiable
real-valued function `f : E → ℝ` and the two-sided Bregman quadratic inequalities
`μ/2 ‖x - y‖^2 ≤ f(y) - f(x) - ⟨∇f(x), y - x⟩ ≤ L/2 ‖x - y‖^2`. -/
theorem isSmoothStronglyConvex_coe_iff_bregman {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    {f : E → ℝ} (hdiff : Differentiable ℝ f) :
    Optimization.IsSmoothStronglyConvex μ (L : WithTop ℝ) (fun x ↦ (f x : EReal)) ↔
      ∀ x y : E,
        μ / 2 * ‖x - y‖ ^ 2 ≤ f y - f x - ⟪gradient f x, y - x⟫ ∧
          f y - f x - ⟪gradient f x, y - x⟫ ≤ L / 2 * ‖x - y‖ ^ 2 := by
  constructor
  · intro hf x y
    obtain ⟨hsc, _, g, hLip⟩ :=
      (Optimization.isSmoothStronglyConvex_coe_iff_hasLipschitzGrad hμ hL).1 hf
    have hconv : ConvexOn ℝ Set.univ f :=
      (VariationalAnalysis.isStronglyConvexWith_coe_iff.1 hsc).convexOn
        (fun r ↦ mul_nonneg (div_nonneg hμ (by norm_num)) (sq_nonneg r))
    have hg_eq : ∀ z : E, g z = gradient f z := fun z ↦ by
      have hf1 : HasFDerivAt f (innerSL ℝ (g z)) z := by simpa using hLip.hasFDerivAt z
      have hf2 : HasFDerivAt f (innerSL ℝ (gradient f z)) z := (hdiff z).hasGradientAt.hasFDerivAt
      have heq : innerSL ℝ (g z) = innerSL ℝ (gradient f z) := hf1.unique hf2
      have hsub_zero : ⟪g z - gradient f z, g z - gradient f z⟫ = 0 := by
        have h1 := congrFun (congrArg DFunLike.coe heq) (g z - gradient f z)
        change ⟪g z, g z - gradient f z⟫ = ⟪gradient f z, g z - gradient f z⟫ at h1
        rw [inner_sub_left, sub_eq_zero]
        exact h1
      rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsub_zero
      exact hsub_zero
    have hsub : gradient f x ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x := by
      rw [← hg_eq x]
      exact (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
        hconv (by simpa using hLip.hasFDerivAt x)).2 rfl
    have hlo := hsc.toReal_add_inner_add_sq_le hsub (EReal.coe_ne_top (f y))
    simp only [EReal.toReal_coe] at hlo
    rw [real_inner_comm, norm_sub_rev y x] at hlo
    have hhi := TauCeti.apply_le_add_inner_add_div_norm_sq
      (fun z ↦ (hdiff z).hasGradientAt.hasFDerivAt)
      (fun u v ↦ by rw [← hg_eq u, ← hg_eq v]; exact hLip.lipschitz u v) x y
    rw [norm_sub_rev] at hhi
    exact ⟨by linarith, by linarith⟩
  · intro hbreg
    have hconv_in : ∀ y z : E, f y + ⟪gradient f y, z - y⟫ ≤ f z := fun y z ↦ by
      have h1 := (hbreg y z).1
      have h2 : 0 ≤ μ / 2 * ‖y - z‖ ^ 2 := mul_nonneg (div_nonneg hμ (by norm_num)) (sq_nonneg _)
      linarith
    have hconv : ConvexOn ℝ Set.univ f := convexOn_of_subgrad_le hconv_in
    have hsm_class : IsSmoothConvexClass L f :=
      ⟨hconv, hdiff, fun x y ↦ ⟨by linarith [hconv_in x y], (hbreg x y).2⟩⟩
    have hf0 := isSmoothStronglyConvex_coe_of_isSmoothConvexClass hL hsm_class
    have hg0 : TauCeti.InGamma0 (fun x ↦ (f x : EReal)) := hf0.inGamma0
    have hsc_mu : VariationalAnalysis.IsStronglyConvexWith μ (fun x ↦ (f x : EReal)) := by
      rw [VariationalAnalysis.isStronglyConvexWith_iff_forall_comb (fun _ ↦ EReal.coe_ne_bot _)]
      intro x y _ _ a b ha hb hab
      let z : E := a • x + b • y
      obtain ⟨hnorm_x, hnorm_y⟩ := convex_comb_norm_sq hb hab x y
      have hx := mul_le_mul_of_nonneg_left (hbreg z x).1 ha
      have hy := mul_le_mul_of_nonneg_left (hbreg z y).1 hb
      rw [norm_sub_rev z x, hnorm_x] at hx
      rw [norm_sub_rev z y, hnorm_y] at hy
      have hlin : a * ⟪gradient f z, x - z⟫ + b * ⟪gradient f z, y - z⟫ = 0 :=
        convex_comb_inner_zero hab (gradient f z) x y
      have hab_comb : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
      have hquad_comb : a * (μ / 2 * (b ^ 2 * ‖x - y‖ ^ 2)) +
          b * (μ / 2 * (a ^ 2 * ‖x - y‖ ^ 2)) = a * b * (μ / 2) * ‖x - y‖ ^ 2 :=
        convex_comb_quad_coeff hab
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [EReal.toReal_coe]
      linarith
    exact ⟨hg0, hsc_mu, hf0.subgradLipschitz⟩

/-- A point `wStar` is a Local Nash Equilibrium (fixed point) of the simultaneous gradient map `g`
when `g wStar = 0`. -/
def IsLocalNashFixedPoint {E : Type*} [Zero E] (g : E → E) (wStar : E) : Prop :=
  g wStar = 0

/-- Defining formula for `IsLocalNashFixedPoint`. -/
theorem isLocalNashFixedPoint_def {E : Type*} [Zero E] (g : E → E) (wStar : E) :
    IsLocalNashFixedPoint g wStar = (g wStar = 0) := by
  unfold IsLocalNashFixedPoint; rfl

/-- Unfolding equivalence for `IsLocalNashFixedPoint`. -/
@[simp] theorem isLocalNashFixedPoint_iff {E : Type*} [Zero E] {g : E → E} {wStar : E} :
    IsLocalNashFixedPoint g wStar ↔ g wStar = 0 := by
  unfold IsLocalNashFixedPoint; exact Iff.rfl

/-- At every fixed point `g wStar = 0`, both inequalities `0 ≤ g wStar` and `g wStar ≤ 0` hold
simultaneously in any preordered space with zero, showing that signing `g(W^*) ≥ 0` /
`g(W^*) ≤ 0` does not distinguish stability from instability. -/
theorem erratum_localNashFixedPoint_stability_vacuous {E : Type*} [Zero E] [Preorder E]
    {g : E → E} {wStar : E} (h : IsLocalNashFixedPoint g wStar) :
    0 ≤ g wStar ∧ g wStar ≤ 0 := by
  rw [isLocalNashFixedPoint_iff] at h
  simp [h]

end

end Papers.arxiv_2111_05508
