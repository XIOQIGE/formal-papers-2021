module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Om Aggrawal, Jan Modersitzki, "Hessian
   Initialization Strategies for L-BFGS Solving Non-linear Inverse Problems", arXiv:2103.10010,
   https://arxiv.org/abs/2103.10010. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2103_10010.QuasiNewton
public import Papers.arxiv_2103_10010.ScalingFactors

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regularized Quadratic Inverse Problem, Eigenvalue Bracketing, and Benchmark

This module formalizes under standard Lean axioms the strictly convex regularized quadratic
inverse-problem model, exact Fréchet gradients and matrix Hessians, exact cancellation of the
regularization operator in the modified secant target, spectral eigenvalue bracketing of all four
proposed scaling parameters with respect to the data-fidelity Hessian, and the exponentially
ill-conditioned diagonal data matrix paired with the 1D Dirichlet Laplacian regularizer.

## Main declarations

* **Regularized quadratic inverse-problem objective and calculus**:
  `Papers.arxiv_2103_10010.quadDataFidelity`, `Papers.arxiv_2103_10010.quadRegularizer`,
  `Papers.arxiv_2103_10010.quadRegularizedObj`,
  `Papers.arxiv_2103_10010.quadRegularizedObj_eq_compositeObj`,
  `Papers.arxiv_2103_10010.hasGradientAt_quadDataFidelity`,
  `Papers.arxiv_2103_10010.gradient_quadDataFidelity`,
  `Papers.arxiv_2103_10010.hessianOperator_quadDataFidelity`,
  `Papers.arxiv_2103_10010.hessianMatrix_quadDataFidelity`,
  `Papers.arxiv_2103_10010.gradient_quadRegularizer`,
  `Papers.arxiv_2103_10010.hessianMatrix_quadRegularizer`,
  `Papers.arxiv_2103_10010.gradient_quadRegularizedObj`,
  `Papers.arxiv_2103_10010.hessianMatrix_quadRegularizedObj`.
* **Strict convexity, global minimizer uniqueness, and regularizer secant cancellation**:
  `Papers.arxiv_2103_10010.posDef_add_smul_of_posDef`,
  `Papers.arxiv_2103_10010.strictConvexOn_quadRegularizedObj`,
  `Papers.arxiv_2103_10010.quadRegularizedObj_pos_of_ne_center`,
  `Papers.arxiv_2103_10010.isMinOn_univ_quadRegularizedObj_center`,
  `Papers.arxiv_2103_10010.isMinOn_univ_quadRegularizedObj_iff_eq_center`,
  `Papers.arxiv_2103_10010.modifiedSecantVec_quadRegularizedObj`,
  `Papers.arxiv_2103_10010.inner_modifiedSecantVec_quadRegularizedObj_pos`,
  `Papers.arxiv_2103_10010.inner_secantGradDiff_quadRegularizedObj_pos`.
* **Data-fidelity Hessian eigenvalue bracketing and strict non-collinear separation**:
  `Papers.arxiv_2103_10010.tauDpUnconstrained_quad_mem_spectrum`,
  `Papers.arxiv_2103_10010.tauDzUnconstrained_quad_mem_spectrum`,
  `Papers.arxiv_2103_10010.tauDuUnconstrained_quad_mem_spectrum`,
  `Papers.arxiv_2103_10010.tauGMUnconstrained_quad_mem_spectrum`,
  `Papers.arxiv_2103_10010.tauAll_quad_mem_spectrum_of_le`,
  `Papers.arxiv_2103_10010.tauAll_modifiedSecantVec_quadRegularizedObj_mem_spectrum`,
  `Papers.arxiv_2103_10010.tau_strict_chain_of_inner_sq_lt`.
* **Exponentially decaying data matrix, Dirichlet Laplacian regularizer, and benchmark witness**:
  `Papers.arxiv_2103_10010.expDecayDataMatrix`,
  `Papers.arxiv_2103_10010.minEigenvalue_expDecayDataMatrix`,
  `Papers.arxiv_2103_10010.maxEigenvalue_expDecayDataMatrix`,
  `Papers.arxiv_2103_10010.spectralCond_expDecayDataMatrix`,
  `Papers.arxiv_2103_10010.ten_pow_six_lt_spectralCond_expDecayDataMatrix_fifteen`,
  `Papers.arxiv_2103_10010.dirichletLaplacianRegMatrix`,
  `Papers.arxiv_2103_10010.posDef_dirichletLaplacianRegMatrix`,
  `Papers.arxiv_2103_10010.exists_quadraticBenchmark_witness`.

## Source correspondence

Anchored to `03-experiments.tex` and
`04-conclusion.tex`:
* `03-experiments.tex`, `` (line 54) and ``:
  composite quadratic objective $0.5(x - c)^\top (D + \alpha R)(x - c)$ with SPD matrices $D, R$,
  $\alpha > 0$, unique global minimizer $x^* = c$, exponentially decaying diagonal data matrix
  $D_{ii} = \exp(-i)$, zero-boundary Dirichlet Laplacian regularizer $R$, regularization-invariant
  modified secant target $z = D p$, and mild regularization benchmark $\alpha = 10^{-3}$ with
  safeguard $\varepsilon = 10^{-6}$.
* `04-conclusion.tex`, `` (line 11):
  spectral eigenvalue estimates showing that $\tau^{\mathrm{Dp}}$, $\tau^{\mathrm{Du}}$,
  $\tau^{\mathrm{GM}}$, and $\tau^{\mathrm{Dz}}$ bracket eigenvalues in
  $[\lambda_{\min}(D), \lambda_{\max}(D)]$ of the data-fidelity Hessian $D$.

## Formalization Notes

None in the quadratic benchmark model and data-fidelity eigenvalue estimates formalized in this
module.
-/

@[expose] public section

open Filter InnerProductSpace Matrix Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2103_10010

/-! ### 1. Strictly Convex Regularized Quadratic Inverse Problem -/

section QuadraticInverseProblem

variable {n : ℕ}

/-- Quadratic data-fidelity functional
$D_{\mathrm{quad}}(x) = \frac{1}{2}\langle x - c, D(x - c)\rangle$ centered at
$c \in \mathbb{R}^n$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadDataFidelity (D : Matrix (Fin n) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x - c, Optimization.euclideanLin D (x - c)⟫_ℝ

/-- Definitional unfolding of `quadDataFidelity`. -/
theorem quadDataFidelity_def (D : Matrix (Fin n) (Fin n) ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    quadDataFidelity D c x = (1 / 2 : ℝ) * ⟪x - c, Optimization.euclideanLin D (x - c)⟫_ℝ := rfl

/-- Evaluation of `quadDataFidelity` at its center `c` vanishes. -/
@[simp, grind =]
theorem quadDataFidelity_self (D : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    quadDataFidelity D c c = 0 := by simp [quadDataFidelity_def]

/-- Evaluation of `quadDataFidelity` for the zero matrix vanishes identically. -/
@[simp, grind =]
theorem quadDataFidelity_zero_matrix (c x : EuclideanSpace ℝ (Fin n)) :
    quadDataFidelity (0 : Matrix (Fin n) (Fin n) ℝ) c x = 0 := by simp [quadDataFidelity_def]

/-- Scaled quadratic regularization functional
$S_{\mathrm{quad}}(x) = \frac{1}{2}\alpha \langle x - c, R(x - c)\rangle$ with regularization
parameter $\alpha \in \mathbb{R}$ and regularizer matrix $R \in \mathbb{R}^{n \times n}$. -/
noncomputable def quadRegularizer (α : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * α * ⟪x - c, Optimization.euclideanLin R (x - c)⟫_ℝ

/-- Definitional unfolding of `quadRegularizer`. -/
theorem quadRegularizer_def (α : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    quadRegularizer α R c x =
      (1 / 2 : ℝ) * α * ⟪x - c, Optimization.euclideanLin R (x - c)⟫_ℝ := rfl

/-- Evaluation of `quadRegularizer` at its center `c` vanishes. -/
@[simp, grind =]
theorem quadRegularizer_self (α : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    quadRegularizer α R c c = 0 := by simp [quadRegularizer_def]

/-- Vanishing of `quadRegularizer` when the regularization parameter $\alpha = 0$. -/
@[simp, grind =]
theorem quadRegularizer_zero_param (R : Matrix (Fin n) (Fin n) ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    quadRegularizer 0 R c x = 0 := by simp [quadRegularizer_def]

/-- Vanishing of `quadRegularizer` for the zero regularizer matrix. -/
@[simp, grind =]
theorem quadRegularizer_zero_matrix (α : ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    quadRegularizer α (0 : Matrix (Fin n) (Fin n) ℝ) c x = 0 := by simp [quadRegularizer_def]

/-- Representation of `quadRegularizer α R c` as `quadDataFidelity (α • R) c`. -/
theorem quadRegularizer_eq_quadDataFidelity_smul (α : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    quadRegularizer α R c x = quadDataFidelity (α • R) c x := by
  rw [quadRegularizer_def, quadDataFidelity_def, Optimization.euclideanLin_smul,
    LinearMap.smul_apply, real_inner_smul_right]; ring

/-- Regularized quadratic inverse-problem objective
$J(x) = \frac{1}{2}\langle x - c, (D + \alpha R)(x - c)\rangle$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadRegularizedObj (D R : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x - c, Optimization.euclideanLin (D + α • R) (x - c)⟫_ℝ

/-- Definitional unfolding of `quadRegularizedObj`. -/
theorem quadRegularizedObj_def (D R : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    quadRegularizedObj D R α c x =
      (1 / 2 : ℝ) * ⟪x - c, Optimization.euclideanLin (D + α • R) (x - c)⟫_ℝ := rfl

/-- Evaluation of `quadRegularizedObj` at its center `c` vanishes. -/
@[simp, grind =]
theorem quadRegularizedObj_self (D R : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    quadRegularizedObj D R α c c = 0 := by simp [quadRegularizedObj_def]

/-- Specialization of `quadRegularizedObj` at $\alpha = 0$ recovers `quadDataFidelity D c`. -/
@[simp, grind =]
theorem quadRegularizedObj_zero_param (D R : Matrix (Fin n) (Fin n) ℝ)
    (c x : EuclideanSpace ℝ (Fin n)) :
    quadRegularizedObj D R 0 c x = quadDataFidelity D c x := by
  simp [quadRegularizedObj_def, quadDataFidelity_def]

/-- Function-level identification of `quadRegularizedObj D R α c` with
`quadDataFidelity (D + α • R) c`. -/
theorem quadRegularizedObj_eq_quadDataFidelity (D R : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    quadRegularizedObj D R α c = quadDataFidelity (D + α • R) c := rfl

/-- Exact decomposition of `quadRegularizedObj` into the sum `compositeObj` of `quadDataFidelity`
and `quadRegularizer`. -/
theorem quadRegularizedObj_eq_compositeObj (D R : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) :
    quadRegularizedObj D R α c =
      compositeObj (quadDataFidelity D c) (quadRegularizer α R c) := by
  ext x
  rw [quadRegularizedObj_def, compositeObj_apply, quadDataFidelity_def, quadRegularizer_def,
    Optimization.euclideanLin_add, Optimization.euclideanLin_smul, LinearMap.add_apply,
    LinearMap.smul_apply, inner_add_right, real_inner_smul_right]; ring

private lemma eq_of_forall_euclideanLin_eq {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ v : EuclideanSpace ℝ (Fin n),
      Optimization.euclideanLin A v = Optimization.euclideanLin B v) : A = B := by
  ext i j
  have hj := congrFun (congrArg WithLp.ofLp (h (EuclideanSpace.single j 1))) i
  simpa [Optimization.euclideanLin_ofLp, EuclideanSpace.single, Matrix.mulVec] using hj

/-- Exact Hilbert-space Fréchet gradient of `quadDataFidelity M c` for symmetric $M$:
$\nabla D_{\mathrm{quad}}(x) = M(x - c)$. -/
theorem hasGradientAt_quadDataFidelity {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (c x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadDataFidelity M c) (Optimization.euclideanLin M (x - c)) x := by
  have heq : quadDataFidelity M c = fun y ↦
      Optimization.quadSteepestObj M (Optimization.euclideanLin M c) y +
        (1 / 2 : ℝ) * ⟪c, Optimization.euclideanLin M c⟫_ℝ := by
    ext y; rw [quadDataFidelity_def, Optimization.quadSteepestObj_def]
    simp only [map_sub, inner_sub_left, inner_sub_right]
    linarith [Optimization.inner_euclideanLin_symm hM y c,
      real_inner_comm y (Optimization.euclideanLin M c),
      real_inner_comm (Optimization.euclideanLin M y) c]
  have hgrad_eq : Optimization.quadGrad M (Optimization.euclideanLin M c) x =
      Optimization.euclideanLin M (x - c) := by rw [Optimization.quadGrad_def, map_sub]
  rw [heq, ← hgrad_eq, hasGradientAt_iff_hasFDerivAt]
  exact (Optimization.hasGradientAt_quadSteepestObj hM
    (Optimization.euclideanLin M c) x).hasFDerivAt.add_const _

/-- Pointwise `gradient` formula for `quadDataFidelity M c` when $M$ is symmetric. -/
theorem gradient_quadDataFidelity {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (c x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadDataFidelity M c) x = Optimization.euclideanLin M (x - c) :=
  (hasGradientAt_quadDataFidelity hM c x).gradient

/-- Exact Hilbert-space Hessian operator of `quadDataFidelity M c` for symmetric $M$. -/
theorem hessianOperator_quadDataFidelity {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (c x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (quadDataFidelity M c) x =
      (Optimization.euclideanLin M).toContinuousLinearMap := by
  rw [← TauCeti.fderiv_gradient]
  refine HasFDerivAt.fderiv ?_
  rw [hasFDerivAt_iff_isLittleO]
  have hzero : (fun y ↦ gradient (quadDataFidelity M c) y - gradient (quadDataFidelity M c) x -
      (Optimization.euclideanLin M).toContinuousLinearMap (y - x)) = 0 := by
    ext y i
    simp [gradient_quadDataFidelity hM]
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

/-- Exact second-order matrix Hessian $\nabla^2 D_{\mathrm{quad}}(x) = M$ for symmetric $M$. -/
theorem hessianMatrix_quadDataFidelity {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (c x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (quadDataFidelity M c) x = M := by
  refine eq_of_forall_euclideanLin_eq fun v ↦ ?_
  rw [euclideanLin_hessianMatrix, hessianOperator_quadDataFidelity hM]
  rfl

/-- Exact Hilbert-space Fréchet gradient of `quadRegularizer α R c` for symmetric $R$:
$\nabla S_{\mathrm{quad}}(x) = \alpha R(x - c)$. -/
theorem hasGradientAt_quadRegularizer (α : ℝ) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsSymm)
    (c x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadRegularizer α R c) (α • Optimization.euclideanLin R (x - c)) x := by
  have heq : quadRegularizer α R c = quadDataFidelity (α • R) c :=
    funext (quadRegularizer_eq_quadDataFidelity_smul α R c)
  rw [heq, ← LinearMap.smul_apply, ← Optimization.euclideanLin_smul]
  exact hasGradientAt_quadDataFidelity (hR.smul α) c x

/-- Pointwise `gradient` formula for `quadRegularizer α R c` when $R$ is symmetric. -/
theorem gradient_quadRegularizer (α : ℝ) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsSymm)
    (c x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadRegularizer α R c) x = α • Optimization.euclideanLin R (x - c) :=
  (hasGradientAt_quadRegularizer α hR c x).gradient

/-- Exact Hilbert-space Hessian operator of `quadRegularizer α R c` for symmetric $R$. -/
theorem hessianOperator_quadRegularizer (α : ℝ) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsSymm)
    (c x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (quadRegularizer α R c) x =
      α • (Optimization.euclideanLin R).toContinuousLinearMap := by
  have heq : quadRegularizer α R c = quadDataFidelity (α • R) c :=
    funext (quadRegularizer_eq_quadDataFidelity_smul α R c)
  rw [heq, hessianOperator_quadDataFidelity (hR.smul α)]
  ext v
  simp [Optimization.euclideanLin_smul]

/-- Exact second-order matrix Hessian $\nabla^2 S_{\mathrm{quad}}(x) = \alpha R$ for symmetric
$R$. -/
theorem hessianMatrix_quadRegularizer (α : ℝ) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsSymm)
    (c x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (quadRegularizer α R c) x = α • R := by
  have heq : quadRegularizer α R c = quadDataFidelity (α • R) c :=
    funext (quadRegularizer_eq_quadDataFidelity_smul α R c)
  rw [heq, hessianMatrix_quadDataFidelity (hR.smul α)]

/-- Exact Hilbert-space Fréchet gradient of `quadRegularizedObj D R α c` for symmetric $D, R$:
$\nabla J(x) = (D + \alpha R)(x - c)$. -/
theorem hasGradientAt_quadRegularizedObj {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) (hR : R.IsSymm) (α : ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadRegularizedObj D R α c)
      (Optimization.euclideanLin (D + α • R) (x - c)) x :=
  hasGradientAt_quadDataFidelity (hD.add (hR.smul α)) c x

/-- Pointwise `gradient` formula for `quadRegularizedObj D R α c` when $D$ and $R$ are
symmetric. -/
theorem gradient_quadRegularizedObj {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) (hR : R.IsSymm) (α : ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadRegularizedObj D R α c) x =
      Optimization.euclideanLin (D + α • R) (x - c) :=
  (hasGradientAt_quadRegularizedObj hD hR α c x).gradient

/-- Exact Hilbert-space Hessian operator of `quadRegularizedObj D R α c` when $D$ and $R$ are
symmetric. -/
theorem hessianOperator_quadRegularizedObj {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) (hR : R.IsSymm) (α : ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.hessianOperator (quadRegularizedObj D R α c) x =
      (Optimization.euclideanLin (D + α • R)).toContinuousLinearMap :=
  hessianOperator_quadDataFidelity (hD.add (hR.smul α)) c x

/-- Exact second-order matrix Hessian $\nabla^2 J(x) = D + \alpha R$ of `quadRegularizedObj` when
$D$ and $R$ are symmetric. -/
theorem hessianMatrix_quadRegularizedObj {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) (hR : R.IsSymm) (α : ℝ) (c x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (quadRegularizedObj D R α c) x = D + α • R :=
  hessianMatrix_quadDataFidelity (hD.add (hR.smul α)) c x

/-- Nonnegativity of `quadDataFidelity M c` when $M$ is symmetric positive semidefinite. -/
theorem quadDataFidelity_nonneg_of_posSemidef {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (c x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadDataFidelity M c x := by
  rw [quadDataFidelity_def]
  exact mul_nonneg (by norm_num) (Optimization.inner_euclideanLin_nonneg_of_posSemidef hM (x - c))

/-- Strict positivity $0 < D_{\mathrm{quad}}(x)$ for every $x \ne c$ when $M$ is SPD. -/
theorem quadDataFidelity_pos_of_ne_center {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {c x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ c) :
    0 < quadDataFidelity M c x := by
  rw [quadDataFidelity_def]
  exact mul_pos (by norm_num)
    (Optimization.inner_euclideanLin_pos_of_posDef hM (sub_ne_zero.mpr hx))

/-- Strict convexity of `quadDataFidelity M c` on `Set.univ` whenever $M$ is SPD. -/
theorem strictConvexOn_quadDataFidelity {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (c : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (quadDataFidelity M c) := by
  have hsc := Optimization.strictConvexOn_quadSteepestObj_of_posDef hM 0
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hsub_ne : x - c ≠ y - c := fun h ↦ hxy (sub_left_inj.mp h)
  have hcomb : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hineq := hsc.2 (Set.mem_univ (x - c)) (Set.mem_univ (y - c)) hsub_ne ha hb hab
  simpa only [Optimization.quadSteepestObj_zero_rhs, quadDataFidelity_def, hcomb] using hineq

/-- Positive definiteness of $D + \alpha R$ when $D$ is SPD, $R$ is SPSD, and $\alpha \ge 0$. -/
theorem posDef_add_smul_of_posSemidef {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosSemidef) {α : ℝ} (hα : 0 ≤ α) :
    (D + α • R).PosDef :=
  hD.add_posSemidef (hR.smul hα)

/-- Strict convexity of `quadRegularizedObj D R α c` when $D$ is SPD, $R$ is SPSD, and
$\alpha \ge 0$. -/
theorem strictConvexOn_quadRegularizedObj_of_posSemidef {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosSemidef) {α : ℝ} (hα : 0 ≤ α)
    (c : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (quadRegularizedObj D R α c) :=
  strictConvexOn_quadDataFidelity (posDef_add_smul_of_posSemidef hD hR hα) c

/-- Nonnegativity of `quadRegularizedObj D R α c` when $D$ is SPD, $R$ is SPSD, and
$\alpha \ge 0$. -/
theorem quadRegularizedObj_nonneg_of_posSemidef {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosSemidef) {α : ℝ} (hα : 0 ≤ α)
    (c x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadRegularizedObj D R α c x :=
  quadDataFidelity_nonneg_of_posSemidef (posDef_add_smul_of_posSemidef hD hR hα).posSemidef c x

/-- Strict positivity of `quadRegularizedObj D R α c x` for $x \ne c$ when $D$ is SPD, $R$ is SPSD,
and $\alpha \ge 0$. -/
theorem quadRegularizedObj_pos_of_ne_center_of_posSemidef {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosSemidef) {α : ℝ} (hα : 0 ≤ α)
    {c x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ c) :
    0 < quadRegularizedObj D R α c x :=
  quadDataFidelity_pos_of_ne_center (posDef_add_smul_of_posSemidef hD hR hα) hx

/-- Global optimality of `c` for `quadRegularizedObj D R α c` when $D$ is SPD, $R$ is SPSD, and
$\alpha \ge 0$. -/
theorem isMinOn_univ_quadRegularizedObj_center_of_posSemidef {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosSemidef) {α : ℝ} (hα : 0 ≤ α)
    (c : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (quadRegularizedObj D R α c) Set.univ c := by
  rw [isMinOn_iff]
  intro x _
  rw [quadRegularizedObj_self]
  exact quadRegularizedObj_nonneg_of_posSemidef hD hR hα c x

/-- Unique global minimizer characterization for `quadRegularizedObj D R α c` when $D$ is SPD,
$R$ is SPSD, and $\alpha \ge 0$. -/
theorem isMinOn_univ_quadRegularizedObj_iff_eq_center_of_posSemidef
    {D R : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (hR : R.PosSemidef) {α : ℝ} (hα : 0 ≤ α)
    {c x : EuclideanSpace ℝ (Fin n)} :
    IsMinOn (quadRegularizedObj D R α c) Set.univ x ↔ x = c := by
  refine ⟨fun hmin ↦ ?_, fun hx ↦ hx ▸ isMinOn_univ_quadRegularizedObj_center_of_posSemidef
    hD hR hα c⟩
  by_contra hne
  have hle : quadRegularizedObj D R α c x ≤ 0 := by
    simpa only [quadRegularizedObj_self] using isMinOn_iff.mp hmin c (Set.mem_univ c)
  linarith [quadRegularizedObj_pos_of_ne_center_of_posSemidef hD hR hα hne]

/-- Positive definiteness of the regularized quadratic Hessian $D + \alpha R$ when $D$ and $R$ are
symmetric positive definite and $\alpha > 0$. -/
theorem posDef_add_smul_of_posDef {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosDef) {α : ℝ} (hα : 0 < α) :
    (D + α • R).PosDef :=
  hD.add (hR.smul hα)

/-- Strict convexity of `quadRegularizedObj D R α c` across $\mathbb{R}^n$ when $D$ and $R$ are
symmetric positive definite and $\alpha > 0$. -/
theorem strictConvexOn_quadRegularizedObj {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosDef) {α : ℝ} (hα : 0 < α)
    (c : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (quadRegularizedObj D R α c) :=
  strictConvexOn_quadDataFidelity (posDef_add_smul_of_posDef hD hR hα) c

/-- Strict positivity $0 < J(x)$ for every $x \ne c$ when $D$ and $R$ are SPD and $\alpha > 0$. -/
theorem quadRegularizedObj_pos_of_ne_center {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosDef) {α : ℝ} (hα : 0 < α)
    {c x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ c) :
    0 < quadRegularizedObj D R α c x :=
  quadDataFidelity_pos_of_ne_center (posDef_add_smul_of_posDef hD hR hα) hx

/-- Global minimization of `quadRegularizedObj D R α c` on `Set.univ` at $x^* = c$ when $D$ and $R$
are SPD and $\alpha > 0$. -/
theorem isMinOn_univ_quadRegularizedObj_center {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosDef) {α : ℝ} (hα : 0 < α)
    (c : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (quadRegularizedObj D R α c) Set.univ c := by
  rw [isMinOn_iff]
  intro x _
  rw [quadRegularizedObj_self]
  exact quadDataFidelity_nonneg_of_posSemidef (posDef_add_smul_of_posDef hD hR hα).posSemidef c x

/-- Exact uniqueness of the global minimizer $x^* = c$ of `quadRegularizedObj D R α c` on
`Set.univ` when $D$ and $R$ are SPD and $\alpha > 0$. -/
theorem isMinOn_univ_quadRegularizedObj_iff_eq_center {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosDef) {α : ℝ} (hα : 0 < α)
    {c x : EuclideanSpace ℝ (Fin n)} :
    IsMinOn (quadRegularizedObj D R α c) Set.univ x ↔ x = c := by
  refine ⟨fun hmin ↦ ?_, fun hx ↦ hx ▸ isMinOn_univ_quadRegularizedObj_center hD hR hα c⟩
  by_contra hne
  have hle : quadRegularizedObj D R α c x ≤ 0 := by
    simpa only [quadRegularizedObj_self] using isMinOn_iff.mp hmin c (Set.mem_univ c)
  linarith [quadRegularizedObj_pos_of_ne_center hD hR hα hne]

/-- First-order stationarity characterization $\nabla J(x) = 0 \iff x = c$ for
`quadRegularizedObj D R α c` when $D$ and $R$ are SPD and $\alpha > 0$. -/
theorem gradient_quadRegularizedObj_eq_zero_iff {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosDef) {α : ℝ} (hα : 0 < α)
    {c x : EuclideanSpace ℝ (Fin n)} :
    gradient (quadRegularizedObj D R α c) x = 0 ↔ x = c := by
  rw [gradient_quadRegularizedObj hD.isSymm_real hR.isSymm_real,
    Optimization.euclideanLin_eq_zero_iff_of_posDef (posDef_add_smul_of_posDef hD hR hα),
    sub_eq_zero]

/-- Exact formula for `secantGradDiff` on `quadDataFidelity M c` when $M$ is symmetric:
$y = M p$ where $p = x' - x$. -/
theorem secantGradDiff_quadDataFidelity {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (c x x' : EuclideanSpace ℝ (Fin n)) :
    secantGradDiff (quadDataFidelity M c) x x' =
      Optimization.euclideanLin M (secantStepVec x x') := by
  rw [secantGradDiff_def, gradient_quadDataFidelity hM, gradient_quadDataFidelity hM,
    ← map_sub, sub_sub_sub_cancel_right, secantStepVec_def]

/-- Exact formula for `secantGradDiff` on `quadRegularizedObj D R α c` when $D$ and $R$ are
symmetric: $y = (D + \alpha R) p$ where $p = x' - x$. -/
theorem secantGradDiff_quadRegularizedObj {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) (hR : R.IsSymm) (α : ℝ) (c x x' : EuclideanSpace ℝ (Fin n)) :
    secantGradDiff (quadRegularizedObj D R α c) x x' =
      Optimization.euclideanLin (D + α • R) (secantStepVec x x') :=
  secantGradDiff_quadDataFidelity (hD.add (hR.smul α)) c x x'

/-- **Exact Regularization Cancellation in `modifiedSecantVec`**: for any symmetric matrices $D, R$,
any parameter $\alpha \in \mathbb{R}$, any center $c$, and any iterates $x, x' \in \mathbb{R}^n$,
subtracting the regularizer Hessian action $A p = \nabla^2 S_{\mathrm{quad}}(x') p$ from the full
gradient difference $y = \nabla J(x') - \nabla J(x)$ cancels $\alpha R$ identically and yields
$z = D p$. -/
theorem modifiedSecantVec_quadRegularizedObj {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.IsSymm) (hR : R.IsSymm) (α : ℝ) (c x x' : EuclideanSpace ℝ (Fin n)) :
    modifiedSecantVec (hessianMatrix (quadRegularizer α R c) x')
      (secantStepVec x x') (secantGradDiff (quadRegularizedObj D R α c) x x') =
      Optimization.euclideanLin D (secantStepVec x x') := by
  rw [modifiedSecantVec_def, hessianMatrix_quadRegularizer α hR,
    secantGradDiff_quadRegularizedObj hD hR, Optimization.euclideanLin_add,
    LinearMap.add_apply, add_sub_cancel_right]

/-- Strict positivity of the modified secant curvature inner product $\langle p, z \rangle > 0$ on
`quadRegularizedObj` across any distinct iterates $x \ne x'$ whenever $D$ is SPD and $R$ is
symmetric (for every $\alpha \in \mathbb{R}$). -/
theorem inner_modifiedSecantVec_quadRegularizedObj_pos {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.IsSymm) (α : ℝ) (c : EuclideanSpace ℝ (Fin n))
    {x x' : EuclideanSpace ℝ (Fin n)} (hx : x ≠ x') :
    0 < ⟪secantStepVec x x',
      modifiedSecantVec (hessianMatrix (quadRegularizer α R c) x')
        (secantStepVec x x') (secantGradDiff (quadRegularizedObj D R α c) x x')⟫_ℝ := by
  rw [modifiedSecantVec_quadRegularizedObj hD.isSymm_real hR]
  have hp : secantStepVec x x' ≠ 0 := by
    rw [secantStepVec_def]; exact sub_ne_zero.mpr hx.symm
  exact Optimization.inner_euclideanLin_pos_of_posDef hD hp

/-- Strict positivity of the full secant curvature inner product $\langle p, y \rangle > 0$ on
`quadRegularizedObj` across any distinct iterates $x \ne x'$ when $D$ is SPD, $R$ is SPSD, and
$\alpha \ge 0$. -/
theorem inner_secantGradDiff_quadRegularizedObj_pos_of_posSemidef {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosSemidef) {α : ℝ} (hα : 0 ≤ α)
    (c : EuclideanSpace ℝ (Fin n)) {x x' : EuclideanSpace ℝ (Fin n)} (hx : x ≠ x') :
    0 < ⟪secantStepVec x x', secantGradDiff (quadRegularizedObj D R α c) x x'⟫_ℝ := by
  rw [secantGradDiff_quadRegularizedObj hD.isSymm_real hR.isHermitian.isSymm]
  have hp : secantStepVec x x' ≠ 0 := by
    rw [secantStepVec_def]; exact sub_ne_zero.mpr hx.symm
  exact Optimization.inner_euclideanLin_pos_of_posDef (posDef_add_smul_of_posSemidef hD hR hα) hp

/-- Strict positivity of the full secant curvature inner product $\langle p, y \rangle > 0$ on
`quadRegularizedObj` across any distinct iterates $x \ne x'$ when $D$ and $R$ are SPD and
$\alpha > 0$. -/
theorem inner_secantGradDiff_quadRegularizedObj_pos {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.PosDef) {α : ℝ} (hα : 0 < α)
    (c : EuclideanSpace ℝ (Fin n)) {x x' : EuclideanSpace ℝ (Fin n)} (hx : x ≠ x') :
    0 < ⟪secantStepVec x x', secantGradDiff (quadRegularizedObj D R α c) x x'⟫_ℝ :=
  inner_secantGradDiff_quadRegularizedObj_pos_of_posSemidef hD hR.posSemidef hα.le c hx

end QuadraticInverseProblem

/-! ### 2. Data-Fidelity Hessian Eigenvalue Estimates and Strict Non-Collinear Separation -/

section EigenvalueBracketing

variable {n : ℕ}

/-- Under positive curvature $\langle p, z \rangle > 0$, the unconstrained ratios satisfy the
monotone chain
$0 < \mathrm{tauDpUnconstrained}(p, z) \le \mathrm{tauDuUnconstrained}(p, z) \le
\mathrm{tauDzUnconstrained}(p, z)$. -/
theorem tauUnconstrained_chain_of_inner_pos {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : 0 < ⟪p, z⟫_ℝ) :
    0 < tauDpUnconstrained p z ∧
      tauDpUnconstrained p z ≤ tauDuUnconstrained p z ∧
      tauDuUnconstrained p z ≤ tauDzUnconstrained p z := by
  have hp_ne : p ≠ 0 := fun h0 ↦ hpz.ne' (by rw [h0, inner_zero_left])
  have hp2 : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
  have hp_sub : 0 < ‖p‖ ^ 2 - tlsLambda p z := norm_sq_left_sub_tlsLambda_pos hpz.ne'
  have hlam_nn : 0 ≤ tlsLambda p z := tlsLambda_nonneg p z
  refine ⟨?_, ?_, ?_⟩
  · rw [tauDpUnconstrained_def, real_inner_self_eq_norm_sq]
    exact div_pos hpz hp2
  · rw [tauDpUnconstrained_def, real_inner_self_eq_norm_sq,
      tauDuUnconstrained_eq_div_norm_sq_sub hpz.ne', div_le_div_iff₀ hp2 hp_sub]
    nlinarith
  · rw [tauDuUnconstrained_def, tauDzUnconstrained_def, real_inner_self_eq_norm_sq]
    exact div_le_div_of_nonneg_right (by linarith) hpz.le

/-- Under positive curvature $\langle p, z \rangle > 0$, the unconstrained geometric mean ratio
$\|z\| / \|p\|$ lies between `tauDpUnconstrained p z` and `tauDzUnconstrained p z`. -/
theorem norm_div_mem_Icc_tauUnconstrained_of_inner_pos {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : 0 < ⟪p, z⟫_ℝ) :
    ‖z‖ / ‖p‖ ∈ Set.Icc (tauDpUnconstrained p z) (tauDzUnconstrained p z) := by
  have hp_ne : p ≠ 0 := fun h0 ↦ hpz.ne' (by rw [h0, inner_zero_left])
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  have hp2 : 0 < ‖p‖ ^ 2 := sq_pos_of_pos hp_pos
  have hcs : ⟪p, z⟫_ℝ ≤ ‖p‖ * ‖z‖ := real_inner_le_norm p z
  refine ⟨?_, ?_⟩
  · rw [tauDpUnconstrained_def, real_inner_self_eq_norm_sq, div_le_div_iff₀ hp2 hp_pos]
    nlinarith
  · rw [tauDzUnconstrained_def, real_inner_self_eq_norm_sq, div_le_div_iff₀ hp_pos hpz]
    nlinarith

/-- Strict positivity $0 < \lambda$ of the total least squares minimum eigenvalue `tlsLambda p z`
whenever $p$ and $z$ are non-collinear ($\langle p, z \rangle^2 < \|p\|^2 \|z\|^2$). -/
theorem tlsLambda_pos_of_inner_sq_lt {p z : EuclideanSpace ℝ (Fin n)}
    (hnc : ⟪p, z⟫_ℝ ^ 2 < ‖p‖ ^ 2 * ‖z‖ ^ 2) :
    0 < tlsLambda p z := by
  have hprod := PaperLib.InnerProductSpace.tlsMinVal_mul_tlsMaxVal z p
  rw [← tlsLambda_eq_tlsMinVal, real_inner_comm p z] at hprod
  have hpos_prod : 0 < tlsLambda p z * PaperLib.InnerProductSpace.tlsMaxVal z p := by linarith
  have hnn : 0 ≤ tlsLambda p z := tlsLambda_nonneg p z
  exact lt_of_le_of_ne hnn fun h0 ↦ by rw [← h0, zero_mul] at hpos_prod; exact lt_irrefl 0 hpos_prod

/-- Strict separation of all four unconstrained scaling ratios when $\langle p, z \rangle > 0$ and
$p, z$ are non-collinear ($\langle p, z \rangle^2 < \|p\|^2 \|z\|^2$). -/
theorem tauUnconstrained_strict_chain_of_inner_sq_lt {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : 0 < ⟪p, z⟫_ℝ) (hnc : ⟪p, z⟫_ℝ ^ 2 < ‖p‖ ^ 2 * ‖z‖ ^ 2) :
    tauDpUnconstrained p z < tauDuUnconstrained p z ∧
      tauDuUnconstrained p z < tauDzUnconstrained p z ∧
      tauDpUnconstrained p z < ‖z‖ / ‖p‖ ∧
      ‖z‖ / ‖p‖ < tauDzUnconstrained p z := by
  have hp_ne : p ≠ 0 := fun h0 ↦ hpz.ne' (by rw [h0, inner_zero_left])
  have hz_ne : z ≠ 0 := fun h0 ↦ hpz.ne' (by rw [h0, inner_zero_right])
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hp2 : 0 < ‖p‖ ^ 2 := sq_pos_of_pos hp_pos
  have hp_sub : 0 < ‖p‖ ^ 2 - tlsLambda p z := norm_sq_left_sub_tlsLambda_pos hpz.ne'
  have hlam_pos : 0 < tlsLambda p z := tlsLambda_pos_of_inner_sq_lt hnc
  have hcs_strict : ⟪p, z⟫_ℝ < ‖p‖ * ‖z‖ := by
    refine (sq_lt_sq₀ hpz.le (mul_nonneg hp_pos.le hz_pos.le)).mp ?_
    rwa [mul_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tauDpUnconstrained_def, real_inner_self_eq_norm_sq,
      tauDuUnconstrained_eq_div_norm_sq_sub hpz.ne', div_lt_div_iff₀ hp2 hp_sub]
    nlinarith
  · rw [tauDuUnconstrained_def, tauDzUnconstrained_def, real_inner_self_eq_norm_sq,
      div_lt_div_iff_of_pos_right hpz]
    linarith
  · rw [tauDpUnconstrained_def, real_inner_self_eq_norm_sq, div_lt_div_iff₀ hp2 hp_pos]
    nlinarith
  · rw [tauDzUnconstrained_def, real_inner_self_eq_norm_sq, div_lt_div_iff₀ hp_pos hpz]
    nlinarith

/-- Strict separation of all four safeguarded scaling parameters whenever
$\langle p, z \rangle > 0$, $p$ and $z$ are non-collinear, and
$\tau_{\min} \le \mathrm{tauDpUnconstrained}(p, z)$. -/
theorem tau_strict_chain_of_inner_sq_lt {p z : EuclideanSpace ℝ (Fin n)}
    (hpz : 0 < ⟪p, z⟫_ℝ) (hnc : ⟪p, z⟫_ℝ ^ 2 < ‖p‖ ^ 2 * ‖z‖ ^ 2)
    {τ_min : ℝ} (hτ : τ_min ≤ tauDpUnconstrained p z) :
    tauDp p z τ_min < tauDu p z τ_min ∧
      tauDu p z τ_min < tauDz p z τ_min ∧
      tauDp p z τ_min < tauGM p z τ_min ∧
      tauGM p z τ_min < tauDz p z τ_min := by
  obtain ⟨h1, h2, h3, h4⟩ := tauUnconstrained_strict_chain_of_inner_sq_lt hpz hnc
  rw [tauDp_eq_max_unconstrained, tauDu_eq_max_unconstrained, tauGM_eq_max_norm_div,
    tauDz_eq_max_unconstrained, max_eq_left hτ, max_eq_left (hτ.trans h1.le),
    max_eq_left (hτ.trans h3.le), max_eq_left (hτ.trans (h1.trans h2).le)]
  exact ⟨h1, h2, h3, h4⟩

/-- **Eigenvalue Bracketing for Unconstrained $\tau^{\mathrm{Dp}}$**: for any SPD data-fidelity
Hessian $D$ and any nonzero step $p \ne 0$, setting $z = D p$, the primal ordinary least squares
ratio $\mathrm{tauDpUnconstrained}(p, D p)$ is the Rayleigh quotient of $D$ at $p$ and lies in
$[\lambda_{\min}(D), \lambda_{\max}(D)]$. -/
theorem tauDpUnconstrained_quad_mem_spectrum {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    tauDpUnconstrained p (Optimization.euclideanLin D p) ∈
      Set.Icc hD.isHermitian.isSymm.minEigenvalue hD.isHermitian.isSymm.maxEigenvalue := by
  have hpp_pos : 0 < dotProduct p.ofLp p.ofLp := by
    rw [← Optimization.inner_eq_dotProduct_ofLp]
    exact real_inner_self_pos.mpr hp
  have hlo := hD.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le p.ofLp
  have hhi := hD.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul p.ofLp
  rw [tauDpUnconstrained_def, Optimization.inner_euclideanLin_right,
    Optimization.inner_eq_dotProduct_ofLp]
  exact ⟨(le_div_iff₀ hpp_pos).mpr hlo, (div_le_iff₀ hpp_pos).mpr hhi⟩

/-- **Eigenvalue Bracketing for Unconstrained $\tau^{\mathrm{Dz}}$**: for any SPD data-fidelity
Hessian $D$ and any nonzero step $p \ne 0$, the dual ordinary least squares ratio
$\mathrm{tauDzUnconstrained}(p, D p) = \langle D p, D p \rangle / \langle p, D p \rangle$ lies in
$[\lambda_{\min}(D), \lambda_{\max}(D)]$. -/
theorem tauDzUnconstrained_quad_mem_spectrum {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    tauDzUnconstrained p (Optimization.euclideanLin D p) ∈
      Set.Icc hD.isHermitian.isSymm.minEigenvalue hD.isHermitian.isSymm.maxEigenvalue := by
  have hne : Nonempty (Fin n) :=
    ⟨⟨0, Nat.pos_of_ne_zero fun hn ↦ hp (by subst hn; exact Subsingleton.elim _ _)⟩⟩
  set z := Optimization.euclideanLin D p
  have hpz_pos : 0 < ⟪p, z⟫_ℝ := Optimization.inner_euclideanLin_pos_of_posDef hD hp
  have hz_ne : z ≠ 0 := (Optimization.euclideanLin_eq_zero_iff_of_posDef hD).not.mpr hp
  have hzz_pos : 0 < ⟪z, z⟫_ℝ := real_inner_self_pos.mpr hz_ne
  have hmin_pos : 0 < hD.isHermitian.isSymm.minEigenvalue := hD.isSymm_minEigenvalue_pos
  have hlo_ray : hD.isHermitian.isSymm.minEigenvalue * ⟪p, p⟫_ℝ ≤ ⟪p, z⟫_ℝ := by
    rw [Optimization.inner_eq_dotProduct_ofLp, Optimization.inner_euclideanLin_right]
    exact hD.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le p.ofLp
  have hhi_ray : ⟪z, Optimization.euclideanLin D z⟫_ℝ ≤
      hD.isHermitian.isSymm.maxEigenvalue * ⟪z, z⟫_ℝ := by
    rw [Optimization.inner_eq_dotProduct_ofLp, Optimization.inner_euclideanLin_right]
    exact hD.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul z.ofLp
  have hcs_pz : ⟪p, z⟫_ℝ ^ 2 ≤ ⟪p, p⟫_ℝ * ⟪z, z⟫_ℝ := by
    simpa only [sq_abs, mul_pow, real_inner_self_eq_norm_sq] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p z) 2
  have hlo : hD.isHermitian.isSymm.minEigenvalue * ⟪p, z⟫_ℝ ≤ ⟪z, z⟫_ℝ := by
    have h1 : hD.isHermitian.isSymm.minEigenvalue * ⟪p, z⟫_ℝ ^ 2 ≤
        hD.isHermitian.isSymm.minEigenvalue * (⟪p, p⟫_ℝ * ⟪z, z⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hcs_pz hmin_pos.le
    have h2 : (hD.isHermitian.isSymm.minEigenvalue * ⟪p, p⟫_ℝ) * ⟪z, z⟫_ℝ ≤ ⟪p, z⟫_ℝ * ⟪z, z⟫_ℝ :=
      mul_le_mul_of_nonneg_right hlo_ray hzz_pos.le
    nlinarith
  have hBcs : ⟪z, z⟫_ℝ ^ 2 ≤ ⟪p, z⟫_ℝ * ⟪z, Optimization.euclideanLin D z⟫_ℝ := by
    let t : ℝ := ⟪z, z⟫_ℝ / ⟪p, z⟫_ℝ
    have hnn := Optimization.inner_euclideanLin_nonneg_of_posDef hD (z - t • p)
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right] at hnn
    have hsym_pz : ⟪p, Optimization.euclideanLin D z⟫_ℝ = ⟪z, z⟫_ℝ := by
      rw [Optimization.inner_euclideanLin_symm hD.isSymm_real]
    have hsym_zp : ⟪z, z⟫_ℝ = ⟪z, Optimization.euclideanLin D p⟫_ℝ := rfl
    have ht : t * ⟪p, z⟫_ℝ = ⟪z, z⟫_ℝ := div_mul_cancel₀ _ hpz_pos.ne'
    have hmul := mul_nonneg hpz_pos.le hnn
    rw [hsym_pz, ← hsym_zp] at hmul
    have ht2 : ⟪p, z⟫_ℝ * (t * ⟪z, z⟫_ℝ) = ⟪z, z⟫_ℝ ^ 2 := by
      calc ⟪p, z⟫_ℝ * (t * ⟪z, z⟫_ℝ) = (t * ⟪p, z⟫_ℝ) * ⟪z, z⟫_ℝ := by ring
        _ = ⟪z, z⟫_ℝ ^ 2 := by rw [ht, sq]
    nlinarith
  have hhi : ⟪z, z⟫_ℝ ≤ hD.isHermitian.isSymm.maxEigenvalue * ⟪p, z⟫_ℝ := by
    have h1 : ⟪p, z⟫_ℝ * ⟪z, Optimization.euclideanLin D z⟫_ℝ ≤
        ⟪p, z⟫_ℝ * (hD.isHermitian.isSymm.maxEigenvalue * ⟪z, z⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hhi_ray hpz_pos.le
    nlinarith
  rw [tauDzUnconstrained_def]
  exact ⟨(le_div_iff₀ hpz_pos).mpr hlo, (div_le_iff₀ hpz_pos).mpr hhi⟩

/-- **Eigenvalue Bracketing for Unconstrained $\tau^{\mathrm{Du}}$**: for any SPD data-fidelity
Hessian $D$ and any nonzero step $p \ne 0$, the total least squares scaling ratio
$\mathrm{tauDuUnconstrained}(p, D p)$ lies in $[\lambda_{\min}(D), \lambda_{\max}(D)]$. -/
theorem tauDuUnconstrained_quad_mem_spectrum {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    tauDuUnconstrained p (Optimization.euclideanLin D p) ∈
      Set.Icc hD.isHermitian.isSymm.minEigenvalue hD.isHermitian.isSymm.maxEigenvalue := by
  have hpz : 0 < ⟪p, Optimization.euclideanLin D p⟫_ℝ :=
    Optimization.inner_euclideanLin_pos_of_posDef hD hp
  obtain ⟨_, h1, h2⟩ := tauUnconstrained_chain_of_inner_pos hpz
  exact ⟨(tauDpUnconstrained_quad_mem_spectrum hD hp).1.trans h1,
    h2.trans (tauDzUnconstrained_quad_mem_spectrum hD hp).2⟩

/-- **Eigenvalue Bracketing for Unconstrained Geometric Mean $\|D p\| / \|p\|$**: for any SPD
data-fidelity Hessian $D$ and any nonzero step $p \ne 0$, the geometric mean ratio
$\|D p\| / \|p\|$ lies in $[\lambda_{\min}(D), \lambda_{\max}(D)]$. -/
theorem tauGMUnconstrained_quad_mem_spectrum {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    (‖Optimization.euclideanLin D p‖ / ‖p‖) ∈
      Set.Icc hD.isHermitian.isSymm.minEigenvalue hD.isHermitian.isSymm.maxEigenvalue := by
  have hpz : 0 < ⟪p, Optimization.euclideanLin D p⟫_ℝ :=
    Optimization.inner_euclideanLin_pos_of_posDef hD hp
  obtain ⟨h1, h2⟩ := norm_div_mem_Icc_tauUnconstrained_of_inner_pos hpz
  exact ⟨(tauDpUnconstrained_quad_mem_spectrum hD hp).1.trans h1,
    h2.trans (tauDzUnconstrained_quad_mem_spectrum hD hp).2⟩

/-- **Safeguarded Eigenvalue Bracketing for All Four Scaling Strategies**: whenever $D$ is SPD,
$p \ne 0$, and the safeguard threshold satisfies $\tau_{\min} \le \lambda_{\min}(D)$, all four
safeguarded scaling factors $\tau^{\mathrm{Dp}}$, $\tau^{\mathrm{Du}}$, $\tau^{\mathrm{GM}}$, and
$\tau^{\mathrm{Dz}}$ evaluated at $z = D p$ lie in $[\lambda_{\min}(D), \lambda_{\max}(D)]$. -/
theorem tauAll_quad_mem_spectrum_of_le {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0)
    {τ_min : ℝ} (hτ : τ_min ≤ hD.isHermitian.isSymm.minEigenvalue) :
    let z := Optimization.euclideanLin D p
    let I := Set.Icc hD.isHermitian.isSymm.minEigenvalue hD.isHermitian.isSymm.maxEigenvalue
    tauDp p z τ_min ∈ I ∧ tauDu p z τ_min ∈ I ∧ tauGM p z τ_min ∈ I ∧ tauDz p z τ_min ∈ I := by
  intro z I
  have hdp := tauDpUnconstrained_quad_mem_spectrum hD hp
  have hdu := tauDuUnconstrained_quad_mem_spectrum hD hp
  have hgm := tauGMUnconstrained_quad_mem_spectrum hD hp
  have hdz := tauDzUnconstrained_quad_mem_spectrum hD hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tauDp_eq_max_unconstrained, max_eq_left (hτ.trans hdp.1)]; exact hdp
  · rw [tauDu_eq_max_unconstrained, max_eq_left (hτ.trans hdu.1)]; exact hdu
  · rw [tauGM_eq_max_norm_div, max_eq_left (hτ.trans hgm.1)]; exact hgm
  · rw [tauDz_eq_max_unconstrained, max_eq_left (hτ.trans hdz.1)]; exact hdz

/-- **Regularization-Invariant Eigenvalue Bracketing on `quadRegularizedObj`**: for any SPD
data-fidelity matrix $D$, any symmetric regularizer $R$, any regularization level
$\alpha \in \mathbb{R}$, any center $c$, and any distinct iterates $x \ne x'$, all four safeguarded
scaling parameters computed from the modified secant vector $z = y - A p$ lie in
$[\lambda_{\min}(D), \lambda_{\max}(D)]$ whenever $\tau_{\min} \le \lambda_{\min}(D)$. -/
theorem tauAll_modifiedSecantVec_quadRegularizedObj_mem_spectrum {D R : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (hR : R.IsSymm) (α : ℝ) (c : EuclideanSpace ℝ (Fin n))
    {x x' : EuclideanSpace ℝ (Fin n)} (hx : x ≠ x')
    {τ_min : ℝ} (hτ : τ_min ≤ hD.isHermitian.isSymm.minEigenvalue) :
    let p := secantStepVec x x'
    let y := secantGradDiff (quadRegularizedObj D R α c) x x'
    let A := hessianMatrix (quadRegularizer α R c) x'
    let z := modifiedSecantVec A p y
    let I := Set.Icc hD.isHermitian.isSymm.minEigenvalue hD.isHermitian.isSymm.maxEigenvalue
    tauDp p z τ_min ∈ I ∧ tauDu p z τ_min ∈ I ∧ tauGM p z τ_min ∈ I ∧ tauDz p z τ_min ∈ I := by
  intro p y A z I
  have hp : p ≠ 0 := by dsimp only [p]; rw [secantStepVec_def]; exact sub_ne_zero.mpr hx.symm
  have hz : z = Optimization.euclideanLin D p :=
    modifiedSecantVec_quadRegularizedObj hD.isSymm_real hR α c x x'
  simpa only [hz] using tauAll_quad_mem_spectrum_of_le hD hp hτ

end EigenvalueBracketing

/-! ### 3. Exponentially Ill-Conditioned Data Matrix, Dirichlet Laplacian, and Benchmark -/

section BenchmarkAndWitness

/-- Diagonal data-fidelity Hessian matrix $D \in \mathbb{R}^{n \times n}$ with exponentially
decaying diagonal entries $D_{ii} = \exp(-(i + 1))$ ($1$-indexed $D_{ii} = \exp(-i)$ for
$i = 1, \dots, n$). -/
noncomputable def expDecayDataMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ Real.exp (-((i.1 : ℝ) + 1))

/-- Definitional unfolding of `expDecayDataMatrix`. -/
theorem expDecayDataMatrix_def (n : ℕ) :
    expDecayDataMatrix n = Matrix.diagonal fun i : Fin n ↦ Real.exp (-((i.1 : ℝ) + 1)) := rfl

/-- Diagonal entry formula `expDecayDataMatrix n i i = Real.exp (-((i.1 : ℝ) + 1))`. -/
@[simp, grind =]
theorem expDecayDataMatrix_apply_same (n : ℕ) (i : Fin n) :
    expDecayDataMatrix n i i = Real.exp (-((i.1 : ℝ) + 1)) := by
  simp [expDecayDataMatrix_def]

/-- Off-diagonal entries of `expDecayDataMatrix n` vanish. -/
theorem expDecayDataMatrix_apply_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    expDecayDataMatrix n i j = 0 := by
  simp [expDecayDataMatrix_def, hij]

/-- Symmetry of `expDecayDataMatrix n` in every dimension $n \in \mathbb{N}$. -/
theorem isSymm_expDecayDataMatrix (n : ℕ) : (expDecayDataMatrix n).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Symmetric positive definiteness of `expDecayDataMatrix n` in every dimension
$n \in \mathbb{N}$. -/
theorem posDef_expDecayDataMatrix (n : ℕ) : (expDecayDataMatrix n).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ Real.exp_pos _

/-- Exact smallest eigenvalue $\lambda_{\min}(D) = \exp(-(m + 1))$ of
`expDecayDataMatrix (m + 1)`. -/
theorem minEigenvalue_expDecayDataMatrix (m : ℕ) :
    (isSymm_expDecayDataMatrix (m + 1)).minEigenvalue = Real.exp (-((m : ℝ) + 1)) := by
  refine le_antisymm ?_ ?_
  · let v : Fin (m + 1) → ℝ := Pi.single (Fin.last m) (1 : ℝ)
    have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (α := ℝ) (by simpa [v] using congrFun h0 (Fin.last m))
    have heig : expDecayDataMatrix (m + 1) *ᵥ v = Real.exp (-((m : ℝ) + 1)) • v := by
      ext i
      rw [expDecayDataMatrix_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = Fin.last m
      · subst hi; simp [v]
      · simp [v, Pi.single_eq_of_ne hi]
    exact ((isSymm_expDecayDataMatrix (m + 1)).eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
  · refine (isSymm_expDecayDataMatrix (m + 1)).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [expDecayDataMatrix_def]
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_le : (i.1 : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hexp : Real.exp (-((m : ℝ) + 1)) ≤ Real.exp (-((i.1 : ℝ) + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsq : c i * (Real.exp (-((i.1 : ℝ) + 1)) * c i) =
        Real.exp (-((i.1 : ℝ) + 1)) * (c i * c i) := by ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hexp (mul_self_nonneg (c i))

/-- Exact largest eigenvalue $\lambda_{\max}(D) = \exp(-1)$ of `expDecayDataMatrix (m + 1)`. -/
theorem maxEigenvalue_expDecayDataMatrix (m : ℕ) :
    (isSymm_expDecayDataMatrix (m + 1)).maxEigenvalue = Real.exp (-1) := by
  refine le_antisymm ?_ ?_
  · refine (isSymm_expDecayDataMatrix (m + 1)).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [expDecayDataMatrix_def]
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_nn : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
    have hexp : Real.exp (-((i.1 : ℝ) + 1)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsq : c i * (Real.exp (-((i.1 : ℝ) + 1)) * c i) =
        Real.exp (-((i.1 : ℝ) + 1)) * (c i * c i) := by ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hexp (mul_self_nonneg (c i))
  · let v : Fin (m + 1) → ℝ := Pi.single 0 (1 : ℝ)
    have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (α := ℝ) (by simpa [v] using congrFun h0 0)
    have heig : expDecayDataMatrix (m + 1) *ᵥ v = Real.exp (-1) • v := by
      ext i
      rw [expDecayDataMatrix_def, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = 0
      · subst hi; simp [v]
      · simp [v, Pi.single_eq_of_ne hi]
    exact ((isSymm_expDecayDataMatrix (m + 1)).eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2

/-- Exact Euclidean spectral condition number $\kappa_2(D) = \exp(m)$ of
`expDecayDataMatrix (m + 1)`. -/
theorem spectralCond_expDecayDataMatrix (m : ℕ) :
    (posDef_expDecayDataMatrix (m + 1)).spectralCond = Real.exp (m : ℝ) := by
  have hsym_eq : (posDef_expDecayDataMatrix (m + 1)).isHermitian.isSymm =
      isSymm_expDecayDataMatrix (m + 1) := Subsingleton.elim _ _
  rw [Matrix.PosDef.spectralCond_def, hsym_eq, maxEigenvalue_expDecayDataMatrix,
    minEigenvalue_expDecayDataMatrix, ← Real.exp_sub]
  congr 1
  ring

/-- Exponential ill-conditioning witness: by dimension $n = 15$ ($m = 14$), the spectral condition
number of `expDecayDataMatrix 15` already exceeds $10^6$. -/
theorem ten_pow_six_lt_spectralCond_expDecayDataMatrix_fifteen :
    (10 : ℝ) ^ 6 < (posDef_expDecayDataMatrix 15).spectralCond := by
  rw [spectralCond_expDecayDataMatrix 14]
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (10 : ℝ) ^ 6 < (2.718 : ℝ) ^ 14 := by norm_num
    _ < (Real.exp 1) ^ 14 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    _ = Real.exp ((14 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

/-- Zero-boundary 1D finite-difference Dirichlet Laplacian regularization matrix
$R_n = \mathrm{dirichletLaplacian1D}(n, 1) \in \mathbb{R}^{n \times n}$ with unit grid spacing. -/
noncomputable def dirichletLaplacianRegMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.dirichletLaplacian1D n 1

/-- Definitional unfolding of `dirichletLaplacianRegMatrix`. -/
theorem dirichletLaplacianRegMatrix_def (n : ℕ) :
    dirichletLaplacianRegMatrix n = Matrix.dirichletLaplacian1D n 1 := rfl

/-- Entrywise identification of `dirichletLaplacianRegMatrix n` with `Matrix.poissonTridiag n`. -/
@[simp, grind =]
theorem dirichletLaplacianRegMatrix_apply (n : ℕ) (i j : Fin n) :
    dirichletLaplacianRegMatrix n i j = Matrix.poissonTridiag n i j := by
  simp [dirichletLaplacianRegMatrix_def]

/-- Symmetry of `dirichletLaplacianRegMatrix n` for every $n \in \mathbb{N}$. -/
theorem isSymm_dirichletLaplacianRegMatrix (n : ℕ) :
    (dirichletLaplacianRegMatrix n).IsSymm :=
  Matrix.isSymm_dirichletLaplacian1D n 1

/-- Symmetric positive definiteness of `dirichletLaplacianRegMatrix n` for every
$n \in \mathbb{N}$. -/
theorem posDef_dirichletLaplacianRegMatrix (n : ℕ) :
    (dirichletLaplacianRegMatrix n).PosDef :=
  Matrix.posDef_dirichletLaplacian1D n one_pos.ne'

/-- **Master Intended-Domain Quadratic Inverse-Problem & Strict-Separation Benchmark Witness**:
on `EuclideanSpace ℝ (Fin 2)` with exponentially decaying data matrix
`D = expDecayDataMatrix 2`, 1D Dirichlet Laplacian regularizer `R = dirichletLaplacianRegMatrix 2`,
mild regularization $\alpha = 10^{-3}$, default safeguard $\varepsilon = 10^{-6}$, center
$c = (1, 1)$, initial iterate $x_0 = 0$, and $x_1 = (1, 1)$, the regularized quadratic problem is
strictly convex with SPD terms, satisfies positive secant and modified-secant curvature with exact
regularizer cancellation $z = D p$, satisfies $\varepsilon \le \exp(-2)$, exhibits strict
separation among the proposed scaling factors
($\tau^{\mathrm{Dp}} < \tau^{\mathrm{Du}} < \tau^{\mathrm{Dz}}$ and
$\tau^{\mathrm{Dp}} < \tau^{\mathrm{GM}} < \tau^{\mathrm{Dz}}$), brackets all four scaling
parameters inside $[\exp(-2), \exp(-1)] = [\lambda_{\min}(D), \lambda_{\max}(D)]$, and yields
symmetric positive-definite regularizer-augmented initial Hessians $B_0 = \tau I + A$ for all four
choices. -/
theorem exists_quadraticBenchmark_witness :
    let D : Matrix (Fin 2) (Fin 2) ℝ := expDecayDataMatrix 2
    let R : Matrix (Fin 2) (Fin 2) ℝ := dirichletLaplacianRegMatrix 2
    let α : ℝ := (10 : ℝ)⁻¹ ^ 3
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 6
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let p : EuclideanSpace ℝ (Fin 2) := secantStepVec x₀ x₁
    let y : EuclideanSpace ℝ (Fin 2) := secantGradDiff (quadRegularizedObj D R α c) x₀ x₁
    let A : Matrix (Fin 2) (Fin 2) ℝ := hessianMatrix (quadRegularizer α R c) x₁
    let z : EuclideanSpace ℝ (Fin 2) := modifiedSecantVec A p y
    D.PosDef ∧ R.PosDef ∧ StrictConvexOn ℝ Set.univ (quadRegularizedObj D R α c) ∧
      0 < ⟪p, y⟫_ℝ ∧ 0 < ⟪p, z⟫_ℝ ∧ z = Optimization.euclideanLin D p ∧
      ε ≤ Real.exp (-2) ∧
      (tauDp p z ε < tauDu p z ε ∧ tauDu p z ε < tauDz p z ε ∧
        tauDp p z ε < tauGM p z ε ∧ tauGM p z ε < tauDz p z ε) ∧
      (tauDp p z ε ∈ Set.Icc (Real.exp (-2)) (Real.exp (-1)) ∧
        tauDu p z ε ∈ Set.Icc (Real.exp (-2)) (Real.exp (-1)) ∧
        tauGM p z ε ∈ Set.Icc (Real.exp (-2)) (Real.exp (-1)) ∧
        tauDz p z ε ∈ Set.Icc (Real.exp (-2)) (Real.exp (-1))) ∧
      (regInitHessian (tauDp p z ε) A).PosDef ∧
      (regInitHessian (tauDu p z ε) A).PosDef ∧
      (regInitHessian (tauGM p z ε) A).PosDef ∧
      (regInitHessian (tauDz p z ε) A).PosDef := by
  intro D R α ε c x₀ x₁ p y A z
  have hD : D.PosDef := posDef_expDecayDataMatrix 2
  have hR : R.PosDef := posDef_dirichletLaplacianRegMatrix 2
  have hα : 0 < α := by norm_num [α]
  have hε : 0 < ε := by norm_num [ε]
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [x₀, x₁] at h0
  have hp_eq : p = WithLp.toLp 2 ![1, 1] := by simp [p, secantStepVec_def, x₀, x₁]
  have hp_ne : p ≠ 0 := by dsimp only [p]; rw [secantStepVec_def]; exact sub_ne_zero.mpr hx₀₁.symm
  have hpy : 0 < ⟪p, y⟫_ℝ := inner_secantGradDiff_quadRegularizedObj_pos hD hR hα c hx₀₁
  have hpz : 0 < ⟪p, z⟫_ℝ :=
    inner_modifiedSecantVec_quadRegularizedObj_pos hD hR.isSymm_real α c hx₀₁
  have hz_eq : z = Optimization.euclideanLin D p :=
    modifiedSecantVec_quadRegularizedObj hD.isSymm_real hR.isSymm_real α c x₀ x₁
  have hε_le : ε ≤ Real.exp (-2) := by
    have hexp1_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp2_lt : Real.exp 2 < 10 ^ 6 := by
      nlinarith [Real.exp_pos 1, hexp1_lt, hexp2_eq]
    have hε_inv : ε = ((10 : ℝ) ^ 6)⁻¹ := by norm_num [ε]
    rw [hε_inv, Real.exp_neg]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)).mpr hexp2_lt |>.le
  have hsymD : hD.isHermitian.isSymm = isSymm_expDecayDataMatrix 2 := Subsingleton.elim _ _
  have hminD : hD.isHermitian.isSymm.minEigenvalue = Real.exp (-2) := by
    rw [hsymD, minEigenvalue_expDecayDataMatrix 1]; norm_num
  have hmaxD : hD.isHermitian.isSymm.maxEigenvalue = Real.exp (-1) := by
    rw [hsymD, maxEigenvalue_expDecayDataMatrix 1]
  have hspec :
      tauDp p z ε ∈ Set.Icc (Real.exp (-2)) (Real.exp (-1)) ∧
      tauDu p z ε ∈ Set.Icc (Real.exp (-2)) (Real.exp (-1)) ∧
      tauGM p z ε ∈ Set.Icc (Real.exp (-2)) (Real.exp (-1)) ∧
      tauDz p z ε ∈ Set.Icc (Real.exp (-2)) (Real.exp (-1)) := by
    have hτ : ε ≤ hD.isHermitian.isSymm.minEigenvalue := by rwa [hminD]
    have hall := tauAll_quad_mem_spectrum_of_le hD hp_ne hτ
    simpa only [← hz_eq, hminD, hmaxD] using hall
  have hnc : ⟪p, z⟫_ℝ ^ 2 < ‖p‖ ^ 2 * ‖z‖ ^ 2 := by
    have hz0 : z.ofLp 0 = Real.exp (-1) := by
      rw [hz_eq, hp_eq]
      dsimp only [D]
      rw [expDecayDataMatrix_def, Optimization.euclideanLin_diagonal]
      norm_num
    have hz1 : z.ofLp 1 = Real.exp (-2) := by
      rw [hz_eq, hp_eq]
      dsimp only [D]
      rw [expDecayDataMatrix_def, Optimization.euclideanLin_diagonal]
      norm_num
    have hp2 : ‖p‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hp_eq]; norm_num
    have hz2 : ‖z‖ ^ 2 = Real.exp (-1) ^ 2 + Real.exp (-2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hz0, hz1]
    have hpz_val : ⟪p, z⟫_ℝ = Real.exp (-1) + Real.exp (-2) := by
      rw [Optimization.inner_eq_dotProduct_ofLp, dotProduct, Fin.sum_univ_two, hp_eq, hz0, hz1]
      simp
    have hdiff : ‖p‖ ^ 2 * ‖z‖ ^ 2 - ⟪p, z⟫_ℝ ^ 2 = (Real.exp (-1) - Real.exp (-2)) ^ 2 := by
      rw [hp2, hz2, hpz_val]; ring
    have hne_exp : Real.exp (-1) - Real.exp (-2) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by norm_num)).ne'
    linarith [sq_pos_of_ne_zero hne_exp]
  have hstrict :
      tauDp p z ε < tauDu p z ε ∧ tauDu p z ε < tauDz p z ε ∧
      tauDp p z ε < tauGM p z ε ∧ tauGM p z ε < tauDz p z ε := by
    have hε_dp : ε ≤ tauDpUnconstrained p z := by
      have hdp_ge := (tauDpUnconstrained_quad_mem_spectrum hD hp_ne).1
      rw [← hz_eq, hminD] at hdp_ge
      exact hε_le.trans hdp_ge
    exact tau_strict_chain_of_inner_sq_lt hpz hnc hε_dp
  have hA_psd : A.PosSemidef := by
    have hA_eq : A = α • R := hessianMatrix_quadRegularizer α hR.isSymm_real c x₁
    rw [hA_eq]
    exact (hR.smul hα).posSemidef
  refine ⟨hD, hR, strictConvexOn_quadRegularizedObj hD hR hα c, hpy, hpz, hz_eq, hε_le,
    hstrict, hspec,
    posDef_regInitHessian_of_posSemidef hA_psd (hε.trans_le (le_tauDp p z ε)),
    posDef_regInitHessian_of_posSemidef hA_psd (hε.trans_le (le_tauDu p z ε)),
    posDef_regInitHessian_of_posSemidef hA_psd (hε.trans_le (le_tauGM p z ε)),
    posDef_regInitHessian_of_posSemidef hA_psd (hε.trans_le (le_tauDz p z ε))⟩

end BenchmarkAndWitness

end Papers.arxiv_2103_10010
