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

public import PaperLib.Analysis.Matrix.SpectralStepsize
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.Optimization.FirstOrder.LBFGS
public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.SteepestDescent.Quadratic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Calculus.Gradient

/-!
# Quasi-Newton Foundations and Regularizer-Augmented SPD Hessian Initialization

This module formalizes the quasi-Newton foundations, limited-memory BFGS recursion, Oren–Luenberger
scalar initializations, and regularizer-augmented positive-definite initial Hessian theory for
non-linear inverse problems over genuine Euclidean space `EuclideanSpace ℝ (Fin n)` and
`Matrix (Fin n) (Fin n) ℝ` under standard Lean axioms.

## Main declarations

* **Composite inverse-problem objective and exact Hessian splitting**:
  `Papers.arxiv_2103_10010.compositeObj`, `Papers.arxiv_2103_10010.hessianMatrix`,
  `Papers.arxiv_2103_10010.euclideanLin_hessianMatrix`,
  `Papers.arxiv_2103_10010.isSymm_hessianMatrix`,
  `Papers.arxiv_2103_10010.gradient_compositeObj`,
  `Papers.arxiv_2103_10010.hessianOperator_compositeObj`,
  `Papers.arxiv_2103_10010.hessianMatrix_compositeObj`.
* **Direct and inverse secant equations**:
  `Papers.arxiv_2103_10010.secantStepVec`, `Papers.arxiv_2103_10010.secantGradDiff`,
  `Papers.arxiv_2103_10010.SatisfiesDirectSecant`,
  `Papers.arxiv_2103_10010.SatisfiesInverseSecant`,
  `Papers.arxiv_2103_10010.satisfiesDirectSecant_iff_satisfiesInverseSecant_inv`.
* **Weighted Frobenius norm and variational uniqueness of inverse BFGS**:
  `Papers.arxiv_2103_10010.weightedFrobNormSq`,
  `Papers.arxiv_2103_10010.weightedFrobNormSq_nonneg`,
  `Papers.arxiv_2103_10010.weightedFrobNormSq_eq_zero_iff`,
  `Papers.arxiv_2103_10010.bfgsAlpha`, `Papers.arxiv_2103_10010.bfgsFactorV`,
  `Papers.arxiv_2103_10010.bfgsInvStep`,
  `Papers.arxiv_2103_10010.bfgsInvStep_eq_bfgsInvUpdate`,
  `Papers.arxiv_2103_10010.isSymm_bfgsInvStep`,
  `Papers.arxiv_2103_10010.satisfiesInverseSecant_bfgsInvStep`,
  `Papers.arxiv_2103_10010.posDef_bfgsInvStep`,
  `Papers.arxiv_2103_10010.bfgsInvStep_scale_invariance`,
  `Papers.arxiv_2103_10010.weightedFrobNormSq_sub_eq_add_bfgsInvStep`,
  `Papers.arxiv_2103_10010.isLeast_weightedFrobNormSq_bfgsInvStep`,
  `Papers.arxiv_2103_10010.weightedFrobNormSq_sub_le_iff_eq_bfgsInvStep`.
* **Limited-memory BFGS window recursion and Oren–Luenberger scaling**:
  `Papers.arxiv_2103_10010.lbfgsWindowStart`,
  `Papers.arxiv_2103_10010.lbfgsMatrixRecurrence`,
  `Papers.arxiv_2103_10010.lbfgsMatrixRecurrence_eq_lbfgsInvMatrix`,
  `Papers.arxiv_2103_10010.euclideanLin_lbfgsMatrixRecurrence_ofLp_eq_lbfgsTwoLoop`,
  `Papers.arxiv_2103_10010.isSymm_lbfgsMatrixRecurrence`,
  `Papers.arxiv_2103_10010.posDef_lbfgsMatrixRecurrence`,
  `Papers.arxiv_2103_10010.orenLuenbergerLSy`,
  `Papers.arxiv_2103_10010.orenLuenbergerLSp`,
  `Papers.arxiv_2103_10010.isLeast_norm_smul_sub_orenLuenbergerLSy`,
  `Papers.arxiv_2103_10010.isLeast_norm_smul_sub_inv_orenLuenbergerLSp`,
  `Papers.arxiv_2103_10010.orenLuenbergerLSy_le_orenLuenbergerLSp`.
* **Regularizer-augmented initial Hessian, modified secant equation, and spectral SPD threshold**:
  `Papers.arxiv_2103_10010.regInitHessian`, `Papers.arxiv_2103_10010.modifiedSecantVec`,
  `Papers.arxiv_2103_10010.satisfiesDirectSecant_regInitHessian_iff`,
  `Papers.arxiv_2103_10010.spdThreshold`,
  `Papers.arxiv_2103_10010.rayleigh_regInitHessian_ge`,
  `Papers.arxiv_2103_10010.rayleigh_regInitHessian_le`,
  `Papers.arxiv_2103_10010.posDef_regInitHessian_iff`,
  `Papers.arxiv_2103_10010.posDef_regInitHessian_of_ge_spdThreshold`,
  `Papers.arxiv_2103_10010.rayleigh_regInitHessian_ge_of_ge_spdThreshold`,
  `Papers.arxiv_2103_10010.posDef_regInitHessian_of_posSemidef`,
  `Papers.arxiv_2103_10010.posDef_inv_regInitHessian_of_posSemidef`.

## Source correspondence

Anchored to `01-introduction.tex` and
`02-initmethods.tex`:
* `01-introduction.tex` (`J(x) = D(x) + S(x)`) and ``
  (`∇²J = ∇²D + ∇²S`): `compositeObj`, `hessianMatrix`, `gradient_compositeObj`,
  `hessianOperator_compositeObj`, `hessianMatrix_compositeObj`.
* `` (`B' p = y`, `p = H' y`): `secantStepVec`, `secantGradDiff`,
  `SatisfiesDirectSecant`, `SatisfiesInverseSecant`,
  `satisfiesDirectSecant_iff_satisfiesInverseSecant_inv`.
* `` (weighted Frobenius variational characterization and rank-two inverse
  BFGS update `H_{k+1} = V_kᵀ H_k V_k + α_k p_k p_kᵀ`): `weightedFrobNormSq`, `bfgsAlpha`,
  `bfgsFactorV`, `bfgsInvStep`, `bfgsInvStep_scale_invariance`,
  `weightedFrobNormSq_sub_eq_add_bfgsInvStep`, `isLeast_weightedFrobNormSq_bfgsInvStep`,
  `weightedFrobNormSq_sub_le_iff_eq_bfgsInvStep`.
* `` (window index `k_ℓ = max{1, k - ℓ - 1}` and recursion
  `M_{j+1} = V_jᵀ M_j V_j + α_j p_j p_jᵀ`): `lbfgsWindowStart`, `lbfgsMatrixRecurrence`,
  `lbfgsMatrixRecurrence_eq_lbfgsInvMatrix`,
  `euclideanLin_lbfgsMatrixRecurrence_ofLp_eq_lbfgsTwoLoop`.
* `` (`τ^{LSy} = (yᵀ p) / (yᵀ y)` and `τ^{LSp} = (pᵀ p) / (yᵀ p)`):
  `orenLuenbergerLSy`, `orenLuenbergerLSp`, `isLeast_norm_smul_sub_orenLuenbergerLSy`,
  `isLeast_norm_smul_sub_inv_orenLuenbergerLSp`, `orenLuenbergerLSy_le_orenLuenbergerLSp`.
* `` (`B_0^k = τ_k I + A_k`), ``
  (`y = B_0^k p ⇔ τ_k p - z = 0` with `z = y - A_k p`), and spectral threshold
  `τ_min = ε - μ_min(A_k)`: `regInitHessian`, `modifiedSecantVec`,
  `satisfiesDirectSecant_regInitHessian_iff`, `spdThreshold`, `posDef_regInitHessian_iff`,
  `posDef_regInitHessian_of_ge_spdThreshold`, `posDef_regInitHessian_of_posSemidef`.

## Formalization Notes

None in the quasi-Newton foundations and SPD Hessian initialization equations formalized in this
module.
-/

@[expose] public section

open Filter InnerProductSpace Matrix Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2103_10010

/-! ### 1. Composite Inverse-Problem Objective and Exact Hessian Splitting -/

section CompositeObjective

variable {n : ℕ}

/-- Composite inverse-problem objective $J(x) = D(x) + S(x)$ combining a data-fitting functional
$D : \mathbb{R}^n \to \mathbb{R}$ and a regularizer $S : \mathbb{R}^n \to \mathbb{R}$. -/
def compositeObj (D S : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ D x + S x

/-- Definitional unfolding of `compositeObj`. -/
theorem compositeObj_def (D S : EuclideanSpace ℝ (Fin n) → ℝ) :
    compositeObj D S = fun x ↦ D x + S x := rfl

/-- Pointwise evaluation of `compositeObj`. -/
@[simp, grind =]
theorem compositeObj_apply (D S : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    compositeObj D S x = D x + S x := rfl

/-- Left zero identity for `compositeObj`. -/
@[simp, grind =]
theorem compositeObj_zero_left (S : EuclideanSpace ℝ (Fin n) → ℝ) :
    compositeObj 0 S = S := by
  ext x; simp [compositeObj_apply]

/-- Right zero identity for `compositeObj`. -/
@[simp, grind =]
theorem compositeObj_zero_right (D : EuclideanSpace ℝ (Fin n) → ℝ) :
    compositeObj D 0 = D := by
  ext x; simp [compositeObj_apply]

/-- Matrix representation $\nabla^2 f(x) \in \mathbb{R}^{n \times n}$ of the Hilbert-space Hessian
operator `TauCeti.hessianOperator f x` in the canonical orthonormal basis of
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator f x).toLinearMap

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (TauCeti.hessianOperator f x).toLinearMap :=
  rfl

/-- Entrywise formula for `hessianMatrix` in terms of the second Fréchet derivative along the
standard basis vectors of `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem hessianMatrix_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    hessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin n) ℝ j)
        (EuclideanSpace.basisFun (Fin n) ℝ i) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_hessianOperator_apply f x i j

/-- Action of `hessianMatrix f x` via `Optimization.euclideanLin` recovers
`TauCeti.hessianOperator f x` on every vector `v : EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanLin_hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    Optimization.euclideanLin (hessianMatrix f x) v = TauCeti.hessianOperator f x v := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmul : (hessianMatrix f x).mulVec v.ofLp =
      ⇑(b.repr (TauCeti.hessianOperator f x v)) := by
    have h := LinearMap.toMatrix_mulVec_repr b b (TauCeti.hessianOperator f x).toLinearMap v
    have hrepr : ⇑(b.repr v) = v.ofLp := by
      ext i
      simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    simpa [hessianMatrix_def, hrepr] using h
  ext i
  rw [Optimization.euclideanLin_ofLp, hmul]
  simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

/-- Symmetry of `hessianMatrix f x` whenever `f` is twice continuously differentiable at `x`. -/
theorem isSymm_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) : (hessianMatrix f x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [hessianMatrix_apply, hessianMatrix_apply]
  exact hf.isSymmSndFDerivAt (by norm_num) _ _

/-- Additivity of the gradient for `compositeObj D S` at a point where both `D` and `S` are
differentiable. -/
theorem gradient_compositeObj {D S : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hD : DifferentiableAt ℝ D x) (hS : DifferentiableAt ℝ S x) :
    gradient (compositeObj D S) x = gradient D x + gradient S x :=
  TauCeti.gradient_add hD hS

/-- Exact operator Hessian splitting for `compositeObj D S` whenever `D` and `S` are $C^2$ at
`x`. -/
theorem hessianOperator_compositeObj {D S : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hD : ContDiffAt ℝ 2 D x) (hS : ContDiffAt ℝ 2 S x) :
    TauCeti.hessianOperator (compositeObj D S) x =
      TauCeti.hessianOperator D x + TauCeti.hessianOperator S x := by
  have hevD : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ D y :=
    (hD.eventually (by simp)).mono fun _ hy ↦
      (hy.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hevS : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ S y :=
    (hS.eventually (by simp)).mono fun _ hy ↦
      (hy.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hevGrad : gradient (compositeObj D S) =ᶠ[𝓝 x] gradient D + gradient S :=
    (hevD.and hevS).mono fun y ⟨hyD, hyS⟩ ↦ TauCeti.gradient_add hyD hyS
  have hDiffD : DifferentiableAt ℝ (gradient D) x :=
    (hD.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDiffS : DifferentiableAt ℝ (gradient S) x :=
    (hS.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    hevGrad.fderiv_eq, fderiv_add hDiffD hDiffS]

/-- Exact matrix Hessian splitting $\nabla^2(D + S)(x) = \nabla^2 D(x) + \nabla^2 S(x)$ whenever
`D` and `S` are $C^2$ at `x`. -/
theorem hessianMatrix_compositeObj {D S : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hD : ContDiffAt ℝ 2 D x) (hS : ContDiffAt ℝ 2 S x) :
    hessianMatrix (compositeObj D S) x = hessianMatrix D x + hessianMatrix S x := by
  rw [hessianMatrix_def, hessianMatrix_def, hessianMatrix_def, hessianOperator_compositeObj hD hS,
    ContinuousLinearMap.toLinearMap_add, map_add]

end CompositeObjective

/-! ### 2. Secant Equations -/

section SecantEquations

variable {n : ℕ}

/-- Secant step displacement vector $p = x' - x \in \mathbb{R}^n$. -/
def secantStepVec (x x' : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x' - x

/-- Definitional unfolding of `secantStepVec`. -/
theorem secantStepVec_def (x x' : EuclideanSpace ℝ (Fin n)) :
    secantStepVec x x' = x' - x := rfl

/-- Coordinate/norm simplification for `secantStepVec x x`. -/
@[simp, grind =]
theorem secantStepVec_self (x : EuclideanSpace ℝ (Fin n)) : secantStepVec x x = 0 :=
  sub_self x

/-- Secant gradient difference vector $y = \nabla J(x') - \nabla J(x) \in \mathbb{R}^n$. -/
noncomputable def secantGradDiff (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient J x' - gradient J x

/-- Definitional unfolding of `secantGradDiff`. -/
theorem secantGradDiff_def (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    secantGradDiff J x x' = gradient J x' - gradient J x := rfl

/-- Vanishing of `secantGradDiff` at identical iterates. -/
@[simp, grind =]
theorem secantGradDiff_self (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : secantGradDiff J x x = 0 :=
  sub_self _

/-- Direct quasi-Newton secant equation $B p = y$ on `EuclideanSpace ℝ (Fin n)`. -/
def SatisfiesDirectSecant (B : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) : Prop :=
  Optimization.euclideanLin B p = y

/-- Definitional unfolding of `SatisfiesDirectSecant`. -/
theorem SatisfiesDirectSecant_def (B : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) :
    SatisfiesDirectSecant B p y = (Optimization.euclideanLin B p = y) := rfl

/-- Equivalence characterization of `SatisfiesDirectSecant`. -/
@[simp, grind =]
theorem satisfiesDirectSecant_iff (B : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) :
    SatisfiesDirectSecant B p y ↔ Optimization.euclideanLin B p = y := Iff.rfl

/-- Coordinatewise `mulVec` characterization of `SatisfiesDirectSecant`. -/
theorem satisfiesDirectSecant_iff_mulVec (B : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) :
    SatisfiesDirectSecant B p y ↔ B *ᵥ p.ofLp = y.ofLp := by
  rw [satisfiesDirectSecant_iff, ← WithLp.ofLp_injective 2 |>.eq_iff,
    Optimization.euclideanLin_ofLp]

/-- Inverse quasi-Newton secant equation $H y = p$ on `EuclideanSpace ℝ (Fin n)`. -/
def SatisfiesInverseSecant (H : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) : Prop :=
  Optimization.euclideanLin H y = p

/-- Definitional unfolding of `SatisfiesInverseSecant`. -/
theorem SatisfiesInverseSecant_def (H : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) :
    SatisfiesInverseSecant H p y = (Optimization.euclideanLin H y = p) := rfl

/-- Equivalence characterization of `SatisfiesInverseSecant`. -/
@[simp, grind =]
theorem satisfiesInverseSecant_iff (H : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) :
    SatisfiesInverseSecant H p y ↔ Optimization.euclideanLin H y = p := Iff.rfl

/-- Coordinatewise `mulVec` characterization of `SatisfiesInverseSecant`. -/
theorem satisfiesInverseSecant_iff_mulVec (H : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) :
    SatisfiesInverseSecant H p y ↔ H *ᵥ y.ofLp = p.ofLp := by
  rw [satisfiesInverseSecant_iff, ← WithLp.ofLp_injective 2 |>.eq_iff,
    Optimization.euclideanLin_ofLp]

/-- For a positive-definite Hessian matrix $B$, the direct secant equation $B p = y$ holds if and
only if its inverse $B^{-1}$ satisfies the inverse secant equation $B^{-1} y = p$. -/
theorem satisfiesDirectSecant_iff_satisfiesInverseSecant_inv {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (p y : EuclideanSpace ℝ (Fin n)) :
    SatisfiesDirectSecant B p y ↔ SatisfiesInverseSecant B⁻¹ p y := by
  rw [satisfiesDirectSecant_iff, satisfiesInverseSecant_iff]
  constructor
  · intro h
    rw [← h, Optimization.euclideanLin_inv_euclideanLin_of_posDef hB]
  · intro h
    rw [← h, Optimization.euclideanLin_euclideanLin_inv_of_posDef hB]

end SecantEquations

/-! ### 3. Weighted Frobenius Norm and Variational Uniqueness of Inverse BFGS -/

section WeightedFrobeniusAndBFGS

variable {n : ℕ}

/-- Squared $W$-weighted Frobenius norm $|A|_F^2 = \mathrm{trace}(W A W A^\top)$ of a matrix
$A \in \mathbb{R}^{n \times n}$ with respect to a weight matrix $W \in \mathbb{R}^{n \times n}$. -/
def weightedFrobNormSq (W A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (W * A * W * Aᵀ).trace

/-- Definitional unfolding of `weightedFrobNormSq`. -/
theorem weightedFrobNormSq_def (W A : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobNormSq W A = (W * A * W * Aᵀ).trace := rfl

/-- The squared weighted Frobenius norm of the zero matrix is zero. -/
@[simp, grind =]
theorem weightedFrobNormSq_zero (W : Matrix (Fin n) (Fin n) ℝ) :
    weightedFrobNormSq W 0 = 0 := by
  simp [weightedFrobNormSq_def]

/-- Spectral coordinate expansion of `weightedFrobNormSq W A` in the orthonormal eigenbasis of a
positive-definite weight matrix `W`. -/
private lemma weightedFrobNormSq_eq_sum_eigenvalues {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (A : Matrix (Fin n) (Fin n) ℝ) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hW.isHermitian.eigenvectorUnitary : Matrix _ _ ℝ)
    let C : Matrix (Fin n) (Fin n) ℝ := Uᵀ * A * U
    let μ : Fin n → ℝ := hW.isHermitian.eigenvalues
    weightedFrobNormSq W A = ∑ i : Fin n, ∑ j : Fin n, μ i * μ j * (C i j) ^ 2 := by
  intro U C μ
  have hU_star : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hW.isHermitian.eigenvectorUnitary
    rwa [hU_star] at h
  have hU_orth' : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hW.isHermitian.eigenvectorUnitary
    rwa [Unitary.coe_star, hU_star] at h
  have hW_diag : W = U * Matrix.diagonal μ * Uᵀ := by
    have hspec := hW.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hspec
    change W = U * Matrix.diagonal (RCLike.ofReal ∘ μ) * star U at hspec
    rw [hU_star] at hspec
    simpa [μ, Matrix.mul_assoc] using hspec
  have hUAU : U * C * Uᵀ = A := by
    calc U * (Uᵀ * A * U) * Uᵀ
        = (U * Uᵀ) * A * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU_orth', Matrix.one_mul, Matrix.mul_one]
  have hCT : Cᵀ = Uᵀ * Aᵀ * U := by
    simp [C, Matrix.transpose_mul, Matrix.mul_assoc]
  have hprod : W * A * W * Aᵀ =
      U * (Matrix.diagonal μ * C * Matrix.diagonal μ * Cᵀ) * Uᵀ := by
    calc W * A * W * Aᵀ
        = (U * Matrix.diagonal μ * Uᵀ) * (U * C * Uᵀ) *
            (U * Matrix.diagonal μ * Uᵀ) * (U * Cᵀ * Uᵀ) := by
          rw [← hW_diag, hUAU]
          have hUAUT : U * Cᵀ * Uᵀ = Aᵀ := by
            rw [hCT]
            calc U * (Uᵀ * Aᵀ * U) * Uᵀ = (U * Uᵀ) * Aᵀ * (U * Uᵀ) := by
                  simp only [Matrix.mul_assoc]
              _ = Aᵀ := by rw [hU_orth', Matrix.one_mul, Matrix.mul_one]
          rw [hUAUT]
      _ = U * (Matrix.diagonal μ * (Uᵀ * U) * C * (Uᵀ * U) *
            Matrix.diagonal μ * (Uᵀ * U) * Cᵀ) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal μ * C * Matrix.diagonal μ * Cᵀ) * Uᵀ := by
          rw [hU_orth, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
  rw [weightedFrobNormSq_def, hprod, Matrix.trace_mul_cycle, hU_orth, Matrix.one_mul, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  ring

/-- Nonnegativity of the squared $W$-weighted Frobenius norm for every matrix $A$ when $W$ is
symmetric positive definite. -/
theorem weightedFrobNormSq_nonneg {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ weightedFrobNormSq W A := by
  rw [weightedFrobNormSq_eq_sum_eigenvalues hW A]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg (hW.eigenvalues_pos i).le (hW.eigenvalues_pos j).le) (sq_nonneg _)

/-- Positive-definiteness of the squared $W$-weighted Frobenius norm: for symmetric positive
definite $W$, `weightedFrobNormSq W A = 0` holds if and only if $A = 0$. -/
theorem weightedFrobNormSq_eq_zero_iff {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef)
    {A : Matrix (Fin n) (Fin n) ℝ} : weightedFrobNormSq W A = 0 ↔ A = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hA ↦ by simp [hA]⟩
  have hexp := weightedFrobNormSq_eq_sum_eigenvalues hW A
  rw [h0] at hexp
  set U : Matrix (Fin n) (Fin n) ℝ :=
    (hW.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set C : Matrix (Fin n) (Fin n) ℝ := Uᵀ * A * U
  set μ : Fin n → ℝ := hW.isHermitian.eigenvalues
  change 0 = ∑ i : Fin n, ∑ j : Fin n, μ i * μ j * (C i j) ^ 2 at hexp
  have hterm_nn : ∀ i j : Fin n, 0 ≤ μ i * μ j * (C i j) ^ 2 := fun i j ↦
    mul_nonneg (mul_nonneg (hW.eigenvalues_pos i).le (hW.eigenvalues_pos j).le) (sq_nonneg _)
  have hsum1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nn i j).mp hexp.symm
  have hC0 : C = 0 := by
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn i k).mp
      (hsum1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hμpos : 0 < μ i * μ j := mul_pos (hW.eigenvalues_pos i) (hW.eigenvalues_pos j)
    have hsq0 : (C i j) ^ 2 = 0 := (mul_eq_zero.mp hij).resolve_left hμpos.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hU_star : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU_orth' : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hW.isHermitian.eigenvectorUnitary
    rwa [Unitary.coe_star, hU_star] at h
  calc A = (U * Uᵀ) * A * (U * Uᵀ) := by rw [hU_orth', Matrix.one_mul, Matrix.mul_one]
    _ = U * C * Uᵀ := by simp only [C, Matrix.mul_assoc]
    _ = 0 := by simp [hC0]

/-- Reciprocal curvature scalar $\alpha = (y^\top p)^{-1} = \langle y, p \rangle^{-1}$. -/
noncomputable def bfgsAlpha (p y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (⟪y, p⟫_ℝ)⁻¹

/-- Definitional unfolding of `bfgsAlpha`. -/
theorem bfgsAlpha_def (p y : EuclideanSpace ℝ (Fin n)) :
    bfgsAlpha p y = (⟪y, p⟫_ℝ)⁻¹ := rfl

/-- Rank-one projection factor $V = I - \alpha y p^\top$ appearing in the inverse BFGS update
$H_{k+1} = V^\top H_k V + \alpha p p^\top$. -/
noncomputable def bfgsFactorV (p y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 - bfgsAlpha p y • Matrix.vecMulVec y.ofLp p.ofLp

/-- Definitional unfolding of `bfgsFactorV`. -/
theorem bfgsFactorV_def (p y : EuclideanSpace ℝ (Fin n)) :
    bfgsFactorV p y = 1 - bfgsAlpha p y • Matrix.vecMulVec y.ofLp p.ofLp := rfl

/-- Transpose of `bfgsFactorV p y`: $(I - \alpha y p^\top)^\top = I - \alpha p y^\top$. -/
theorem transpose_bfgsFactorV (p y : EuclideanSpace ℝ (Fin n)) :
    (bfgsFactorV p y)ᵀ = 1 - bfgsAlpha p y • Matrix.vecMulVec p.ofLp y.ofLp := by
  simp [bfgsFactorV_def, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- Single inverse BFGS update step $H_+ = V^\top H V + \alpha p p^\top$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def bfgsInvStep (H : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (bfgsFactorV p y)ᵀ * H * bfgsFactorV p y + bfgsAlpha p y • Matrix.vecMulVec p.ofLp p.ofLp

/-- Definitional unfolding of `bfgsInvStep`. -/
theorem bfgsInvStep_def (H : Matrix (Fin n) (Fin n) ℝ) (p y : EuclideanSpace ℝ (Fin n)) :
    bfgsInvStep H p y =
      (bfgsFactorV p y)ᵀ * H * bfgsFactorV p y +
        bfgsAlpha p y • Matrix.vecMulVec p.ofLp p.ofLp := rfl

/-- Exact agreement between `bfgsInvStep` and `Optimization.bfgsInvUpdate` from Layer 3. -/
theorem bfgsInvStep_eq_bfgsInvUpdate (H : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) :
    bfgsInvStep H p y = Optimization.bfgsInvUpdate H p.ofLp y.ofLp := by
  have hα : bfgsAlpha p y = 1 / (y.ofLp ⬝ᵥ p.ofLp) := by
    rw [bfgsAlpha_def, Optimization.inner_eq_dotProduct_ofLp, one_div]
  rw [bfgsInvStep_def, transpose_bfgsFactorV, bfgsFactorV_def, Optimization.bfgsInvUpdate_def, hα]

/-- Symmetry preservation of `bfgsInvStep`: if $H$ is symmetric, so is `bfgsInvStep H p y`. -/
theorem isSymm_bfgsInvStep {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (p y : EuclideanSpace ℝ (Fin n)) : (bfgsInvStep H p y).IsSymm := by
  rw [bfgsInvStep_eq_bfgsInvUpdate]
  exact Optimization.isSymm_bfgsInvUpdate hH p.ofLp y.ofLp

/-- Inverse secant property of `bfgsInvStep`: whenever $\langle y, p \rangle \ne 0$, the updated
matrix satisfies `SatisfiesInverseSecant (bfgsInvStep H p y) p y`. -/
theorem satisfiesInverseSecant_bfgsInvStep (H : Matrix (Fin n) (Fin n) ℝ)
    {p y : EuclideanSpace ℝ (Fin n)} (hyp : ⟪y, p⟫_ℝ ≠ 0) :
    SatisfiesInverseSecant (bfgsInvStep H p y) p y := by
  rw [satisfiesInverseSecant_iff_mulVec, bfgsInvStep_eq_bfgsInvUpdate]
  apply Optimization.bfgsInvUpdate_mulVec
  rwa [← Optimization.inner_eq_dotProduct_ofLp]

/-- Hereditary positive definiteness of `bfgsInvStep`: if $H$ is SPD and $\langle y, p \rangle > 0$,
then `bfgsInvStep H p y` is SPD. -/
theorem posDef_bfgsInvStep {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    {p y : EuclideanSpace ℝ (Fin n)} (hyp : 0 < ⟪y, p⟫_ℝ) :
    (bfgsInvStep H p y).PosDef := by
  rw [bfgsInvStep_eq_bfgsInvUpdate]
  apply Optimization.posDef_bfgsInvUpdate hH
  rwa [← Optimization.inner_eq_dotProduct_ofLp]

/-- Scale invariance of the inverse BFGS update under rescaling of the objective ($J \mapsto c J$,
$y \mapsto c y$, $H \mapsto c^{-1} H$) for any nonzero scalar $c \ne 0$. -/
theorem bfgsInvStep_scale_invariance (H : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0) :
    bfgsInvStep (c⁻¹ • H) p (c • y) = c⁻¹ • bfgsInvStep H p y := by
  have hα : bfgsAlpha p (c • y) = c⁻¹ * bfgsAlpha p y := by
    rw [bfgsAlpha_def, bfgsAlpha_def, real_inner_smul_left, mul_inv]
  have hscalar : (c⁻¹ * bfgsAlpha p y) * c = bfgsAlpha p y := by
    calc (c⁻¹ * bfgsAlpha p y) * c = bfgsAlpha p y * (c⁻¹ * c) := by ring
      _ = bfgsAlpha p y := by rw [inv_mul_cancel₀ hc, mul_one]
  have hV : bfgsFactorV p (c • y) = bfgsFactorV p y := by
    rw [bfgsFactorV_def, bfgsFactorV_def, hα, WithLp.ofLp_smul, Matrix.smul_vecMulVec,
      smul_smul, mul_comm (c⁻¹ * bfgsAlpha p y) c]
    rw [mul_comm c (c⁻¹ * bfgsAlpha p y), hscalar]
  rw [bfgsInvStep_def, bfgsInvStep_def, hV, hα, Matrix.mul_smul, Matrix.smul_mul, smul_add,
    smul_smul]

/-- Orthogonality of the inverse BFGS step $E = H_+ - H$ and any symmetric secant-difference
perturbation $\Delta$ ($\Delta^\top = \Delta$, $\Delta y = 0$) in the $W$-weighted Frobenius inner
product when $W$ is symmetric and satisfies $W p = y$. -/
private lemma trace_weighted_bfgsInvStep_sub_mul_eq_zero {H W Δ : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hW : W.IsSymm) (hΔ : Δ.IsSymm) {p y : EuclideanSpace ℝ (Fin n)}
    (hWsec : SatisfiesDirectSecant W p y) (hΔy : Δ *ᵥ y.ofLp = 0) :
    (W * (bfgsInvStep H p y - H) * W * Δᵀ).trace = 0 := by
  have hWp : W *ᵥ p.ofLp = y.ofLp := (satisfiesDirectSecant_iff_mulVec W p y).mp hWsec
  have hpW : p.ofLp ᵥ* W = y.ofLp := by rw [← Matrix.mulVec_transpose, hW.eq, hWp]
  have hyH : y.ofLp ᵥ* H = H *ᵥ y.ofLp := by rw [← Matrix.mulVec_transpose, hH.eq]
  have hyΔ : y.ofLp ᵥ* Δ = 0 := by rw [← Matrix.mulVec_transpose, hΔ.eq, hΔy]
  set α : ℝ := 1 / (y.ofLp ⬝ᵥ p.ofLp)
  set γ : ℝ := α * (1 + α * (y.ofLp ⬝ᵥ (H *ᵥ y.ofLp)))
  have hE : bfgsInvStep H p y - H =
      -(α • Matrix.vecMulVec p.ofLp (H *ᵥ y.ofLp)) -
        α • Matrix.vecMulVec (H *ᵥ y.ofLp) p.ofLp +
        γ • Matrix.vecMulVec p.ofLp p.ofLp := by
    rw [bfgsInvStep_eq_bfgsInvUpdate, Optimization.bfgsInvUpdate_eq_add_rankTwo, hyH]
    ext i j
    simp only [α, γ, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have hrank1_left : ∀ v : Fin n → ℝ,
      (W * Matrix.vecMulVec p.ofLp v * W * Δ).trace = 0 := by
    intro v
    have h1 : W * Matrix.vecMulVec p.ofLp v * W * Δ =
        Matrix.vecMulVec y.ofLp ((v ᵥ* W) ᵥ* Δ) := by
      rw [Matrix.mul_vecMulVec, hWp, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul]
    rw [h1, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, hΔy,
      dotProduct_zero]
  have hrank1_right : ∀ u : Fin n → ℝ,
      (W * Matrix.vecMulVec u p.ofLp * W * Δ).trace = 0 := by
    intro u
    have h1 : W * Matrix.vecMulVec u p.ofLp * W * Δ =
        Matrix.vecMulVec (W *ᵥ u) (y.ofLp ᵥ* Δ) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hpW, Matrix.vecMulVec_mul]
    rw [h1, hyΔ, Matrix.trace_vecMulVec, dotProduct_zero]
  rw [hΔ.eq, hE]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_neg, Matrix.trace_smul, hrank1_left, hrank1_right, smul_zero, neg_zero, sub_zero,
    add_zero]

/-- **Exact Pythagorean Decomposition for Inverse BFGS**: when $H$ is symmetric, $W$ is SPD with
$W p = y$ ($p \ne 0$), and $M$ is any symmetric matrix satisfying the inverse secant equation
$M y = p$, the squared $W$-weighted Frobenius distance decomposes orthogonally as
$|M - H|_F^2 = |M - H_+|_F^2 + |H_+ - H|_F^2$ where $H_+ = \mathrm{bfgsInvStep}(H, p, y)$. -/
theorem weightedFrobNormSq_sub_eq_add_bfgsInvStep {H W M : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hW : W.PosDef) {p y : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0)
    (hWsec : SatisfiesDirectSecant W p y) (hMsym : M.IsSymm)
    (hMsec : SatisfiesInverseSecant M p y) :
    weightedFrobNormSq W (M - H) =
      weightedFrobNormSq W (M - bfgsInvStep H p y) +
        weightedFrobNormSq W (bfgsInvStep H p y - H) := by
  have hyp_pos : 0 < ⟪y, p⟫_ℝ := by
    rw [← (satisfiesDirectSecant_iff W p y).mp hWsec, real_inner_comm]
    exact Optimization.inner_euclideanLin_pos_of_posDef hW hp
  set Hplus := bfgsInvStep H p y
  set Δ := M - Hplus
  set E := Hplus - H
  have hHplus_sym : Hplus.IsSymm := isSymm_bfgsInvStep hH p y
  have hΔ_sym : Δ.IsSymm := hMsym.sub hHplus_sym
  have hHplus_sec : SatisfiesInverseSecant Hplus p y :=
    satisfiesInverseSecant_bfgsInvStep H hyp_pos.ne'
  have hΔy : Δ *ᵥ y.ofLp = 0 := by
    rw [Matrix.sub_mulVec, (satisfiesInverseSecant_iff_mulVec M p y).mp hMsec,
      (satisfiesInverseSecant_iff_mulVec Hplus p y).mp hHplus_sec, sub_self]
  have hcross1 : (W * E * W * Δᵀ).trace = 0 :=
    trace_weighted_bfgsInvStep_sub_mul_eq_zero hH hW.isSymm_real hΔ_sym hWsec hΔy
  have hcross2 : (W * Δ * W * Eᵀ).trace = 0 := by
    have htr : (W * Δ * W * Eᵀ)ᵀ = (E * W * Δᵀ) * W := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW.isSymm_real.eq,
        Matrix.mul_assoc]
    have hcyc : ((E * W * Δᵀ) * W).trace = (W * E * W * Δᵀ).trace := by
      rw [Matrix.trace_mul_comm (E * W * Δᵀ) W]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.trace_transpose, htr, hcyc, hcross1]
  have hsplit : M - H = Δ + E := by simp [Δ, E]
  rw [hsplit, weightedFrobNormSq_def, weightedFrobNormSq_def, weightedFrobNormSq_def,
    Matrix.transpose_add]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, hcross1, hcross2, add_zero, zero_add]

/-- **Variational Optimality of Inverse BFGS**: for symmetric $H$, SPD weight matrix $W$ satisfying
$W p = y$ with $p \ne 0$, `bfgsInvStep H p y` achieves the minimum squared $W$-weighted Frobenius
distance $|M - H|_F^2$ over all symmetric matrices $M$ satisfying $M y = p$. -/
theorem isLeast_weightedFrobNormSq_bfgsInvStep (H W : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsSymm) (hW : W.PosDef) {p y : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0)
    (hWsec : SatisfiesDirectSecant W p y) :
    IsLeast
      ((fun M ↦ weightedFrobNormSq W (M - H)) ''
        {M : Matrix (Fin n) (Fin n) ℝ | M.IsSymm ∧ SatisfiesInverseSecant M p y})
      (weightedFrobNormSq W (bfgsInvStep H p y - H)) := by
  have hyp_pos : 0 < ⟪y, p⟫_ℝ := by
    rw [← (satisfiesDirectSecant_iff W p y).mp hWsec, real_inner_comm]
    exact Optimization.inner_euclideanLin_pos_of_posDef hW hp
  refine ⟨⟨bfgsInvStep H p y,
    ⟨isSymm_bfgsInvStep hH p y, satisfiesInverseSecant_bfgsInvStep H hyp_pos.ne'⟩, rfl⟩, ?_⟩
  rintro _ ⟨M, ⟨hMsym, hMsec⟩, rfl⟩
  dsimp only
  rw [weightedFrobNormSq_sub_eq_add_bfgsInvStep hH hW hp hWsec hMsym hMsec]
  linarith [weightedFrobNormSq_nonneg hW (M - bfgsInvStep H p y)]

/-- **Variational Uniqueness of Inverse BFGS**: among all symmetric matrices $M$ satisfying the
inverse secant equation $M y = p$, the weighted Frobenius distance satisfies
$|M - H|_F^2 \le |H_+ - H|_F^2$ if and only if $M = \mathrm{bfgsInvStep}(H, p, y)$. -/
theorem weightedFrobNormSq_sub_le_iff_eq_bfgsInvStep {H W M : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hW : W.PosDef) {p y : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0)
    (hWsec : SatisfiesDirectSecant W p y) (hMsym : M.IsSymm)
    (hMsec : SatisfiesInverseSecant M p y) :
    weightedFrobNormSq W (M - H) ≤ weightedFrobNormSq W (bfgsInvStep H p y - H) ↔
      M = bfgsInvStep H p y := by
  refine ⟨fun hle ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  rw [weightedFrobNormSq_sub_eq_add_bfgsInvStep hH hW hp hWsec hMsym hMsec] at hle
  have hnn := weightedFrobNormSq_nonneg hW (M - bfgsInvStep H p y)
  have hzero : weightedFrobNormSq W (M - bfgsInvStep H p y) = 0 := by linarith
  exact sub_eq_zero.mp ((weightedFrobNormSq_eq_zero_iff hW).mp hzero)

end WeightedFrobeniusAndBFGS

/-! ### 4. Limited-Memory BFGS Window Recursion and Oren–Luenberger Scaling -/

section LBFGSAndOrenLuenberger

variable {n : ℕ}

/-- Starting index $k_\ell = \max\{1, k - \ell - 1\}$ of the bounded-memory curvature window in
limited-memory BFGS. -/
def lbfgsWindowStart (k ℓ : ℕ) : ℕ :=
  max 1 (k - ℓ - 1)

/-- Definitional unfolding of `lbfgsWindowStart`. -/
theorem lbfgsWindowStart_def (k ℓ : ℕ) :
    lbfgsWindowStart k ℓ = max 1 (k - ℓ - 1) := rfl

/-- `lbfgsWindowStart k ℓ` is always at least `1`. -/
@[simp]
theorem one_le_lbfgsWindowStart (k ℓ : ℕ) : 1 ≤ lbfgsWindowStart k ℓ :=
  le_max_left 1 (k - ℓ - 1)

/-- Explicit chronological matrix recursion $M_{j+1} = V_j^\top M_j V_j + \alpha_j p_j p_j^\top$
folding `bfgsInvStep` from oldest curvature pair to newest curvature pair starting at $M_0$. -/
noncomputable def lbfgsMatrixRecurrence (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  pairs.foldl (fun M py ↦ bfgsInvStep M py.1 py.2) M₀

/-- Definitional unfolding of `lbfgsMatrixRecurrence`. -/
theorem lbfgsMatrixRecurrence_def (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    lbfgsMatrixRecurrence M₀ pairs =
      pairs.foldl (fun M py ↦ bfgsInvStep M py.1 py.2) M₀ := rfl

/-- Base case of `lbfgsMatrixRecurrence` on an empty curvature history. -/
@[simp, grind =]
theorem lbfgsMatrixRecurrence_nil (M₀ : Matrix (Fin n) (Fin n) ℝ) :
    lbfgsMatrixRecurrence M₀ [] = M₀ := rfl

/-- Step rule of `lbfgsMatrixRecurrence` when prepending an oldest pair `py`. -/
@[simp, grind =]
theorem lbfgsMatrixRecurrence_cons (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (py : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (tail : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    lbfgsMatrixRecurrence M₀ (py :: tail) =
      lbfgsMatrixRecurrence (bfgsInvStep M₀ py.1 py.2) tail := rfl

/-- Chronological newest-pair step rule of `lbfgsMatrixRecurrence` when appending `py` at the end:
$M_{k+1} = V_k^\top M_k V_k + \alpha_k p_k p_k^\top$. -/
@[simp, grind =]
theorem lbfgsMatrixRecurrence_concat (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (py : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    lbfgsMatrixRecurrence M₀ (pairs ++ [py]) =
      bfgsInvStep (lbfgsMatrixRecurrence M₀ pairs) py.1 py.2 := by
  simp [lbfgsMatrixRecurrence_def]

/-- Exact bridge between chronological `lbfgsMatrixRecurrence` and newest-first
`Optimization.lbfgsInvMatrix` from Layer 3. -/
theorem lbfgsMatrixRecurrence_eq_lbfgsInvMatrix (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    lbfgsMatrixRecurrence M₀ pairs =
      Optimization.lbfgsInvMatrix M₀
        (pairs.reverse.map fun py ↦ (py.1.ofLp, py.2.ofLp)) := by
  induction pairs using List.reverseRecOn with
  | nil => simp
  | append_singleton init py ih =>
    rw [lbfgsMatrixRecurrence_concat, ih, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, Optimization.lbfgsInvMatrix_cons,
      bfgsInvStep_eq_bfgsInvUpdate]

/-- Exact equivalence between the Euclidean matrix action of `lbfgsMatrixRecurrence` and Nocedal's
matrix-free two-loop recursion `Optimization.lbfgsTwoLoop`. -/
theorem euclideanLin_lbfgsMatrixRecurrence_ofLp_eq_lbfgsTwoLoop (M₀ : Matrix (Fin n) (Fin n) ℝ)
    (pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) :
    (Optimization.euclideanLin (lbfgsMatrixRecurrence M₀ pairs) q).ofLp =
      Optimization.lbfgsTwoLoop M₀
        (pairs.reverse.map fun py ↦ (py.1.ofLp, py.2.ofLp)) q.ofLp := by
  rw [Optimization.euclideanLin_ofLp, lbfgsMatrixRecurrence_eq_lbfgsInvMatrix,
    Optimization.lbfgsTwoLoop_eq_lbfgsInvMatrix_mulVec]

/-- Symmetry preservation of `lbfgsMatrixRecurrence`. -/
theorem isSymm_lbfgsMatrixRecurrence {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.IsSymm)
    (pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (lbfgsMatrixRecurrence M₀ pairs).IsSymm := by
  rw [lbfgsMatrixRecurrence_eq_lbfgsInvMatrix]
  exact Optimization.isSymm_lbfgsInvMatrix hM₀ _

/-- Hereditary positive definiteness of `lbfgsMatrixRecurrence` whenever $M_0$ is SPD and every
stored curvature pair satisfies $\langle y_j, p_j \rangle > 0$. -/
theorem posDef_lbfgsMatrixRecurrence {M₀ : Matrix (Fin n) (Fin n) ℝ} (hM₀ : M₀.PosDef)
    {pairs : List (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hcurv : ∀ py ∈ pairs, 0 < ⟪py.2, py.1⟫_ℝ) :
    (lbfgsMatrixRecurrence M₀ pairs).PosDef := by
  rw [lbfgsMatrixRecurrence_eq_lbfgsInvMatrix]
  refine Optimization.posDef_lbfgsInvMatrix hM₀ ?_
  intro uv huv
  rcases List.mem_map.mp huv with ⟨py, hpy_rev, rfl⟩
  have hpy : py ∈ pairs := List.mem_reverse.mp hpy_rev
  simpa [Optimization.inner_eq_dotProduct_ofLp] using hcurv py hpy

/-- Oren–Luenberger inverse-Hessian scaling factor
$\tau^{\mathrm{LSy}}(p, y) = (y^\top p) / (y^\top y) =
\langle y, p \rangle / \langle y, y \rangle$. -/
noncomputable def orenLuenbergerLSy (p y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪y, p⟫_ℝ / ⟪y, y⟫_ℝ

/-- Definitional unfolding of `orenLuenbergerLSy`. -/
theorem orenLuenbergerLSy_def (p y : EuclideanSpace ℝ (Fin n)) :
    orenLuenbergerLSy p y = ⟪y, p⟫_ℝ / ⟪y, y⟫_ℝ := rfl

/-- Zero-step evaluation of `orenLuenbergerLSy`. -/
@[simp, grind =]
theorem orenLuenbergerLSy_zero_left (y : EuclideanSpace ℝ (Fin n)) :
    orenLuenbergerLSy 0 y = 0 := by
  simp [orenLuenbergerLSy_def]

/-- Bridge identifying `orenLuenbergerLSy p y` with the second Barzilai–Borwein step size
`InnerProductSpace.bb2Stepsize p y`. -/
theorem orenLuenbergerLSy_eq_bb2Stepsize (p y : EuclideanSpace ℝ (Fin n)) :
    orenLuenbergerLSy p y = InnerProductSpace.bb2Stepsize p y := by
  rw [orenLuenbergerLSy_def, InnerProductSpace.bb2Stepsize_def, real_inner_comm]

/-- Oren–Luenberger direct-secant scaling factor
$\tau^{\mathrm{LSp}}(p, y) = (p^\top p) / (y^\top p) =
\langle p, p \rangle / \langle y, p \rangle$. -/
noncomputable def orenLuenbergerLSp (p y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪p, p⟫_ℝ / ⟪y, p⟫_ℝ

/-- Definitional unfolding of `orenLuenbergerLSp`. -/
theorem orenLuenbergerLSp_def (p y : EuclideanSpace ℝ (Fin n)) :
    orenLuenbergerLSp p y = ⟪p, p⟫_ℝ / ⟪y, p⟫_ℝ := rfl

/-- Zero-step evaluation of `orenLuenbergerLSp`. -/
@[simp, grind =]
theorem orenLuenbergerLSp_zero_left (y : EuclideanSpace ℝ (Fin n)) :
    orenLuenbergerLSp 0 y = 0 := by
  simp [orenLuenbergerLSp_def]

/-- Bridge identifying `orenLuenbergerLSp p y` with the first Barzilai–Borwein step size
`InnerProductSpace.bb1Stepsize p y`. -/
theorem orenLuenbergerLSp_eq_bb1Stepsize (p y : EuclideanSpace ℝ (Fin n)) :
    orenLuenbergerLSp p y = InnerProductSpace.bb1Stepsize p y := by
  rw [orenLuenbergerLSp_def, InnerProductSpace.bb1Stepsize_def, real_inner_comm p y]

/-- Exact unconstrained ordinary least-squares identity for $\|\xi u - v\|^2$ around
$\xi_* = \langle u, v \rangle / \langle u, u \rangle$ for $u \ne 0$. -/
private lemma norm_smul_sub_sq_decomp {u v : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (ξ : ℝ) :
    let ξ₀ := ⟪u, v⟫_ℝ / ⟪u, u⟫_ℝ
    ‖ξ • u - v‖ ^ 2 = ‖ξ₀ • u - v‖ ^ 2 + (ξ - ξ₀) ^ 2 * ‖u‖ ^ 2 := by
  intro ξ₀
  have huu : ⟪u, u⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
  have horth : ⟪u, ξ₀ • u - v⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right]
    dsimp only [ξ₀]
    rw [div_mul_cancel₀ _ huu, sub_self]
  have hsplit : ξ • u - v = (ξ - ξ₀) • u + (ξ₀ • u - v) := by
    rw [sub_smul]; abel
  rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, horth, mul_zero, mul_zero, add_zero]
  ring

/-- Ordinary least-squares optimality of `orenLuenbergerLSy`: for $y \ne 0$,
$\tau^{\mathrm{LSy}}(p, y)$ minimizes the inverse secant residual $\|\tau y - p\|$ over all
$\tau \in \mathbb{R}$ (and uniquely so). -/
theorem isLeast_norm_smul_sub_orenLuenbergerLSy (p : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    IsLeast (Set.range fun τ : ℝ ↦ ‖τ • y - p‖) ‖orenLuenbergerLSy p y • y - p‖ := by
  refine ⟨⟨orenLuenbergerLSy p y, rfl⟩, ?_⟩
  rintro _ ⟨τ, rfl⟩
  have hsq : ‖orenLuenbergerLSy p y • y - p‖ ^ 2 ≤ ‖τ • y - p‖ ^ 2 := by
    have h := norm_smul_sub_sq_decomp (v := p) hy τ
    rw [← orenLuenbergerLSy_def p y] at h
    rw [h]
    linarith [mul_nonneg (sq_nonneg (τ - orenLuenbergerLSy p y)) (sq_nonneg ‖y‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Ordinary least-squares optimality of $(\tau^{\mathrm{LSp}})^{-1}$: for $p \ne 0$,
$(\tau^{\mathrm{LSp}}(p, y))^{-1} = \langle y, p \rangle / \langle p, p \rangle$ minimizes the
direct secant residual $\|\beta p - y\|$ over all $\beta \in \mathbb{R}$. -/
theorem isLeast_norm_smul_sub_inv_orenLuenbergerLSp {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    IsLeast (Set.range fun β : ℝ ↦ ‖β • p - y‖) ‖(orenLuenbergerLSp p y)⁻¹ • p - y‖ := by
  have hinv : (orenLuenbergerLSp p y)⁻¹ = ⟪p, y⟫_ℝ / ⟪p, p⟫_ℝ := by
    rw [orenLuenbergerLSp_def, inv_div, real_inner_comm]
  refine ⟨⟨(orenLuenbergerLSp p y)⁻¹, rfl⟩, ?_⟩
  rintro _ ⟨β, rfl⟩
  have hsq : ‖(orenLuenbergerLSp p y)⁻¹ • p - y‖ ^ 2 ≤ ‖β • p - y‖ ^ 2 := by
    have h := norm_smul_sub_sq_decomp (v := y) hp β
    rw [← hinv] at h
    rw [h]
    linarith [mul_nonneg (sq_nonneg (β - (orenLuenbergerLSp p y)⁻¹)) (sq_nonneg ‖p‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Cauchy–Schwarz ordering $\tau^{\mathrm{LSy}}(p, y) \le \tau^{\mathrm{LSp}}(p, y)$ whenever
the curvature inner product satisfies $\langle y, p \rangle > 0$. -/
theorem orenLuenbergerLSy_le_orenLuenbergerLSp {p y : EuclideanSpace ℝ (Fin n)}
    (hyp : 0 < ⟪y, p⟫_ℝ) :
    orenLuenbergerLSy p y ≤ orenLuenbergerLSp p y := by
  rw [orenLuenbergerLSy_eq_bb2Stepsize, orenLuenbergerLSp_eq_bb1Stepsize]
  exact InnerProductSpace.bb2Stepsize_le_bb1Stepsize (by rwa [real_inner_comm])

end LBFGSAndOrenLuenberger

/-! ### 5. Regularizer-Augmented Initial Hessian, Modified Secant Equation & SPD Threshold -/

section RegularizerInitHessian

variable {n : ℕ}

/-- Proposed regularizer-augmented initial Hessian approximation $B_0 = \tau I + A$, combining a
scalar multiple $\tau I$ for the data-fidelity Hessian with the regularizer Hessian $A$. -/
def regInitHessian (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  τ • (1 : Matrix (Fin n) (Fin n) ℝ) + A

/-- Definitional unfolding of `regInitHessian`. -/
theorem regInitHessian_def (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    regInitHessian τ A = τ • (1 : Matrix (Fin n) (Fin n) ℝ) + A := rfl

/-- Entrywise evaluation of `regInitHessian`. -/
@[simp, grind =]
theorem regInitHessian_apply (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    regInitHessian τ A i j = τ * (1 : Matrix (Fin n) (Fin n) ℝ) i j + A i j := by
  simp [regInitHessian_def]

/-- Zero-regularizer specialization of `regInitHessian`: $B_0(\tau, 0) = \tau I$. -/
@[simp, grind =]
theorem regInitHessian_zero_right (τ : ℝ) :
    regInitHessian τ (0 : Matrix (Fin n) (Fin n) ℝ) = τ • 1 := by
  simp [regInitHessian_def]

/-- Zero-scalar specialization of `regInitHessian`: $B_0(0, A) = A$. -/
@[simp, grind =]
theorem regInitHessian_zero_left (A : Matrix (Fin n) (Fin n) ℝ) :
    regInitHessian 0 A = A := by
  simp [regInitHessian_def]

/-- Euclidean operator action of `regInitHessian τ A`: $(\tau I + A) v = \tau v + A v$. -/
theorem euclideanLin_regInitHessian (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Optimization.euclideanLin (regInitHessian τ A) v =
      τ • v + Optimization.euclideanLin A v := by
  rw [regInitHessian_def, Optimization.euclideanLin_add, Optimization.euclideanLin_smul,
    Optimization.euclideanLin_one]
  rfl

/-- Symmetry preservation of `regInitHessian`: if $A$ is symmetric, so is $\tau I + A$. -/
theorem isSymm_regInitHessian (τ : ℝ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (regInitHessian τ A).IsSymm := by
  rw [regInitHessian_def]
  exact (Matrix.isSymm_one.smul τ).add hA

/-- Modified secant target vector $z = y - A p \in \mathbb{R}^n$ subtracting the known regularizer
Hessian action $A p$ from the full gradient difference $y$. -/
noncomputable def modifiedSecantVec (A : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y - Optimization.euclideanLin A p

/-- Definitional unfolding of `modifiedSecantVec`. -/
theorem modifiedSecantVec_def (A : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) :
    modifiedSecantVec A p y = y - Optimization.euclideanLin A p := rfl

/-- When the regularizer matrix is zero ($A = 0$), the modified secant vector reduces to $y$. -/
@[simp, grind =]
theorem modifiedSecantVec_zero_matrix (p y : EuclideanSpace ℝ (Fin n)) :
    modifiedSecantVec (0 : Matrix (Fin n) (Fin n) ℝ) p y = y := by
  simp [modifiedSecantVec_def]

/-- **Modified Secant Equivalence**: the regularizer-augmented initial Hessian $B_0 = \tau I + A$
satisfies the direct secant equation $B_0 p = y$ if and only if $\tau p - z = 0$ where
$z = y - A p$. -/
theorem satisfiesDirectSecant_regInitHessian_iff (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (p y : EuclideanSpace ℝ (Fin n)) :
    SatisfiesDirectSecant (regInitHessian τ A) p y ↔ τ • p - modifiedSecantVec A p y = 0 := by
  rw [satisfiesDirectSecant_iff, euclideanLin_regInitHessian, modifiedSecantVec_def]
  constructor
  · intro h
    rw [← h]; abel
  · intro h
    have h' : τ • p = y - Optimization.euclideanLin A p := sub_eq_zero.mp h
    rw [h']; abel

/-- Spectral positive-definiteness lower threshold $\tau_{\min} = \varepsilon - \mu_{\min}(A)$ for
a symmetric regularizer Hessian $A$ and tolerance $\varepsilon \in \mathbb{R}$. -/
noncomputable def spdThreshold (ε : ℝ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) : ℝ :=
  ε - hA.minEigenvalue

/-- Definitional unfolding of `spdThreshold`. -/
theorem spdThreshold_def (ε : ℝ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    spdThreshold ε hA = ε - hA.minEigenvalue := rfl

/-- Rayleigh quadratic lower bound for `regInitHessian`: for symmetric $A$,
$(\tau + \mu_{\min}(A)) \|v\|^2 \le \langle v, (\tau I + A) v \rangle$ for all
$v \in \mathbb{R}^n$. -/
theorem rayleigh_regInitHessian_ge (τ : ℝ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (v : EuclideanSpace ℝ (Fin n)) :
    (τ + hA.minEigenvalue) * ‖v‖ ^ 2 ≤
      ⟪v, Optimization.euclideanLin (regInitHessian τ A) v⟫_ℝ := by
  have hv_norm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [← Optimization.inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq]
  have hlo := hA.minEigenvalue_mul_dotProduct_le v.ofLp
  rw [hv_norm, ← Optimization.inner_euclideanLin_right] at hlo
  rw [euclideanLin_regInitHessian, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linarith

/-- Rayleigh quadratic upper bound for `regInitHessian`: for symmetric $A$,
$\langle v, (\tau I + A) v \rangle \le (\tau + \mu_{\max}(A)) \|v\|^2$ for all
$v \in \mathbb{R}^n$. -/
theorem rayleigh_regInitHessian_le (τ : ℝ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, Optimization.euclideanLin (regInitHessian τ A) v⟫_ℝ ≤
      (τ + hA.maxEigenvalue) * ‖v‖ ^ 2 := by
  have hv_norm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [← Optimization.inner_eq_dotProduct_ofLp, real_inner_self_eq_norm_sq]
  have hhi := hA.dotProduct_mulVec_le_maxEigenvalue_mul v.ofLp
  rw [hv_norm, ← Optimization.inner_euclideanLin_right] at hhi
  rw [euclideanLin_regInitHessian, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linarith

/-- Exact spectral characterization of positive definiteness for `regInitHessian τ A` in positive
dimension (`[NeZero n]`): for symmetric $A$, $\tau I + A$ is SPD if and only if
$-\mu_{\min}(A) < \tau$. -/
theorem posDef_regInitHessian_iff [NeZero n] (τ : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    (regInitHessian τ A).PosDef ↔ -hA.minEigenvalue < τ := by
  constructor
  · intro hPD
    obtain ⟨u, hu1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu1
    have hpos : 0 < u ⬝ᵥ (regInitHessian τ A *ᵥ u) := by
      simpa only [star_trivial] using hPD.dotProduct_mulVec_pos hu_ne
    rw [regInitHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu1,
      mul_one, mul_one] at hpos
    linarith
  · intro hτ
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_regInitHessian τ hA)) fun u hu ↦ ?_
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
    have hv_ne : v ≠ 0 := fun h0 ↦ hu (congr_arg WithLp.ofLp h0)
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hray := rayleigh_regInitHessian_ge τ hA v
    rw [Optimization.inner_euclideanLin_right] at hray
    rw [star_trivial]
    have hpos : 0 < (τ + hA.minEigenvalue) * ‖v‖ ^ 2 := mul_pos (by linarith) hv_sq
    exact lt_of_lt_of_le hpos hray

/-- Uniform coercivity $\varepsilon \|v\|^2 \le \langle v, (\tau I + A) v \rangle$ whenever $A$ is
symmetric and $\tau \ge \tau_{\min} = \varepsilon - \mu_{\min}(A)$. -/
theorem rayleigh_regInitHessian_ge_of_ge_spdThreshold {ε τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hτ : spdThreshold ε hA ≤ τ) (v : EuclideanSpace ℝ (Fin n)) :
    ε * ‖v‖ ^ 2 ≤ ⟪v, Optimization.euclideanLin (regInitHessian τ A) v⟫_ℝ := by
  have hle : ε ≤ τ + hA.minEigenvalue := by
    rw [spdThreshold_def] at hτ; linarith
  exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)).trans (rayleigh_regInitHessian_ge τ hA v)

/-- Positive definiteness of `regInitHessian τ A` across all dimensions $n \in \mathbb{N}$ whenever
$A$ is symmetric, $\varepsilon > 0$, and $\tau \ge \tau_{\min} = \varepsilon - \mu_{\min}(A)$. -/
theorem posDef_regInitHessian_of_ge_spdThreshold {ε τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hε : 0 < ε) (hτ : spdThreshold ε hA ≤ τ) :
    (regInitHessian τ A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_regInitHessian τ hA)) fun u hu ↦ ?_
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  have hv_ne : v ≠ 0 := fun h0 ↦ hu (congr_arg WithLp.ofLp h0)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hray := rayleigh_regInitHessian_ge_of_ge_spdThreshold hA hτ v
  rw [Optimization.inner_euclideanLin_right] at hray
  rw [star_trivial]
  exact lt_of_lt_of_le (mul_pos hε hv_sq) hray

/-- When the regularizer Hessian $A$ is symmetric positive semidefinite and $\tau > 0$, the initial
Hessian $B_0 = \tau I + A$ is symmetric positive definite (justifying the practical choice
$\tau_{\min} = \varepsilon > 0$ for SPSD regularizers). -/
theorem posDef_regInitHessian_of_posSemidef {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hτ : 0 < τ) :
    (regInitHessian τ A).PosDef := by
  rw [regInitHessian_def]
  exact ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hτ).add_posSemidef hA

/-- When $A$ is symmetric positive semidefinite and $\tau > 0$, the inverse initial Hessian
$H_0 = (\tau I + A)^{-1}$ is also symmetric positive definite. -/
theorem posDef_inv_regInitHessian_of_posSemidef {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hτ : 0 < τ) :
    (regInitHessian τ A)⁻¹.PosDef :=
  (posDef_regInitHessian_of_posSemidef hA hτ).inv

end RegularizerInitHessian

end Papers.arxiv_2103_10010
