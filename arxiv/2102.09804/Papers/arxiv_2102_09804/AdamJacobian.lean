module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß, "Local
   Convergence of Adaptive Gradient Descent Optimizers", arXiv:2102.09804 (v1),
   https://arxiv.org/abs/2102.09804. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09804.AdamSystems
public import PaperLib.Dynamics.DiscreteStability.Jury
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.Sqrt

/-!
# Equilibrium Jacobian, Spectrum, and Spectral-Radius Stability of Autonomous ADAM

This module develops the `C¹` Fréchet differentiability and Jacobian computations for the
autonomous smoothed ADAM map `adamAutonomous`, the block-matrix spectrum theorem (Theorem III.2),
the open-unit-disk eigenvalue stability theorem (Theorem III.3), and the negative-`ε`
counterexample from Bock and Weiß (`arXiv:2102.09804v1`). All results in this module are proved
under standard Lean axioms.

## Main declarations

- **Block Jacobian & CLM**: `adamEqJacobianMatrix`, `adamEqJacobianMatrix_def`,
  `adamEqJacobianCLM`, `adamEqJacobianCLM_def`, `toLinearMap_adamEqJacobianCLM`,
  `conj_toLinearMap_adamEqJacobianCLM`, `complexifiedSpectrum_adamEqJacobianCLM`.
- **Differentiability & Fréchet derivative**: `contDiffAt_adamAutonomous_of_pos`,
  `contDiffAt_adamAutonomous_zero_zero`, `adamJacobianCLM`, `hasFDerivAt_adamAutonomous_of_pos`,
  `hasFDerivAt_adamAutonomous_zero_zero`, `hasFDerivAt_adamAutonomous_zero_zero_of_pos`.
- **Characteristic polynomial & spectrum (Theorem III.2)**: `charpoly_adamEqJacobianMatrix`,
  `complexifiedSpectrum_adamEqJacobianMatrix`, `complexifiedSpectrum_adamAutonomous_zero_zero`,
  `complexifiedSpectrum_adamAutonomous_zero_zero_of_pos`,
  `adamEqJacobian_eigenvalue_quadratic_roots`.
- **Spectral-radius stability (Theorem III.3)**: `isDiscreteAttracting_adamEqJacobianMatrix`,
  `isDiscreteAttracting_fderiv_adamAutonomous_of_ne_zero`,
  `isDiscreteAttracting_fderiv_adamAutonomous`, `isDiscreteAttractingPt_adamAutonomous_of_ne_zero`,
  `isDiscreteAttractingPt_adamAutonomous`, `spectralRadius_adamEqJacobian_lt_one`,
  `isDiscreteAttractingPt_adamAutonomous_of_isLocalMin`.
- **Negative-`ε` erratum disproof**: `adam_neg_eps_counterexample`.

## Source correspondence

Formalized from `arXiv:2102.09804v1`
(`Local_Convergence_of_Adaptive_Gradient_Descent_Optimizers.tex`):
- Section III (Eq. `(m', v', w')` Jacobian and equilibrium Jacobian `J_{\bar T}(0, 0, w_\star)`):
  `adamJacobianCLM`, `hasFDerivAt_adamAutonomous_of_pos`, `adamEqJacobianMatrix`,
  `adamEqJacobianCLM`, `hasFDerivAt_adamAutonomous_zero_zero`.
- `` and Appendix B proof (``):
  `charpoly_adamEqJacobianMatrix`, `complexifiedSpectrum_adamEqJacobianMatrix`,
  `complexifiedSpectrum_adamAutonomous_zero_zero`, `adamEqJacobian_eigenvalue_quadratic_roots`.
- `` and ``:
  `isDiscreteAttracting_fderiv_adamAutonomous`, `isDiscreteAttractingPt_adamAutonomous`,
  `spectralRadius_adamEqJacobian_lt_one`, `isDiscreteAttractingPt_adamAutonomous_of_isLocalMin`.

## Formalization Notes

1. In `` of `arXiv:2102.09804v1`, `\epsilon \in \R` is permitted to be negative,
   whereas `√(v' + ε^2)` evaluates at `v' = 0` to `|ε| = -ε > 0` rather than `ε`. Consequently
   `J_{\bar T}(0, 0, w_\star)` and `\varphi_i` carry `|ε|` instead of `ε`, and when `ε < 0` the
   literal inequality `` holds automatically for negative right-hand-side
   ratios while the true Jacobian can have eigenvalues outside the open unit disk
   (`adam_neg_eps_counterexample`). Requiring `0 < ε` repairs `` and
   ``.
2. In the general-point Jacobian formula of Section III (`\partial w_{t+1} / \partial w_t`),
   differentiating `(v_{t+1} + \epsilon^2)^{-1/2}` via
   `\partial v_{t+1} / \partial w_t = 2(1 - \beta_2) \mathrm{diag}(g(w_t)) \nabla_w g(w_t)`
   produces a factor `(1 - \beta_2)` on the second term `m_{t+1}(v_{t+1} + \epsilon^2)^{-3/2} g`
   that is omitted in the printed display (`hasFDerivAt_adamAutonomous_of_pos`). At
   `(0, 0, w_\star)` with `∇f(w_\star) = 0`, that term vanishes identically.
-/

public section

open scoped Gradient Matrix

namespace Papers.arxiv_2102_09804

/-! ### Equilibrium block Jacobian matrix and continuous linear map -/

/-- Block Jacobian matrix `J_{\bar T}(0, 0, w_\star)` of the autonomous smoothed ADAM map
at an equilibrium `(0, 0, w_\star)` with Hessian matrix `H` and positive denominator `ε_pos`. -/
noncomputable def adamEqJacobianMatrix {n : ℕ} (α ε_pos β₁ β₂ : ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ Fin n) ((Fin n ⊕ Fin n) ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (β₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (β₂ • 1))
    (Matrix.fromRows ((1 - β₁) • H) 0)
    (Matrix.fromCols (-(α * β₁ / ε_pos) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0)
    (1 - (α * (1 - β₁) / ε_pos) • H)

/-- Continuous linear map on `ThreeBlockSpace n` representing the equilibrium Jacobian
`J_{\bar T}(0, 0, w_\star)` of `adamAutonomous`. -/
noncomputable def adamEqJacobianCLM {n : ℕ} (α ε_pos β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (w_star : EuclideanSpace ℝ (Fin n)) :
    ThreeBlockSpace n →L[ℝ] ThreeBlockSpace n :=
  let H := TauCeti.hessianOperator f w_star
  let m_out := β₁ • block1CLM n + (1 - β₁) • (H.comp (block3CLM n))
  let v_out := β₂ • block2CLM n
  let w_out :=
    block3CLM n - (α * β₁ / ε_pos) • block1CLM n -
      (α * (1 - β₁) / ε_pos) • (H.comp (block3CLM n))
  (threeBlockIn1CLM n).comp m_out +
    (threeBlockIn2CLM n).comp v_out +
    (threeBlockIn3CLM n).comp w_out

section EquilibriumJacobianAPI

variable {n : ℕ} (α ε_pos β₁ β₂ : ℝ)

theorem adamEqJacobianMatrix_def (H : Matrix (Fin n) (Fin n) ℝ) :
    adamEqJacobianMatrix α ε_pos β₁ β₂ H =
      Matrix.fromBlocks
        (Matrix.fromBlocks (β₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (β₂ • 1))
        (Matrix.fromRows ((1 - β₁) • H) 0)
        (Matrix.fromCols (-(α * β₁ / ε_pos) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0)
        (1 - (α * (1 - β₁) / ε_pos) • H) := by rfl

theorem adamEqJacobianCLM_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w_star : EuclideanSpace ℝ (Fin n)) :
    adamEqJacobianCLM α ε_pos β₁ β₂ f w_star =
      (threeBlockIn1CLM n).comp
          (β₁ • block1CLM n +
            (1 - β₁) • ((TauCeti.hessianOperator f w_star).comp (block3CLM n))) +
        (threeBlockIn2CLM n).comp (β₂ • block2CLM n) +
        (threeBlockIn3CLM n).comp
          (block3CLM n - (α * β₁ / ε_pos) • block1CLM n -
            (α * (1 - β₁) / ε_pos) •
              ((TauCeti.hessianOperator f w_star).comp (block3CLM n))) := by rfl

@[simp, grind =]
theorem block1_adamEqJacobianCLM (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w_star : EuclideanSpace ℝ (Fin n)) (x : ThreeBlockSpace n) :
    block1 (adamEqJacobianCLM α ε_pos β₁ β₂ f w_star x) =
      β₁ • block1 x + (1 - β₁) • TauCeti.hessianOperator f w_star (block3 x) := by
  simp [adamEqJacobianCLM_def]

@[simp, grind =]
theorem block2_adamEqJacobianCLM (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w_star : EuclideanSpace ℝ (Fin n)) (x : ThreeBlockSpace n) :
    block2 (adamEqJacobianCLM α ε_pos β₁ β₂ f w_star x) = β₂ • block2 x := by
  simp [adamEqJacobianCLM_def]

@[simp, grind =]
theorem block3_adamEqJacobianCLM (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w_star : EuclideanSpace ℝ (Fin n)) (x : ThreeBlockSpace n) :
    block3 (adamEqJacobianCLM α ε_pos β₁ β₂ f w_star x) =
      block3 x - (α * β₁ / ε_pos) • block1 x -
        (α * (1 - β₁) / ε_pos) • TauCeti.hessianOperator f w_star (block3 x) := by
  simp [adamEqJacobianCLM_def]

theorem adamEqJacobianCLM_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w_star : EuclideanSpace ℝ (Fin n)) (x : ThreeBlockSpace n) :
    adamEqJacobianCLM α ε_pos β₁ β₂ f w_star x =
      threeBlock
        (β₁ • block1 x + (1 - β₁) • TauCeti.hessianOperator f w_star (block3 x))
        (β₂ • block2 x)
        (block3 x - (α * β₁ / ε_pos) • block1 x -
          (α * (1 - β₁) / ε_pos) • TauCeti.hessianOperator f w_star (block3 x)) := by
  apply threeBlock_ext <;> simp

@[simp, grind =]
theorem adamEqJacobianMatrix_inl_inl_inl_inl (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    adamEqJacobianMatrix α ε_pos β₁ β₂ H (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) =
      if i = j then β₁ else 0 := by
  simp [adamEqJacobianMatrix_def, Matrix.one_apply]

@[simp, grind =]
theorem adamEqJacobianMatrix_inl_inl_inl_inr (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    adamEqJacobianMatrix α ε_pos β₁ β₂ H (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = 0 := by
  simp [adamEqJacobianMatrix_def]

@[simp, grind =]
theorem adamEqJacobianMatrix_inl_inl_inr (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    adamEqJacobianMatrix α ε_pos β₁ β₂ H (Sum.inl (Sum.inl i)) (Sum.inr j) =
      (1 - β₁) * H i j := by
  simp [adamEqJacobianMatrix_def]

@[simp, grind =]
theorem adamEqJacobianMatrix_inl_inr_inl_inl (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    adamEqJacobianMatrix α ε_pos β₁ β₂ H (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) = 0 := by
  simp [adamEqJacobianMatrix_def]

@[simp, grind =]
theorem adamEqJacobianMatrix_inl_inr_inl_inr (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    adamEqJacobianMatrix α ε_pos β₁ β₂ H (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) =
      if i = j then β₂ else 0 := by
  simp [adamEqJacobianMatrix_def, Matrix.one_apply]

@[simp, grind =]
theorem adamEqJacobianMatrix_inl_inr_inr (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    adamEqJacobianMatrix α ε_pos β₁ β₂ H (Sum.inl (Sum.inr i)) (Sum.inr j) = 0 := by
  simp [adamEqJacobianMatrix_def]

@[simp, grind =]
theorem adamEqJacobianMatrix_inr_inl_inl (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    adamEqJacobianMatrix α ε_pos β₁ β₂ H (Sum.inr i) (Sum.inl (Sum.inl j)) =
      if i = j then -(α * β₁ / ε_pos) else 0 := by
  by_cases hij : i = j <;> simp [adamEqJacobianMatrix_def, hij]

@[simp, grind =]
theorem adamEqJacobianMatrix_inr_inl_inr (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    adamEqJacobianMatrix α ε_pos β₁ β₂ H (Sum.inr i) (Sum.inl (Sum.inr j)) = 0 := by
  simp [adamEqJacobianMatrix_def]

@[simp, grind =]
theorem adamEqJacobianMatrix_inr_inr (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    adamEqJacobianMatrix α ε_pos β₁ β₂ H (Sum.inr i) (Sum.inr j) =
      (if i = j then 1 else 0) - (α * (1 - β₁) / ε_pos) * H i j := by
  simp [adamEqJacobianMatrix_def, Matrix.one_apply]

/-- Block-vector action of `adamEqJacobianMatrix α ε_pos β₁ β₂ (hessianMatrix f w_star)` on
`EuclideanSpace` agrees with `adamEqJacobianCLM α ε_pos β₁ β₂ f w_star`. -/
theorem toLinearMap_adamEqJacobianCLM (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w_star : EuclideanSpace ℝ (Fin n)) :
    (adamEqJacobianCLM α ε_pos β₁ β₂ f w_star).toLinearMap =
      Matrix.toEuclideanLin
        (adamEqJacobianMatrix α ε_pos β₁ β₂ (hessianMatrix f w_star)) := by
  ext x ((i | i) | i)
  · simp only [ContinuousLinearMap.coe_coe, adamEqJacobianCLM_apply, threeBlock_inl_inl,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, adamEqJacobianMatrix_inl_inl_inl_inl,
      adamEqJacobianMatrix_inl_inl_inl_inr, adamEqJacobianMatrix_inl_inl_inr,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
      add_zero]
    have hH : ∑ j : Fin n, (1 - β₁) * hessianMatrix f w_star i j * x (Sum.inr j) =
        (1 - β₁) * TauCeti.hessianOperator f w_star (block3 x) i := by
      rw [← hessianMatrix_mulVec f w_star (block3 x) i]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, block3_apply]
    rw [hH, block1_apply]
  · simp only [ContinuousLinearMap.coe_coe, adamEqJacobianCLM_apply, threeBlock_inl_inr,
      PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, adamEqJacobianMatrix_inl_inr_inl_inl,
      adamEqJacobianMatrix_inl_inr_inl_inr, adamEqJacobianMatrix_inl_inr_inr,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, block2_apply]
  · simp only [ContinuousLinearMap.coe_coe, adamEqJacobianCLM_apply, threeBlock_inr,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, adamEqJacobianMatrix_inr_inl_inl,
      adamEqJacobianMatrix_inr_inl_inr, adamEqJacobianMatrix_inr_inr,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
      add_zero, sub_mul, one_mul]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hH : ∑ j : Fin n, α * (1 - β₁) / ε_pos * hessianMatrix f w_star i j * x (Sum.inr j) =
        α * (1 - β₁) / ε_pos * TauCeti.hessianOperator f w_star (block3 x) i := by
      rw [← hessianMatrix_mulVec f w_star (block3 x) i]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, block3_apply]
    rw [hH]
    simp only [block3_apply, block1_apply]
    ring

/-- Conjugating `(adamEqJacobianCLM ...).toLinearMap` by `WithLp.linearEquiv 2 ℝ _` yields
`Matrix.toLin' (adamEqJacobianMatrix ...)`. -/
theorem conj_toLinearMap_adamEqJacobianCLM (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w_star : EuclideanSpace ℝ (Fin n)) :
    (WithLp.linearEquiv 2 ℝ (((Fin n ⊕ Fin n) ⊕ Fin n) → ℝ)).conj
        (adamEqJacobianCLM α ε_pos β₁ β₂ f w_star).toLinearMap =
      Matrix.toLin' (adamEqJacobianMatrix α ε_pos β₁ β₂ (hessianMatrix f w_star)) := by
  rw [toLinearMap_adamEqJacobianCLM]
  ext v idx
  simp [LinearEquiv.conj_apply, Matrix.toLpLin_apply, Matrix.toLin'_apply]

/-- `(adamEqJacobianCLM ...).toLinearMap` equals the inverse conjugation of
`Matrix.toLin' (adamEqJacobianMatrix ...)` by `WithLp.linearEquiv 2 ℝ _`. -/
theorem toLinearMap_adamEqJacobianCLM_eq_conj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w_star : EuclideanSpace ℝ (Fin n)) :
    (adamEqJacobianCLM α ε_pos β₁ β₂ f w_star).toLinearMap =
      (WithLp.linearEquiv 2 ℝ (((Fin n ⊕ Fin n) ⊕ Fin n) → ℝ)).symm.conj
        (Matrix.toLin' (adamEqJacobianMatrix α ε_pos β₁ β₂ (hessianMatrix f w_star))) := by
  rw [← conj_toLinearMap_adamEqJacobianCLM α ε_pos β₁ β₂ f w_star]
  ext x idx
  simp [LinearEquiv.conj_apply]

/-- Complexified spectrum agreement between `adamEqJacobianCLM` and `adamEqJacobianMatrix`. -/
theorem complexifiedSpectrum_adamEqJacobianCLM (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (w_star : EuclideanSpace ℝ (Fin n)) :
    Dynamics.complexifiedSpectrum (adamEqJacobianCLM α ε_pos β₁ β₂ f w_star).toLinearMap =
      Dynamics.complexifiedSpectrum
        (Matrix.toLin' (adamEqJacobianMatrix α ε_pos β₁ β₂ (hessianMatrix f w_star))) := by
  ext z
  simp only [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly]
  rw [← conj_toLinearMap_adamEqJacobianCLM α ε_pos β₁ β₂ f w_star, LinearEquiv.charpoly_conj]

end EquilibriumJacobianAPI

/-! ### `C¹` differentiability and Fréchet derivative of `adamAutonomous` -/

section AdamDerivative

private lemma contDiffAt_block1_coord {n : ℕ} (x : ThreeBlockSpace n) (i : Fin n) :
    ContDiffAt ℝ 1 (fun y : ThreeBlockSpace n ↦ block1 y i) x := by
  have hfun : (fun y : ThreeBlockSpace n ↦ block1 y i) = fun y ↦ (block1CLM n y) i := by
    ext y; simp
  rw [hfun]
  exact (contDiffAt_piLp_apply 2).comp x (block1CLM n).contDiff.contDiffAt

private lemma contDiffAt_block2_coord {n : ℕ} (x : ThreeBlockSpace n) (i : Fin n) :
    ContDiffAt ℝ 1 (fun y : ThreeBlockSpace n ↦ block2 y i) x := by
  have hfun : (fun y : ThreeBlockSpace n ↦ block2 y i) = fun y ↦ (block2CLM n y) i := by
    ext y; simp
  rw [hfun]
  exact (contDiffAt_piLp_apply 2).comp x (block2CLM n).contDiff.contDiffAt

private lemma contDiffAt_block3_coord {n : ℕ} (x : ThreeBlockSpace n) (i : Fin n) :
    ContDiffAt ℝ 1 (fun y : ThreeBlockSpace n ↦ block3 y i) x := by
  have hfun : (fun y : ThreeBlockSpace n ↦ block3 y i) = fun y ↦ (block3CLM n y) i := by
    ext y; simp
  rw [hfun]
  exact (contDiffAt_piLp_apply 2).comp x (block3CLM n).contDiff.contDiffAt

private lemma contDiffAt_grad_block3_coord {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ThreeBlockSpace n} (hf : ContDiffAt ℝ 2 f (block3 x)) (i : Fin n) :
    ContDiffAt ℝ 1 (fun y : ThreeBlockSpace n ↦ ∇ f (block3 y) i) x := by
  have hg : ContDiffAt ℝ 1 (∇ f) (block3 x) := hf.gradient_right (m := 1) (by norm_num)
  have h3 : ContDiffAt ℝ 1 (block3 (n := n)) x := by
    have hfun : (block3 (n := n)) = ⇑(block3CLM n) := by ext y j; simp
    rw [hfun]
    exact (block3CLM n).contDiff.contDiffAt
  exact (contDiffAt_piLp_apply 2).comp x (hg.comp x h3)

/-- General `C¹` regularity of `adamAutonomous` at any state `x` where `f` is `C²` at `block3 x`
and every denominator radicand `v'_i(x) + ε^2` is strictly positive. -/
theorem contDiffAt_adamAutonomous_of_pos {n : ℕ} (α ε β₁ β₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ThreeBlockSpace n}
    (hf : ContDiffAt ℝ 2 f (block3 x))
    (hpos : ∀ i : Fin n, 0 < adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2) :
    ContDiffAt ℝ 1 (adamAutonomous α ε β₁ β₂ f) x := by
  refine contDiffAt_piLp' 2 fun idx ↦ ?_
  rcases idx with (i | i) | i
  · simp only [adamAutonomous_def, threeBlock_inl_inl, adamNextM_apply]
    exact (contDiffAt_const.mul (contDiffAt_block1_coord x i)).add
      (contDiffAt_const.mul (contDiffAt_grad_block3_coord hf i))
  · simp only [adamAutonomous_def, threeBlock_inl_inr, adamNextV_apply]
    exact (contDiffAt_const.mul (contDiffAt_block2_coord x i)).add
      (contDiffAt_const.mul ((contDiffAt_grad_block3_coord hf i).pow 2))
  · simp only [adamAutonomous_def, threeBlock_inr, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      vecDiv_apply, vecSqrtAddSq_apply, adamNextM_apply, adamNextV_apply]
    have hm' : ContDiffAt ℝ 1
        (fun y : ThreeBlockSpace n ↦ β₁ * block1 y i + (1 - β₁) * ∇ f (block3 y) i) x :=
      (contDiffAt_const.mul (contDiffAt_block1_coord x i)).add
        (contDiffAt_const.mul (contDiffAt_grad_block3_coord hf i))
    have hv' : ContDiffAt ℝ 1
        (fun y : ThreeBlockSpace n ↦
          β₂ * block2 y i + (1 - β₂) * ∇ f (block3 y) i ^ 2 + ε ^ 2) x :=
      ((contDiffAt_const.mul (contDiffAt_block2_coord x i)).add
        (contDiffAt_const.mul ((contDiffAt_grad_block3_coord hf i).pow 2))).add contDiffAt_const
    have hrad_ne : β₂ * block2 x i + (1 - β₂) * ∇ f (block3 x) i ^ 2 + ε ^ 2 ≠ 0 := by
      have hi := hpos i
      rw [adamNextV_apply] at hi
      exact hi.ne'
    have hsqrt : ContDiffAt ℝ 1
        (fun y : ThreeBlockSpace n ↦
          Real.sqrt (β₂ * block2 y i + (1 - β₂) * ∇ f (block3 y) i ^ 2 + ε ^ 2)) x :=
      hv'.sqrt hrad_ne
    have hsqrt_ne :
        Real.sqrt (β₂ * block2 x i + (1 - β₂) * ∇ f (block3 x) i ^ 2 + ε ^ 2) ≠ 0 := by
      have hi := hpos i
      rw [adamNextV_apply] at hi
      exact (Real.sqrt_pos.mpr hi).ne'
    have hinv : ContDiffAt ℝ 1
        (fun y : ThreeBlockSpace n ↦
          (Real.sqrt (β₂ * block2 y i + (1 - β₂) * ∇ f (block3 y) i ^ 2 + ε ^ 2))⁻¹) x :=
      hsqrt.inv hsqrt_ne
    exact (contDiffAt_block3_coord x i).sub (contDiffAt_const.mul (hm'.mul hinv))

/-- `C¹` regularity of `adamAutonomous` at an equilibrium `(0, 0, w_star)` whenever `f` is `C²`
at `w_star`, `∇f(w_star) = 0`, and `ε ≠ 0`. -/
theorem contDiffAt_adamAutonomous_zero_zero {n : ℕ} (α ε β₁ β₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    ContDiffAt ℝ 1 (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star) := by
  refine contDiffAt_adamAutonomous_of_pos α ε β₁ β₂ (by simpa using hf) fun i ↦ ?_
  simp [hcrit, sq_pos_of_ne_zero hε]

/-- General-point Jacobian continuous linear map of `adamAutonomous` at `x` (incorporating the
exact `(1 - β₂)` factor in `∂w'/∂w`, correcting the omitted factor in the source paper). -/
noncomputable def adamJacobianCLM {n : ℕ} (α ε β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ThreeBlockSpace n) :
    ThreeBlockSpace n →L[ℝ] ThreeBlockSpace n :=
  let g := ∇ f (block3 x)
  let m' := adamNextM β₁ f (block1 x) (block3 x)
  let v' := adamNextV β₂ f (block2 x) (block3 x)
  let H := TauCeti.hessianOperator f (block3 x)
  let dH := H.comp (block3CLM n)
  let invSqrt := WithLp.toLp 2 (fun i : Fin n ↦ (Real.sqrt (v' i + ε ^ 2))⁻¹)
  let invCube := WithLp.toLp 2 (fun i : Fin n ↦ (Real.sqrt (v' i + ε ^ 2) * (v' i + ε ^ 2))⁻¹)
  let dm := β₁ • block1CLM n + (1 - β₁) • dH
  let dv_vec : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ 2 * (1 - β₂) * g i * u i)
        map_add' := fun u v ↦ by ext i; simp [mul_add]
        map_smul' := fun c u ↦ by ext i; simp; ring }
  let dv := β₂ • block2CLM n + dv_vec.comp dH
  let mulInvSqrt : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ vecMul invSqrt u
        map_add' := fun u v ↦ by ext i; simp [mul_add]
        map_smul' := fun c u ↦ by ext i; simp; ring }
  let mulInvCubeM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ (m' i * invCube i / 2) * u i)
        map_add' := fun u v ↦ by ext i; simp [mul_add]
        map_smul' := fun c u ↦ by ext i; simp; ring }
  let dw := block3CLM n - α • (mulInvSqrt.comp dm - mulInvCubeM.comp dv)
  (threeBlockIn1CLM n).comp dm +
    (threeBlockIn2CLM n).comp dv +
    (threeBlockIn3CLM n).comp dw

theorem adamJacobianCLM_def {n : ℕ} (α ε β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : ThreeBlockSpace n) (u : ThreeBlockSpace n) :
    adamJacobianCLM α ε β₁ β₂ f x u =
      let g := ∇ f (block3 x)
      let m' := adamNextM β₁ f (block1 x) (block3 x)
      let v' := adamNextV β₂ f (block2 x) (block3 x)
      let H := TauCeti.hessianOperator f (block3 x)
      let dm := β₁ • block1 u + (1 - β₁) • H (block3 u)
      let dv := β₂ • block2 u +
        WithLp.toLp 2 (fun i ↦ 2 * (1 - β₂) * g i * H (block3 u) i)
      let dw := block3 u - α • WithLp.toLp 2 (fun i ↦
        (Real.sqrt (v' i + ε ^ 2))⁻¹ * dm i -
          (m' i * (Real.sqrt (v' i + ε ^ 2) * (v' i + ε ^ 2))⁻¹ / 2) * dv i)
      threeBlock dm dv dw := by
  apply threeBlock_ext
  · simp [adamJacobianCLM]
  · simp [adamJacobianCLM]
  · ext i
    dsimp only [adamJacobianCLM]
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply,
      ContinuousLinearMap.comp_sub, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      block1CLM_apply, threeBlockIn1CLM_apply, threeBlock_smul, smul_zero, block3CLM_apply,
      threeBlock_add, add_zero, block2CLM_apply, threeBlockIn2CLM_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, zero_add, sub_apply,
      threeBlockIn3CLM_apply, threeBlock_sub, sub_self, block3_threeBlock, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.add_apply, vecMul_apply, smul_eq_mul]
    ring

private lemma hasFDerivAt_piLp' {ι H : Type*} {E : ι → Type*}
    [NormedAddCommGroup H] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [NormedSpace ℝ H] [Finite ι]
    {f : H → PiLp 2 E} {f' : H →L[ℝ] PiLp 2 E} {y : H}
    (hf : ∀ i, HasFDerivAt (fun x ↦ f x i) (PiLp.proj 2 E i ∘L f') y) :
    HasFDerivAt f f' y := by
  rw [← hasFDerivWithinAt_univ]
  exact (hasFDerivWithinAt_piLp 2).mpr fun i ↦ (hf i).hasFDerivWithinAt

private lemma hasFDerivAt_block_coord {n : ℕ} (x : ThreeBlockSpace n) (i : Fin n) :
    HasFDerivAt (fun y : ThreeBlockSpace n ↦ block1 y i)
      ((EuclideanSpace.proj i).comp (block1CLM n)) x ∧
    HasFDerivAt (fun y : ThreeBlockSpace n ↦ block2 y i)
      ((EuclideanSpace.proj i).comp (block2CLM n)) x ∧
    HasFDerivAt (fun y : ThreeBlockSpace n ↦ block3 y i)
      ((EuclideanSpace.proj i).comp (block3CLM n)) x := by
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun y : ThreeBlockSpace n ↦ block1 y i) =
        ((EuclideanSpace.proj i).comp (block1CLM n)) := by
      ext y; simp [EuclideanSpace.proj]
    rw [hfun]
    exact ((EuclideanSpace.proj i).comp (block1CLM n)).hasFDerivAt
  · have hfun : (fun y : ThreeBlockSpace n ↦ block2 y i) =
        ((EuclideanSpace.proj i).comp (block2CLM n)) := by
      ext y; simp [EuclideanSpace.proj]
    rw [hfun]
    exact ((EuclideanSpace.proj i).comp (block2CLM n)).hasFDerivAt
  · have hfun : (fun y : ThreeBlockSpace n ↦ block3 y i) =
        ((EuclideanSpace.proj i).comp (block3CLM n)) := by
      ext y; simp [EuclideanSpace.proj]
    rw [hfun]
    exact ((EuclideanSpace.proj i).comp (block3CLM n)).hasFDerivAt

private lemma hasFDerivAt_grad_block3_coord {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ThreeBlockSpace n} (hf : ContDiffAt ℝ 2 f (block3 x)) (i : Fin n) :
    HasFDerivAt (fun y : ThreeBlockSpace n ↦ ∇ f (block3 y) i)
      ((EuclideanSpace.proj i).comp ((TauCeti.hessianOperator f (block3 x)).comp (block3CLM n)))
      x := by
  have hg : HasFDerivAt (∇ f) (TauCeti.hessianOperator f (block3 x)) (block3 x) :=
    hf.hasFDerivAt_gradient
  have h3 : HasFDerivAt (block3 (n := n)) (block3CLM n) x := by
    have hfun : (block3 (n := n)) = ⇑(block3CLM n) := by ext y j; simp
    rw [hfun]
    exact (block3CLM n).hasFDerivAt
  have hcomp := hg.comp x h3
  have hproj := ((EuclideanSpace.proj i).hasFDerivAt (x := ∇ f (block3 x))).comp x hcomp
  simpa [Function.comp_def, EuclideanSpace.proj] using hproj

/-- General-point Fréchet derivative of `adamAutonomous` whenever `f` is `C²` at `block3 x`
and `∀ i, 0 < adamNextV β₂ f (block2 x) (block3 x) i + ε^2`. -/
theorem hasFDerivAt_adamAutonomous_of_pos {n : ℕ} (α ε β₁ β₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ThreeBlockSpace n}
    (hf : ContDiffAt ℝ 2 f (block3 x))
    (hpos : ∀ i : Fin n, 0 < adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2) :
    HasFDerivAt (adamAutonomous α ε β₁ β₂ f) (adamJacobianCLM α ε β₁ β₂ f x) x := by
  refine hasFDerivAt_piLp' fun idx ↦ ?_
  rcases idx with (i | i) | i
  · obtain ⟨hb1, _, _⟩ := hasFDerivAt_block_coord x i
    have hg := hasFDerivAt_grad_block3_coord hf i
    have hfun : (fun y : ThreeBlockSpace n ↦ adamAutonomous α ε β₁ β₂ f y (Sum.inl (Sum.inl i))) =
        fun y ↦ β₁ * block1 y i + (1 - β₁) * ∇ f (block3 y) i := by
      ext y; simp [adamAutonomous_def]
    rw [hfun]
    convert (hb1.const_mul β₁).add (hg.const_mul (1 - β₁)) using 1
    ext u
    simp [adamJacobianCLM_def]
  · obtain ⟨_, hb2, _⟩ := hasFDerivAt_block_coord x i
    have hg := hasFDerivAt_grad_block3_coord hf i
    have hsq : HasFDerivAt (fun y : ThreeBlockSpace n ↦ (∇ f (block3 y) i) ^ 2)
        ((2 * ∇ f (block3 x) i) •
          ((EuclideanSpace.proj i).comp
            ((TauCeti.hessianOperator f (block3 x)).comp (block3CLM n)))) x := by
      have hp := hg.pow 2
      simpa [pow_one, mul_comm, mul_assoc] using hp
    have hfun : (fun y : ThreeBlockSpace n ↦ adamAutonomous α ε β₁ β₂ f y (Sum.inl (Sum.inr i))) =
        fun y ↦ β₂ * block2 y i + (1 - β₂) * (∇ f (block3 y) i) ^ 2 := by
      ext y; simp [adamAutonomous_def]
    rw [hfun]
    convert (hb2.const_mul β₂).add (hsq.const_mul (1 - β₂)) using 1
    ext u
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, PiLp.proj_apply,
      add_apply, smul_apply, smul_eq_mul, adamJacobianCLM_def, threeBlock_inl_inr,
      PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.proj, block2CLM_apply, block3CLM_apply]
    ring
  · obtain ⟨hb1, hb2, hb3⟩ := hasFDerivAt_block_coord x i
    have hg := hasFDerivAt_grad_block3_coord hf i
    let dmL : ThreeBlockSpace n →L[ℝ] ℝ :=
      β₁ • ((EuclideanSpace.proj i).comp (block1CLM n)) +
        (1 - β₁) •
          ((EuclideanSpace.proj i).comp
            ((TauCeti.hessianOperator f (block3 x)).comp (block3CLM n)))
    have hdm : HasFDerivAt
        (fun y : ThreeBlockSpace n ↦ adamNextM β₁ f (block1 y) (block3 y) i) dmL x := by
      have heq : (fun y : ThreeBlockSpace n ↦ adamNextM β₁ f (block1 y) (block3 y) i) =
          fun y ↦ β₁ * block1 y i + (1 - β₁) * ∇ f (block3 y) i := by
        ext y; simp
      rw [heq]
      exact (hb1.const_mul β₁).add (hg.const_mul (1 - β₁))
    have hsq : HasFDerivAt (fun y : ThreeBlockSpace n ↦ (∇ f (block3 y) i) ^ 2)
        ((2 * ∇ f (block3 x) i) •
          ((EuclideanSpace.proj i).comp
            ((TauCeti.hessianOperator f (block3 x)).comp (block3CLM n)))) x := by
      have hp := hg.pow 2
      simpa [pow_one, mul_comm, mul_assoc] using hp
    let dvL : ThreeBlockSpace n →L[ℝ] ℝ :=
      β₂ • ((EuclideanSpace.proj i).comp (block2CLM n)) +
        (1 - β₂) • ((2 * ∇ f (block3 x) i) •
          ((EuclideanSpace.proj i).comp
            ((TauCeti.hessianOperator f (block3 x)).comp (block3CLM n))))
    have hdv : HasFDerivAt
        (fun y : ThreeBlockSpace n ↦ adamNextV β₂ f (block2 y) (block3 y) i + ε ^ 2) dvL x := by
      have heq : (fun y : ThreeBlockSpace n ↦ adamNextV β₂ f (block2 y) (block3 y) i + ε ^ 2) =
          fun y ↦ (β₂ * block2 y i + (1 - β₂) * (∇ f (block3 y) i) ^ 2) + ε ^ 2 := by
        ext y; simp
      rw [heq]
      exact ((hb2.const_mul β₂).add (hsq.const_mul (1 - β₂))).add_const (ε ^ 2)
    have hs_pos : 0 < adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2 := hpos i
    have hsqrt_pos : 0 < Real.sqrt (adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2) :=
      Real.sqrt_pos.mpr hs_pos
    have hsqrt_deriv : HasDerivAt Real.sqrt
        (1 / (2 * Real.sqrt (adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2)))
        (adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2) :=
      Real.hasDerivAt_sqrt hs_pos.ne'
    have hsqrt_comp := hsqrt_deriv.comp_hasFDerivAt x hdv
    have hinv_comp := (hasDerivAt_inv hsqrt_pos.ne').comp_hasFDerivAt x hsqrt_comp
    have hdiv := hdm.mul hinv_comp
    have hfun : (fun y : ThreeBlockSpace n ↦ adamAutonomous α ε β₁ β₂ f y (Sum.inr i)) =
        fun y ↦ block3 y i - α *
          (adamNextM β₁ f (block1 y) (block3 y) i *
            (Real.sqrt (adamNextV β₂ f (block2 y) (block3 y) i + ε ^ 2))⁻¹) := by
      ext y; simp [adamAutonomous_def, div_eq_mul_inv]
    rw [hfun]
    convert hb3.sub (hdiv.const_mul α) using 1
    · ext y; rfl
    · ext u
      have hsq_rad :
          (Real.sqrt (adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2)) ^ 2 =
            adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2 :=
        Real.sq_sqrt hs_pos.le
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, PiLp.proj_apply, sub_apply,
        add_apply, smul_apply, smul_eq_mul, adamJacobianCLM_def, threeBlock_inr, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.proj, block1CLM_apply, block2CLM_apply,
        block3CLM_apply, dmL, dvL]
      have hden :
          (Real.sqrt (adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2) *
              (adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2))⁻¹ =
            (Real.sqrt (adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2) ^ 2)⁻¹ *
              (Real.sqrt (adamNextV β₂ f (block2 x) (block3 x) i + ε ^ 2))⁻¹ := by
        rw [hsq_rad, ← mul_inv, mul_comm]
      rw [hden]
      field_simp [hsqrt_pos.ne']
      ring

/-- At a critical equilibrium `(0, 0, w_star)` (`∇f(w_star) = 0`, `ε ≠ 0`), `adamAutonomous` has
Fréchet derivative `adamEqJacobianCLM α |ε| β₁ β₂ f w_star`. -/
theorem hasFDerivAt_adamAutonomous_zero_zero {n : ℕ} (α ε β₁ β₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    HasFDerivAt (adamAutonomous α ε β₁ β₂ f)
      (adamEqJacobianCLM α |ε| β₁ β₂ f w_star) (threeBlock 0 0 w_star) := by
  have hgen := hasFDerivAt_adamAutonomous_of_pos α ε β₁ β₂ (x := threeBlock 0 0 w_star)
    (by simpa using hf) (fun i ↦ by simp [hcrit, sq_pos_of_ne_zero hε])
  have hclm : adamJacobianCLM α ε β₁ β₂ f (threeBlock 0 0 w_star) =
      adamEqJacobianCLM α |ε| β₁ β₂ f w_star := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    apply threeBlock_ext
    · simp [adamJacobianCLM_def]
    · ext i
      simp [adamJacobianCLM_def, hcrit]
    · ext i
      simp [adamJacobianCLM_def, hcrit, Real.sqrt_sq_eq_abs, div_eq_mul_inv]
      ring
  rwa [hclm] at hgen

/-- Specialization of `hasFDerivAt_adamAutonomous_zero_zero` for positive stabilization `ε > 0`. -/
theorem hasFDerivAt_adamAutonomous_zero_zero_of_pos {n : ℕ} (α ε β₁ β₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : 0 < ε) :
    HasFDerivAt (adamAutonomous α ε β₁ β₂ f)
      (adamEqJacobianCLM α ε β₁ β₂ f w_star) (threeBlock 0 0 w_star) := by
  simpa [abs_of_pos hε] using hasFDerivAt_adamAutonomous_zero_zero α ε β₁ β₂ hf hcrit hε.ne'

/-- Explicit `fderiv` formula for `adamAutonomous` at `(0, 0, w_star)` when `ε ≠ 0`. -/
theorem fderiv_adamAutonomous_zero_zero {n : ℕ} (α ε β₁ β₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) :
    fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star) =
      adamEqJacobianCLM α |ε| β₁ β₂ f w_star :=
  (hasFDerivAt_adamAutonomous_zero_zero α ε β₁ β₂ hf hcrit hε).fderiv

/-- Explicit `fderiv` formula for `adamAutonomous` at `(0, 0, w_star)` when `0 < ε`. -/
theorem fderiv_adamAutonomous_zero_zero_of_pos {n : ℕ} (α ε β₁ β₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : 0 < ε) :
    fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star) =
      adamEqJacobianCLM α ε β₁ β₂ f w_star :=
  (hasFDerivAt_adamAutonomous_zero_zero_of_pos α ε β₁ β₂ hf hcrit hε).fderiv

end AdamDerivative

/-! ### Characteristic polynomial and eigenvalues of the equilibrium Jacobian (Theorem III.2) -/

section EigenvaluesTheorem

private def swapOutBlock2Equiv (n : ℕ) :
    Fin n ⊕ (Fin n ⊕ Fin n) ≃ (Fin n ⊕ Fin n) ⊕ Fin n where
  toFun
    | Sum.inl i => Sum.inl (Sum.inr i)
    | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl i)
    | Sum.inr (Sum.inr i) => Sum.inr i
  invFun
    | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl i)
    | Sum.inl (Sum.inr i) => Sum.inl i
    | Sum.inr i => Sum.inr (Sum.inr i)
  left_inv x := by rcases x with i | (i | i) <;> rfl
  right_inv x := by rcases x with (i | i) | i <;> rfl

/-- Exact characteristic polynomial of `adamEqJacobianMatrix α ε_abs β₁ β₂ H` for any Hermitian
matrix `H`, splitting off `(X - β₂)^n` and the `n` quadratic factors in the eigenvalues `μ_i` of
`H` (Theorem III.2 / Appendix B). -/
theorem charpoly_adamEqJacobianMatrix {n : ℕ} (α ε_abs β₁ β₂ : ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) :
    (adamEqJacobianMatrix α ε_abs β₁ β₂ H).charpoly =
      (Polynomial.X - Polynomial.C β₂) ^ n *
        ∏ i : Fin n,
          (Polynomial.X ^ 2 -
            Polynomial.C (β₁ + 1 - (α * hH.eigenvalues i / ε_abs) * (1 - β₁)) * Polynomial.X +
              Polynomial.C β₁) := by
  let J := adamEqJacobianMatrix α ε_abs β₁ β₂ H
  let M₂₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks
      (β₁ • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((1 - β₁) • H)
      (-(α * β₁ / ε_abs) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (1 - (α * (1 - β₁) / ε_abs) • H)
  let e := swapOutBlock2Equiv n
  have hsub : J.submatrix e e =
      Matrix.fromBlocks (β₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 M₂₂ := by
    ext (i | (i | i)) (j | (j | j)) <;>
      simp [J, M₂₂, e, swapOutBlock2Equiv, adamEqJacobianMatrix_def]
  have hchar_reind : J.charpoly =
      (Matrix.fromBlocks (β₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 M₂₂).charpoly := by
    rw [← hsub]
    simpa [Matrix.reindex_apply] using (Matrix.charpoly_reindex e.symm J).symm
  rw [hchar_reind, Matrix.charpoly_fromBlocks_zero₂₁]
  have hβ₂ : (β₂ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly =
      (Polynomial.X - Polynomial.C β₂) ^ n := by
    have hdiag : (β₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) = Matrix.diagonal (fun _ : Fin n ↦ β₂) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_fin]
  rw [hβ₂]
  congr 1
  let Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let Qstar : Matrix (Fin n) (Fin n) ℝ := (star hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hQstarQ : Qstar * Q = 1 := by
    simp [Q, Qstar]
  have hspec : Qstar * H * Q = Matrix.diagonal hH.eigenvalues := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Q, Qstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using h
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks Q 0 0 Q
  let Uinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks Qstar 0 0 Qstar
  have hUinvU : Uinv * U = 1 := by
    simp [U, Uinv, Matrix.fromBlocks_multiply, hQstarQ, Matrix.fromBlocks_one]
  let D := Matrix.diagonal hH.eigenvalues
  let Mdiag : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks
      (β₁ • (1 : Matrix (Fin n) (Fin n) ℝ))
      ((1 - β₁) • D)
      (-(α * β₁ / ε_abs) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (1 - (α * (1 - β₁) / ε_abs) • D)
  have hconj : Uinv * M₂₂ * U = Mdiag := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQstarQ]
    · rw [Matrix.mul_smul, Matrix.smul_mul, hspec]
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQstarQ]
    · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQstarQ, Matrix.mul_smul,
        Matrix.smul_mul, hspec]
  have hchar_conj : M₂₂.charpoly = Mdiag.charpoly := by
    rw [← hconj]
    simp only [Matrix.charpoly]
    have hUinv_map : Uinv.map Polynomial.C * U.map Polynomial.C = 1 := by
      rw [← Matrix.map_mul, hUinvU]
      exact Matrix.map_one Polynomial.C (map_zero _) (map_one _)
    have hU_scalar :
        Uinv.map Polynomial.C * Matrix.scalar (Fin n ⊕ Fin n) Polynomial.X *
            U.map Polynomial.C =
          Matrix.scalar (Fin n ⊕ Fin n) Polynomial.X := by
      have hcomm_Uinv :
          Uinv.map Polynomial.C * Matrix.scalar (Fin n ⊕ Fin n) Polynomial.X =
            Matrix.scalar (Fin n ⊕ Fin n) Polynomial.X * Uinv.map Polynomial.C :=
        (Matrix.scalar_commute Polynomial.X (fun _ ↦ Commute.all _ _)
          (Uinv.map Polynomial.C)).symm
      rw [hcomm_Uinv, Matrix.mul_assoc, hUinv_map, Matrix.mul_one]
    have hcharm : (Uinv * M₂₂ * U).charmatrix =
        Uinv.map Polynomial.C * M₂₂.charmatrix * U.map Polynomial.C := by
      have hmap : (Uinv * M₂₂ * U).map Polynomial.C =
          Uinv.map Polynomial.C * M₂₂.map Polynomial.C * U.map Polynomial.C := by
        rw [Matrix.map_mul, Matrix.map_mul]
      rw [Matrix.charmatrix, Matrix.charmatrix, Matrix.mul_sub, Matrix.sub_mul, hU_scalar]
      exact congrArg (Matrix.scalar (Fin n ⊕ Fin n) Polynomial.X - ·) hmap
    rw [hcharm, Matrix.det_mul, Matrix.det_mul, mul_comm (Uinv.map Polynomial.C).det, mul_assoc,
      ← Matrix.det_mul, hUinv_map, Matrix.det_one, mul_one]
  rw [hchar_conj]
  let A' : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    Matrix.diagonal fun _ : Fin n ↦ Polynomial.X - Polynomial.C β₁
  let B' : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    Matrix.diagonal fun i : Fin n ↦ -Polynomial.C ((1 - β₁) * hH.eigenvalues i)
  let C' : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    Matrix.diagonal fun _ : Fin n ↦ Polynomial.C (α * β₁ / ε_abs)
  let D' : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    Matrix.diagonal fun i : Fin n ↦
      Polynomial.X - Polynomial.C (1 - (α * (1 - β₁) / ε_abs) * hH.eigenvalues i)
  have hMdiag_charm : Mdiag.charmatrix = Matrix.fromBlocks A' B' C' D' := by
    ext (i | i) (j | j) <;>
      by_cases hij : i = j <;> simp [Mdiag, D, A', B', C', D', Matrix.charmatrix, hij]
  have hcomm : Commute C' D' := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [C', D', mul_comm]
    · simp [C', D', hij]
  rw [Matrix.charpoly, hMdiag_charm, Matrix.det_fromBlocks_of_commute_bottom hcomm]
  have hdet_eq : A' * D' - B' * C' =
      Matrix.diagonal fun i : Fin n ↦
        Polynomial.X ^ 2 -
          Polynomial.C (β₁ + 1 - (α * hH.eigenvalues i / ε_abs) * (1 - β₁)) * Polynomial.X +
            Polynomial.C β₁ := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        A', B', C', D']
      have h1 : β₁ + (1 - (α * (1 - β₁) / ε_abs) * hH.eigenvalues i) =
          β₁ + 1 - (α * hH.eigenvalues i / ε_abs) * (1 - β₁) := by ring
      have h2 : β₁ * (1 - (α * (1 - β₁) / ε_abs) * hH.eigenvalues i) +
          (1 - β₁) * hH.eigenvalues i * (α * β₁ / ε_abs) = β₁ := by ring
      calc (Polynomial.X - Polynomial.C β₁) *
              (Polynomial.X -
                Polynomial.C (1 - (α * (1 - β₁) / ε_abs) * hH.eigenvalues i)) -
            (-Polynomial.C ((1 - β₁) * hH.eigenvalues i)) *
              Polynomial.C (α * β₁ / ε_abs)
          = Polynomial.X ^ 2 -
              (Polynomial.C β₁ +
                Polynomial.C (1 - (α * (1 - β₁) / ε_abs) * hH.eigenvalues i)) *
                  Polynomial.X +
              (Polynomial.C β₁ *
                  Polynomial.C (1 - (α * (1 - β₁) / ε_abs) * hH.eigenvalues i) +
                Polynomial.C ((1 - β₁) * hH.eigenvalues i) *
                  Polynomial.C (α * β₁ / ε_abs)) := by ring
        _ = Polynomial.X ^ 2 -
              Polynomial.C (β₁ + 1 - (α * hH.eigenvalues i / ε_abs) * (1 - β₁)) *
                Polynomial.X +
              Polynomial.C β₁ := by
          rw [← map_add, ← map_mul, ← map_mul, ← map_add, h1, h2]
    · simp [A', B', C', D', hij]
  rw [hdet_eq, Matrix.det_diagonal]

/-- Exact complexified spectrum membership for `adamEqJacobianMatrix α ε_abs β₁ β₂ H`. -/
theorem complexifiedSpectrum_adamEqJacobianMatrix {n : ℕ} (α ε_abs β₁ β₂ : ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (adamEqJacobianMatrix α ε_abs β₁ β₂ H)) ↔
      (n ≠ 0 ∧ z = (β₂ : ℂ)) ∨
        ∃ i : Fin n,
          z ^ 2 - ((β₁ + 1 - (α * hH.eigenvalues i / ε_abs) * (1 - β₁) : ℝ) : ℂ) * z +
            (β₁ : ℂ) = 0 := by
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    charpoly_adamEqJacobianMatrix α ε_abs β₁ β₂ hH]
  simp only [map_mul, map_pow, map_sub, map_add, map_prod, Polynomial.aeval_X,
    Polynomial.aeval_C, Complex.coe_algebraMap, Complex.ofReal_one, mul_eq_zero,
    pow_eq_zero_iff', sub_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  have hcast (i : Fin n) :
      (β₁ : ℂ) + 1 - ((α * hH.eigenvalues i / ε_abs : ℝ) : ℂ) * (1 - (β₁ : ℂ)) =
        ((β₁ + 1 - (α * hH.eigenvalues i / ε_abs) * (1 - β₁) : ℝ) : ℂ) := by
    push_cast; ring
  simp_rw [hcast]
  tauto

/-- **Theorem III.2** (``): exact complexified spectrum of
`fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star)` when `ε ≠ 0`. -/
theorem complexifiedSpectrum_adamAutonomous_zero_zero {n : ℕ} (α ε β₁ β₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : ε ≠ 0) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star)).toLinearMap ↔
      (n ≠ 0 ∧ z = (β₂ : ℂ)) ∨
        ∃ i : Fin n,
          z ^ 2 -
            ((β₁ + 1 - (α * (isHermitian_hessianMatrix hf).eigenvalues i / |ε|) *
              (1 - β₁) : ℝ) : ℂ) * z + (β₁ : ℂ) = 0 := by
  rw [fderiv_adamAutonomous_zero_zero α ε β₁ β₂ hf hcrit hε,
    complexifiedSpectrum_adamEqJacobianCLM,
    complexifiedSpectrum_adamEqJacobianMatrix α |ε| β₁ β₂ (isHermitian_hessianMatrix hf)]

/-- Specialization of `complexifiedSpectrum_adamAutonomous_zero_zero` for positive `ε > 0`. -/
theorem complexifiedSpectrum_adamAutonomous_zero_zero_of_pos {n : ℕ} (α ε β₁ β₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0) (hε : 0 < ε) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star)).toLinearMap ↔
      (n ≠ 0 ∧ z = (β₂ : ℂ)) ∨
        ∃ i : Fin n,
          z ^ 2 -
            ((β₁ + 1 - (α * (isHermitian_hessianMatrix hf).eigenvalues i / ε) *
              (1 - β₁) : ℝ) : ℂ) * z + (β₁ : ℂ) = 0 := by
  simpa [abs_of_pos hε] using
    complexifiedSpectrum_adamAutonomous_zero_zero α ε β₁ β₂ hf hcrit hε.ne' z

/-- Exact quadratic root formula for the eigenvalues `λ_{2,3;i}` in Theorem III.2. -/
theorem adamEqJacobian_eigenvalue_quadratic_roots (b β₁ : ℝ) (z : ℂ) :
    z ^ 2 - (b : ℂ) * z + (β₁ : ℂ) = 0 ↔
      z = ((b : ℂ) + Complex.sqrt ((b ^ 2 - 4 * β₁ : ℝ) : ℂ)) / 2 ∨
      z = ((b : ℂ) - Complex.sqrt ((b ^ 2 - 4 * β₁ : ℝ) : ℂ)) / 2 := by
  let s : ℂ := Complex.sqrt ((b ^ 2 - 4 * β₁ : ℝ) : ℂ)
  have hs : s ^ 2 = ((b ^ 2 - 4 * β₁ : ℝ) : ℂ) := Complex.sq_sqrt _
  have hfact : z ^ 2 - (b : ℂ) * z + (β₁ : ℂ) =
      (z - ((b : ℂ) + s) / 2) * (z - ((b : ℂ) - s) / 2) := by
    calc z ^ 2 - (b : ℂ) * z + (β₁ : ℂ)
        = z ^ 2 - (b : ℂ) * z + ((b : ℂ) ^ 2 - ((b ^ 2 - 4 * β₁ : ℝ) : ℂ)) / 4 := by
          push_cast; ring
      _ = z ^ 2 - (b : ℂ) * z + ((b : ℂ) ^ 2 - s ^ 2) / 4 := by rw [hs]
      _ = (z - ((b : ℂ) + s) / 2) * (z - ((b : ℂ) - s) / 2) := by ring
  rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end EigenvaluesTheorem

/-! ### Spectral-radius stability and Jury criterion (Theorem III.3) -/

section SpectralRadiusTheorem

/-- **Theorem III.3 (Matrix form)**: under `0 < α`, `0 < ε_abs`, `0 ≤ β₁ < 1`, `0 ≤ β₂ < 1`,
`H.PosDef`, and `SatisfiesAdamBound α ε_abs β₁ H hH.isHermitian`, the equilibrium Jacobian matrix
`adamEqJacobianMatrix α ε_abs β₁ β₂ H` is discrete-time attracting (`‖z‖ < 1` for all complex
eigenvalues `z`). -/
theorem isDiscreteAttracting_adamEqJacobianMatrix {n : ℕ} {α ε_abs β₁ β₂ : ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hα : 0 < α) (hε : 0 < ε_abs)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hH : H.PosDef) (hbound : SatisfiesAdamBound α ε_abs β₁ H hH.isHermitian) :
    Dynamics.IsDiscreteAttracting
      (Matrix.toLin' (adamEqJacobianMatrix α ε_abs β₁ β₂ H)) := by
  intro z hz
  rw [complexifiedSpectrum_adamEqJacobianMatrix α ε_abs β₁ β₂ hH.isHermitian z] at hz
  rcases hz with ⟨_, rfl⟩ | ⟨i, hquad⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg hβ₂0]
    exact hβ₂1
  · let φ : ℝ := (α * hH.isHermitian.eigenvalues i / ε_abs) * (1 - β₁)
    have hμ_pos : 0 < hH.isHermitian.eigenvalues i := hH.eigenvalues_pos i
    have hφ_pos : 0 < φ := by
      dsimp [φ]
      exact mul_pos (div_pos (mul_pos hα hμ_pos) hε) (sub_pos.mpr hβ₁1)
    have hφ_lt : φ < 2 * β₁ + 2 := by
      rw [satisfiesAdamBound_iff] at hbound
      have hi := hbound i
      dsimp [φ]
      linarith [show (α * hH.isHermitian.eigenvalues i / ε_abs) * (1 - β₁) =
        (α / ε_abs) * hH.isHermitian.eigenvalues i * (1 - β₁) by ring]
    have hquad' : z ^ 2 - ((β₁ + 1 - φ : ℝ) : ℂ) * z + (β₁ : ℂ) = 0 := hquad
    have hre : z.re ^ 2 - z.im ^ 2 - (β₁ + 1 - φ) * z.re + β₁ = 0 := by
      have h := congrArg Complex.re hquad'
      simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at h
      linarith
    have him : (2 * z.re - (β₁ + 1 - φ)) * z.im = 0 := by
      have h := congrArg Complex.im hquad'
      simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at h
      linarith
    by_cases him0 : z.im = 0
    · have hr0 : z.re ^ 2 - (β₁ + 1 - φ) * z.re + β₁ = 0 := by rw [him0] at hre; linarith
      have hlt1 : z.re < 1 := by
        by_contra hge
        have hr_ge : 1 ≤ z.re := not_lt.mp hge
        have hfact : z.re ^ 2 - (β₁ + 1 - φ) * z.re + β₁ =
            (z.re - 1) * (z.re - β₁) + φ * z.re := by ring
        nlinarith [mul_nonneg (sub_nonneg.mpr hr_ge) (by linarith : 0 ≤ z.re - β₁),
          mul_pos hφ_pos (by linarith : 0 < z.re)]
      have hgt1 : -1 < z.re := by
        by_contra hle
        have hr_le : z.re ≤ -1 := not_lt.mp hle
        have hfact : z.re ^ 2 - (β₁ + 1 - φ) * z.re + β₁ =
            (-z.re - 1) * (-z.re - β₁) + (2 * β₁ + 2 - φ) * (-z.re) := by ring
        nlinarith [mul_nonneg (by linarith : 0 ≤ -z.re - 1) (by linarith : 0 ≤ -z.re - β₁),
          mul_pos (by linarith : 0 < 2 * β₁ + 2 - φ) (by linarith : 0 < -z.re)]
      have hz_real : z = (z.re : ℂ) := Complex.ext rfl him0
      rw [hz_real, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hgt1, hlt1⟩
    · have htr_eq : 2 * z.re - (β₁ + 1 - φ) = 0 := (mul_eq_zero.mp him).resolve_right him0
      have hnsq : Complex.normSq z = β₁ := by
        calc Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply, sq]
          _ = z.re * (2 * z.re - (β₁ + 1 - φ)) + β₁ := by linarith
          _ = β₁ := by rw [htr_eq]; ring
      rw [Complex.norm_def, hnsq]
      calc Real.sqrt β₁ < Real.sqrt 1 := Real.sqrt_lt_sqrt hβ₁0 hβ₁1
        _ = 1 := Real.sqrt_one

/-- **Theorem III.3 (Linearized `ε ≠ 0` form)**: `fderiv ℝ (adamAutonomous α ε β₁ β₂ f)` at
`(0, 0, w_star)` is discrete-time attracting under `SatisfiesAdamBound α |ε| β₁`. -/
theorem isDiscreteAttracting_fderiv_adamAutonomous_of_ne_zero {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : ε ≠ 0) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α |ε| β₁ (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsDiscreteAttracting
      (fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star)).toLinearMap := by
  intro z hz
  rw [fderiv_adamAutonomous_zero_zero α ε β₁ β₂ hf hcrit hε,
    complexifiedSpectrum_adamEqJacobianCLM] at hz
  exact isDiscreteAttracting_adamEqJacobianMatrix hα (abs_pos.mpr hε) hβ₁0 hβ₁1 hβ₂0 hβ₂1 hH
    hbound z hz

/-- **Theorem III.3 (Linearized `ε > 0` form)**: `fderiv ℝ (adamAutonomous α ε β₁ β₂ f)` at
`(0, 0, w_star)` is discrete-time attracting. -/
theorem isDiscreteAttracting_fderiv_adamAutonomous {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsDiscreteAttracting
      (fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star)).toLinearMap :=
  isDiscreteAttracting_fderiv_adamAutonomous_of_ne_zero hα hε.ne' hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH
    (by simpa [abs_of_pos hε] using hbound)

/-- **Theorem III.3 (Fixed-point `ε ≠ 0` form)**: `(0, 0, w_star)` is a discrete-time attracting
fixed point of `adamAutonomous α ε β₁ β₂ f` under `SatisfiesAdamBound α |ε| β₁`. -/
theorem isDiscreteAttractingPt_adamAutonomous_of_ne_zero {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : ε ≠ 0) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α |ε| β₁ (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsDiscreteAttractingPt (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star) :=
  ⟨critical_imp_fixedPt_adamAutonomous α ε β₁ β₂ f hcrit,
   (hasFDerivAt_adamAutonomous_zero_zero α ε β₁ β₂ hf hcrit hε).differentiableAt,
   isDiscreteAttracting_fderiv_adamAutonomous_of_ne_zero hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH
     hbound⟩

/-- **Theorem III.3 (Fixed-point `ε > 0` form)**: `(0, 0, w_star)` is a discrete-time attracting
fixed point of `adamAutonomous α ε β₁ β₂ f`. -/
theorem isDiscreteAttractingPt_adamAutonomous {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsDiscreteAttractingPt (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star) :=
  isDiscreteAttractingPt_adamAutonomous_of_ne_zero hα hε.ne' hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH
    (by simpa [abs_of_pos hε] using hbound)

/-- **Theorem III.3 (Spectral-radius form)** (``): in positive
dimension `[NeZero n]`, `spectralRadius ℂ (adamEqJacobianMatrix ...)` is strictly less than `1`. -/
theorem spectralRadius_adamEqJacobian_lt_one {n : ℕ} [NeZero n] {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    spectralRadius ℂ
      ((adamEqJacobianMatrix α ε β₁ β₂ (hessianMatrix f w_star)).map Complex.ofRealHom) < 1 := by
  have : Nonempty ((Fin n ⊕ Fin n) ⊕ Fin n) := ⟨Sum.inr 0⟩
  rw [← Matrix.isSchurStable_iff_spectralRadius_lt_one,
    ← Dynamics.isDiscreteAttracting_toLin'_iff_isSchurStable]
  exact isDiscreteAttracting_adamEqJacobianMatrix hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hH hbound

/-- Local-minimum wrapper for Theorem III.3 deriving `∇f(w_star) = 0` from `IsLocalMin f w_star`. -/
theorem isDiscreteAttractingPt_adamAutonomous_of_isLocalMin {n : ℕ} {α ε β₁ β₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hε : 0 < ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hf : ContDiffAt ℝ 2 f w_star) (hmin : IsLocalMin f w_star)
    (hH : (hessianMatrix f w_star).PosDef)
    (hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f w_star) hH.isHermitian) :
    Dynamics.IsDiscreteAttractingPt (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 w_star) := by
  have hcrit : ∇ f w_star = 0 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient, hmin.fderiv_eq_zero, map_zero]
  exact isDiscreteAttractingPt_adamAutonomous hα hε hβ₁0 hβ₁1 hβ₂0 hβ₂1 hf hcrit hH hbound

end SpectralRadiusTheorem

/-! ### Negative-`ε` erratum counterexample (`Alg. 1`, `Eq. 1`, `Thm III.2`, `Thm III.3`) -/

section NegEpsCounterexample

/-- **Erratum 1 counterexample (`ε < 0`)**: with `n = 1`, `f(w) = w₀^2 / 2`, `w_star = 0`,
`α = 1`, `ε = -1/10 < 0`, `β₁ = 1/2`, and `β₂ = 1/2`, all literal hypotheses of Algorithm 1,
`Eq. 1` (`SatisfiesAdamBound`), and Theorem III.3 hold (`0 < α`, `ε ≠ 0`, `β₁, β₂ ∈ (0, 1)`,
`IsLocalMin f 0`, `(hessianMatrix f 0).PosDef`), yet the true equilibrium Jacobian of
`adamAutonomous` has a real eigenvalue `< -1` (hence norm `> 1`), refuting
`IsDiscreteAttracting` and `IsDiscreteAttractingPt`. -/
theorem adam_neg_eps_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (w 0) ^ 2 / 2
    let α : ℝ := 1
    let ε : ℝ := -(1 / 10)
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 2
    0 < α ∧ ε < 0 ∧ ε ≠ 0 ∧ 0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧
      ContDiff ℝ ⊤ f ∧ IsLocalMin f 0 ∧ ∇ f 0 = 0 ∧
      ∃ hH : (hessianMatrix f 0).PosDef,
        SatisfiesAdamBound α ε β₁ (hessianMatrix f 0) hH.isHermitian ∧
        (∃ z ∈ Dynamics.complexifiedSpectrum
          (fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 0)).toLinearMap, 1 < ‖z‖) ∧
        ¬ Dynamics.IsDiscreteAttracting
          (fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 0)).toLinearMap ∧
        ¬ Dynamics.IsDiscreteAttractingPt (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 0) := by
  intro f α ε β₁ β₂
  have hf_smooth : ContDiff ℝ ⊤ f := by
    have hp : ContDiff ℝ ⊤ (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) :=
      contDiff_piLp_apply (p := 2)
    exact (hp.pow 2).div_const 2
  have hf2 : ContDiffAt ℝ 2 f 0 := hf_smooth.contDiffAt.of_le (by norm_num)
  have hmin : IsLocalMin f 0 := Filter.Eventually.of_forall fun w ↦ by
    simp only [f, PiLp.zero_apply]
    norm_num
    positivity
  have hgrad : ∀ w : EuclideanSpace ℝ (Fin 1), ∇ f w = w := by
    intro w
    have hfd :
        HasFDerivAt f (w 0 • PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) w := by
      have hp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
          (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) w :=
        PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 w (0 : Fin 1)
      have hpow := (hp.pow 2).const_mul (1 / 2 : ℝ)
      convert hpow using 1
      · ext u; simp [f, div_eq_mul_inv, mul_comm]
      · ext v
        simp only [smul_apply, smul_eq_mul]
        ring
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
    rw [toDual_gradient, hfd.fderiv]
    ext v
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hcrit : ∇ f 0 = 0 := by rw [hgrad 0]
  have hHessOp : TauCeti.hessianOperator f 0 = ContinuousLinearMap.id ℝ _ := by
    rw [← TauCeti.fderiv_gradient]
    have hfun : ∇ f = id := funext hgrad
    rw [hfun]
    exact fderiv_id
  have hHessMat : hessianMatrix f 0 = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [hessianMatrix_apply, hHessOp, EuclideanSpace.single]
  have hH_pos : (hessianMatrix f 0).PosDef := by
    rw [hHessMat, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_one, star_trivial]
    exact mul_self_pos.mpr hx0
  have heig0 : hH_pos.isHermitian.eigenvalues 0 = 1 := by
    have h1 := hH_pos.isHermitian.det_eq_prod_eigenvalues
    simp only [Fin.prod_univ_one, RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← h1, hHessMat, Matrix.det_one]
  have hbound : SatisfiesAdamBound α ε β₁ (hessianMatrix f 0) hH_pos.isHermitian := by
    rw [satisfiesAdamBound_iff]
    intro i
    fin_cases i
    dsimp
    rw [heig0]
    dsimp [α, ε, β₁]
    norm_num
  let r : ℝ := (-7 - Real.sqrt 41) / 4
  have h41 : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have hr_lt : r < -1 := by
    have h6 : (6 : ℝ) < Real.sqrt 41 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [r]
    linarith
  have hr_root : (r : ℂ) ^ 2 -
      ((β₁ + 1 - (α * (isHermitian_hessianMatrix hf2).eigenvalues 0 / |ε|) *
        (1 - β₁) : ℝ) : ℂ) * (r : ℂ) + (β₁ : ℂ) = 0 := by
    have heig' : (isHermitian_hessianMatrix hf2).eigenvalues 0 = 1 := heig0
    rw [heig']
    have hreal : r ^ 2 - (β₁ + 1 - (α * 1 / |ε|) * (1 - β₁)) * r + β₁ = 0 := by
      dsimp [r, α, ε, β₁]
      norm_num
      linear_combination (1 / 16 : ℝ) * h41
    exact_mod_cast hreal
  have hspec : (r : ℂ) ∈ Dynamics.complexifiedSpectrum
      (fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 0)).toLinearMap := by
    rw [complexifiedSpectrum_adamAutonomous_zero_zero α ε β₁ β₂ hf2 hcrit (by norm_num) (r : ℂ)]
    exact Or.inr ⟨0, hr_root⟩
  have hnorm : 1 < ‖(r : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact lt_abs.mpr (Or.inr (by linarith))
  have hnot_att : ¬ Dynamics.IsDiscreteAttracting
      (fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 0)).toLinearMap :=
    Dynamics.not_isDiscreteAttracting_of_mem_complexifiedSpectrum hspec hnorm.le
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hf_smooth, hmin, hcrit, hH_pos, hbound, ⟨(r : ℂ), hspec, hnorm⟩, hnot_att,
    fun hpt ↦ hnot_att hpt.isDiscreteAttracting⟩

end NegEpsCounterexample

end Papers.arxiv_2102_09804
