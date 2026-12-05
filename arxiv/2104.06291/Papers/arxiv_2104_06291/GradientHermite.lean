module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akil Narayan, Liang Yan, Tao Zhou, "Optimal
   design for kernel interpolation: applications to uncertainty quantification",
   arXiv:2104.06291, https://arxiv.org/abs/2104.06291. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06291.KernelsAndBenchmarks
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gradient-Enhanced Hermite Kernel Interpolation and Design Matrix

This module formalizes the gradient-enhanced radial basis function (RBF) Hermite interpolation
framework from Section 2.3 (lines 153–218) of Akil Narayan, Liang Yan, and Tao Zhou, *Optimal
design for kernel interpolation: applications to uncertainty quantification* (`arXiv:2104.06291`).

## Main declarations

* **Radial profile partial derivatives**:
  `radialProfileEval`, `radialProfileEval_def`, `radialPartial₁`, `radialPartial₁_def`,
  `radialPartial₂`, `radialPartial₂_def`, `differentiable_radialProfileEval`,
  `contDiff_radialPartial₁`, `differentiable_radialPartial₁`, `radialPartial₂_eq_fderiv_fderiv`,
  `radialProfileEval_neg`, `radialPartial₁_neg`, `radialPartial₂_neg`, `radialPartial₂_comm`,
  `fderiv_radialProfileEval_sub_left`, `fderiv_radialPartial₁_sub_left`,
  `fderiv_radialProfileEval_sub_right`, `fderiv_radialPartial₁_sub_right`.
* **Gradient-enhanced Hermite interpolant**:
  `hermiteInterpolant`, `hermiteInterpolant_def`, `differentiable_hermiteInterpolant`,
  `fderiv_hermiteInterpolant_single`.
* **Derivative-major block design matrix $\mathbf{B}$**:
  `hermiteBlockEntry`, `hermiteBlockEntry_zero_zero`, `hermiteBlockEntry_zero_succ`,
  `hermiteBlockEntry_succ_zero`, `hermiteBlockEntry_succ_succ`,
  `hermiteDesignMatrix`, `hermiteDesignMatrix_apply`, `hermiteDesignMatrixFlat`,
  `hermiteDesignMatrixFlat_def`, `hermiteDesignMatrix_isSymm`, `hermiteDesignMatrixFlat_isSymm`,
  `hermitePackVec`, `hermitePackVec_zero`, `hermitePackVec_succ`,
  `hermiteUnpackC`, `hermiteUnpackBeta`, `hermitePackVec_unpack`, `hermiteUnpackC_pack`,
  `hermiteUnpackBeta_pack`, `hermitePackVecFlat`, `hermitePackVecFlat_def`,
  `hermiteDesignMatrix_mulVec_zero`, `hermiteDesignMatrix_mulVec_succ`,
  `hermiteDesignMatrix_mulVec_eq_iff`, `hermiteDesignMatrixFlat_mulVec_eq_iff`,
  `existsUnique_hermiteInterpolant_coeffs`.
* **Concrete non-vacuity witness ($d = 1, N = 2$ Gaussian RBF)**:
  `gaussian1D_radialProfileEval`, `contDiff_gaussian1D_radialProfileEval`,
  `gaussian1D_radialPartial₁`, `gaussian1D_radialPartial₂`,
  `gaussian1DNodes`, `gaussian1DHermiteMatrix_posDef`,
  `existsUnique_gaussian1DHermiteInterpolant`.

## Source correspondence

`main-arxiv.tex` (`arXiv:2104.06291`, Section 2.3):
* Line 157 ($u_N(Z)$ Hermite RBF interpolant and $\Phi'_m$):
  `radialProfileEval`, `radialPartial₁`, `hermiteInterpolant`, `fderiv_hermiteInterpolant_single`.
* Line 160 ($\lambda_i u = \lambda_i u_N$ generalized Hermite interpolation conditions and unique
  solvability when $\mathbf{B}$ is nonsingular):
  `hermitePackVec`, `hermiteUnpackC`, `hermiteUnpackBeta`, `hermitePackVecFlat`,
  `hermiteDesignMatrix_mulVec_eq_iff`, `hermiteDesignMatrixFlat_mulVec_eq_iff`,
  `existsUnique_hermiteInterpolant_coeffs`, `existsUnique_gaussian1DHermiteInterpolant`.
* Lines 164–180 (derivative-major block matrix $\mathbf{B}$ and blocks $\mathbf{A}_{m,n}$ with
  $\Phi''_{m,n}$): `radialPartial₂`, `hermiteBlockEntry`, `hermiteDesignMatrix`,
  `hermiteDesignMatrixFlat`.
* Line 182 (symmetry of the $(d+1)N \times (d+1)N$ matrix $\mathbf{B}$):
  `radialProfileEval_neg`, `radialPartial₁_neg`, `radialPartial₂_neg`, `radialPartial₂_comm`,
  `hermiteDesignMatrix_isSymm`, `hermiteDesignMatrixFlat_isSymm`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Finset
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2104_06291

/-! ### 1. Radial Profile Partial Derivatives -/

section RadialPartials

/-- Radial basis kernel evaluation $r \mapsto \Phi(\varepsilon \|r\|)$ on $\mathbb{R}^d$
(line 157 of `arXiv:2104.06291`). -/
noncomputable def radialProfileEval {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Φ (ε * ‖r‖)

/-- Definitional unfolding of `radialProfileEval`. -/
theorem radialProfileEval_def {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    radialProfileEval Φ ε r = Φ (ε * ‖r‖) := rfl

/-- First coordinate partial derivative $\Phi'_m(\varepsilon \|r\|) =
\frac{\partial}{\partial r^{(m)}} [\Phi(\varepsilon \|r\|)]$ along the $m$-th standard basis
vector $e_m$ (line 157 of `arXiv:2104.06291`). -/
noncomputable def radialPartial₁ {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ) (m : Fin d)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (radialProfileEval Φ ε) r (EuclideanSpace.single m 1)

/-- Definitional unfolding of `radialPartial₁`. -/
theorem radialPartial₁_def {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ) (m : Fin d)
    (r : EuclideanSpace ℝ (Fin d)) :
    radialPartial₁ Φ ε m r = fderiv ℝ (radialProfileEval Φ ε) r (EuclideanSpace.single m 1) :=
  rfl

/-- Second coordinate partial derivative $\Phi''_{m,n}(\varepsilon \|r\|) =
\frac{\partial^2}{\partial r^{(m)} \partial r^{(n)}} [\Phi(\varepsilon \|r\|)]$ along standard
basis vectors $e_m, e_n$ (line 179 of `arXiv:2104.06291`). -/
noncomputable def radialPartial₂ {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ) (m n : Fin d)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun y ↦ radialPartial₁ Φ ε n y) r (EuclideanSpace.single m 1)

/-- Definitional unfolding of `radialPartial₂`. -/
theorem radialPartial₂_def {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ) (m n : Fin d)
    (r : EuclideanSpace ℝ (Fin d)) :
    radialPartial₂ Φ ε m n r =
      fderiv ℝ (fun y ↦ radialPartial₁ Φ ε n y) r (EuclideanSpace.single m 1) :=
  rfl

/-- If $r \mapsto \Phi(\varepsilon \|r\|)$ is $C^2$, it is Fréchet differentiable everywhere. -/
theorem differentiable_radialProfileEval {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε)) :
    Differentiable ℝ (radialProfileEval (d := d) Φ ε) :=
  hΦ.differentiable (by decide)

/-- If $r \mapsto \Phi(\varepsilon \|r\|)$ is $C^2$, each first coordinate partial derivative
$r \mapsto \Phi'_n(\varepsilon \|r\|)$ is $C^1$. -/
theorem contDiff_radialPartial₁ {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε)) (n : Fin d) :
    ContDiff ℝ 1 (fun y ↦ radialPartial₁ Φ ε n y) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (radialProfileEval (d := d) Φ ε)) :=
    hΦ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single n 1)).contDiff.comp h1

/-- If $r \mapsto \Phi(\varepsilon \|r\|)$ is $C^2$, each first coordinate partial derivative
$r \mapsto \Phi'_n(\varepsilon \|r\|)$ is Fréchet differentiable everywhere. -/
theorem differentiable_radialPartial₁ {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε)) (n : Fin d) :
    Differentiable ℝ (fun y ↦ radialPartial₁ Φ ε n y) :=
  (contDiff_radialPartial₁ hΦ n).differentiable (by decide)

/-- Expressing `radialPartial₂` as the iterated second Fréchet derivative bilinear form evaluated on
$(e_m, e_n)$. -/
theorem radialPartial₂_eq_fderiv_fderiv {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε)) (m n : Fin d)
    (r : EuclideanSpace ℝ (Fin d)) :
    radialPartial₂ Φ ε m n r =
      fderiv ℝ (fderiv ℝ (radialProfileEval (d := d) Φ ε)) r
        (EuclideanSpace.single m 1) (EuclideanSpace.single n 1) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ (radialProfileEval (d := d) Φ ε)) r :=
    (hΦ.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by decide) r
  have hL : (fun y ↦ radialPartial₁ Φ ε n y) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single n 1)) ∘
        (fderiv ℝ (radialProfileEval (d := d) Φ ε)) := rfl
  rw [radialPartial₂, hL, fderiv_comp r (ContinuousLinearMap.differentiableAt _) h1,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]

/-- Even parity of the radial profile evaluation: $\Phi(\varepsilon \|-r\|) =
\Phi(\varepsilon \|r\|)$. -/
@[simp]
theorem radialProfileEval_neg {d : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    radialProfileEval Φ ε (-r) = radialProfileEval Φ ε r := by
  simp [radialProfileEval, norm_neg]

private theorem fderiv_neg_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r v : E) :
    fderiv ℝ (fun y : E ↦ -y) r v = -v := by
  have hneg : (fun y : E ↦ -y) = ⇑(-(ContinuousLinearMap.id ℝ E)) := rfl
  rw [hneg, ContinuousLinearMap.fderiv]
  simp

private theorem fderiv_sub_const_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z r v : E) :
    fderiv ℝ (fun y : E ↦ y - z) r v = v := by
  have hsub : (fun y : E ↦ y - z) = fun y ↦ (ContinuousLinearMap.id ℝ E) y - z := rfl
  rw [hsub, fderiv_sub_const, ContinuousLinearMap.fderiv]
  simp

private theorem fderiv_const_sub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z r v : E) :
    fderiv ℝ (fun y : E ↦ Z - y) r v = -v := by
  have hsub : (fun y : E ↦ Z - y) = fun y ↦ Z - (ContinuousLinearMap.id ℝ E) y := rfl
  rw [hsub, fderiv_const_sub, ContinuousLinearMap.fderiv]
  simp

/-- Odd parity of first partial derivatives of a radial function:
$\Phi'_m(\varepsilon \|-r\|) = -\Phi'_m(\varepsilon \|r\|)$. -/
theorem radialPartial₁_neg {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε)) (m : Fin d)
    (r : EuclideanSpace ℝ (Fin d)) :
    radialPartial₁ Φ ε m (-r) = -radialPartial₁ Φ ε m r := by
  have hd : Differentiable ℝ (radialProfileEval Φ ε) := differentiable_radialProfileEval hΦ
  have heq : radialProfileEval Φ ε =
      (radialProfileEval Φ ε) ∘ (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) := by
    ext y
    exact (radialProfileEval_neg Φ ε y).symm
  have hcomp : fderiv ℝ (radialProfileEval Φ ε) r (EuclideanSpace.single m 1) =
      fderiv ℝ (radialProfileEval Φ ε) (-r)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) r (EuclideanSpace.single m 1)) := by
    conv_lhs => rw [heq]
    rw [fderiv_comp r (hd (-r)) differentiable_id.neg.differentiableAt,
      ContinuousLinearMap.comp_apply]
  rw [fderiv_neg_apply, map_neg] at hcomp
  rw [radialPartial₁, radialPartial₁]
  linarith

/-- Even parity of second partial derivatives of a radial function:
$\Phi''_{m,n}(\varepsilon \|-r\|) = \Phi''_{m,n}(\varepsilon \|r\|)$. -/
theorem radialPartial₂_neg {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε)) (m n : Fin d)
    (r : EuclideanSpace ℝ (Fin d)) :
    radialPartial₂ Φ ε m n (-r) = radialPartial₂ Φ ε m n r := by
  have hd1 : Differentiable ℝ (fun y ↦ radialPartial₁ Φ ε n y) :=
    differentiable_radialPartial₁ hΦ n
  have heq : (fun y ↦ radialPartial₁ Φ ε n (-y)) =
      fun y ↦ -radialPartial₁ Φ ε n y := by
    ext y
    exact radialPartial₁_neg hΦ n y
  have h1 : fderiv ℝ (fun y ↦ radialPartial₁ Φ ε n (-y)) r (EuclideanSpace.single m 1) =
      -radialPartial₂ Φ ε m n (-r) := by
    change fderiv ℝ ((fun y ↦ radialPartial₁ Φ ε n y) ∘
        (fun y : EuclideanSpace ℝ (Fin d) ↦ -y)) r (EuclideanSpace.single m 1) = _
    rw [fderiv_comp r (hd1 (-r)) differentiable_id.neg.differentiableAt,
      ContinuousLinearMap.comp_apply, fderiv_neg_apply, map_neg]
    rfl
  have h2 : fderiv ℝ (fun y ↦ -radialPartial₁ Φ ε n y) r (EuclideanSpace.single m 1) =
      -radialPartial₂ Φ ε m n r := by
    change fderiv ℝ (-(fun y ↦ radialPartial₁ Φ ε n y)) r (EuclideanSpace.single m 1) = _
    rw [fderiv_neg, neg_apply]
    rfl
  rw [heq] at h1
  linarith

/-- Schwarz symmetry of second partial derivatives of a $C^2$ radial function:
$\Phi''_{m,n}(\varepsilon \|r\|) = \Phi''_{n,m}(\varepsilon \|r\|)$. -/
theorem radialPartial₂_comm {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε)) (m n : Fin d)
    (r : EuclideanSpace ℝ (Fin d)) :
    radialPartial₂ Φ ε m n r = radialPartial₂ Φ ε n m r := by
  rw [radialPartial₂_eq_fderiv_fderiv hΦ m n r, radialPartial₂_eq_fderiv_fderiv hΦ n m r]
  exact (hΦ.contDiffAt.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single m 1) (EuclideanSpace.single n 1)

/-- Differentiation of $Z \mapsto \Phi(\varepsilon \|Z - z\|)$ with respect to the evaluation
point $Z$ along the $m$-th coordinate vector. -/
theorem fderiv_radialProfileEval_sub_left {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z Z : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    fderiv ℝ (fun y ↦ radialProfileEval Φ ε (y - z)) Z (EuclideanSpace.single m 1) =
      radialPartial₁ Φ ε m (Z - z) := by
  have hd := differentiable_radialProfileEval hΦ
  have hsub : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - z) Z :=
    (differentiable_id.sub_const z).differentiableAt
  change fderiv ℝ ((radialProfileEval Φ ε) ∘ (fun y ↦ y - z)) Z
    (EuclideanSpace.single m 1) = _
  rw [fderiv_comp Z (hd (Z - z)) hsub,
    ContinuousLinearMap.comp_apply, fderiv_sub_const_apply]
  rfl

/-- Differentiation of $Z \mapsto \Phi'_n(\varepsilon \|Z - z\|)$ with respect to the evaluation
point $Z$ along the $m$-th coordinate vector. -/
theorem fderiv_radialPartial₁_sub_left {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z Z : EuclideanSpace ℝ (Fin d)) (m n : Fin d) :
    fderiv ℝ (fun y ↦ radialPartial₁ Φ ε n (y - z)) Z (EuclideanSpace.single m 1) =
      radialPartial₂ Φ ε m n (Z - z) := by
  have hd1 := differentiable_radialPartial₁ hΦ n
  have hsub : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y - z) Z :=
    (differentiable_id.sub_const z).differentiableAt
  change fderiv ℝ ((fun y ↦ radialPartial₁ Φ ε n y) ∘ (fun y ↦ y - z)) Z
    (EuclideanSpace.single m 1) = _
  rw [fderiv_comp Z (hd1 (Z - z)) hsub,
    ContinuousLinearMap.comp_apply, fderiv_sub_const_apply]
  rfl

/-- Differentiation of $y \mapsto \Phi(\varepsilon \|Z - y\|)$ with respect to the center $y$
along the $m$-th coordinate vector introduces a minus sign. -/
theorem fderiv_radialProfileEval_sub_right {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (Z z : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    fderiv ℝ (fun y ↦ radialProfileEval Φ ε (Z - y)) z (EuclideanSpace.single m 1) =
      -radialPartial₁ Φ ε m (Z - z) := by
  have hd := differentiable_radialProfileEval hΦ
  have hsub : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Z - y) z :=
    (differentiable_id.const_sub Z).differentiableAt
  change fderiv ℝ ((radialProfileEval Φ ε) ∘ (fun y ↦ Z - y)) z
    (EuclideanSpace.single m 1) = _
  rw [fderiv_comp z (hd (Z - z)) hsub,
    ContinuousLinearMap.comp_apply, fderiv_const_sub_apply, map_neg]
  rfl

/-- Differentiation of $y \mapsto \Phi'_n(\varepsilon \|Z - y\|)$ with respect to the center $y$
along the $m$-th coordinate vector introduces a minus sign. -/
theorem fderiv_radialPartial₁_sub_right {d : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (Z z : EuclideanSpace ℝ (Fin d)) (m n : Fin d) :
    fderiv ℝ (fun y ↦ radialPartial₁ Φ ε n (Z - y)) z (EuclideanSpace.single m 1) =
      -radialPartial₂ Φ ε m n (Z - z) := by
  have hd1 := differentiable_radialPartial₁ hΦ n
  have hsub : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ Z - y) z :=
    (differentiable_id.const_sub Z).differentiableAt
  change fderiv ℝ ((fun y ↦ radialPartial₁ Φ ε n y) ∘ (fun y ↦ Z - y)) z
    (EuclideanSpace.single m 1) = _
  rw [fderiv_comp z (hd1 (Z - z)) hsub,
    ContinuousLinearMap.comp_apply, fderiv_const_sub_apply, map_neg]
  rfl

end RadialPartials

/-! ### 2. Gradient-Enhanced Hermite Interpolant -/

section HermiteInterpolant

/-- The gradient-enhanced radial basis function (Hermite) interpolant
$$u_N(Z) = \sum_{j=1}^N c_j \Phi(\varepsilon \|Z - z_j\|) -
\sum_{m=1}^d \sum_{j=1}^N \beta_{m,j} \Phi'_m(\varepsilon \|Z - z_j\|)$$
from line 157 of `arXiv:2104.06291`. -/
noncomputable def hermiteInterpolant {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin N, c j * radialProfileEval Φ ε (Z - z j) -
    ∑ m : Fin d, ∑ j : Fin N, β m j * radialPartial₁ Φ ε m (Z - z j)

/-- Definitional unfolding of `hermiteInterpolant`. -/
theorem hermiteInterpolant_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin d)) :
    hermiteInterpolant Φ ε z c β Z =
      ∑ j : Fin N, c j * radialProfileEval Φ ε (Z - z j) -
        ∑ m : Fin d, ∑ j : Fin N, β m j * radialPartial₁ Φ ε m (Z - z j) :=
  rfl

/-- Differentiability of `hermiteInterpolant` when $r \mapsto \Phi(\varepsilon \|r\|)$ is $C^2$. -/
theorem differentiable_hermiteInterpolant {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ) :
    Differentiable ℝ (hermiteInterpolant Φ ε z c β) := by
  have hd := differentiable_radialProfileEval hΦ
  have h1 : Differentiable ℝ
      (fun Z ↦ ∑ j : Fin N, c j * radialProfileEval Φ ε (Z - z j)) := by
    refine Differentiable.fun_sum fun j _ ↦ ?_
    exact (hd.comp (differentiable_id.sub_const (z j))).const_mul (c j)
  have h2 : Differentiable ℝ
      (fun Z ↦ ∑ m : Fin d, ∑ j : Fin N, β m j * radialPartial₁ Φ ε m (Z - z j)) := by
    refine Differentiable.fun_sum fun m _ ↦ Differentiable.fun_sum fun j _ ↦ ?_
    exact ((differentiable_radialPartial₁ hΦ m).comp
      (differentiable_id.sub_const (z j))).const_mul (β m j)
  exact h1.sub h2

/-- The $m$-th partial derivative of the gradient-enhanced Hermite interpolant $u_N(Z)$:
$$\frac{\partial u_N}{\partial Z^{(m)}}(Z) = \sum_{j=1}^N c_j \Phi'_m(\varepsilon \|Z - z_j\|) -
\sum_{n=1}^d \sum_{j=1}^N \beta_{n,j} \Phi''_{m,n}(\varepsilon \|Z - z_j\|).$$ -/
theorem fderiv_hermiteInterpolant_single {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ)
    (Z : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    fderiv ℝ (hermiteInterpolant Φ ε z c β) Z (EuclideanSpace.single m 1) =
      ∑ j : Fin N, c j * radialPartial₁ Φ ε m (Z - z j) -
        ∑ n : Fin d, ∑ j : Fin N, β n j * radialPartial₂ Φ ε m n (Z - z j) := by
  have hd := differentiable_radialProfileEval hΦ
  have hcomp1 : ∀ j : Fin N,
      DifferentiableAt ℝ (fun y ↦ radialProfileEval Φ ε (y - z j)) Z := fun j ↦
    (hd.comp (differentiable_id.sub_const (z j))).differentiableAt
  have hcomp2 : ∀ n : Fin d, ∀ j : Fin N,
      DifferentiableAt ℝ (fun y ↦ radialPartial₁ Φ ε n (y - z j)) Z := fun n j ↦
    ((differentiable_radialPartial₁ hΦ n).comp (differentiable_id.sub_const (z j))).differentiableAt
  have hterm1 : ∀ j : Fin N,
      DifferentiableAt ℝ (fun y ↦ c j * radialProfileEval Φ ε (y - z j)) Z := fun j ↦
    (hcomp1 j).const_mul (c j)
  have hterm2 : ∀ n : Fin d, ∀ j : Fin N,
      DifferentiableAt ℝ (fun y ↦ β n j * radialPartial₁ Φ ε n (y - z j)) Z := fun n j ↦
    (hcomp2 n j).const_mul (β n j)
  have hsum1 : DifferentiableAt ℝ
      (fun y ↦ ∑ j : Fin N, c j * radialProfileEval Φ ε (y - z j)) Z :=
    DifferentiableAt.fun_sum fun j _ ↦ hterm1 j
  have hsum2 : DifferentiableAt ℝ
      (fun y ↦ ∑ n : Fin d, ∑ j : Fin N, β n j * radialPartial₁ Φ ε n (y - z j)) Z :=
    DifferentiableAt.fun_sum fun n _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hterm2 n j
  change fderiv ℝ
    ((fun y ↦ ∑ j : Fin N, c j * radialProfileEval Φ ε (y - z j)) -
      (fun y ↦ ∑ n : Fin d, ∑ j : Fin N, β n j * radialPartial₁ Φ ε n (y - z j)))
    Z (EuclideanSpace.single m 1) = _
  rw [fderiv_sub hsum1 hsum2, sub_apply,
    fderiv_fun_sum (fun j _ ↦ hterm1 j), fderiv_fun_sum (fun n _ ↦
      DifferentiableAt.fun_sum fun j _ ↦ hterm2 n j),
    sum_apply, sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_const_mul (hcomp1 j), smul_apply, smul_eq_mul,
      fderiv_radialProfileEval_sub_left hΦ]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [fderiv_fun_sum (fun j _ ↦ hterm2 n j), sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_const_mul (hcomp2 n j), smul_apply, smul_eq_mul,
      fderiv_radialPartial₁_sub_left hΦ]

end HermiteInterpolant

/-! ### 3. Derivative-Major Block Design Matrix $\mathbf{B}$ -/

section DesignMatrix

/-- The $(m, n)$-th $N \times N$ block $\mathbf{A}_{m,n}$ of the gradient-enhanced Hermite
design matrix $\mathbf{B}$ from lines 174–180 of `arXiv:2104.06291`:
* $m = 0, n = 0$: $\Phi(\varepsilon \|z_i - z_j\|)$,
* $m = 0, n \ne 0$: $-\Phi'_n(\varepsilon \|z_i - z_j\|)$,
* $m \ne 0, n = 0$: $\Phi'_m(\varepsilon \|z_i - z_j\|)$,
* $m \ne 0, n \ne 0$: $-\Phi''_{m,n}(\varepsilon \|z_i - z_j\|)$. -/
noncomputable def hermiteBlockEntry {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (m n : Fin (d + 1)) : Matrix (Fin N) (Fin N) ℝ :=
  Fin.cases
    (Fin.cases
      (Matrix.of fun i j ↦ radialProfileEval Φ ε (z i - z j))
      (fun n' ↦ Matrix.of fun i j ↦ -radialPartial₁ Φ ε n' (z i - z j))
      n)
    (fun m' ↦ Fin.cases
      (Matrix.of fun i j ↦ radialPartial₁ Φ ε m' (z i - z j))
      (fun n' ↦ Matrix.of fun i j ↦ -radialPartial₂ Φ ε m' n' (z i - z j))
      n)
    m

/-- Entry $(0, 0)$ of `hermiteBlockEntry`. -/
@[simp]
theorem hermiteBlockEntry_zero_zero {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    hermiteBlockEntry Φ ε z 0 0 i j = radialProfileEval Φ ε (z i - z j) :=
  rfl

/-- Entry $(0, n + 1)$ of `hermiteBlockEntry`. -/
@[simp]
theorem hermiteBlockEntry_zero_succ {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin d) (i j : Fin N) :
    hermiteBlockEntry Φ ε z 0 n.succ i j = -radialPartial₁ Φ ε n (z i - z j) :=
  rfl

/-- Entry $(m + 1, 0)$ of `hermiteBlockEntry`. -/
@[simp]
theorem hermiteBlockEntry_succ_zero {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (m : Fin d) (i j : Fin N) :
    hermiteBlockEntry Φ ε z m.succ 0 i j = radialPartial₁ Φ ε m (z i - z j) :=
  rfl

/-- Entry $(m + 1, n + 1)$ of `hermiteBlockEntry`. -/
@[simp]
theorem hermiteBlockEntry_succ_succ {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (m n : Fin d) (i j : Fin N) :
    hermiteBlockEntry Φ ε z m.succ n.succ i j = -radialPartial₂ Φ ε m n (z i - z j) :=
  rfl

/-- The derivative-major block design matrix $\mathbf{B}$ indexed by
$\mathrm{Fin}(d + 1) \times \mathrm{Fin}\,N$ (lines 164–180 of `arXiv:2104.06291`). -/
noncomputable def hermiteDesignMatrix {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℝ :=
  Matrix.of fun p q ↦ hermiteBlockEntry Φ ε z p.1 q.1 p.2 q.2

/-- Definitional unfolding of `hermiteDesignMatrix`. -/
theorem hermiteDesignMatrix_apply {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (p q : Fin (d + 1) × Fin N) :
    hermiteDesignMatrix Φ ε z p q = hermiteBlockEntry Φ ε z p.1 q.1 p.2 q.2 :=
  rfl

/-- Flattened $(d + 1)N \times (d + 1)N$ form of the gradient-enhanced Hermite design matrix
$\mathbf{B}$ via `finProdFinEquiv` (line 182 of `arXiv:2104.06291`). -/
noncomputable def hermiteDesignMatrixFlat {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin ((d + 1) * N)) (Fin ((d + 1) * N)) ℝ :=
  (hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional unfolding of `hermiteDesignMatrixFlat`. -/
theorem hermiteDesignMatrixFlat_def {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    hermiteDesignMatrixFlat Φ ε z =
      (hermiteDesignMatrix Φ ε z).reindex finProdFinEquiv finProdFinEquiv :=
  rfl

/-- **Symmetry of the gradient-enhanced Hermite design matrix $\mathbf{B}$** (line 182 of
`arXiv:2104.06291`): whenever $r \mapsto \Phi(\varepsilon \|r\|)$ is $C^2$, $\mathbf{B}^T =
\mathbf{B}$. -/
theorem hermiteDesignMatrix_isSymm {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    (hermiteDesignMatrix Φ ε z).IsSymm := by
  ext ⟨m, i⟩ ⟨n, j⟩
  simp only [transpose_apply, hermiteDesignMatrix_apply]
  have hdiff : z j - z i = -(z i - z j) := (neg_sub (z i) (z j)).symm
  refine Fin.cases ?_ ?_ m <;> refine Fin.cases ?_ ?_ n
  · rw [hermiteBlockEntry_zero_zero, hermiteBlockEntry_zero_zero, hdiff, radialProfileEval_neg]
  · intro n'
    rw [hermiteBlockEntry_succ_zero, hermiteBlockEntry_zero_succ, hdiff, radialPartial₁_neg hΦ]
  · intro m'
    rw [hermiteBlockEntry_zero_succ, hermiteBlockEntry_succ_zero, hdiff, radialPartial₁_neg hΦ,
      neg_neg]
  · intro m' n'
    rw [hermiteBlockEntry_succ_succ, hermiteBlockEntry_succ_succ, hdiff,
      radialPartial₂_neg hΦ, radialPartial₂_comm hΦ]

/-- Symmetry of the flattened $(d + 1)N \times (d + 1)N$ Hermite design matrix $\mathbf{B}$
(line 182 of `arXiv:2104.06291`). -/
theorem hermiteDesignMatrixFlat_isSymm {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    (hermiteDesignMatrixFlat Φ ε z).IsSymm :=
  (hermiteDesignMatrix_isSymm hΦ z).reindex finProdFinEquiv

/-- Derivative-major packing of function-value data $c \in \mathbb{R}^N$ and gradient data
$\beta \in \mathbb{R}^{d \times N}$ into $\mathbb{R}^{\mathrm{Fin}(d + 1) \times \mathrm{Fin}\,N}$
(line 160 of `arXiv:2104.06291`). -/
def hermitePackVec {d N : ℕ} (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ) :
    Fin (d + 1) × Fin N → ℝ :=
  fun p ↦ Fin.cases c β p.1 p.2

/-- Zeroth block component of `hermitePackVec`. -/
@[simp]
theorem hermitePackVec_zero {d N : ℕ} (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ) (i : Fin N) :
    hermitePackVec c β (0, i) = c i :=
  rfl

/-- $(m + 1)$-st block component of `hermitePackVec`. -/
@[simp]
theorem hermitePackVec_succ {d N : ℕ} (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ)
    (m : Fin d) (i : Fin N) :
    hermitePackVec c β (m.succ, i) = β m i :=
  rfl

/-- Flattened derivative-major packing of $(c, \beta)$ into $\mathbb{R}^{(d + 1)N}$. -/
def hermitePackVecFlat {d N : ℕ} (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ) :
    Fin ((d + 1) * N) → ℝ :=
  hermitePackVec c β ∘ finProdFinEquiv.symm

/-- Definitional unfolding of `hermitePackVecFlat`. -/
theorem hermitePackVecFlat_def {d N : ℕ} (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ) :
    hermitePackVecFlat c β = hermitePackVec c β ∘ finProdFinEquiv.symm :=
  rfl

/-- Block row $0$ of $\mathbf{B} \begin{bmatrix} c \\ \beta \end{bmatrix}$ evaluates the Hermite
interpolant $u_N(z_i)$ at the $i$-th node. -/
theorem hermiteDesignMatrix_mulVec_zero {d N : ℕ} (Φ : ℝ → ℝ) (ε : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ)
    (i : Fin N) :
    (hermiteDesignMatrix Φ ε z *ᵥ hermitePackVec c β) (0, i) =
      hermiteInterpolant Φ ε z c β (z i) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
    hermiteDesignMatrix_apply, hermiteBlockEntry_zero_zero, hermiteBlockEntry_zero_succ,
    hermitePackVec_zero, hermitePackVec_succ, hermiteInterpolant_def, mul_neg,
    Finset.sum_neg_distrib, sub_eq_add_neg, mul_comm]

/-- Block row $m + 1$ of $\mathbf{B} \begin{bmatrix} c \\ \beta \end{bmatrix}$ evaluates the
$m$-th partial derivative $\frac{\partial u_N}{\partial Z^{(m)}}(z_i)$ at the $i$-th node. -/
theorem hermiteDesignMatrix_mulVec_succ {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ)
    (m : Fin d) (i : Fin N) :
    (hermiteDesignMatrix Φ ε z *ᵥ hermitePackVec c β) (m.succ, i) =
      fderiv ℝ (hermiteInterpolant Φ ε z c β) (z i) (EuclideanSpace.single m 1) := by
  rw [fderiv_hermiteInterpolant_single hΦ]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
    hermiteDesignMatrix_apply, hermiteBlockEntry_succ_zero, hermiteBlockEntry_succ_succ,
    hermitePackVec_zero, hermitePackVec_succ, mul_neg, Finset.sum_neg_distrib,
    sub_eq_add_neg, mul_comm]

/-- **Generalized Hermite interpolation equivalence** (line 160 of `arXiv:2104.06291`):
solving the block linear system $\mathbf{B} \begin{bmatrix} c \\ \beta \end{bmatrix} =
\begin{bmatrix} u \\ \partial u \end{bmatrix}$ is equivalent to $u_N$ matching both the
function values $u_i$ and the first partial derivatives $(\partial u)_{m,i}$ at every node
$z_i$. -/
theorem hermiteDesignMatrix_mulVec_eq_iff {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c u : Fin N → ℝ) (β du : Fin d → Fin N → ℝ) :
    hermiteDesignMatrix Φ ε z *ᵥ hermitePackVec c β = hermitePackVec u du ↔
      (∀ i, hermiteInterpolant Φ ε z c β (z i) = u i) ∧
        (∀ m i, fderiv ℝ (hermiteInterpolant Φ ε z c β) (z i) (EuclideanSpace.single m 1) =
          du m i) := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun m i ↦ ?_⟩
    · have h0 := congr_fun h (0, i)
      rwa [hermiteDesignMatrix_mulVec_zero, hermitePackVec_zero] at h0
    · have hm := congr_fun h (m.succ, i)
      rwa [hermiteDesignMatrix_mulVec_succ hΦ, hermitePackVec_succ] at hm
  · rintro ⟨hu, hdu⟩
    ext ⟨m, i⟩
    refine Fin.cases ?_ ?_ m
    · rw [hermiteDesignMatrix_mulVec_zero, hermitePackVec_zero]
      exact hu i
    · intro m'
      rw [hermiteDesignMatrix_mulVec_succ hΦ, hermitePackVec_succ]
      exact hdu m' i

/-- Flattened $(d + 1)N \times (d + 1)N$ generalized Hermite interpolation equivalence. -/
theorem hermiteDesignMatrixFlat_mulVec_eq_iff {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (c u : Fin N → ℝ) (β du : Fin d → Fin N → ℝ) :
    hermiteDesignMatrixFlat Φ ε z *ᵥ hermitePackVecFlat c β = hermitePackVecFlat u du ↔
      (∀ i, hermiteInterpolant Φ ε z c β (z i) = u i) ∧
        (∀ m i, fderiv ℝ (hermiteInterpolant Φ ε z c β) (z i) (EuclideanSpace.single m 1) =
          du m i) := by
  rw [← hermiteDesignMatrix_mulVec_eq_iff hΦ]
  have hcomp : ((hermitePackVec c β ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv.symm.symm) =
      hermitePackVec c β := by
    ext x
    simp
  constructor
  · intro h
    ext p
    have hp := congr_fun h (finProdFinEquiv p)
    simp only [hermiteDesignMatrixFlat_def, hermitePackVecFlat_def, reindex_apply,
      submatrix_mulVec_equiv, hcomp, Function.comp_apply, Equiv.symm_apply_apply] at hp
    exact hp
  · intro h
    ext k
    simp only [hermiteDesignMatrixFlat_def, hermitePackVecFlat_def, reindex_apply,
      submatrix_mulVec_equiv, hcomp, Function.comp_apply]
    exact congr_fun h (finProdFinEquiv.symm k)

/-- Unpack the function-value coefficient block $c \in \mathbb{R}^N$ from a derivative-major
packed vector on $\mathrm{Fin}(d + 1) \times \mathrm{Fin}\,N$. -/
def hermiteUnpackC {d N : ℕ} (v : Fin (d + 1) × Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ v (0, i)

/-- Unpack the gradient coefficient block $\beta \in \mathbb{R}^{d \times N}$ from a
derivative-major packed vector on $\mathrm{Fin}(d + 1) \times \mathrm{Fin}\,N$. -/
def hermiteUnpackBeta {d N : ℕ} (v : Fin (d + 1) × Fin N → ℝ) : Fin d → Fin N → ℝ :=
  fun m i ↦ v (m.succ, i)

/-- Round-trip identity: repacking unpacked $(c, \beta)$ recovers the original vector. -/
@[simp]
theorem hermitePackVec_unpack {d N : ℕ} (v : Fin (d + 1) × Fin N → ℝ) :
    hermitePackVec (hermiteUnpackC v) (hermiteUnpackBeta v) = v := by
  ext ⟨m, i⟩
  refine Fin.cases ?_ ?_ m
  · rfl
  · intro m'
    rfl

/-- Round-trip identity: unpacking the $c$-block of `hermitePackVec c β` recovers `c`. -/
@[simp]
theorem hermiteUnpackC_pack {d N : ℕ} (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ) :
    hermiteUnpackC (hermitePackVec c β) = c :=
  rfl

/-- Round-trip identity: unpacking the $\beta$-block of `hermitePackVec c β` recovers `β`. -/
@[simp]
theorem hermiteUnpackBeta_pack {d N : ℕ} (c : Fin N → ℝ) (β : Fin d → Fin N → ℝ) :
    hermiteUnpackBeta (hermitePackVec c β) = β :=
  rfl

/-- **Existence and uniqueness of gradient-enhanced Hermite interpolant coefficients**:
when the radial profile $r \mapsto \Phi(\varepsilon \|r\|)$ is $C^2$ and the Hermite design matrix
$\mathbf{B}$ is nonsingular, any prescribed nodal values $u_i$ and partial derivatives
$(\partial u)_{m,i}$ admit unique coefficients $(c, \beta)$ for `hermiteInterpolant`. -/
theorem existsUnique_hermiteInterpolant_coeffs {d N : ℕ} {Φ : ℝ → ℝ} {ε : ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContDiff ℝ 2 (radialProfileEval (d := d) Φ ε))
    (hB : IsUnit (hermiteDesignMatrix Φ ε z))
    (u : Fin N → ℝ) (du : Fin d → Fin N → ℝ) :
    ∃! p : (Fin N → ℝ) × (Fin d → Fin N → ℝ),
      (∀ i, hermiteInterpolant Φ ε z p.1 p.2 (z i) = u i) ∧
        (∀ m i, fderiv ℝ (hermiteInterpolant Φ ε z p.1 p.2) (z i) (EuclideanSpace.single m 1) =
          du m i) := by
  set B := hermiteDesignMatrix Φ ε z
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  set v : Fin (d + 1) × Fin N → ℝ := B⁻¹ *ᵥ hermitePackVec u du
  refine ⟨(hermiteUnpackC v, hermiteUnpackBeta v), ?_, ?_⟩
  · dsimp only
    rw [← hermiteDesignMatrix_mulVec_eq_iff hΦ, hermitePackVec_unpack]
    simp only [v, B, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rintro ⟨c, β⟩ hq
    have hsys : B *ᵥ hermitePackVec c β = hermitePackVec u du :=
      (hermiteDesignMatrix_mulVec_eq_iff hΦ z c u β du).mpr hq
    have hpack : hermitePackVec c β = v := by
      calc
        hermitePackVec c β = (1 : Matrix (Fin (d + 1) × Fin N) _ ℝ) *ᵥ hermitePackVec c β := by
          rw [Matrix.one_mulVec]
        _ = (B⁻¹ * B) *ᵥ hermitePackVec c β := by rw [Matrix.nonsing_inv_mul _ hdet]
        _ = B⁻¹ *ᵥ (B *ᵥ hermitePackVec c β) := by rw [Matrix.mulVec_mulVec]
        _ = v := by rw [hsys]
    exact Prod.ext
      (by rw [← hermiteUnpackC_pack c β, hpack])
      (by rw [← hermiteUnpackBeta_pack c β, hpack])

end DesignMatrix

/-! ### 4. Concrete Non-Vacuity Witness ($d = 1, N = 2$ Gaussian RBF) -/

section Gaussian1DWitness

/-- On $\mathbb{R}^1$ with unit shape parameter $\varepsilon = 1$, the Gaussian radial profile
evaluates to $r \mapsto \exp(-(r_0)^2)$. -/
theorem gaussian1D_radialProfileEval (r : EuclideanSpace ℝ (Fin 1)) :
    radialProfileEval gaussianRBF 1 r = Real.exp (-(r 0) ^ 2) := by
  rw [radialProfileEval_def, gaussianRBF_def, one_mul]
  congr 1
  have hnorm : ‖r‖ ^ 2 = (r 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  rw [hnorm]

private noncomputable def coordZeroCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

@[simp]
private theorem coordZeroCLM_apply (r : EuclideanSpace ℝ (Fin 1)) :
    coordZeroCLM r = r 0 :=
  rfl

/-- Smoothness ($C^2$) of the 1D unit-scale Gaussian radial profile on $\mathbb{R}^1$. -/
theorem contDiff_gaussian1D_radialProfileEval :
    ContDiff ℝ 2 (radialProfileEval (d := 1) gaussianRBF 1) := by
  have heq : radialProfileEval (d := 1) gaussianRBF 1 =
      fun r : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(coordZeroCLM r) ^ 2) := by
    ext r
    exact gaussian1D_radialProfileEval r
  rw [heq]
  exact ((coordZeroCLM.contDiff.pow 2).neg).exp

private theorem hasDerivAt_gaussian1D_scalar (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * t)) t := by
    have hpow := (hasDerivAt_pow 2 t).neg
    convert hpow using 1
    ring
  have h2 := (Real.hasDerivAt_exp (-t ^ 2)).comp t h1
  convert h2 using 1
  · rfl
  · ring

private theorem hasDerivAt_gaussian1D_scalar_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -2 * x * Real.exp (-x ^ 2))
      ((4 * t ^ 2 - 2) * Real.exp (-t ^ 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2)
  have h2 := hasDerivAt_gaussian1D_scalar t
  have hprod := h1.mul h2
  convert hprod using 1
  ring

/-- Closed-form first partial derivative of the 1D unit-scale Gaussian radial profile:
$\Phi'_0(\|r\|) = -2 r_0 \exp(-r_0^2)$. -/
theorem gaussian1D_radialPartial₁ (r : EuclideanSpace ℝ (Fin 1)) :
    radialPartial₁ gaussianRBF 1 0 r = -2 * r 0 * Real.exp (-(r 0) ^ 2) := by
  have hcomp : HasFDerivAt (radialProfileEval (d := 1) gaussianRBF 1)
      ((-2 * r 0 * Real.exp (-(r 0) ^ 2)) • coordZeroCLM) r := by
    have h := (hasDerivAt_gaussian1D_scalar (r 0)).comp_hasFDerivAt r coordZeroCLM.hasFDerivAt
    convert h using 1
    ext v
    exact gaussian1D_radialProfileEval v
  rw [radialPartial₁_def, hcomp.fderiv, smul_apply, coordZeroCLM_apply]
  simp

/-- Closed-form second partial derivative of the 1D unit-scale Gaussian radial profile:
$\Phi''_{0,0}(\|r\|) = (4 r_0^2 - 2) \exp(-r_0^2)$. -/
theorem gaussian1D_radialPartial₂ (r : EuclideanSpace ℝ (Fin 1)) :
    radialPartial₂ gaussianRBF 1 0 0 r = (4 * (r 0) ^ 2 - 2) * Real.exp (-(r 0) ^ 2) := by
  have hcomp : HasFDerivAt (fun y ↦ radialPartial₁ gaussianRBF 1 0 y)
      (((4 * (r 0) ^ 2 - 2) * Real.exp (-(r 0) ^ 2)) • coordZeroCLM) r := by
    have h := (hasDerivAt_gaussian1D_scalar_deriv (r 0)).comp_hasFDerivAt r
      coordZeroCLM.hasFDerivAt
    convert h using 1
    ext v
    exact gaussian1D_radialPartial₁ v
  rw [radialPartial₂_def, hcomp.fderiv, smul_apply, coordZeroCLM_apply]
  simp

/-- Two distinct nodes $z_0 = 0, z_1 = 1 \in \mathbb{R}^1$ for the $d = 1, N = 2$ Hermite
design matrix witness. -/
noncomputable def gaussian1DNodes : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![0, EuclideanSpace.single 0 1]

private theorem exp_neg_one_lt_two_fifths : Real.exp (-1) < 2 / 5 := by
  have hsum : (∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / Nat.factorial i) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hexp1 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  norm_num
  linarith

/-- **Positive definiteness of the $4 \times 4$ gradient-enhanced Gaussian Hermite design matrix**
for $d = 1, N = 2, \varepsilon = 1$, and nodes $z_0 = 0, z_1 = 1$:
`hermiteDesignMatrix gaussianRBF 1 gaussian1DNodes` is strictly positive definite, establishing
joint non-vacuity of the Hermite design matrix construction. -/
theorem gaussian1DHermiteMatrix_posDef :
    (hermiteDesignMatrix gaussianRBF 1 gaussian1DNodes).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hHerm : (hermiteDesignMatrix gaussianRBF 1 gaussian1DNodes).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hermiteDesignMatrix_isSymm contDiff_gaussian1D_radialProfileEval gaussian1DNodes
  refine ⟨hHerm, ?_⟩
  intro x hx
  set e : ℝ := Real.exp (-1)
  have he_pos : 0 < e := Real.exp_pos (-1)
  have he_lt : e < 2 / 5 := exp_neg_one_lt_two_fifths
  set x0 : ℝ := x (0, 0)
  set x1 : ℝ := x (0, 1)
  set y0 : ℝ := x (1, 0)
  set y1 : ℝ := x (1, 1)
  have h1 : (1 : Fin (1 + 1)) = (0 : Fin 1).succ := rfl
  have hz0 : (gaussian1DNodes 0).ofLp 0 = 0 := by simp [gaussian1DNodes]
  have hz1 : (gaussian1DNodes 1).ofLp 0 = 1 := by simp [gaussian1DNodes]
  have hquad : star x ⬝ᵥ (hermiteDesignMatrix gaussianRBF 1 gaussian1DNodes *ᵥ x) =
      x0 ^ 2 + x1 ^ 2 + 2 * y0 ^ 2 + 2 * y1 ^ 2 +
        2 * e * x0 * x1 - 4 * e * x0 * y1 + 4 * e * x1 * y0 - 4 * e * y0 * y1 := by
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one, hermiteDesignMatrix_apply]
    simp only [h1, hermiteBlockEntry_zero_zero, hermiteBlockEntry_zero_succ,
      hermiteBlockEntry_succ_zero, hermiteBlockEntry_succ_succ,
      gaussian1D_radialProfileEval, gaussian1D_radialPartial₁, gaussian1D_radialPartial₂,
      PiLp.sub_apply]
    simp only [Fin.succ_zero_eq_one]
    rw [hz0, hz1]
    norm_num [e]
    ring
  have hc1 : 0 < 1 - 3 * e ^ 2 := by nlinarith only [he_pos, he_lt]
  have hc2 : 0 < 2 - 12 * e ^ 2 + 2 * e ^ 4 := by nlinarith only [he_pos, he_lt, sq_nonneg e]
  have hsos : (1 - 3 * e ^ 2) *
      (x0 ^ 2 + x1 ^ 2 + 2 * y0 ^ 2 + 2 * y1 ^ 2 +
        2 * e * x0 * x1 - 4 * e * x0 * y1 + 4 * e * x1 * y0 - 4 * e * y0 * y1) =
      2 * (1 - 3 * e ^ 2) * (y0 + e * (x1 - y1)) ^ 2 +
        (1 - 3 * e ^ 2) * (x0 + e * (x1 - 2 * y1)) ^ 2 +
        ((1 - 3 * e ^ 2) * x1 + 4 * e ^ 2 * y1) ^ 2 +
        (2 - 12 * e ^ 2 + 2 * e ^ 4) * y1 ^ 2 := by
    ring
  by_contra hle
  push Not at hle
  rw [hquad] at hle
  have hnonpos : (1 - 3 * e ^ 2) *
      (x0 ^ 2 + x1 ^ 2 + 2 * y0 ^ 2 + 2 * y1 ^ 2 +
        2 * e * x0 * x1 - 4 * e * x0 * y1 + 4 * e * x1 * y0 - 4 * e * y0 * y1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc1) hle
  rw [hsos] at hnonpos
  have ht1 : 0 ≤ 2 * (1 - 3 * e ^ 2) * (y0 + e * (x1 - y1)) ^ 2 := by positivity
  have ht2 : 0 ≤ (1 - 3 * e ^ 2) * (x0 + e * (x1 - 2 * y1)) ^ 2 := by positivity
  have ht3 : 0 ≤ ((1 - 3 * e ^ 2) * x1 + 4 * e ^ 2 * y1) ^ 2 := sq_nonneg _
  have ht4 : 0 ≤ (2 - 12 * e ^ 2 + 2 * e ^ 4) * y1 ^ 2 := by positivity
  have ht4_zero : (2 - 12 * e ^ 2 + 2 * e ^ 4) * y1 ^ 2 = 0 := by
    linarith only [hnonpos, ht1, ht2, ht3, ht4]
  have hy1_sq : y1 ^ 2 = 0 := (mul_eq_zero.mp ht4_zero).resolve_left (ne_of_gt hc2)
  have hy1 : y1 = 0 := sq_eq_zero_iff.mp hy1_sq
  have hx1_sq : ((1 - 3 * e ^ 2) * x1 + 4 * e ^ 2 * y1) ^ 2 = 0 := by
    linarith only [hnonpos, ht1, ht2, ht3, ht4]
  rw [hy1, mul_zero, add_zero] at hx1_sq
  have hx1 : x1 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp hx1_sq)).resolve_left (ne_of_gt hc1)
  have ht2_zero : (1 - 3 * e ^ 2) * (x0 + e * (x1 - 2 * y1)) ^ 2 = 0 := by
    linarith only [hnonpos, ht1, ht2, ht3, ht4]
  have hx0_sq : (x0 + e * (x1 - 2 * y1)) ^ 2 = 0 :=
    (mul_eq_zero.mp ht2_zero).resolve_left (ne_of_gt hc1)
  rw [hx1, hy1] at hx0_sq
  have hx0 : x0 = 0 := by
    have h0 := sq_eq_zero_iff.mp hx0_sq
    linarith only [h0]
  have ht1_zero : 2 * (1 - 3 * e ^ 2) * (y0 + e * (x1 - y1)) ^ 2 = 0 := by
    linarith only [hnonpos, ht1, ht2, ht3, ht4]
  have hy0_sq : (y0 + e * (x1 - y1)) ^ 2 = 0 :=
    (mul_eq_zero.mp ht1_zero).resolve_left (by linarith only [hc1])
  rw [hx1, hy1] at hy0_sq
  have hy0 : y0 = 0 := by
    have h0 := sq_eq_zero_iff.mp hy0_sq
    linarith only [h0]
  apply hx
  ext ⟨m, i⟩
  fin_cases m <;> fin_cases i
  · exact hx0
  · exact hx1
  · exact hy0
  · exact hy1

/-- Unique solvability witness for the $1\mathrm{D}$ unit-scale Gaussian Hermite interpolant at
the two nodes `gaussian1DNodes`. -/
theorem existsUnique_gaussian1DHermiteInterpolant (u : Fin 2 → ℝ) (du : Fin 1 → Fin 2 → ℝ) :
    ∃! p : (Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ),
      (∀ i, hermiteInterpolant gaussianRBF 1 gaussian1DNodes p.1 p.2 (gaussian1DNodes i) = u i) ∧
        (∀ m i, fderiv ℝ (hermiteInterpolant gaussianRBF 1 gaussian1DNodes p.1 p.2)
          (gaussian1DNodes i) (EuclideanSpace.single m 1) = du m i) :=
  existsUnique_hermiteInterpolant_coeffs contDiff_gaussian1D_radialProfileEval
    gaussian1DHermiteMatrix_posDef.isUnit u du

end Gaussian1DWitness

end Papers.arxiv_2104_06291
