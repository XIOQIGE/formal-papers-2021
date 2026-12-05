module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan Stipanović, "DN-ADMM: Distributed
Newton ADMM for Multi-agent Optimization", arXiv:2109.14243v1, https://arxiv.org/abs/2109.14243.
Original paper copyright (c) 2021 Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan
Stipanović, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Calculus.Gradient

import TauCeti.Analysis.Convex.Hessian

/-!
# Smooth Second-Order Convexity, Proximal Calculus, and Local LASSO Objectives for DN-ADMM

This module develops the smooth second-order calculus, nonsmooth proximal operator and Moreau
envelope properties, canonical indicator and coordinate $\ell_1$ proximal formulas, and distributed
LASSO local quadratic objectives underlying Distributed Newton ADMM (`DNADMM`).

## Main declarations

* `DNADMM.hessianOp`, `DNADMM.hessianMatrix`, `DNADMM.toEuclideanLin_hessianMatrix`,
  `DNADMM.inner_hessianMatrix_eq`, `DNADMM.isHermitian_hessianMatrix`,
  `DNADMM.isSymm_hessianMatrix`, `DNADMM.loewner_hessianMatrix_iff`: Euclidean Hessian continuous
  linear operator and matrix representation, symmetry via Schwarz's theorem, and Loewner order
  characterization by Rayleigh inner-product bounds.
* `DNADMM.HasBoundedHessianSingle`, `DNADMM.IsTwiceDiffBoundedHessian`: uniform positive Loewner
  Hessian bounds $m_f I \preceq \nabla^2 f^i(x) \preceq M_f I$ for a single function and for an
  $n$-agent family, together with strong convexity (`HasBoundedHessianSingle.strongConvexOn`),
  quadratic Taylor bounds (`HasBoundedHessianSingle.quadratic_lower_bound`,
  `HasBoundedHessianSingle.quadratic_upper_bound`), gradient monotonicity and Lipschitz continuity
  (`HasBoundedHessianSingle.inner_gradient_sub_ge`, `HasBoundedHessianSingle.norm_hessianOp_le`,
  `HasBoundedHessianSingle.lipschitzWith_gradient`, `HasBoundedHessianSingle.norm_gradient_sub_le`),
  second-order linearization residual bound
  (`HasBoundedHessianSingle.norm_gradient_add_hessian_sub_le`), and Nesterov's co-coercivity
  inequality (`HasBoundedHessianSingle.nesterov_cocoercivity`).
* `DNADMM.IsClosedProperConvex`, `DNADMM.isClosedProperConvex_coe`,
  `DNADMM.inner_sub_nonneg_of_mem_subdifferential`, `DNADMM.proxOp`, `DNADMM.moreauEnv`:
  closed proper convex extended-real functionals on $\mathbb{R}^d$, subdifferential monotonicity,
  proximal operator $\mathrm{prox}_{\mu g}$, and Moreau envelope $M_{\mu g}$, with unique minimizer
  characterization (`DNADMM.eq_proxOp_iff_forall_le`, `DNADMM.existsUnique_proxOp_minimizer`),
  envelope attainment (`DNADMM.moreauEnv_eq`, `DNADMM.moreauEnv_coe_eq`), subgradient optimality
  (`DNADMM.inv_mu_smul_sub_mem_subdifferential_proxOp`), $1$-Lipschitz nonexpansiveness
  (`DNADMM.lipschitzWith_proxOp`, `DNADMM.norm_proxOp_sub_le`), and almost-everywhere
  differentiability (`DNADMM.ae_differentiableAt_proxOp`).
* `DNADMM.indicatorEReal`, `DNADMM.isClosedProperConvex_indicatorEReal`,
  `DNADMM.proxOp_indicatorEReal_mem`, `DNADMM.norm_sub_proxOp_indicatorEReal_sq_le`,
  `DNADMM.eq_proxOp_indicatorEReal_iff`, `DNADMM.proxOp_indicatorEReal_eq_of_pos`,
  `DNADMM.l1NormEReal`, `DNADMM.isClosedProperConvex_l1NormEReal`,
  `DNADMM.proxOp_l1NormEReal_apply`, `DNADMM.proxOp_l1NormEReal_eq_sign_mul_max`: metric projection
  onto nonempty closed convex sets and coordinatewise soft-thresholding for the $\ell_1$ norm.
* `DNADMM.lassoLocalCost`, `DNADMM.differentiable_lassoLocalCost`,
  `DNADMM.gradient_lassoLocalCost`, `DNADMM.differentiable_gradient_lassoLocalCost`,
  `DNADMM.hessianMatrix_lassoLocalCost`, `DNADMM.isTwiceDiffBoundedHessian_lassoLocalCost`:
  distributed LASSO local least-squares cost $\frac{1}{2}\|A_i x - b_i\|^2$ and its gradient,
  Hessian $A_i^\top A_i$, and multi-agent bounded-Hessian verification.

## Source correspondence

Read against `work.tex`:

* Section II-A, Assumption 1, `\label{4}` (lines 121–125): `DNADMM.hessianOp`,
  `DNADMM.hessianMatrix`, `DNADMM.loewner_hessianMatrix_iff`, `DNADMM.HasBoundedHessianSingle`,
  `DNADMM.HasBoundedHessianSingle.strongConvexOn`,
  `DNADMM.HasBoundedHessianSingle.lipschitzWith_gradient`, `DNADMM.IsTwiceDiffBoundedHessian`.
* Section II-B, `\label{5b}` (lines 126–144): `DNADMM.IsClosedProperConvex`,
  `DNADMM.proxOp`, `DNADMM.moreauEnv`, `DNADMM.eq_proxOp_iff_forall_le`,
  `DNADMM.existsUnique_proxOp_minimizer`, `DNADMM.moreauEnv_eq`, `DNADMM.lipschitzWith_proxOp`,
  `DNADMM.ae_differentiableAt_proxOp`, `DNADMM.indicatorEReal`,
  `DNADMM.norm_sub_proxOp_indicatorEReal_sq_le`, `DNADMM.l1NormEReal`,
  `DNADMM.proxOp_l1NormEReal_eq_sign_mul_max`.
* Section IV, Assumption 2 (lines 301–304): `DNADMM.IsClosedProperConvex`,
  `DNADMM.inner_sub_nonneg_of_mem_subdifferential`,
  `DNADMM.inv_mu_smul_sub_mem_subdifferential_proxOp`.
* Section IV, `\label{30}` (lines 352–360):
  `DNADMM.HasBoundedHessianSingle.nesterov_cocoercivity`.
* Section V (lines 479–483): `DNADMM.lassoLocalCost`, `DNADMM.gradient_lassoLocalCost`,
  `DNADMM.hessianMatrix_lassoLocalCost`, `DNADMM.isTwiceDiffBoundedHessian_lassoLocalCost`.
* Appendix D, `\label{comp1}` (lines 650–655):
  `DNADMM.HasBoundedHessianSingle.norm_gradient_add_hessian_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2109_14243

/-! ### 1. Smooth second-order calculus and bounded-Hessian strongly convex functions -/

section HessianOp

variable {ι : Type*} [Fintype ι]

/-- The Euclidean Hessian operator of $\varphi : \mathbb{R}^\iota \to \mathbb{R}$ at $x$, defined as
the Fréchet derivative of its gradient $\nabla \varphi$ at $x$. -/
noncomputable def hessianOp (φ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  fderiv ℝ (∇ φ) x

/-- Definitional formula for `DNADMM.hessianOp`. -/
lemma hessianOp_def (φ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    hessianOp φ x = fderiv ℝ (∇ φ) x := rfl

/-- Evaluating `DNADMM.hessianOp` on a direction $v$ applies `fderiv ℝ (∇ φ) x` to $v$. -/
@[simp, grind =]
lemma hessianOp_apply (φ : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    hessianOp φ x v = fderiv ℝ (∇ φ) x v := rfl

private lemma dotProduct_self_eq_norm_sq (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]

private lemma hasGradientAt_sub_quad {c : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : Differentiable ℝ φ) (u : EuclideanSpace ℝ ι) :
    HasGradientAt (fun z : EuclideanSpace ℝ ι ↦ φ z - c / 2 * ‖z‖ ^ 2) (∇ φ u - c • u) u := by
  have hq : HasGradientAt (fun z : EuclideanSpace ℝ ι ↦ c / 2 * ‖z‖ ^ 2) (c • u) u := by
    simpa only [add_zero] using
      TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ ι) c 0 u
  rw [hasGradientAt_iff_hasFDerivAt] at hq ⊢
  exact ((hφ u).hasGradientAt.hasFDerivAt.sub hq).congr_fderiv (by ext v; simp)

private lemma hasGradientAt_quad_sub {c : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : Differentiable ℝ φ) (u : EuclideanSpace ℝ ι) :
    HasGradientAt (fun z : EuclideanSpace ℝ ι ↦ c / 2 * ‖z‖ ^ 2 - φ z) (c • u - ∇ φ u) u := by
  have hq : HasGradientAt (fun z : EuclideanSpace ℝ ι ↦ c / 2 * ‖z‖ ^ 2) (c • u) u := by
    simpa only [add_zero] using
      TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ ι) c 0 u
  rw [hasGradientAt_iff_hasFDerivAt] at hq ⊢
  exact (hq.sub (hφ u).hasGradientAt.hasFDerivAt).congr_fderiv (by ext v; simp)

private lemma norm_sq_sub_norm_sq_sub_two_inner (x y : EuclideanSpace ℝ ι) :
    ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 := by
  have hy : ‖y‖ ^ 2 = ‖x + (y - x)‖ ^ 2 := congrArg (fun v ↦ ‖v‖ ^ 2) (add_sub_cancel x y).symm
  rw [hy, norm_add_sq_real]
  ring

private lemma inner_sub_sub_eq (x y u w : EuclideanSpace ℝ ι) :
    ⟪x - y, u - w⟫_ℝ = -⟪u, y - x⟫_ℝ - ⟪w, x - y⟫_ℝ := by
  have hxy : y - x = -(x - y) := by abel
  rw [inner_sub_right, real_inner_comm u (x - y), real_inner_comm w (x - y), hxy, inner_neg_right]
  ring

private lemma opNorm_le_of_isSymmetric_of_inner_bounds
    {T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} {M : ℝ} (hM : 0 ≤ M)
    (hsym : (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric)
    (hb : ∀ v : EuclideanSpace ℝ ι, -M * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ ∧ ⟪T v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) :
    ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦ ?_
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne (T u) 0 with hTu | hTu
  · rw [hTu, norm_zero]
    positivity
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
  set u₁ : EuclideanSpace ℝ ι := ‖u‖⁻¹ • u
  set w : EuclideanSpace ℝ ι := ‖T u‖⁻¹ • T u
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTu_pos.le), inv_mul_cancel₀ hTu_pos.ne']
  have hpol : ⟪T (u₁ + w), u₁ + w⟫_ℝ - ⟪T (u₁ - w), u₁ - w⟫_ℝ = 4 * ⟪T u₁, w⟫_ℝ := by
    have hwu : ⟪T w, u₁⟫_ℝ = ⟪T u₁, w⟫_ℝ := by
      rw [hsym.apply_clm w u₁, real_inner_comm (T u₁) w]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hwu]
    ring
  have hpar : ‖u₁ + w‖ ^ 2 + ‖u₁ - w‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hu₁_norm, hw_norm]
    ring
  have h1 : ⟪T u₁, w⟫_ℝ ≤ M := by nlinarith [(hb (u₁ + w)).2, (hb (u₁ - w)).1]
  have heval : ⟪T u₁, w⟫_ℝ = ‖T u‖ / ‖u‖ := by
    simp only [u₁, w, map_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [hu_pos.ne', hTu_pos.ne']
  rwa [heval, div_le_iff₀ hu_pos] at h1

end HessianOp

section HessianMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The $\iota \times \iota$ Hessian matrix of $\varphi : \mathbb{R}^\iota \to \mathbb{R}$ at $x$ in
the standard Euclidean basis, with $(i, j)$-entry $(\nabla^2 \varphi(x) e_j)_i$. -/
noncomputable def hessianMatrix (φ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (hessianOp φ x (EuclideanSpace.single j 1)) i

/-- Definitional formula for `DNADMM.hessianMatrix`. -/
lemma hessianMatrix_def (φ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    hessianMatrix φ x = Matrix.of fun i j ↦ (hessianOp φ x (EuclideanSpace.single j 1)) i := rfl

/-- Entrywise evaluation of `DNADMM.hessianMatrix`. -/
@[simp, grind =]
lemma hessianMatrix_apply (φ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    hessianMatrix φ x i j = (hessianOp φ x (EuclideanSpace.single j 1)) i := rfl

/-- Applying the Euclidean linear map of `hessianMatrix φ x` recovers `hessianOp φ x`. -/
theorem toEuclideanLin_hessianMatrix (φ : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (hessianMatrix φ x) v = hessianOp φ x v := by
  have hv : ∑ j : ι, v j • EuclideanSpace.single j (1 : ℝ) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun ι ℝ).sum_repr v
  ext i
  conv_rhs => rw [← hv]
  rw [map_sum]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    hessianMatrix_apply, hessianOp_apply, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The Euclidean inner product against `Matrix.toEuclideanLin (hessianMatrix φ x) u` agrees with
the inner product against `hessianOp φ x u`. -/
theorem inner_hessianMatrix_eq (φ : EuclideanSpace ℝ ι → ℝ) (x u v : EuclideanSpace ℝ ι) :
    ⟪Matrix.toEuclideanLin (hessianMatrix φ x) u, v⟫_ℝ = ⟪hessianOp φ x u, v⟫_ℝ := by
  rw [toEuclideanLin_hessianMatrix]

/-- If $\varphi$ is differentiable everywhere and $\nabla \varphi$ is differentiable at $x$, then
`hessianMatrix φ x` is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_hessianMatrix {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hφ : Differentiable ℝ φ) (hgrad : DifferentiableAt ℝ (∇ φ) x) :
    (hessianMatrix φ x).IsSymm := by
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall fun y ↦ hφ y) hgrad.hasFDerivAt
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  have hij := hsymm.apply_clm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  change ⟪hessianOp φ x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
    ⟪EuclideanSpace.single i 1, hessianOp φ x (EuclideanSpace.single j 1)⟫_ℝ at hij
  simpa only [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left, conj_trivial,
    one_mul, Matrix.transpose_apply, hessianMatrix_apply] using hij

/-- If $\varphi$ is differentiable everywhere and $\nabla \varphi$ is differentiable at $x$, then
`hessianMatrix φ x` is Hermitian (`Matrix.IsHermitian`). -/
theorem isHermitian_hessianMatrix {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hφ : Differentiable ℝ φ) (hgrad : DifferentiableAt ℝ (∇ φ) x) :
    (hessianMatrix φ x).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact isSymm_hessianMatrix hφ hgrad

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin (M : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ⟪Matrix.toEuclideanLin M v, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]

/-- **Loewner order characterization of Hessian bounds**: for a Hermitian `hessianMatrix φ x`, the
two-sided matrix inequality $m_f I \preceq \nabla^2 \varphi(x) \preceq M_f I$ holds if and only if
every $v \in \mathbb{R}^\iota$ satisfies
$m_f \|v\|^2 \le \langle \nabla^2 \varphi(x) v, v \rangle \le M_f \|v\|^2$. -/
theorem loewner_hessianMatrix_iff {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {m_f M_f : ℝ} (hH : (hessianMatrix φ x).IsHermitian) :
    (m_f • (1 : Matrix ι ι ℝ) ≤ hessianMatrix φ x ∧
        hessianMatrix φ x ≤ M_f • (1 : Matrix ι ι ℝ)) ↔
      ∀ v : EuclideanSpace ℝ ι,
        m_f * ‖v‖ ^ 2 ≤ ⟪hessianOp φ x v, v⟫_ℝ ∧ ⟪hessianOp φ x v, v⟫_ℝ ≤ M_f * ‖v‖ ^ 2 := by
  have hsym : (hessianMatrix φ x).IsSymm := Matrix.isHermitian_iff_isSymm.mp hH
  have hH_lo : (hessianMatrix φ x - m_f • (1 : Matrix ι ι ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hsym.eq]
  have hH_hi : (M_f • (1 : Matrix ι ι ℝ) - hessianMatrix φ x).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hsym.eq]
  rw [Matrix.le_iff, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [hH_lo, hH_hi, true_and, star_trivial]
  constructor
  · rintro ⟨hlo, hhi⟩ v
    have h1 := hlo v.ofLp
    have h2 := hhi v.ofLp
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_mulVec_eq_inner_toEuclideanLin,
      inner_hessianMatrix_eq, dotProduct_self_eq_norm_sq] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro hv
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨h1, _⟩ := hv (WithLp.toLp 2 w)
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hw1 := dotProduct_mulVec_eq_inner_toEuclideanLin (hessianMatrix φ x) (WithLp.toLp 2 w)
      have hw2 := dotProduct_self_eq_norm_sq (WithLp.toLp 2 w)
      rw [WithLp.ofLp_toLp] at hw1 hw2
      rw [hw1, inner_hessianMatrix_eq, hw2]
      linarith
    · obtain ⟨_, h2⟩ := hv (WithLp.toLp 2 w)
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hw1 := dotProduct_mulVec_eq_inner_toEuclideanLin (hessianMatrix φ x) (WithLp.toLp 2 w)
      have hw2 := dotProduct_self_eq_norm_sq (WithLp.toLp 2 w)
      rw [WithLp.ofLp_toLp] at hw1 hw2
      rw [hw1, inner_hessianMatrix_eq, hw2]
      linarith

/-- Twice-differentiable function $\varphi : \mathbb{R}^\iota \to \mathbb{R}$ with uniform positive
Loewner Hessian bounds $0 < m_f$, $0 < M_f$, and
$m_f I \preceq \nabla^2 \varphi(x) \preceq M_f I$ for all $x \in \mathbb{R}^\iota$. -/
def HasBoundedHessianSingle (m_f M_f : ℝ) (φ : EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 < m_f ∧ 0 < M_f ∧ Differentiable ℝ φ ∧ Differentiable ℝ (∇ φ) ∧
    ∀ x : EuclideanSpace ℝ ι,
      m_f • (1 : Matrix ι ι ℝ) ≤ hessianMatrix φ x ∧
        hessianMatrix φ x ≤ M_f • (1 : Matrix ι ι ℝ)

/-- Definitional expansion of `DNADMM.HasBoundedHessianSingle`. -/
theorem hasBoundedHessianSingle_def (m_f M_f : ℝ) (φ : EuclideanSpace ℝ ι → ℝ) :
    HasBoundedHessianSingle m_f M_f φ ↔
      0 < m_f ∧ 0 < M_f ∧ Differentiable ℝ φ ∧ Differentiable ℝ (∇ φ) ∧
        ∀ x : EuclideanSpace ℝ ι,
          m_f • (1 : Matrix ι ι ℝ) ≤ hessianMatrix φ x ∧
            hessianMatrix φ x ≤ M_f • (1 : Matrix ι ι ℝ) := Iff.rfl

/-- Simp characterization of `DNADMM.HasBoundedHessianSingle`. -/
@[simp, grind =]
theorem hasBoundedHessianSingle_iff {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ} :
    HasBoundedHessianSingle m_f M_f φ ↔
      0 < m_f ∧ 0 < M_f ∧ Differentiable ℝ φ ∧ Differentiable ℝ (∇ φ) ∧
        ∀ x : EuclideanSpace ℝ ι,
          m_f • (1 : Matrix ι ι ℝ) ≤ hessianMatrix φ x ∧
            hessianMatrix φ x ≤ M_f • (1 : Matrix ι ι ℝ) := Iff.rfl

namespace HasBoundedHessianSingle

/-- Quadratic-form Rayleigh bounds $m_f \|v\|^2 \le \langle \nabla^2 \varphi(x) v, v \rangle \le
M_f \|v\|^2$ under `HasBoundedHessianSingle`. -/
theorem inner_hessianOp_bounds {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) (x v : EuclideanSpace ℝ ι) :
    m_f * ‖v‖ ^ 2 ≤ ⟪hessianOp φ x v, v⟫_ℝ ∧ ⟪hessianOp φ x v, v⟫_ℝ ≤ M_f * ‖v‖ ^ 2 := by
  have hH := isHermitian_hessianMatrix hφ.2.2.1 (hφ.2.2.2.1 x)
  exact (loewner_hessianMatrix_iff hH).mp (hφ.2.2.2.2 x) v

/-- On a nonempty coordinate index type $\iota$, `HasBoundedHessianSingle m_f M_f φ` implies
$m_f \le M_f$. -/
theorem le_of_nonempty [Nonempty ι] {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) : m_f ≤ M_f := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e := EuclideanSpace.single i₀ (1 : ℝ)
  have he : ‖e‖ ^ 2 = 1 := by simp [e]
  obtain ⟨hlo, hhi⟩ := hφ.inner_hessianOp_bounds 0 e
  rw [he, mul_one] at hlo hhi
  exact hlo.trans hhi

private lemma convexOn_sub_quad {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) :
    ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ ι ↦ φ u - m_f / 2 * ‖u‖ ^ 2) := by
  set ψ : EuclideanSpace ℝ ι → ℝ := fun u ↦ φ u - m_f / 2 * ‖u‖ ^ 2
  have hgrad_eq : ∇ ψ = fun u ↦ ∇ φ u - m_f • u :=
    funext fun u ↦ (hasGradientAt_sub_quad hφ.2.2.1 u).gradient
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun u _ ↦ (hasGradientAt_sub_quad hφ.2.2.1 u).differentiableAt)
    (H := fun u ↦ hessianOp φ u - m_f • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))
    (fun u _ ↦ ?_) (fun u _ v ↦ ?_)
  · rw [hgrad_eq]
    exact (hφ.2.2.2.1 u).hasFDerivAt.sub
      (m_f • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).hasFDerivAt
  · simp only [sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [(hφ.inner_hessianOp_bounds u v).1]

private lemma convexOn_quad_sub {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) :
    ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ ι ↦ M_f / 2 * ‖u‖ ^ 2 - φ u) := by
  set χ : EuclideanSpace ℝ ι → ℝ := fun u ↦ M_f / 2 * ‖u‖ ^ 2 - φ u
  have hgrad_eq : ∇ χ = fun u ↦ M_f • u - ∇ φ u :=
    funext fun u ↦ (hasGradientAt_quad_sub hφ.2.2.1 u).gradient
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun u _ ↦ (hasGradientAt_quad_sub hφ.2.2.1 u).differentiableAt)
    (H := fun u ↦ M_f • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - hessianOp φ u)
    (fun u _ ↦ ?_) (fun u _ v ↦ ?_)
  · rw [hgrad_eq]
    exact ((M_f • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).hasFDerivAt).sub
      (hφ.2.2.2.1 u).hasFDerivAt
  · simp only [sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [(hφ.inner_hessianOp_bounds u v).2]

/-- Lower Hessian bound $m_f I \preceq \nabla^2 \varphi(x)$ implies strong convexity of $\varphi$ on
$\mathbb{R}^\iota$ with parameter $m_f$. -/
theorem strongConvexOn {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) :
    StrongConvexOn Set.univ m_f φ :=
  strongConvexOn_iff_convex.mpr hφ.convexOn_sub_quad

/-- Under `HasBoundedHessianSingle m_f M_f φ`, $\varphi$ is convex on $\mathbb{R}^\iota$. -/
theorem convexOn {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) :
    ConvexOn ℝ Set.univ φ :=
  strongConvexOn_zero.mp (hφ.strongConvexOn.mono hφ.1.le)

/-- Quadratic Taylor lower bound for $\varphi$ under `HasBoundedHessianSingle`:
$\varphi(x) + \langle \nabla \varphi(x), y - x \rangle + \frac{m_f}{2} \|y - x\|^2 \le \varphi(y)$.
-/
theorem quadratic_lower_bound {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) (x y : EuclideanSpace ℝ ι) :
    φ x + ⟪∇ φ x, y - x⟫_ℝ + (m_f / 2) * ‖y - x‖ ^ 2 ≤ φ y := by
  have htan := hφ.convexOn_sub_quad.inner_gradient_sub_le
    (hasGradientAt_sub_quad hφ.2.2.1 x).differentiableAt y
  rw [(hasGradientAt_sub_quad hφ.2.2.1 x).gradient, inner_sub_left, real_inner_smul_left] at htan
  have hsq := congrArg (fun t ↦ m_f / 2 * t) (norm_sq_sub_norm_sq_sub_two_inner x y)
  linarith

/-- Quadratic Taylor upper bound for $\varphi$ under `HasBoundedHessianSingle`:
$\varphi(y) \le \varphi(x) + \langle \nabla \varphi(x), y - x \rangle + \frac{M_f}{2} \|y - x\|^2$.
-/
theorem quadratic_upper_bound {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) (x y : EuclideanSpace ℝ ι) :
    φ y ≤ φ x + ⟪∇ φ x, y - x⟫_ℝ + (M_f / 2) * ‖y - x‖ ^ 2 := by
  have htan := hφ.convexOn_quad_sub.inner_gradient_sub_le
    (hasGradientAt_quad_sub hφ.2.2.1 x).differentiableAt y
  rw [(hasGradientAt_quad_sub hφ.2.2.1 x).gradient, inner_sub_left, real_inner_smul_left] at htan
  have hsq := congrArg (fun t ↦ M_f / 2 * t) (norm_sq_sub_norm_sq_sub_two_inner x y)
  linarith

/-- Strong monotonicity of the gradient $\nabla \varphi$ with modulus $m_f$:
$m_f \|x - y\|^2 \le \langle x - y, \nabla \varphi(x) - \nabla \varphi(y) \rangle$. -/
theorem inner_gradient_sub_ge {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) (x y : EuclideanSpace ℝ ι) :
    m_f * ‖x - y‖ ^ 2 ≤ ⟪x - y, ∇ φ x - ∇ φ y⟫_ℝ := by
  have h1 := hφ.quadratic_lower_bound x y
  have h2 := hφ.quadratic_lower_bound y x
  rw [norm_sub_rev y x] at h1
  have hinner := inner_sub_sub_eq x y (∇ φ x) (∇ φ y)
  linarith

/-- Operator norm bound $\|\nabla^2 \varphi(x)\| \le M_f$ under `HasBoundedHessianSingle`. -/
theorem norm_hessianOp_le {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) (x : EuclideanSpace ℝ ι) :
    ‖hessianOp φ x‖ ≤ M_f := by
  have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall fun y ↦ hφ.2.2.1 y) (hφ.2.2.2.1 x).hasFDerivAt
  refine opNorm_le_of_isSymmetric_of_inner_bounds hφ.2.1.le hsym fun v ↦ ?_
  obtain ⟨hlo, hhi⟩ := hφ.inner_hessianOp_bounds x v
  refine ⟨?_, hhi⟩
  have h0 : 0 ≤ m_f * ‖v‖ ^ 2 := mul_nonneg hφ.1.le (sq_nonneg _)
  have hM : -M_f * ‖v‖ ^ 2 ≤ 0 := by nlinarith [hφ.2.1, sq_nonneg ‖v‖]
  exact hM.trans (h0.trans hlo)

/-- The gradient $\nabla \varphi$ is $M_f$-Lipschitz continuous under `HasBoundedHessianSingle`. -/
theorem lipschitzWith_gradient {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) :
    LipschitzWith (Real.toNNReal M_f) (∇ φ) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) hφ.2.2.2.1 fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M_f hφ.2.1.le]
  exact hφ.norm_hessianOp_le x

/-- Norm Lipschitz bound $\|\nabla \varphi(x) - \nabla \varphi(y)\| \le M_f \|x - y\|$ under
`HasBoundedHessianSingle`. -/
theorem norm_gradient_sub_le {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) (x y : EuclideanSpace ℝ ι) :
    ‖∇ φ x - ∇ φ y‖ ≤ M_f * ‖x - y‖ := by
  simpa only [Real.coe_toNNReal M_f hφ.2.1.le] using hφ.lipschitzWith_gradient.norm_sub_le x y

/-- Second-order linearization residual bound under `HasBoundedHessianSingle`:
$\|\nabla \varphi(x) + \nabla^2 \varphi(x)(y - x) - \nabla \varphi(y)\| \le 2 M_f \|y - x\|$. -/
theorem norm_gradient_add_hessian_sub_le {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) (x y : EuclideanSpace ℝ ι) :
    ‖∇ φ x + Matrix.toEuclideanLin (hessianMatrix φ x) (y - x) - ∇ φ y‖ ≤
      2 * M_f * ‖y - x‖ := by
  rw [toEuclideanLin_hessianMatrix,
    show ∇ φ x + hessianOp φ x (y - x) - ∇ φ y = (∇ φ x - ∇ φ y) + hessianOp φ x (y - x) by abel]
  calc
    ‖(∇ φ x - ∇ φ y) + hessianOp φ x (y - x)‖
        ≤ ‖∇ φ x - ∇ φ y‖ + ‖hessianOp φ x (y - x)‖ := norm_add_le _ _
    _ ≤ M_f * ‖x - y‖ + ‖hessianOp φ x‖ * ‖y - x‖ :=
      add_le_add (hφ.norm_gradient_sub_le x y) ((hessianOp φ x).le_opNorm (y - x))
    _ ≤ M_f * ‖y - x‖ + M_f * ‖y - x‖ := by
      rw [norm_sub_rev x y]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hφ.norm_hessianOp_le x) (norm_nonneg _))
    _ = 2 * M_f * ‖y - x‖ := by ring

/-- **Nesterov's strongly-convex smooth co-coercivity inequality**: for $\varphi$ satisfying
`HasBoundedHessianSingle m_f M_f φ` and all $x, y \in \mathbb{R}^\iota$,
$\frac{m_f M_f}{m_f + M_f} \|x - y\|^2 + \frac{1}{m_f + M_f} \|\nabla \varphi(x) -
\nabla \varphi(y)\|^2 \le \langle x - y, \nabla \varphi(x) - \nabla \varphi(y) \rangle$. -/
theorem nesterov_cocoercivity {m_f M_f : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : HasBoundedHessianSingle m_f M_f φ) (x y : EuclideanSpace ℝ ι) :
    m_f * M_f / (m_f + M_f) * ‖x - y‖ ^ 2 +
        1 / (m_f + M_f) * ‖∇ φ x - ∇ φ y‖ ^ 2 ≤
      ⟪x - y, ∇ φ x - ∇ φ y⟫_ℝ := by
  have hsum_pos : 0 < m_f + M_f := add_pos hφ.1 hφ.2.1
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hnorm_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hmM : m_f ≤ M_f := by
    obtain ⟨hlo, hhi⟩ := hφ.inner_hessianOp_bounds x (x - y)
    exact le_of_mul_le_mul_right (hlo.trans hhi) hnorm_pos
  rcases eq_or_lt_of_le hmM with rfl | hlt
  · -- Equal-bound case `m_f = M_f`: quadratic lower and upper Taylor bounds coincide.
    have hquad_eq : ∀ u z : EuclideanSpace ℝ ι,
        φ z = φ u + ⟪∇ φ u, z - u⟫_ℝ + m_f / 2 * ‖z - u‖ ^ 2 :=
      fun u z ↦ le_antisymm (hφ.quadratic_upper_bound u z) (hφ.quadratic_lower_bound u z)
    let v := (∇ φ x - ∇ φ y) - m_f • (x - y)
    have h1 := hquad_eq x y
    have h2 := hquad_eq y (y + v)
    have h3 := hquad_eq x (y + v)
    rw [add_sub_cancel_left] at h2
    rw [show y + v - x = (y - x) + v by abel, norm_add_sq_real, inner_add_right] at h3
    have hinner_v : ⟪v, v⟫_ℝ = ⟪∇ φ x, v⟫_ℝ - ⟪∇ φ y, v⟫_ℝ + m_f * ⟪y - x, v⟫_ℝ := by
      simp only [v, inner_sub_left, real_inner_smul_left]
      ring
    have hv_sq : ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      linarith
    have hgrad_diff : ∇ φ x - ∇ φ y = m_f • (x - y) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv_sq))
    rw [hgrad_diff, norm_smul, Real.norm_of_nonneg hφ.1.le, mul_pow, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have h_eq : m_f * m_f / (m_f + m_f) * ‖x - y‖ ^ 2 +
        1 / (m_f + m_f) * (m_f ^ 2 * ‖x - y‖ ^ 2) = m_f * ‖x - y‖ ^ 2 := by
      field_simp [hsum_pos.ne']
    exact h_eq.le
  · -- Strict case `m_f < M_f`: Baillon–Haddad co-coercivity on `θ(u) = φ(u) - m_f / 2 * ‖u‖ ^ 2`.
    set θ : EuclideanSpace ℝ ι → ℝ := fun u ↦ φ u - m_f / 2 * ‖u‖ ^ 2
    have hθ_grad : ∀ u, ∇ θ u = ∇ φ u - m_f • u :=
      fun u ↦ (hasGradientAt_sub_quad hφ.2.2.1 u).gradient
    have hθ_diff : ∀ u, DifferentiableAt ℝ θ u :=
      fun u ↦ (hasGradientAt_sub_quad hφ.2.2.1 u).differentiableAt
    set L := M_f - m_f
    have hL : 0 < L := sub_pos.mpr hlt
    have hθ_upper : ∀ u w : EuclideanSpace ℝ ι,
        θ w ≤ θ u + ⟪∇ θ u, w - u⟫_ℝ + (L / 2) * ‖w - u‖ ^ 2 := by
      intro u w
      have hup := hφ.quadratic_upper_bound u w
      have hsq := congrArg (fun t ↦ m_f / 2 * t) (norm_sq_sub_norm_sq_sub_two_inner u w)
      simp only [θ, L, hθ_grad u, inner_sub_left, real_inner_smul_left]
      linarith
    have hbreg : ∀ u w : EuclideanSpace ℝ ι,
        1 / (2 * L) * ‖∇ θ u - ∇ θ w‖ ^ 2 ≤ θ w - θ u - ⟪∇ θ u, w - u⟫_ℝ := by
      intro u w
      let z := w - L⁻¹ • (∇ θ w - ∇ θ u)
      have hconv_uz : θ u + ⟪∇ θ u, z - u⟫_ℝ ≤ θ z := by
        have htan := hφ.convexOn_sub_quad.inner_gradient_sub_le (hθ_diff u) z
        change ⟪∇ θ u, z - u⟫_ℝ ≤ θ z - θ u at htan
        linarith
      have hup_wz : θ z ≤ θ w + ⟪∇ θ w, z - w⟫_ℝ + (L / 2) * ‖z - w‖ ^ 2 := hθ_upper w z
      have hzw : z - w = -(L⁻¹ • (∇ θ w - ∇ θ u)) := by simp [z]
      have hzu : z - u = (w - u) + (z - w) := by abel
      have hin1 : ⟪∇ θ u, z - u⟫_ℝ =
          ⟪∇ θ u, w - u⟫_ℝ - L⁻¹ * ⟪∇ θ u, ∇ θ w - ∇ θ u⟫_ℝ := by
        rw [hzu, inner_add_right, hzw, inner_neg_right, real_inner_smul_right]
        ring
      have hin2 : ⟪∇ θ w, z - w⟫_ℝ = -L⁻¹ * ⟪∇ θ w, ∇ θ w - ∇ θ u⟫_ℝ := by
        rw [hzw, inner_neg_right, real_inner_smul_right]
        ring
      have hin_diff : -L⁻¹ * ⟪∇ θ w, ∇ θ w - ∇ θ u⟫_ℝ + L⁻¹ * ⟪∇ θ u, ∇ θ w - ∇ θ u⟫_ℝ =
          -L⁻¹ * ‖∇ θ u - ∇ θ w‖ ^ 2 := by
        have hsub : ⟪∇ θ w, ∇ θ w - ∇ θ u⟫_ℝ - ⟪∇ θ u, ∇ θ w - ∇ θ u⟫_ℝ =
            ‖∇ θ u - ∇ θ w‖ ^ 2 := by
          rw [← inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev]
        linarith [congrArg (fun t ↦ -L⁻¹ * t) hsub]
      have hnorm_zw : (L / 2) * ‖z - w‖ ^ 2 = 1 / (2 * L) * ‖∇ θ u - ∇ θ w‖ ^ 2 := by
        rw [hzw, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
          norm_sub_rev (∇ θ w) (∇ θ u), mul_pow]
        field_simp [hL.ne']
      have hinv : L⁻¹ * ‖∇ θ u - ∇ θ w‖ ^ 2 - 1 / (2 * L) * ‖∇ θ u - ∇ θ w‖ ^ 2 =
          1 / (2 * L) * ‖∇ θ u - ∇ θ w‖ ^ 2 := by
        field_simp [hL.ne']
        ring
      linarith
    have hcoco_θ : ‖∇ θ x - ∇ θ y‖ ^ 2 ≤ L * ⟪x - y, ∇ θ x - ∇ θ y⟫_ℝ := by
      have hb1 := hbreg x y
      have hb2 := hbreg y x
      rw [norm_sub_rev (∇ θ y) (∇ θ x)] at hb2
      have hinner := inner_sub_sub_eq x y (∇ θ x) (∇ θ y)
      have htwo : 1 / (2 * L) * ‖∇ θ x - ∇ θ y‖ ^ 2 + 1 / (2 * L) * ‖∇ θ x - ∇ θ y‖ ^ 2 =
          1 / L * ‖∇ θ x - ∇ θ y‖ ^ 2 := by
        field_simp [hL.ne']
        ring
      have hadd : 1 / L * ‖∇ θ x - ∇ θ y‖ ^ 2 ≤ ⟪x - y, ∇ θ x - ∇ θ y⟫_ℝ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hadd hL.le
      have hcancel : L * (1 / L * ‖∇ θ x - ∇ θ y‖ ^ 2) = ‖∇ θ x - ∇ θ y‖ ^ 2 := by
        field_simp [hL.ne']
      linarith
    have hθ_sub : ∇ θ x - ∇ θ y = (∇ φ x - ∇ φ y) - m_f • (x - y) := by
      rw [hθ_grad x, hθ_grad y, smul_sub]
      abel
    have hlhs : ‖∇ θ x - ∇ θ y‖ ^ 2 =
        ‖∇ φ x - ∇ φ y‖ ^ 2 - 2 * m_f * ⟪x - y, ∇ φ x - ∇ φ y⟫_ℝ + m_f ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hθ_sub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - y) (∇ φ x - ∇ φ y),
        norm_smul, Real.norm_of_nonneg hφ.1.le, mul_pow]
      ring
    have hrhs : ⟪x - y, ∇ θ x - ∇ θ y⟫_ℝ = ⟪x - y, ∇ φ x - ∇ φ y⟫_ℝ - m_f * ‖x - y‖ ^ 2 := by
      rw [hθ_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hlhs, hrhs] at hcoco_θ
    have hmain : m_f * M_f * ‖x - y‖ ^ 2 + ‖∇ φ x - ∇ φ y‖ ^ 2 ≤
        (m_f + M_f) * ⟪x - y, ∇ φ x - ∇ φ y⟫_ℝ := by
      simp only [L] at hcoco_θ
      nlinarith
    rw [div_mul_eq_mul_div, one_div, inv_mul_eq_div, ← add_div, div_le_iff₀ hsum_pos]
    linarith

end HasBoundedHessianSingle

end HessianMatrix

section MultiAgentBoundedHessian

/-- Multi-agent bounded-Hessian regularity for local smooth costs
$f : \mathrm{Fin}\, n \to \mathbb{R}^d \to \mathbb{R}$: $0 < m_f$, $0 < M_f$, and each $f^i$ is
twice differentiable with $m_f I \preceq \nabla^2 f^i(x) \preceq M_f I$ for all $x \in
\mathbb{R}^d$. -/
def IsTwiceDiffBoundedHessian {n d : ℕ} (m_f M_f : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < m_f ∧ 0 < M_f ∧ ∀ i : Fin n, Differentiable ℝ (f i) ∧ Differentiable ℝ (∇ (f i)) ∧
    ∀ x : EuclideanSpace ℝ (Fin d),
      m_f • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix (f i) x ∧
        hessianMatrix (f i) x ≤ M_f • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional expansion of `DNADMM.IsTwiceDiffBoundedHessian`. -/
theorem isTwiceDiffBoundedHessian_def {n d : ℕ} (m_f M_f : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsTwiceDiffBoundedHessian m_f M_f f ↔
      0 < m_f ∧ 0 < M_f ∧ ∀ i : Fin n, Differentiable ℝ (f i) ∧ Differentiable ℝ (∇ (f i)) ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          m_f • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix (f i) x ∧
            hessianMatrix (f i) x ≤ M_f • (1 : Matrix (Fin d) (Fin d) ℝ) := Iff.rfl

/-- Simp characterization of `DNADMM.IsTwiceDiffBoundedHessian`. -/
@[simp, grind =]
theorem isTwiceDiffBoundedHessian_iff {n d : ℕ} {m_f M_f : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsTwiceDiffBoundedHessian m_f M_f f ↔
      0 < m_f ∧ 0 < M_f ∧ ∀ i : Fin n, Differentiable ℝ (f i) ∧ Differentiable ℝ (∇ (f i)) ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          m_f • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix (f i) x ∧
            hessianMatrix (f i) x ≤ M_f • (1 : Matrix (Fin d) (Fin d) ℝ) := Iff.rfl

/-- Extracting single-agent `HasBoundedHessianSingle` regularity for agent $i$ from
`IsTwiceDiffBoundedHessian`. -/
theorem IsTwiceDiffBoundedHessian.apply {n d : ℕ} {m_f M_f : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (i : Fin n) :
    HasBoundedHessianSingle m_f M_f (f i) :=
  ⟨hf.1, hf.2.1, (hf.2.2 i).1, (hf.2.2 i).2.1, (hf.2.2 i).2.2⟩

/-- When $0 < n$ and $0 < d$, `IsTwiceDiffBoundedHessian m_f M_f f` implies $m_f \le M_f$. -/
theorem IsTwiceDiffBoundedHessian.le_of_pos {n d : ℕ} {m_f M_f : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 0 < n) (hd : 0 < d)
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) :
    m_f ≤ M_f := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact (hf.apply ⟨0, hn⟩).le_of_nonempty

end MultiAgentBoundedHessian

/-! ### 2. Closed proper convex regularizers, proximal operators, and Moreau envelopes -/

section ProximalAndMoreau

/-- An extended-real functional $g : \mathbb{R}^d \to \overline{\mathbb{R}}$ is *closed, proper,
and convex* if it is proper (`TauCeti.IsProper`), lower semicontinuous, and has convex real
epigraph $\{(z, r) \mid g(z) \le r\}$. -/
def IsClosedProperConvex {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EReal) : Prop :=
  TauCeti.IsProper g ∧ LowerSemicontinuous g ∧
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | g p.1 ≤ p.2}

/-- Definitional expansion of `DNADMM.IsClosedProperConvex`. -/
theorem isClosedProperConvex_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → EReal) :
    IsClosedProperConvex g ↔
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | g p.1 ≤ p.2} := Iff.rfl

/-- Simp characterization of `DNADMM.IsClosedProperConvex`. -/
@[simp, grind =]
theorem isClosedProperConvex_iff {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EReal} :
    IsClosedProperConvex g ↔
      TauCeti.IsProper g ∧ LowerSemicontinuous g ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | g p.1 ≤ p.2} := Iff.rfl

/-- Coercing a continuous convex function $g_0 : \mathbb{R}^d \to \mathbb{R}$ into `EReal` yields
a closed, proper, convex functional. -/
theorem isClosedProperConvex_coe {d : ℕ} {g₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : Continuous g₀) (hcvx : ConvexOn ℝ Set.univ g₀) :
    IsClosedProperConvex (fun z ↦ (g₀ z : EReal)) := by
  refine ⟨TauCeti.isProper_coe g₀,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_⟩
  have hepi := (TauCeti.convexOn_iff_convex_epigraph_ite
    (Ω := (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) (u := g₀)).mp hcvx
  simpa only [Set.mem_univ, ↓reduceIte] using hepi

/-- **Monotonicity of the convex subdifferential**: for any $g : \mathbb{R}^d \to
\overline{\mathbb{R}}$ and subgradients $w_1 \in \partial g(z_1)$, $w_2 \in \partial g(z_2)$,
$0 \le \langle z_1 - z_2, w_1 - w_2 \rangle$. -/
theorem inner_sub_nonneg_of_mem_subdifferential {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EReal}
    {z₁ z₂ w₁ w₂ : EuclideanSpace ℝ (Fin d)}
    (hw₁ : w₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g z₁)
    (hw₂ : w₂ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g z₂) :
    0 ≤ ⟪z₁ - z₂, w₁ - w₂⟫_ℝ := by
  have hle := TauCeti.apply_le_apply_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin d))) hw₂ hw₁
  simp only [innerₗ_apply_apply] at hle
  rw [inner_sub_right]
  linarith

/-- The proximal operator $\mathrm{prox}_{\mu g}(v)$ on $\mathbb{R}^d$ with parameter $\mu \in
\mathbb{R}$, defined via `TauCeti.proximalMap g (Real.toNNReal μ) v`. -/
noncomputable def proxOp {d : ℕ} (μ : ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  TauCeti.proximalMap g (Real.toNNReal μ) v

/-- Definitional formula for `DNADMM.proxOp`. -/
lemma proxOp_def {d : ℕ} (μ : ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal)
    (v : EuclideanSpace ℝ (Fin d)) :
    proxOp μ g v = TauCeti.proximalMap g (Real.toNNReal μ) v := rfl

/-- The Moreau envelope $M_{\mu g}(v)$ on $\mathbb{R}^d$ with parameter $\mu \in \mathbb{R}$,
defined via `TauCeti.moreauEnvelope g (Real.toNNReal μ) v`. -/
noncomputable def moreauEnv {d : ℕ} (μ : ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.moreauEnvelope g (Real.toNNReal μ) v

/-- Definitional formula for `DNADMM.moreauEnv`. -/
lemma moreauEnv_def {d : ℕ} (μ : ℝ) (g : EuclideanSpace ℝ (Fin d) → EReal)
    (v : EuclideanSpace ℝ (Fin d)) :
    moreauEnv μ g v = TauCeti.moreauEnvelope g (Real.toNNReal μ) v := rfl

/-- **Unique argmin characterization of `proxOp`**: for closed, proper, convex $g$ and $0 < \mu$,
$z = \mathrm{prox}_{\mu g}(v)$ if and only if $z$ minimizes
$w \mapsto g(w) + \frac{1}{2\mu}\|v - w\|^2$ over $\mathbb{R}^d$. -/
theorem eq_proxOp_iff_forall_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) {μ : ℝ} (hμ : 0 < μ)
    (v z : EuclideanSpace ℝ (Fin d)) :
    z = proxOp μ g v ↔
      ∀ w : EuclideanSpace ℝ (Fin d),
        g z + ((‖v - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) ≤
          g w + ((‖v - w‖ ^ 2 / (2 * μ) : ℝ) : EReal) := by
  have hτ : 0 < Real.toNNReal μ := Real.toNNReal_pos.mpr hμ
  rw [proxOp_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg.1 hg.2.2 hg.2.1 hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm,
    Real.coe_toNNReal μ hμ.le]

/-- **Existence and uniqueness of the proximal minimizer**: for closed, proper, convex $g$ and
$0 < \mu$, the functional $w \mapsto g(w) + \frac{1}{2\mu}\|v - w\|^2$ admits a unique global
minimizer on $\mathbb{R}^d$ (namely `proxOp μ g v`). -/
theorem existsUnique_proxOp_minimizer {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin d)) :
    ∃! z : EuclideanSpace ℝ (Fin d),
      ∀ w : EuclideanSpace ℝ (Fin d),
        g z + ((‖v - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) ≤
          g w + ((‖v - w‖ ^ 2 / (2 * μ) : ℝ) : EReal) :=
  ⟨proxOp μ g v, (eq_proxOp_iff_forall_le hg hμ v _).mp rfl,
    fun z hz ↦ (eq_proxOp_iff_forall_le hg hμ v z).mpr hz⟩

/-- For closed, proper, convex $g$ and $0 < \mu$, `proxOp μ g v` lies in the effective domain
$g(z) \ne \top$. -/
theorem apply_proxOp_ne_top {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin d)) :
    g (proxOp μ g v) ≠ ⊤ := by
  rw [proxOp_def]
  exact TauCeti.apply_proximalMap_ne_top hg.1 hg.2.2 hg.2.1 (Real.toNNReal_pos.mpr hμ) v

/-- For closed, proper, convex $g$, $g(\mathrm{prox}_{\mu g}(v)) \ne \bot$. -/
theorem apply_proxOp_ne_bot {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) (μ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    g (proxOp μ g v) ≠ ⊥ :=
  hg.1.ne_bot (proxOp μ g v)

/-- **Moreau envelope value formula**: for closed, proper, convex $g$ and $0 < \mu$,
$M_{\mu g}(v) = g(\mathrm{prox}_{\mu g}(v)) + \frac{1}{2\mu}\|v - \mathrm{prox}_{\mu g}(v)\|^2$. -/
theorem moreauEnv_eq {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin d)) :
    moreauEnv μ g v =
      (g (proxOp μ g v)).toReal + ‖v - proxOp μ g v‖ ^ 2 / (2 * μ) := by
  rw [moreauEnv_def, proxOp_def,
    TauCeti.moreauEnvelope_eq_toReal_add_div hg.1 hg.2.2 hg.2.1 (Real.toNNReal_pos.mpr hμ) v,
    Real.coe_toNNReal μ hμ.le]

/-- Real-valued specialization of `DNADMM.moreauEnv_eq` when
$g(z) = (g_0(z) : \overline{\mathbb{R}})$ is the coercion of $g_0 : \mathbb{R}^d \to \mathbb{R}$. -/
theorem moreauEnv_coe_eq {d : ℕ} {g₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsClosedProperConvex (fun z ↦ (g₀ z : EReal))) {μ : ℝ} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    moreauEnv μ (fun z ↦ (g₀ z : EReal)) v =
      g₀ (proxOp μ (fun z ↦ (g₀ z : EReal)) v) +
        ‖v - proxOp μ (fun z ↦ (g₀ z : EReal)) v‖ ^ 2 / (2 * μ) := by
  rw [moreauEnv_eq hg hμ v, EReal.toReal_coe]

/-- **Subdifferential optimality of `proxOp`**: for closed, proper, convex $g$ and $0 < \mu$,
$\mu^{-1}(v - \mathrm{prox}_{\mu g}(v)) \in \partial g(\mathrm{prox}_{\mu g}(v))$. -/
theorem inv_mu_smul_sub_mem_subdifferential_proxOp {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) {μ : ℝ} (hμ : 0 < μ) (v : EuclideanSpace ℝ (Fin d)) :
    μ⁻¹ • (v - proxOp μ g v) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g (proxOp μ g v) := by
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential hg.1 hg.2.2 hg.2.1
    (Real.toNNReal_pos.mpr hμ) v
  rwa [Real.coe_toNNReal μ hμ.le, ← proxOp_def] at hmem

/-- **Nonexpansiveness (`1`-Lipschitz continuity) of `proxOp`** for closed, proper, convex $g$ and
$0 < \mu$. -/
theorem lipschitzWith_proxOp {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) {μ : ℝ} (hμ : 0 < μ) :
    LipschitzWith 1 (proxOp μ g) := by
  rw [show proxOp μ g = TauCeti.proximalMap g (Real.toNNReal μ) from funext (proxOp_def μ g)]
  exact TauCeti.lipschitzWith_proximalMap hg.1 hg.2.2 hg.2.1 (Real.toNNReal_pos.mpr hμ)

/-- Norm nonexpansiveness $\|\mathrm{prox}_{\mu g}(u) - \mathrm{prox}_{\mu g}(w)\| \le \|u - w\|$
for closed, proper, convex $g$ and $0 < \mu$. -/
theorem norm_proxOp_sub_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) {μ : ℝ} (hμ : 0 < μ)
    (u w : EuclideanSpace ℝ (Fin d)) :
    ‖proxOp μ g u - proxOp μ g w‖ ≤ ‖u - w‖ := by
  simpa only [NNReal.coe_one, one_mul] using (lipschitzWith_proxOp hg hμ).norm_sub_le u w

/-- **Almost-everywhere differentiability of `proxOp`** with respect to Lebesgue measure on
$\mathbb{R}^d$, deduced from $1$-Lipschitz continuity via Rademacher's theorem. -/
theorem ae_differentiableAt_proxOp {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EReal}
    (hg : IsClosedProperConvex g) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᵐ v ∂MeasureTheory.volume, DifferentiableAt ℝ (proxOp μ g) v :=
  (lipschitzWith_proxOp hg hμ).ae_differentiableAt

end ProximalAndMoreau

/-! ### 3. Canonical proximal examples: convex indicator projection and $\ell_1$ shrinkage -/

section IndicatorAndL1Examples

/-- Extended-real convex indicator functional of $X \subseteq \mathbb{R}^d$, equal to $0$ on $X$
and $\top$ outside $X$. -/
noncomputable def indicatorEReal {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : EReal :=
  @ite EReal (z ∈ X) (Classical.propDecidable _) 0 ⊤

/-- Definitional `ite` formula for `DNADMM.indicatorEReal`. -/
lemma indicatorEReal_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    indicatorEReal X z = @ite EReal (z ∈ X) (Classical.propDecidable _) 0 ⊤ := rfl

/-- Inside $X$, `indicatorEReal X` evaluates to $0$. -/
@[simp, grind =]
lemma indicatorEReal_of_mem {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ X) :
    indicatorEReal X z = 0 := by
  rw [indicatorEReal_def, ite_eq_left hz]

/-- Outside $X$, `indicatorEReal X` evaluates to $\top$. -/
@[simp, grind =]
lemma indicatorEReal_of_notMem {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∉ X) :
    indicatorEReal X z = ⊤ := by
  rw [indicatorEReal_def, ite_eq_right hz]

/-- For a nonempty, closed, convex set $X \subseteq \mathbb{R}^d$, `indicatorEReal X` is closed,
proper, and convex. -/
theorem isClosedProperConvex_indicatorEReal {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X) :
    IsClosedProperConvex (indicatorEReal X) := by
  classical
  have h_ite : indicatorEReal X = fun z ↦ if z ∈ X then ((0 : ℝ) : EReal) else ⊤ := by
    ext z
    by_cases hz : z ∈ X <;> simp [hz]
  refine ⟨?_, ?_, ?_⟩
  · rw [h_ite]
    exact TauCeti.isProper_ite hXne (fun _ ↦ (0 : ℝ))
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · convert isClosed_univ
      ext z
      simp
    · rcases le_or_gt (0 : EReal) y with hy0 | hy0
      · have hset : indicatorEReal X ⁻¹' Set.Iic y = X := by
          ext z
          by_cases hz : z ∈ X
          · simp [hz, hy0]
          · simp [hz, top_le_iff, hy_top]
        rw [hset]
        exact hXcl
      · have hset : indicatorEReal X ⁻¹' Set.Iic y = ∅ := by
          ext z
          by_cases hz : z ∈ X
          · simp [hz, not_le_of_gt hy0]
          · simp [hz, top_le_iff, hy_top]
        rw [hset]
        exact isClosed_empty
  · rw [h_ite]
    exact (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := X) (u := fun _ ↦ (0 : ℝ))).mp
      (convexOn_const 0 hXcvx)

/-- For a nonempty, closed, convex set $X \subseteq \mathbb{R}^d$ and $0 < \mu$,
$\mathrm{prox}_{\mu \, \delta_X}(v) \in X$. -/
theorem proxOp_indicatorEReal_mem {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X) {μ : ℝ} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    proxOp μ (indicatorEReal X) v ∈ X := by
  have htop := apply_proxOp_ne_top (isClosedProperConvex_indicatorEReal hXne hXcl hXcvx) hμ v
  by_contra hnot
  exact htop (indicatorEReal_of_notMem hnot)

/-- **Metric projection optimality of `proxOp μ (indicatorEReal X)`**: for nonempty, closed,
convex $X \subseteq \mathbb{R}^d$ and $0 < \mu$, $\mathrm{prox}_{\mu \, \delta_X}(v)$ minimizes
squared Euclidean distance $\|v - z\|^2$ over $z \in X$. -/
theorem norm_sub_proxOp_indicatorEReal_sq_le {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X) {μ : ℝ} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∀ z ∈ X, ‖v - proxOp μ (indicatorEReal X) v‖ ^ 2 ≤ ‖v - z‖ ^ 2 := by
  intro z hz
  have hp_mem := proxOp_indicatorEReal_mem hXne hXcl hXcvx hμ v
  have hmin := (eq_proxOp_iff_forall_le
    (isClosedProperConvex_indicatorEReal hXne hXcl hXcvx) hμ v _).mp rfl z
  rw [indicatorEReal_of_mem hp_mem, indicatorEReal_of_mem hz, zero_add, zero_add,
    EReal.coe_le_coe_iff, div_le_div_iff_of_pos_right (by positivity : 0 < 2 * μ)] at hmin
  exact hmin

/-- Unique metric-projection characterization of `proxOp μ (indicatorEReal X)` onto nonempty,
closed, convex $X \subseteq \mathbb{R}^d$ for $0 < \mu$. -/
theorem eq_proxOp_indicatorEReal_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X) {μ : ℝ} (hμ : 0 < μ)
    (v p : EuclideanSpace ℝ (Fin d)) :
    p = proxOp μ (indicatorEReal X) v ↔
      p ∈ X ∧ ∀ z ∈ X, ‖v - p‖ ^ 2 ≤ ‖v - z‖ ^ 2 := by
  constructor
  · rintro rfl
    exact ⟨proxOp_indicatorEReal_mem hXne hXcl hXcvx hμ v,
      norm_sub_proxOp_indicatorEReal_sq_le hXne hXcl hXcvx hμ v⟩
  · rintro ⟨hp, hmin⟩
    refine (eq_proxOp_iff_forall_le (isClosedProperConvex_indicatorEReal hXne hXcl hXcvx) hμ v
      p).mpr fun w ↦ ?_
    by_cases hw : w ∈ X
    · rw [indicatorEReal_of_mem hp, indicatorEReal_of_mem hw, zero_add, zero_add,
        EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right (hmin w hw) (by positivity)
    · rw [indicatorEReal_of_notMem hw, EReal.top_add_coe]
      exact le_top

/-- For a nonempty, closed, convex set $X \subseteq \mathbb{R}^d$, the proximal operator of
`indicatorEReal X` is independent of the positive parameter $\mu > 0$. -/
theorem proxOp_indicatorEReal_eq_of_pos {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXcvx : Convex ℝ X) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (v : EuclideanSpace ℝ (Fin d)) :
    proxOp μ₁ (indicatorEReal X) v = proxOp μ₂ (indicatorEReal X) v :=
  (eq_proxOp_indicatorEReal_iff hXne hXcl hXcvx hμ₂ v _).mpr
    ((eq_proxOp_indicatorEReal_iff hXne hXcl hXcvx hμ₁ v _).mp rfl)

/-- Extended-real coordinate $\ell_1$-norm regularizer $g(z) = \sum_{k=1}^d |z_k|$ on
$\mathbb{R}^d$, defined as the `EReal` coercion of `Optimization.weightedL1 1`. -/
noncomputable def l1NormEReal (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) : EReal :=
  (Optimization.weightedL1 1 z : EReal)

/-- Definitional formula for `DNADMM.l1NormEReal`. -/
lemma l1NormEReal_def (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    l1NormEReal d z = (Optimization.weightedL1 1 z : EReal) := rfl

/-- Explicit coordinate sum evaluation of `DNADMM.l1NormEReal`. -/
@[simp, grind =]
lemma l1NormEReal_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    l1NormEReal d z = ((∑ k : Fin d, |z k| : ℝ) : EReal) := by
  rw [l1NormEReal_def, Optimization.weightedL1_def, one_mul]

/-- The coordinate $\ell_1$-norm regularizer `l1NormEReal d` is closed, proper, and convex. -/
theorem isClosedProperConvex_l1NormEReal (d : ℕ) :
    IsClosedProperConvex (l1NormEReal d) := by
  rw [show l1NormEReal d = fun z ↦ (Optimization.weightedL1 1 z : EReal) from
    funext (l1NormEReal_def d)]
  exact ⟨Optimization.isProper_weightedL1_ereal 1,
    Optimization.lowerSemicontinuous_weightedL1_ereal 1,
    Optimization.convex_epigraph_weightedL1_ereal zero_le_one⟩

/-- Coordinatewise soft-thresholding formula for the proximal operator of `l1NormEReal d` when
$0 < \mu$: $(\mathrm{prox}_{\mu \|\cdot\|_1}(v))_k = \mathrm{softThreshold}(\mu, v_k)$. -/
theorem proxOp_l1NormEReal_apply {d : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    proxOp μ (l1NormEReal d) v k = Real.softThreshold μ (v k) := by
  rw [proxOp_def, show l1NormEReal d = fun z ↦ (Optimization.weightedL1 1 z : EReal) from
    funext (l1NormEReal_def d),
    Optimization.proximalMap_weightedL1 zero_le_one (Real.toNNReal_pos.mpr hμ) v,
    EuclideanSpace.softThreshold_apply, Real.coe_toNNReal μ hμ.le, mul_one]

/-- Sign-magnitude soft-thresholding formula for the proximal operator of `l1NormEReal d` when
$0 < \mu$: $(\mathrm{prox}_{\mu \|\cdot\|_1}(v))_k = \mathrm{sign}(v_k) \max(|v_k| - \mu, 0)$. -/
theorem proxOp_l1NormEReal_eq_sign_mul_max {d : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    proxOp μ (l1NormEReal d) v k = Real.sign (v k) * max (|v k| - μ) 0 := by
  rw [proxOp_l1NormEReal_apply hμ v k]
  rcases lt_trichotomy (v k) 0 with hk | hk | hk
  · rw [Real.sign_of_neg hk, abs_of_neg hk, Real.softThreshold_def,
      max_eq_right (by linarith : v k - μ ≤ 0)]
    ring
  · rw [hk, Real.softThreshold_zero_right_of_nonneg hμ.le, Real.sign_zero, zero_mul]
  · rw [Real.sign_of_pos hk, abs_of_pos hk, one_mul, Real.softThreshold_def,
      max_eq_right (by linarith : -(v k) - μ ≤ 0), sub_zero]

end IndicatorAndL1Examples

/-! ### 4. Distributed LASSO local least-squares objective -/

section DistributedLasso

/-- Local quadratic least-squares cost $\frac{1}{2}\|A_i x - b_i\|^2$ held by agent $i$ in a
distributed LASSO problem with design matrix $A_i \in \mathbb{R}^{p \times d}$ and observation
vector $b_i \in \mathbb{R}^p$. -/
noncomputable def lassoLocalCost {p d : ℕ} (A_i : Matrix (Fin p) (Fin d) ℝ)
    (b_i : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A_i x - b_i‖ ^ 2

/-- Definitional formula for `DNADMM.lassoLocalCost`. -/
lemma lassoLocalCost_def {p d : ℕ} (A_i : Matrix (Fin p) (Fin d) ℝ)
    (b_i : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    lassoLocalCost A_i b_i x = (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A_i x - b_i‖ ^ 2 := rfl

/-- Pointwise evaluation of `DNADMM.lassoLocalCost`. -/
@[simp, grind =]
lemma lassoLocalCost_apply {p d : ℕ} (A_i : Matrix (Fin p) (Fin d) ℝ)
    (b_i : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    lassoLocalCost A_i b_i x = (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A_i x - b_i‖ ^ 2 := rfl

private lemma inner_toEuclideanLin_left {p d : ℕ} (A_i : Matrix (Fin p) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin p)) :
    ⟪Matrix.toEuclideanLin A_i u, w⟫_ℝ = ⟪u, Matrix.toEuclideanLin A_iᵀ w⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  change w.ofLp ⬝ᵥ (A_i *ᵥ u.ofLp) = (A_iᵀ *ᵥ w.ofLp) ⬝ᵥ u.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma hasGradientAt_lassoLocalCost {p d : ℕ} (A_i : Matrix (Fin p) (Fin d) ℝ)
    (b_i : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (lassoLocalCost A_i b_i)
      (Matrix.toEuclideanLin A_iᵀ (Matrix.toEuclideanLin A_i x - b_i)) x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (Matrix.toEuclideanLin A_i).toContinuousLinearMap
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) ↦ ‖w - b_i‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) ((2 : ℝ) • (L x - b_i))) (L x) :=
    hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub b_i (L x))
  have hcomp := (hsq.comp x L.hasFDerivAt).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [L, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  rw [real_inner_comm (Matrix.toEuclideanLin A_i v) (Matrix.toEuclideanLin A_i x - b_i),
    inner_toEuclideanLin_left,
    real_inner_comm (Matrix.toEuclideanLin A_iᵀ (Matrix.toEuclideanLin A_i x - b_i)) v]
  ring

/-- The local LASSO objective `lassoLocalCost A_i b_i` is differentiable everywhere on
$\mathbb{R}^d$. -/
theorem differentiable_lassoLocalCost {p d : ℕ} (A_i : Matrix (Fin p) (Fin d) ℝ)
    (b_i : EuclideanSpace ℝ (Fin p)) :
    Differentiable ℝ (lassoLocalCost A_i b_i) :=
  fun x ↦ (hasGradientAt_lassoLocalCost A_i b_i x).differentiableAt

/-- Gradient formula $\nabla (\frac{1}{2}\|A_i x - b_i\|^2) = A_i^\top (A_i x - b_i)$ for
`lassoLocalCost A_i b_i`. -/
theorem gradient_lassoLocalCost {p d : ℕ} (A_i : Matrix (Fin p) (Fin d) ℝ)
    (b_i : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (lassoLocalCost A_i b_i) x =
      Matrix.toEuclideanLin A_iᵀ (Matrix.toEuclideanLin A_i x - b_i) :=
  (hasGradientAt_lassoLocalCost A_i b_i x).gradient

private lemma hasFDerivAt_gradient_lassoLocalCost {p d : ℕ} (A_i : Matrix (Fin p) (Fin d) ℝ)
    (b_i : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (∇ (lassoLocalCost A_i b_i))
      (Matrix.toEuclideanLin (A_iᵀ * A_i)).toContinuousLinearMap x := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin (A_iᵀ * A_i)).toContinuousLinearMap
  have hfun : ∇ (lassoLocalCost A_i b_i) = fun y ↦ T y - Matrix.toEuclideanLin A_iᵀ b_i := by
    ext y k
    rw [gradient_lassoLocalCost, map_sub]
    simp only [T, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_sub,
      Pi.sub_apply, Matrix.mulVec_mulVec]
  rw [hfun]
  exact T.hasFDerivAt.sub_const (Matrix.toEuclideanLin A_iᵀ b_i)

/-- The gradient $\nabla (\mathrm{lassoLocalCost}\, A_i\, b_i)$ is differentiable everywhere on
$\mathbb{R}^d$. -/
theorem differentiable_gradient_lassoLocalCost {p d : ℕ} (A_i : Matrix (Fin p) (Fin d) ℝ)
    (b_i : EuclideanSpace ℝ (Fin p)) :
    Differentiable ℝ (∇ (lassoLocalCost A_i b_i)) :=
  fun x ↦ (hasFDerivAt_gradient_lassoLocalCost A_i b_i x).differentiableAt

/-- Constant Hessian matrix $\nabla^2 (\frac{1}{2}\|A_i x - b_i\|^2) = A_i^\top A_i$ for
`lassoLocalCost A_i b_i`. -/
theorem hessianMatrix_lassoLocalCost {p d : ℕ} (A_i : Matrix (Fin p) (Fin d) ℝ)
    (b_i : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (lassoLocalCost A_i b_i) x = A_iᵀ * A_i := by
  ext j k
  rw [hessianMatrix_apply, hessianOp_apply,
    (hasFDerivAt_gradient_lassoLocalCost A_i b_i x).fderiv]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]

/-- Multi-agent local LASSO costs $f^i(x) = \frac{1}{2}\|A_i x - b_i\|^2$ satisfy
`IsTwiceDiffBoundedHessian m_f M_f` whenever $0 < m_f$, $0 < M_f$, and each Gram matrix satisfies
$m_f I \preceq A_i^\top A_i \preceq M_f I$. -/
theorem isTwiceDiffBoundedHessian_lassoLocalCost {n p d : ℕ} {m_f M_f : ℝ}
    (A : Fin n → Matrix (Fin p) (Fin d) ℝ) (b : Fin n → EuclideanSpace ℝ (Fin p))
    (hm : 0 < m_f) (hM : 0 < M_f)
    (hA : ∀ i : Fin n,
      m_f • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ (A i)ᵀ * A i ∧
        (A i)ᵀ * A i ≤ M_f • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    IsTwiceDiffBoundedHessian m_f M_f (fun i ↦ lassoLocalCost (A i) (b i)) := by
  refine ⟨hm, hM, fun i ↦ ⟨differentiable_lassoLocalCost (A i) (b i),
    differentiable_gradient_lassoLocalCost (A i) (b i), fun x ↦ ?_⟩⟩
  rw [hessianMatrix_lassoLocalCost]
  exact hA i

end DistributedLasso

end Papers.arxiv_2109_14243
