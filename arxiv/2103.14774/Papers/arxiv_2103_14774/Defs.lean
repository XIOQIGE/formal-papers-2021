module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Bethany I. Caldwell, and
   C. Yalçın Kaya, "A Generalized Multivariable Newton Method", arXiv:2103.14774 (v1),
   https://arxiv.org/abs/2103.14774. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Calculus, Matrix Norms, and Local $C^1$-Homeomorphisms

Coordinate functions, Euclidean gradients, Jacobian and coordinate Hessian matrices, quadratic-form
and operator-norm vectors, pointwise $C^0$/$C^1$ regularity, local $C^1$-homeomorphisms, local
inverses, composite Jacobian identities, and positive-constant Lipschitz continuity on
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Coordinate derivatives, Jacobians, and Hessians**:
  `coordFun`, `coordGrad`, `jacobianMatrix`, `toEuclideanCLM_jacobianMatrix`, `norm_jacobianMatrix`,
  `jacobianMatrix_comp`, `jacobianMatrix_id`, `coordHessian`, `coordHessian_isSymm`,
  `coordHessian_isHermitian`, `continuousAt_coordHessian`,
  `fderiv_fderiv_coordFun_eq_dotProduct_mulVec`.
- **Quadratic-form and operator-norm vectors**:
  `quadFormVec`, `opNormVec`, `norm_quadFormVec_le`.
- **Local regularity, $C^1$-homeomorphisms, local inverse, and Lipschitz continuity**:
  `IsC0On`, `IsC1On`, `isC1On_iff_contDiffOn`, `isC1On_iff_continuousOn_jacobianMatrix`,
  `localInv`, `IsHomeomorphOn`, `IsC1HomeomorphOn`, `isC1HomeomorphOn_iff_localInv`,
  `IsC1HomeomorphOn.isUnit_jacobianMatrix`, `IsC1HomeomorphOn.isOpen_image`,
  `IsC1HomeomorphOn.isC1On_localInv`, `IsC1HomeomorphOn.jacobianMatrix_inv`,
  `jacobianMatrix_comp_localInv`, `jacobianMatrix_comp_localInv_inv`, `IsLipschitzOn`.

## Source correspondence

Anchored to `gnewton.tex` (`arXiv:2103.14774v1`, Section 2):
- `\label{def:GradJacHess}`: `coordFun`, `coordGrad`, `jacobianMatrix`, `coordHessian`,
  `coordHessian_isSymm`, `continuousAt_coordHessian`.
- `\label{lem:Tg}`: `quadFormVec`, `opNormVec`, `norm_quadFormVec_le`.
- `\label{def:homeo}`: `IsC0On`, `IsC1On`, `isC1On_iff_continuousOn_jacobianMatrix`,
  `IsHomeomorphOn`, `IsC1HomeomorphOn`, `isC1HomeomorphOn_iff_localInv`, `IsLipschitzOn`.
- `\label{rem:homeo}` & `\label{eq:inv}`: `IsC1HomeomorphOn.isUnit_jacobianMatrix`,
  `IsC1HomeomorphOn.isOpen_image`, `IsC1HomeomorphOn.isC1On_localInv`,
  `IsC1HomeomorphOn.jacobianMatrix_inv`, `IsC1HomeomorphOn.jacobianMatrix_mul_localInv`.
- `\label{rem:Jacobian}` & `\label{eq:inv2}`: `isC1On_comp_localInv`,
  `jacobianMatrix_comp_localInv`, `isUnit_jacobianMatrix_comp_localInv`,
  `jacobianMatrix_comp_localInv_inv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_14774

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff Matrix Matrix.Norms.L2Operator

/-! ### 1. Coordinate Functions, Gradients, Jacobians, and Hessians -/

section GradJacHessDefs
variable {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- The `i`-th scalar coordinate function `x ↦ (g x)_i` of a map into `EuclideanSpace ℝ (Fin m)`. -/
def coordFun (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ := (g x).ofLp i
theorem coordFun_def (i : Fin m) : coordFun g i = fun x ↦ (g x).ofLp i := by rfl
@[simp, grind =] theorem coordFun_apply (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    coordFun g i x = (g x).ofLp i := by rfl

/-- The Euclidean gradient `∇ g_i(x)` of the `i`-th coordinate function of `g` at `x`. -/
noncomputable def coordGrad (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := gradient (coordFun g i) x
theorem coordGrad_def (i : Fin m) : coordGrad g i = fun x ↦ gradient (coordFun g i) x := by rfl
@[simp, grind =] theorem coordGrad_apply (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    coordGrad g i x = gradient (coordFun g i) x := by rfl

/-- The `j`-th coordinate of `coordGrad g i x` equals the directional derivative of `coordFun g i`
along the `j`-th standard basis vector. -/
theorem coordGrad_ofLp (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (coordGrad g i x).ofLp j = fderiv ℝ (coordFun g i) x (EuclideanSpace.single j (1 : ℝ)) := by
  have hinner : ⟪gradient (coordFun g i) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      fderiv ℝ (coordFun g i) x (EuclideanSpace.single j (1 : ℝ)) := by
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient (coordFun g i) x)
      (EuclideanSpace.single j (1 : ℝ)) = _; simp [gradient]
  rw [coordGrad_apply, ← hinner, EuclideanSpace.inner_single_right]; simp

/-- The `m × n` Jacobian matrix `J_g(x)` of `g` at `x`, with `(i, j)` entry `∂g_i / ∂x_j (x)`. -/
noncomputable def jacobianMatrix (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (coordFun g i) x (EuclideanSpace.single j (1 : ℝ))
theorem jacobianMatrix_def (x : EuclideanSpace ℝ (Fin n)) : jacobianMatrix g x =
    Matrix.of fun i j ↦ fderiv ℝ (coordFun g i) x (EuclideanSpace.single j (1 : ℝ)) := by rfl
@[simp, grind =] theorem jacobianMatrix_apply (x : EuclideanSpace ℝ (Fin n))
    (i : Fin m) (j : Fin n) :
    jacobianMatrix g x i j = fderiv ℝ (coordFun g i) x (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Each row `i` of `jacobianMatrix g x` is the transpose of `coordGrad g i x`. -/
theorem jacobianMatrix_apply_eq_coordGrad (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    jacobianMatrix g x i j = (coordGrad g i x).ofLp j :=
  (coordGrad_ofLp g i x j).symm

/-- The `n × n` coordinate Hessian matrix `∇²g_i(x)` of the `i`-th coordinate function of `g`. -/
noncomputable def coordHessian (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := Optimization.hessianMatrix (coordFun g i) x
theorem coordHessian_def (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    coordHessian g i x = Optimization.hessianMatrix (coordFun g i) x := by rfl
@[simp, grind =] theorem coordHessian_apply (i : Fin m) (x : EuclideanSpace ℝ (Fin n))
    (j k : Fin n) : coordHessian g i x j k = fderiv ℝ (fderiv ℝ (coordFun g i)) x
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) := by
  rw [coordHessian_def, Optimization.hessianMatrix_apply]

/-- Second Fréchet derivative evaluation of `coordFun g i` as the bilinear form of
`coordHessian g i x`. -/
theorem fderiv_fderiv_coordFun_eq_dotProduct_mulVec (i : Fin m)
    (x p q : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (coordFun g i)) x p q = p.ofLp ⬝ᵥ (coordHessian g i x *ᵥ q.ofLp) := by
  rw [coordHessian_def]; exact Optimization.fderiv_fderiv_eq_dotProduct_mulVec (coordFun g i) x p q

end GradJacHessDefs

section GradJacHessCalculus

private lemma coordFun_eq_proj_comp {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    coordFun g i = (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∘ g := rfl

private lemma sum_ofLp_smul_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) = v := by ext j; simp [Pi.single_apply]

/-- If `g` is differentiable at `x`, then each coordinate function `coordFun g i` is differentiable
at `x`. -/
theorem differentiableAt_coordFun {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g x) (i : Fin m) : DifferentiableAt ℝ (coordFun g i) x :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).differentiableAt.comp x hg

/-- Directional derivative of `coordFun g i` at `x` equals the `i`-th coordinate of `fderiv ℝ g x`.
-/
theorem fderiv_coordFun_apply {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g x) (i : Fin m) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (coordFun g i) x v = (fderiv ℝ g x v).ofLp i := by
  rw [coordFun_eq_proj_comp, ((EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp x hg.hasFDerivAt).fderiv]; rfl

/-- If `g` is $C^k$ at `x`, then each coordinate function `coordFun g i` is $C^k$ at `x`. -/
theorem contDiffAt_coordFun {n m : ℕ} {k : WithTop ℕ∞}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ k g x) (i : Fin m) : ContDiffAt ℝ k (coordFun g i) x :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hg

/-- When two maps agree on a neighborhood of `x`, their Jacobian matrices at `x` coincide. -/
theorem jacobianMatrix_congr_of_eventuallyEq {n m : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (h : g₁ =ᶠ[𝓝 x] g₂) : jacobianMatrix g₁ x = jacobianMatrix g₂ x := by
  ext i j
  have hi : coordFun g₁ i =ᶠ[𝓝 x] coordFun g₂ i := h.mono fun _ hy ↦ by simp [hy]
  simp only [jacobianMatrix_apply, hi.fderiv_eq]

/-- For a differentiable self-map `g` of `EuclideanSpace ℝ (Fin n)` at `x`, the continuous linear
map associated with `jacobianMatrix g x` equals `fderiv ℝ g x`. -/
theorem toEuclideanCLM_jacobianMatrix {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g x) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jacobianMatrix g x) = fderiv ℝ g x := by
  ext v i; rw [Matrix.toEuclideanCLM_apply_apply, ← fderiv_coordFun_apply hg i v]
  conv_rhs => rw [← sum_ofLp_smul_single v]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, jacobianMatrix_apply, mul_comm]

/-- For a differentiable self-map `g` of `EuclideanSpace ℝ (Fin n)` at `x`, the $\ell_2$ operator
norm of `jacobianMatrix g x` equals `‖fderiv ℝ g x‖`. -/
theorem norm_jacobianMatrix {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g x) :
    ‖jacobianMatrix g x‖ = ‖fderiv ℝ g x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_jacobianMatrix hg]

/-- Chain rule for Jacobian matrices: `jacobianMatrix (g ∘ h) x = J_g(h x) * J_h(x)`. -/
theorem jacobianMatrix_comp {n m p : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (h x)) (hh : DifferentiableAt ℝ h x) :
    jacobianMatrix (g ∘ h) x = jacobianMatrix g (h x) * jacobianMatrix h x := by
  ext i j
  have hcomp : coordFun (g ∘ h) i = coordFun g i ∘ h := rfl
  rw [jacobianMatrix_apply, hcomp, fderiv_comp x (differentiableAt_coordFun hg i) hh,
    ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  set w := fderiv ℝ h x (EuclideanSpace.single j (1 : ℝ))
  conv_lhs => rw [← sum_ofLp_smul_single w]
  rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← fderiv_coordFun_apply hh k, jacobianMatrix_apply,
    jacobianMatrix_apply, mul_comm]

/-- The Jacobian matrix of the identity map on `EuclideanSpace ℝ (Fin n)` is `1`. -/
@[simp, grind =] theorem jacobianMatrix_id {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 1 := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) ?_
  rw [toEuclideanCLM_jacobianMatrix differentiableAt_id, fderiv_id, map_one]; rfl

/-- If `g` is $C^2$ at `x`, then `coordHessian g i x` is symmetric. -/
theorem coordHessian_isSymm {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (i : Fin m)
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g x) : (coordHessian g i x).IsSymm := by
  rw [coordHessian_def]; exact Optimization.hessianMatrix_isSymm (contDiffAt_coordFun hg i)

/-- If `g` is $C^2$ at `x`, then `coordHessian g i x` is Hermitian over `ℝ`. -/
theorem coordHessian_isHermitian {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (i : Fin m)
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g x) :
    (coordHessian g i x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (coordHessian_isSymm i hg)

/-- If `g` is $C^2$ at `x`, then `fderiv ℝ (coordFun g i)` is $C^1$ at `x`. -/
theorem contDiffAt_fderiv_coordFun {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (i : Fin m)
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g x) :
    ContDiffAt ℝ 1 (fderiv ℝ (coordFun g i)) x := by
  have hc2 : ContDiffAt ℝ ((1 : ℕ) + 1) (coordFun g i) x := contDiffAt_coordFun hg i
  obtain ⟨f', ⟨u, hu, hf'⟩, hcf'⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hc2
  refine hcf'.congr_of_eventuallyEq ?_
  filter_upwards [hu] with y hy using (hf' y hy).fderiv

/-- If `g` is $C^2$ at `x`, then `coordHessian g i` is continuous at `x`. -/
theorem continuousAt_coordHessian {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (i : Fin m)
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g x) :
    ContinuousAt (coordHessian g i) x := by
  let L : (Fin n → Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcf2 : ContinuousAt (fderiv ℝ (fderiv ℝ (coordFun g i))) x :=
    (contDiffAt_fderiv_coordFun i hg).continuousAt_fderiv one_ne_zero
  have hpi : ContinuousAt (fun y j k ↦ fderiv ℝ (fderiv ℝ (coordFun g i)) y
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))) x :=
    continuousAt_pi.mpr fun j ↦ continuousAt_pi.mpr fun k ↦
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ _
          (EuclideanSpace.single j (1 : ℝ))).continuous.continuousAt.comp hcf2)
  have heq : coordHessian g i = fun y ↦ L (fun j k ↦ fderiv ℝ (fderiv ℝ (coordFun g i)) y
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))) := by
    funext y; ext j k; rw [coordHessian_apply]; rfl
  rw [heq]
  exact L.continuous_of_finiteDimensional.continuousAt.comp hpi

end GradJacHessCalculus

/-! ### 2. Quadratic-Form Vectors and Euclidean Operator-Norm Vectors -/

section QuadFormVec
variable {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) ℝ)

/-- Vector `v ∈ ℝⁿ` with `i`-th coordinate `uᵀ A_i u`. -/
def quadFormVec (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ u.ofLp ⬝ᵥ (A i *ᵥ u.ofLp)
theorem quadFormVec_def (u : EuclideanSpace ℝ (Fin n)) :
    quadFormVec A u = WithLp.toLp 2 fun i ↦ u.ofLp ⬝ᵥ (A i *ᵥ u.ofLp) := by rfl
@[simp, grind =] theorem quadFormVec_apply (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (quadFormVec A u).ofLp i = u.ofLp ⬝ᵥ (A i *ᵥ u.ofLp) := by rfl

/-- Vector `w ∈ ℝⁿ` with `i`-th coordinate `‖A_i‖` ($\ell_2$ operator norm). -/
noncomputable def opNormVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ ‖A i‖
theorem opNormVec_def : opNormVec A = WithLp.toLp 2 fun i ↦ ‖A i‖ := by rfl
@[simp, grind =] theorem opNormVec_apply (i : Fin n) : (opNormVec A).ofLp i = ‖A i‖ := by rfl

private lemma abs_dotProduct_mulVec_le (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : |u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)| ≤ ‖u‖ ^ 2 * ‖M‖ := by
  have hinner : ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
    simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M u u
  rw [← hinner, ← Real.norm_eq_abs]
  calc ‖⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫_ℝ‖
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M u‖ := norm_inner_le_norm u _
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm u) (norm_nonneg u)
    _ = ‖u‖ ^ 2 * ‖M‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

/-- Euclidean norm bound `‖quadFormVec A u‖ ≤ ‖u‖ ^ 2 * ‖opNormVec A‖`. -/
theorem norm_quadFormVec_le (u : EuclideanSpace ℝ (Fin n)) :
    ‖quadFormVec A u‖ ≤ ‖u‖ ^ 2 * ‖opNormVec A‖ := by
  have hrhs_nn : 0 ≤ ‖u‖ ^ 2 * ‖opNormVec A‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, mul_pow, ← pow_mul, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [quadFormVec_apply, opNormVec_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  calc (u.ofLp ⬝ᵥ (A i *ᵥ u.ofLp)) ^ 2
      ≤ (‖u‖ ^ 2 * ‖A i‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_mulVec_le (A i) u) 2
    _ = ‖u‖ ^ (2 * 2) * ‖A i‖ ^ 2 := by ring

end QuadFormVec

/-! ### 3. Pointwise Regularity, Local Inverse, $C^1$-Homeomorphisms, and Lipschitz Maps -/

section RegularityDefs
variable {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (D : Set (EuclideanSpace ℝ (Fin n)))

/-- Pointwise continuity of `h` at every point `x ∈ D` ($h \in \mathcal{C}^0(D)$). -/
def IsC0On : Prop := ∀ x ∈ D, ContinuousAt h x
theorem isC0On_def : IsC0On h D = ∀ x ∈ D, ContinuousAt h x := by rfl
@[simp, grind =] theorem isC0On_iff : IsC0On h D ↔ ∀ x ∈ D, ContinuousAt h x := by rfl

/-- Pointwise continuous differentiability of `h` at every `x ∈ D` ($h \in \mathcal{C}^1(D)$). -/
def IsC1On : Prop := ∀ x ∈ D, ContDiffAt ℝ 1 h x
theorem isC1On_def : IsC1On h D = ∀ x ∈ D, ContDiffAt ℝ 1 h x := by rfl
@[simp, grind =] theorem isC1On_iff : IsC1On h D ↔ ∀ x ∈ D, ContDiffAt ℝ 1 h x := by rfl

end RegularityDefs

section RegularityLemmas
variable {n m : ℕ} {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {D : Set (EuclideanSpace ℝ (Fin n))}

/-- Pointwise continuity on `D` implies `ContinuousOn h D`. -/
theorem IsC0On.continuousOn (hh : IsC0On h D) : ContinuousOn h D :=
  fun x hx ↦ (hh x hx).continuousWithinAt

/-- Every $C^1$ map on `D` is $C^0$ on `D`. -/
theorem IsC1On.isC0On (hh : IsC1On h D) : IsC0On h D := fun x hx ↦ (hh x hx).continuousAt

/-- Every map satisfying `IsC1On h D` is Fréchet differentiable at each point of `D`. -/
theorem IsC1On.differentiableAt (hh : IsC1On h D) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    DifferentiableAt ℝ h x := (hh x hx).differentiableAt one_ne_zero

/-- On an open set `D`, `IsC1On h D` is equivalent to `ContDiffOn ℝ 1 h D`. -/
theorem isC1On_iff_contDiffOn (hD : IsOpen D) : IsC1On h D ↔ ContDiffOn ℝ 1 h D :=
  ⟨fun hh x hx ↦ (hh x hx).contDiffWithinAt, fun hh x hx ↦ (hh x hx).contDiffAt (hD.mem_nhds hx)⟩

private noncomputable def basisCLM (i : Fin m) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single i (1 : ℝ))

private lemma basisCLM_ofLp (i k : Fin m) (j : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    (basisCLM i j v).ofLp k = if k = i then v.ofLp j else 0 := by
  have heq : basisCLM i j v = v.ofLp j • EuclideanSpace.single i (1 : ℝ) := rfl
  rw [heq]; by_cases hki : k = i
  · subst hki; simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, hki]

private lemma fderiv_eq_sum_jacobianMatrix {y : EuclideanSpace ℝ (Fin n)}
    (hy : DifferentiableAt ℝ h y) :
    fderiv ℝ h y = ∑ i : Fin m, ∑ j : Fin n, jacobianMatrix h y i j • basisCLM i j := by
  ext v k
  let pk := (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
  change (fderiv ℝ h y v).ofLp k =
    pk ((∑ i : Fin m, ∑ j : Fin n, jacobianMatrix h y i j • basisCLM i j) v)
  rw [← fderiv_coordFun_apply hy k v, FunLike.coe_sum, Finset.sum_apply, map_sum]
  have hrhs : (∑ i : Fin m, pk ((∑ j : Fin n, jacobianMatrix h y i j • basisCLM i j) v)) =
      ∑ j : Fin n, jacobianMatrix h y k j * v.ofLp j := by
    rw [Finset.sum_eq_single k]
    · rw [FunLike.coe_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, map_smul, smul_eq_mul]
      change jacobianMatrix h y k j * (basisCLM k j v).ofLp k = _; simp [basisCLM_ofLp]
    · intro i _ hik; rw [FunLike.coe_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_apply, map_smul, smul_eq_mul]
      change jacobianMatrix h y i j * (basisCLM i j v).ofLp k = 0; simp [basisCLM_ofLp, hik.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hrhs]; conv_lhs => rw [← sum_ofLp_smul_single v]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, jacobianMatrix_apply, mul_comm]

private lemma continuous_matrix_entry (i : Fin m) (j : Fin n) :
    Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) := by
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact L.continuous_of_finiteDimensional

/-- On an open set `D`, `IsC1On h D` holds iff `h` is differentiable on `D` and `jacobianMatrix h`
is continuous on `D`. -/
theorem isC1On_iff_continuousOn_jacobianMatrix (hD : IsOpen D) :
    IsC1On h D ↔ DifferentiableOn ℝ h D ∧ ContinuousOn (jacobianMatrix h) D := by
  refine ⟨fun hh ↦ ⟨fun x hx ↦ (hh.differentiableAt hx).differentiableWithinAt, fun x hx ↦ ?_⟩,
    ?_⟩
  · let L : (Fin m → Fin n → ℝ) →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ :=
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hpi : ContinuousAt (fun y i j ↦
        fderiv ℝ (coordFun h i) y (EuclideanSpace.single j (1 : ℝ))) x :=
      continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single j (1 : ℝ))).continuous.continuousAt.comp
          ((contDiffAt_coordFun (hh x hx) i).continuousAt_fderiv one_ne_zero)
    exact (L.continuous_of_finiteDimensional.continuousAt.comp hpi).continuousWithinAt
  · rintro ⟨hd, hcont⟩ x hx; rw [contDiffAt_one_iff]
    refine ⟨fderiv ℝ h, D, hD.mem_nhds hx, ?_,
      fun y hy ↦ (hd.differentiableAt (hD.mem_nhds hy)).hasFDerivAt⟩
    refine ContinuousOn.congr ?_
      (fun y hy ↦ fderiv_eq_sum_jacobianMatrix (hd.differentiableAt (hD.mem_nhds hy)))
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((continuous_matrix_entry i j).comp_continuousOn hcont).smul continuousOn_const

end RegularityLemmas

section LocalInvAndHomeomorphDefs

/-- The local inverse `s⁻¹ : ℝⁿ → ℝⁿ` of `s` restricted to `D`, via `Function.invFunOn s D`. -/
noncomputable def localInv {n : ℕ} (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  Function.invFunOn s D
theorem localInv_def {n : ℕ} (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin n))) : localInv s D = Function.invFunOn s D := by rfl

/-- Left-inverse property of `localInv s D` on `D` when `s` is injective on `D`. -/
theorem localInv_apply_image {n : ℕ} {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hs : Set.InjOn s D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) : localInv s D (s x) = x :=
  hs.leftInvOn_invFunOn hx

/-- Right-inverse property `s (localInv s D y) = y` for every `y ∈ s '' D`. -/
theorem apply_localInv {n : ℕ} {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ s '' D) :
    s (localInv s D y) = y := Function.invFunOn_eq hy

/-- Membership property `localInv s D y ∈ D` for every `y ∈ s '' D`. -/
theorem localInv_mem {n : ℕ} {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ s '' D) :
    localInv s D y ∈ D := Function.invFunOn_mem hy

/-- Uniqueness of the local inverse on `s '' D`: any left inverse `sInv` on `D` agrees with
`localInv s D` at every `y ∈ s '' D`. -/
theorem localInv_eq_of_leftInvOn {n : ℕ}
    {s sInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hleft : Set.LeftInvOn sInv s D)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ s '' D) : localInv s D y = sInv y := by
  obtain ⟨x, hx, rfl⟩ := hy; rw [localInv_apply_image hleft.injOn hx, hleft hx]

@[simp, grind =] theorem localInv_id_univ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    localInv (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) Set.univ x = x :=
  localInv_apply_image (Set.injOn_id Set.univ) (Set.mem_univ x)

/-- `h` is a homeomorphism from `A` to `B` (in the ambient-neighborhood sense): `h` maps `A`
bijectively onto `B` with `h ∈ C⁰(A)` and admits an inverse `hInv` with `hInv ∈ C⁰(B)`. -/
def IsHomeomorphOn {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Set.BijOn h A B ∧ IsC0On h A ∧ ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    Set.LeftInvOn hInv h A ∧ Set.RightInvOn hInv h B ∧ IsC0On hInv B
theorem isHomeomorphOn_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A B : Set (EuclideanSpace ℝ (Fin n))) : IsHomeomorphOn h A B =
      (Set.BijOn h A B ∧ IsC0On h A ∧ ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        Set.LeftInvOn hInv h A ∧ Set.RightInvOn hInv h B ∧ IsC0On hInv B) := by rfl
@[simp, grind =] theorem isHomeomorphOn_iff {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A B : Set (EuclideanSpace ℝ (Fin n))) : IsHomeomorphOn h A B ↔
      Set.BijOn h A B ∧ IsC0On h A ∧ ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        Set.LeftInvOn hInv h A ∧ Set.RightInvOn hInv h B ∧ IsC0On hInv B := by rfl

/-- `h` is a $C^1$-homeomorphism from `A` to `B`: `h` maps `A` bijectively onto `B` with
`h ∈ C¹(A)` and admits an inverse `hInv` with `hInv ∈ C¹(B)`. -/
def IsC1HomeomorphOn {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Set.BijOn h A B ∧ IsC1On h A ∧ ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    Set.LeftInvOn hInv h A ∧ Set.RightInvOn hInv h B ∧ IsC1On hInv B
theorem isC1HomeomorphOn_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A B : Set (EuclideanSpace ℝ (Fin n))) : IsC1HomeomorphOn h A B =
      (Set.BijOn h A B ∧ IsC1On h A ∧ ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        Set.LeftInvOn hInv h A ∧ Set.RightInvOn hInv h B ∧ IsC1On hInv B) := by rfl
@[simp, grind =] theorem isC1HomeomorphOn_iff {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (A B : Set (EuclideanSpace ℝ (Fin n))) : IsC1HomeomorphOn h A B ↔
      Set.BijOn h A B ∧ IsC1On h A ∧ ∃ hInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        Set.LeftInvOn hInv h A ∧ Set.RightInvOn hInv h B ∧ IsC1On hInv B := by rfl

/-- Every $C^1$-homeomorphism from `A` to `B` is a homeomorphism from `A` to `B`. -/
theorem IsC1HomeomorphOn.isHomeomorphOn {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hh : IsC1HomeomorphOn h A B) :
    IsHomeomorphOn h A B :=
  let ⟨hbij, hc1, hInv, hl, hr, hc1Inv⟩ := hh
  ⟨hbij, fun x hx ↦ (hc1 x hx).continuousAt, hInv, hl, hr, fun y hy ↦ (hc1Inv y hy).continuousAt⟩

end LocalInvAndHomeomorphDefs

section C1HomeomorphCalculus
variable {n : ℕ} {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {D : Set (EuclideanSpace ℝ (Fin n))}

private lemma jacobianMatrix_mul_eq_one_of_leftInvOn
    {sInv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hD : IsOpen D) (hs : IsC1On s D)
    (hleft : Set.LeftInvOn sInv s D) (hsInv : IsC1On sInv (s '' D))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    jacobianMatrix sInv (s x) * jacobianMatrix s x = 1 ∧
      jacobianMatrix s x * jacobianMatrix sInv (s x) = 1 := by
  have hev : sInv ∘ s =ᶠ[𝓝 x] id := by filter_upwards [hD.mem_nhds hx] with y hy using hleft hy
  have h1 : jacobianMatrix sInv (s x) * jacobianMatrix s x = 1 := by
    rw [← jacobianMatrix_comp (hsInv.differentiableAt (Set.mem_image_of_mem s hx))
      (hs.differentiableAt hx), jacobianMatrix_congr_of_eventuallyEq hev, jacobianMatrix_id]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- If `D` is open and `s` is a $C^1$-homeomorphism onto `s '' D`, then `jacobianMatrix s x` is
invertible at every `x ∈ D`. -/
theorem IsC1HomeomorphOn.isUnit_jacobianMatrix (hD : IsOpen D)
    (hs : IsC1HomeomorphOn s D (s '' D)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    IsUnit (jacobianMatrix s x) := by
  obtain ⟨_, hsC1, sInv, hleft, _, hsInvC1⟩ := hs
  obtain ⟨hBA, hAB⟩ := jacobianMatrix_mul_eq_one_of_leftInvOn hD hsC1 hleft hsInvC1 hx
  exact ⟨⟨jacobianMatrix s x, jacobianMatrix sInv (s x), hAB, hBA⟩, rfl⟩

/-- If `D` is open and `s` is a $C^1$-homeomorphism onto `s '' D`, then `s '' D` is open. -/
theorem IsC1HomeomorphOn.isOpen_image (hD : IsOpen D)
    (hs : IsC1HomeomorphOn s D (s '' D)) : IsOpen (s '' D) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, hx, rfl⟩
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp (hs.isUnit_jacobianMatrix hD hx)).ne_zero
  let e := (jacobianMatrix s x).toEuclideanCLE hdet
  have hstrict : HasStrictFDerivAt s (e : EuclideanSpace ℝ (Fin n) →L[ℝ] _) x := by
    rw [Matrix.coe_toEuclideanCLE, toEuclideanCLM_jacobianMatrix (hs.2.1.differentiableAt hx)]
    exact ((isC1On_iff _ _).mp hs.2.1 x hx).hasStrictFDerivAt_fderiv one_ne_zero
  rw [← hstrict.map_nhds_eq_of_equiv]; exact Filter.image_mem_map (hD.mem_nhds hx)

/-- If `D` is open and `s` is a $C^1$-homeomorphism onto `s '' D`, then `localInv s D` is $C^1$
on `s '' D`. -/
theorem IsC1HomeomorphOn.isC1On_localInv (hD : IsOpen D)
    (hs : IsC1HomeomorphOn s D (s '' D)) : IsC1On (localInv s D) (s '' D) := by
  have hOpen : IsOpen (s '' D) := hs.isOpen_image hD
  obtain ⟨_, _, sInv, hleft, _, hsInvC1⟩ := hs; intro y hy
  have hev : localInv s D =ᶠ[𝓝 y] sInv := by
    filter_upwards [hOpen.mem_nhds hy] with z hz using localInv_eq_of_leftInvOn hleft hz
  exact (hsInvC1 y hy).congr_of_eventuallyEq hev

/-- On an open set `D`, `IsC1HomeomorphOn s D (s '' D)` is equivalent to injectivity on `D`,
`IsC1On s D`, and `IsC1On (localInv s D) (s '' D)`. -/
theorem isC1HomeomorphOn_iff_localInv (hD : IsOpen D) :
    IsC1HomeomorphOn s D (s '' D) ↔
      Set.BijOn s D (s '' D) ∧ IsC1On s D ∧ IsC1On (localInv s D) (s '' D) :=
  ⟨fun hs ↦ ⟨hs.1, hs.2.1, hs.isC1On_localInv hD⟩,
   fun ⟨hbij, hsC1, hsInv⟩ ↦ ⟨hbij, hsC1, localInv s D,
     fun _ hx ↦ localInv_apply_image hbij.injOn hx, fun _ hy ↦ apply_localInv hy, hsInv⟩⟩

/-- Inverse Jacobian identity `(jacobianMatrix s x)⁻¹ = jacobianMatrix (localInv s D) (s x)` for
`x ∈ D`. -/
theorem IsC1HomeomorphOn.jacobianMatrix_inv (hD : IsOpen D)
    (hs : IsC1HomeomorphOn s D (s '' D)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    (jacobianMatrix s x)⁻¹ = jacobianMatrix (localInv s D) (s x) := by
  have hOpen : IsOpen (s '' D) := hs.isOpen_image hD
  obtain ⟨_, hsC1, sInv, hleft, _, hsInvC1⟩ := hs
  obtain ⟨_, hAB⟩ := jacobianMatrix_mul_eq_one_of_leftInvOn hD hsC1 hleft hsInvC1 hx
  have hev : localInv s D =ᶠ[𝓝 (s x)] sInv := by
    filter_upwards [hOpen.mem_nhds (Set.mem_image_of_mem s hx)] with z hz
      using localInv_eq_of_leftInvOn hleft hz
  rw [jacobianMatrix_congr_of_eventuallyEq hev]; exact Matrix.inv_eq_right_inv hAB

/-- Product identity `jacobianMatrix s x * jacobianMatrix (localInv s D) (s x) = 1` for `x ∈ D`. -/
theorem IsC1HomeomorphOn.jacobianMatrix_mul_localInv (hD : IsOpen D)
    (hs : IsC1HomeomorphOn s D (s '' D)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    jacobianMatrix s x * jacobianMatrix (localInv s D) (s x) = 1 := by
  rw [← hs.jacobianMatrix_inv hD hx]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hs.isUnit_jacobianMatrix hD hx))

/-- Product identity `jacobianMatrix (localInv s D) (s x) * jacobianMatrix s x = 1` for `x ∈ D`. -/
theorem IsC1HomeomorphOn.jacobianMatrix_localInv_mul (hD : IsOpen D)
    (hs : IsC1HomeomorphOn s D (s '' D)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    jacobianMatrix (localInv s D) (s x) * jacobianMatrix s x = 1 :=
  mul_eq_one_comm.mp (hs.jacobianMatrix_mul_localInv hD hx)

end C1HomeomorphCalculus

section CompLocalInvAndLipschitz

/-- If `D` is open, `s` is a $C^1$-homeomorphism onto `s '' D`, and `f` is $C^1$ on `D`, then
`f ∘ localInv s D` is $C^1$ on `s '' D`. -/
theorem isC1On_comp_localInv {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hs : IsC1HomeomorphOn s D (s '' D)) (hf : IsC1On f D) :
    IsC1On (f ∘ localInv s D) (s '' D) :=
  let hsInv := hs.isC1On_localInv hD
  fun y hy ↦ ((isC1On_iff _ _).mp hf (localInv s D y) (localInv_mem hy)).comp y
    ((isC1On_iff _ _).mp hsInv y hy)

/-- Jacobian formula `J_{f ∘ s⁻¹}(s x) = J_f(x) * (J_s(x))⁻¹` for `x ∈ D`. -/
theorem jacobianMatrix_comp_localInv {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hs : IsC1HomeomorphOn s D (s '' D)) (hf : IsC1On f D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    jacobianMatrix (f ∘ localInv s D) (s x) = jacobianMatrix f x * (jacobianMatrix s x)⁻¹ := by
  obtain ⟨hbij, _, _⟩ := (isC1HomeomorphOn_iff _ _ _).mp hs
  have hx_eq : localInv s D (s x) = x := localInv_apply_image hbij.injOn hx
  have hdf : DifferentiableAt ℝ f (localInv s D (s x)) := by
    rw [hx_eq]; exact hf.differentiableAt hx
  have hdsInv : DifferentiableAt ℝ (localInv s D) (s x) :=
    (hs.isC1On_localInv hD).differentiableAt (Set.mem_image_of_mem s hx)
  rw [jacobianMatrix_comp hdf hdsInv, hx_eq, hs.jacobianMatrix_inv hD hx]

/-- Invertibility of `jacobianMatrix (f ∘ localInv s D) (s x)` when `jacobianMatrix f x` is
invertible. -/
theorem isUnit_jacobianMatrix_comp_localInv {n : ℕ}
    {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hs : IsC1HomeomorphOn s D (s '' D)) (hf : IsC1On f D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hunit : IsUnit (jacobianMatrix f x)) :
    IsUnit (jacobianMatrix (f ∘ localInv s D) (s x)) := by
  rw [jacobianMatrix_comp_localInv hD hs hf hx]
  exact hunit.mul (Matrix.isUnit_nonsing_inv_iff.mpr (hs.isUnit_jacobianMatrix hD hx))

/-- Inverse Jacobian formula `(J_{f ∘ s⁻¹}(s x))⁻¹ = J_s(x) * (J_f(x))⁻¹` when `J_f(x)` is
invertible. -/
theorem jacobianMatrix_comp_localInv_inv {n : ℕ}
    {f s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hs : IsC1HomeomorphOn s D (s '' D)) (hf : IsC1On f D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hunit : IsUnit (jacobianMatrix f x)) :
    (jacobianMatrix (f ∘ localInv s D) (s x))⁻¹ = jacobianMatrix s x * (jacobianMatrix f x)⁻¹ := by
  rw [jacobianMatrix_comp_localInv hD hs hf hx]; refine Matrix.inv_eq_right_inv ?_
  have hs_det := (Matrix.isUnit_iff_isUnit_det _).mp (hs.isUnit_jacobianMatrix hD hx)
  have hf_det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  calc jacobianMatrix f x * (jacobianMatrix s x)⁻¹ *
        (jacobianMatrix s x * (jacobianMatrix f x)⁻¹)
      = jacobianMatrix f x * ((jacobianMatrix s x)⁻¹ * jacobianMatrix s x) *
          (jacobianMatrix f x)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = jacobianMatrix f x * (jacobianMatrix f x)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hs_det, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ hf_det

/-- Positive-constant Lipschitz predicate `h ∈ Lip_β(D)`: `0 < β` and
`‖h x - h x'‖ ≤ β * ‖x - x'‖` on `D`. -/
def IsLipschitzOn {α γ : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup γ]
    (β : ℝ) (h : α → γ) (D : Set α) : Prop :=
  0 < β ∧ ∀ x ∈ D, ∀ x' ∈ D, ‖h x - h x'‖ ≤ β * ‖x - x'‖
theorem isLipschitzOn_def {α γ : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup γ]
    (β : ℝ) (h : α → γ) (D : Set α) :
    IsLipschitzOn β h D = (0 < β ∧ ∀ x ∈ D, ∀ x' ∈ D, ‖h x - h x'‖ ≤ β * ‖x - x'‖) := by rfl
@[simp, grind =] theorem isLipschitzOn_iff {α γ : Type*}
    [SeminormedAddCommGroup α] [SeminormedAddCommGroup γ] (β : ℝ) (h : α → γ) (D : Set α) :
    IsLipschitzOn β h D ↔ 0 < β ∧ ∀ x ∈ D, ∀ x' ∈ D, ‖h x - h x'‖ ≤ β * ‖x - x'‖ := by rfl

end CompLocalInvAndLipschitz

end Papers.arxiv_2103_14774
