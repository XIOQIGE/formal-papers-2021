module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoyu Dai, Yang Liu, Yifei Pan, "$L^2$
   estimate for polynomials of the Laplace operator with Gaussian measure", arXiv:2106.03938,
   https://arxiv.org/abs/2106.03938. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Gaussian Weight Calculus, Twisted Laplacian Commutators, and Gaussian Integration by Parts

For functions on `EuclideanSpace ℝ (Fin n)`, this module develops the differential and integral
identities underlying the $L^2(\mathbb{R}^n, e^{-|x|^2})$ a priori coercivity estimate for the
Laplace operator and its constant-coefficient shifts:

1. Calculus of the quadratic Gaussian weight exponent $\varphi(x) = \|x\|^2$ (`gaussianWeight`),
   computing $\nabla \varphi(x) = 2x$, $\Delta \varphi(x) = 2n$,
   $\|\nabla \varphi(x)\|^2 = 4\|x\|^2$, $\nabla(\|\nabla \varphi\|^2)(x) = 8x$, and
   $\Delta(\|\nabla \varphi\|^2)(x) = 8n$, together with `C^k` smoothness
   (`contDiff_complexGradNormSq`) of the canonical squared Euclidean gradient norm
   `EllipticCarleman.complexGradNormSq` ($|\nabla \phi(x)|^2$).
2. Pointwise expansion of the twisted formal adjoint action
   $\Delta_\varphi^* \phi = \overline{e^\varphi \Delta(\overline{\phi} e^{-\varphi})}$ for a general
   twice continuously differentiable weight $\varphi$, and the fourth-order commutator expansion for
   $\Delta(\Delta_\varphi^* \phi) - \Delta_\varphi^*(\Delta \phi)$.
3. The Euler radial commutator identity $\Delta(\nabla \phi \cdot x) = \nabla(\Delta \phi) \cdot x
   + 2 \Delta \phi$ for three-times continuously differentiable complex-valued functions.
4. Specialization to the Gaussian weight $\varphi(x) = \|x\|^2$, yielding the pointwise identity
   $\Delta(\Delta_\varphi^* \phi) - \Delta_\varphi^*(\Delta \phi) = 8n\phi + 16(\nabla\phi \cdot x)
   - 8\Delta\phi$ and, via integration by parts on smooth compactly supported test functions, the
   weighted commutator identity
   $\langle \phi, \Delta(\Delta_\varphi^* \phi) - \Delta_\varphi^*(\Delta \phi) \rangle_\varphi
   = 8n \|\phi\|_\varphi^2 + 8 \|\nabla \phi\|_\varphi^2$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2106.03938».gaussianWeight`: the quadratic Gaussian weight exponent
  `x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin n)`, with calculus lemmas `gradient_gaussianWeight`,
  `laplacian_gaussianWeight`, `norm_gradient_gaussianWeight_sq`,
  `gradient_norm_gradient_gaussianWeight_sq`, and `laplacian_norm_gradient_gaussianWeight_sq`.
* `Papers.«arxiv-2106.03938».complexGradNormSq`,
  `Papers.«arxiv-2106.03938».contDiff_complexGradNormSq`: canonical squared Euclidean gradient norm
  and its `C^k` regularity when `ϕ` is `C^{k+1}`.
* `Papers.«arxiv-2106.03938».conj_exp_mul_laplacian_conj_mul_exp_neg`: pointwise expansion of
  `conj (exp (φ x) * Δ (fun y ↦ conj (ϕ y) * exp (-φ y)) x)`.
* `Papers.«arxiv-2106.03938».laplacian_twistedAdj_sub_twistedAdj_laplacian_general`: general
  fourth-order smooth-weight commutator formula for `Δ (Δ_φ^* ϕ) - Δ_φ^* (Δ ϕ)`.
* `Papers.«arxiv-2106.03938».laplacian_fderiv_self`: the Euler commutator identity
  `Δ (fun y ↦ fderiv ℝ ϕ y y) x = fderiv ℝ (Δ ϕ) x x + 2 * Δ ϕ x`.
* `Papers.«arxiv-2106.03938».gaussian_commutator_eq`: pointwise Gaussian commutator identity
  `Δ (Δ_φ^* ϕ) x - Δ_φ^* (Δ ϕ) x = 8 * n * ϕ x + 16 * fderiv ℝ ϕ x x - 8 * Δ ϕ x`.
* `Papers.«arxiv-2106.03938».integral_conj_mul_two_fderiv_self_sub_laplacian_gaussian`: Gaussian
  integration-by-parts identity equating `∫ conj ϕ * (2 * Dϕ(x) - Δϕ) * exp(-‖x‖²)` to
  `∫ complexGradNormSq ϕ * exp(-‖x‖²)` for smooth compactly supported `ϕ`.
* `Papers.«arxiv-2106.03938».integral_gaussian_commutator_eq` and
  `Papers.«arxiv-2106.03938».re_integral_gaussian_commutator_eq`: the Gaussian weighted commutator
  energy identity in `ℂ` and `ℝ`, together with
  `Papers.«arxiv-2106.03938».integral_complexGradNormSq_mul_exp_neg_gaussianWeight_nonneg` and
  `Papers.«arxiv-2106.03938».eight_mul_le_re_integral_gaussian_commutator`.

## Source correspondence

* `conj_exp_mul_laplacian_conj_mul_exp_neg`: equation `(\ref{1})` in `main.tex` (lines 279–282).
* `laplacian_twistedAdj_sub_twistedAdj_laplacian_general`: equation `(\ref{41})` in `main.tex`
  (lines 300–307).
* `gradient_gaussianWeight`, `laplacian_gaussianWeight`, `norm_gradient_gaussianWeight_sq`,
  `gradient_norm_gradient_gaussianWeight_sq`, `laplacian_norm_gradient_gaussianWeight_sq`:
  Gaussian weight derivatives in `main.tex` (lines 308–309).
* `laplacian_fderiv_self`: Euler commutator formula in `main.tex` (line 311).
* `gaussian_commutator_eq`: pointwise Gaussian commutator formula in `main.tex` (lines 312–315).
* `integral_conj_mul_two_fderiv_self_sub_laplacian_gaussian`: Gaussian integration-by-parts step in
  `main.tex` (lines 324–336).
* `integral_gaussian_commutator_eq`, `re_integral_gaussian_commutator_eq`: Lemma 2.4
  (`\label{lemmak}`, lines 266–343) in `main.tex`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2106_03938

open InnerProductSpace Laplacian MeasureTheory
open scoped ComplexConjugate ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Gaussian Weight and Complex Gradient Norm Squared -/

section GaussianWeight

/-- The quadratic Gaussian weight exponent `φ(x) = ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin n)`. -/
def gaussianWeight (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ 2

/-- Function-level unfolding of `gaussianWeight`. -/
theorem gaussianWeight_def (n : ℕ) :
    gaussianWeight n = fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem gaussianWeight_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    gaussianWeight n x = ‖x‖ ^ 2 :=
  rfl

/-- The Gaussian weight exponent `‖x‖ ^ 2` is everywhere nonnegative. -/
theorem gaussianWeight_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaussianWeight n x :=
  sq_nonneg ‖x‖

/-- The Gaussian weight exponent `x ↦ ‖x‖ ^ 2` is smooth of arbitrary order `k`. -/
theorem contDiff_gaussianWeight (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (gaussianWeight n) :=
  contDiff_id.norm_sq ℝ

/-- The gradient of `gaussianWeight n` at `x` is `2 • x`. -/
@[simp]
theorem gradient_gaussianWeight (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (gaussianWeight n) x = (2 : ℝ) • x := by
  simpa [gaussianWeight_def] using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x

/-- The Laplacian of `gaussianWeight n` at every point `x` equals `2 * n`. -/
@[simp]
theorem laplacian_gaussianWeight (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (gaussianWeight n) x = 2 * (n : ℝ) := by
  rw [gaussianWeight_def, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]

/-- The squared norm of the gradient of `gaussianWeight n` at `x` is `4 * ‖x‖ ^ 2`. -/
theorem norm_gradient_gaussianWeight_sq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖∇ (gaussianWeight n) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
  rw [gradient_gaussianWeight, norm_smul, Real.norm_ofNat, mul_pow]
  ring

/-- The gradient of `y ↦ ‖∇ (gaussianWeight n) y‖ ^ 2` at `x` is `8 • x`. -/
theorem gradient_norm_gradient_gaussianWeight_sq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ ‖∇ (gaussianWeight n) y‖ ^ 2) x = (8 : ℝ) • x := by
  have hfun : (fun y ↦ ‖∇ (gaussianWeight n) y‖ ^ 2) = fun y ↦ (8 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
    ext y
    rw [norm_gradient_gaussianWeight_sq]
    ring
  rw [hfun, TauCeti.gradient_mul_norm_sq_add]

/-- The Laplacian of `y ↦ ‖∇ (gaussianWeight n) y‖ ^ 2` at `x` equals `8 * n`. -/
theorem laplacian_norm_gradient_gaussianWeight_sq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ ‖∇ (gaussianWeight n) y‖ ^ 2) x = 8 * (n : ℝ) := by
  have hfun : (fun y ↦ ‖∇ (gaussianWeight n) y‖ ^ 2) = (4 : ℝ) • gaussianWeight n := by
    ext y
    rw [norm_gradient_gaussianWeight_sq, Pi.smul_apply, gaussianWeight_apply, smul_eq_mul]
  rw [hfun, InnerProductSpace.laplacian_smul (4 : ℝ) (contDiff_gaussianWeight n).contDiffAt,
    laplacian_gaussianWeight]
  ring

end GaussianWeight

section ComplexGradNormSq

/-- Squared Euclidean gradient norm `|∇ϕ(x)|² = ∑ j, ‖Dϕ(x)(e_j)‖²`. -/
def complexGradNormSq {n : ℕ} (ϕ : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, ‖fderiv ℝ ϕ x (EuclideanSpace.single j 1)‖ ^ 2

/-- Function-level unfolding of `complexGradNormSq`. -/
theorem complexGradNormSq_def {n : ℕ} (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    complexGradNormSq ϕ =
      fun x ↦ ∑ j : Fin n, ‖fderiv ℝ ϕ x (EuclideanSpace.single j 1)‖ ^ 2 :=
  rfl

/-- Pointwise unfolding of `complexGradNormSq`. -/
@[simp]
theorem complexGradNormSq_apply {n : ℕ} (ϕ : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    complexGradNormSq ϕ x = ∑ j : Fin n, ‖fderiv ℝ ϕ x (EuclideanSpace.single j 1)‖ ^ 2 :=
  rfl

/-- `complexGradNormSq` is everywhere nonnegative. -/
theorem complexGradNormSq_nonneg {n : ℕ} (ϕ : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ complexGradNormSq ϕ x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- If `ϕ` is `C^{k+1}`, then `complexGradNormSq ϕ` is `C^k`. -/
theorem contDiff_complexGradNormSq {n : ℕ} {k : WithTop ℕ∞}
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ (k + 1) ϕ) :
    ContDiff ℝ k (complexGradNormSq ϕ) := by
  rw [complexGradNormSq_def]
  have hf : ContDiff ℝ k (fderiv ℝ ϕ) := hϕ.fderiv_right le_rfl
  exact ContDiff.sum fun j _ ↦ (hf.clm_apply contDiff_const).norm_sq ℝ

end ComplexGradNormSq

/-! ### 2. Pointwise Twisted Laplacian Expansion and General Weight Commutator -/

section GeneralWeightCommutator

private lemma laplacian_conj_comp {n : ℕ} (ϕ : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ conj (ϕ y)) x = conj (Δ ϕ x) := by
  have h := congrFun (InnerProductSpace.laplacian_CLE_comp_left (f := ϕ) (l := Complex.conjCLE)) x
  simpa [Function.comp_def] using h

private lemma fderiv_conj_comp {n : ℕ} (ϕ : EuclideanSpace ℝ (Fin n) → ℂ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ conj (ϕ y)) x v = conj (fderiv ℝ ϕ x v) := by
  have h := DFunLike.congr_fun (Complex.conjCLE.comp_fderiv (f := ϕ) (x := x)) v
  simpa [Function.comp_def] using h

private lemma gradient_exp_neg {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) :
    ∇ (fun y ↦ Real.exp (-φ y)) x = (-Real.exp (-φ x)) • ∇ φ x := by
  have hneg : HasGradientAt (fun y ↦ -φ y) (-∇ φ x) x := by
    rw [← TauCeti.gradient_neg]
    exact hφ.neg.hasGradientAt
  have hcomp : HasGradientAt (Real.exp ∘ fun y ↦ -φ y) (Real.exp (-φ x) • -∇ φ x) x :=
    HasDerivAt.comp_hasGradientAt (f := Real.exp) (g := fun y ↦ -φ y)
      (Real.hasDerivAt_exp (-φ x)) hneg
  simpa [Function.comp_def, smul_neg, neg_smul] using hcomp.gradient

private lemma laplacian_exp_neg {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) :
    Δ (fun y ↦ Real.exp (-φ y)) x =
      Real.exp (-φ x) * ‖∇ φ x‖ ^ 2 - Real.exp (-φ x) * Δ φ x := by
  have h := ContDiffAt.laplacian_comp (F := Real.exp) (q := fun y ↦ -φ y) (x := x)
    Real.contDiff_exp.contDiffAt hφ.neg
  have hd2 : deriv (deriv Real.exp) (-φ x) = Real.exp (-φ x) := by
    simp [Real.deriv_exp]
  change Δ (Real.exp ∘ fun y ↦ -φ y) x =
    Real.exp (-φ x) * ‖∇ φ x‖ ^ 2 - Real.exp (-φ x) * Δ φ x
  rw [h, hd2, Real.deriv_exp, show (fun y ↦ -φ y) = -φ from rfl, TauCeti.gradient_neg, norm_neg,
    InnerProductSpace.laplacian_neg, Pi.neg_apply]
  ring

/-- Pointwise expansion of the twisted formal adjoint of the Laplacian with respect to a smooth
weight `e^{-φ}`: for `C²` functions `φ : ℝⁿ → ℝ` and `ϕ : ℝⁿ → ℂ`,
`conj (e^{φ(x)} Δ(conj ϕ · e^{-φ})(x)) = Δϕ(x) + ‖∇φ(x)‖² ϕ(x) - Δφ(x) ϕ(x) - 2 Dϕ(x)(∇φ(x))`. -/
theorem conj_exp_mul_laplacian_conj_mul_exp_neg {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hϕ : ContDiff ℝ 2 ϕ) (x : EuclideanSpace ℝ (Fin n)) :
    conj ((Real.exp (φ x) : ℂ) * Δ (fun y ↦ conj (ϕ y) * (Real.exp (-φ y) : ℂ)) x) =
      Δ ϕ x + (‖∇ φ x‖ ^ 2 : ℂ) * ϕ x - (Δ φ x : ℂ) * ϕ x - 2 * fderiv ℝ ϕ x (∇ φ x) := by
  have hfun : (fun y ↦ conj (ϕ y) * (Real.exp (-φ y) : ℂ)) =
      fun y ↦ Real.exp (-φ y) • conj (ϕ y) := by
    ext y
    rw [Complex.real_smul, mul_comm]
  have hw : ContDiffAt ℝ 2 (fun y ↦ Real.exp (-φ y)) x :=
    (Real.contDiff_exp.comp hφ.neg).contDiffAt
  have hψ : ContDiffAt ℝ 2 (fun y ↦ conj (ϕ y)) x :=
    (Complex.conjCLE.contDiff.comp hϕ).contDiffAt
  have hφd : DifferentiableAt ℝ φ x := (hφ.differentiable (by norm_num)) x
  have hexp_cancel : (Real.exp (φ x) : ℂ) * (Real.exp (-φ x) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [hfun, hw.laplacian_fun_smul hψ, laplacian_conj_comp, gradient_exp_neg hφd,
    ContinuousLinearMap.map_smul, fderiv_conj_comp, laplacian_exp_neg hφ.contDiffAt]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  calc conj ((Real.exp (φ x) : ℂ) *
        ((Real.exp (-φ x) : ℂ) * conj (Δ ϕ x) +
          2 * (-(Real.exp (-φ x) : ℂ) * conj (fderiv ℝ ϕ x (∇ φ x))) +
          ((Real.exp (-φ x) : ℂ) * (‖∇ φ x‖ ^ 2 : ℂ) -
            (Real.exp (-φ x) : ℂ) * (Δ φ x : ℂ)) * conj (ϕ x)))
      = conj (((Real.exp (φ x) : ℂ) * (Real.exp (-φ x) : ℂ)) *
          (conj (Δ ϕ x) + (‖∇ φ x‖ ^ 2 : ℂ) * conj (ϕ x) -
            (Δ φ x : ℂ) * conj (ϕ x) - 2 * conj (fderiv ℝ ϕ x (∇ φ x)))) := by
        congr 1
        ring
    _ = Δ ϕ x + (‖∇ φ x‖ ^ 2 : ℂ) * ϕ x - (Δ φ x : ℂ) * ϕ x - 2 * fderiv ℝ ϕ x (∇ φ x) := by
        rw [hexp_cancel, one_mul]
        simp only [map_sub, map_add, map_mul, map_pow, RingHomCompTriple.comp_apply,
          RingHom.id_apply, Complex.conj_ofReal, map_ofNat]

/-- General fourth-order smooth-weight commutator formula: for `C⁴` functions `φ : ℝⁿ → ℝ` and
`ϕ : ℝⁿ → ℂ`, let `T ψ(x) = conj (e^{φ(x)} Δ(conj ψ · e^{-φ})(x))`; then `Δ(T ϕ)(x) - T(Δ ϕ)(x)`
expands into first- and second-order operators involving `‖∇φ‖²`, `Δφ`, and `∇φ`. -/
theorem laplacian_twistedAdj_sub_twistedAdj_laplacian_general {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ 4 φ) (hϕ : ContDiff ℝ 4 ϕ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ conj ((Real.exp (φ y) : ℂ) *
        Δ (fun z ↦ conj (ϕ z) * (Real.exp (-φ z) : ℂ)) y)) x -
      conj ((Real.exp (φ x) : ℂ) *
        Δ (fun z ↦ conj (Δ ϕ z) * (Real.exp (-φ z) : ℂ)) x) =
      (Δ (fun y ↦ ‖∇ φ y‖ ^ 2) x : ℂ) * ϕ x +
        2 * fderiv ℝ ϕ x (∇ (fun y ↦ ‖∇ φ y‖ ^ 2) x) -
        (Δ (Δ φ) x : ℂ) * ϕ x -
        2 * fderiv ℝ ϕ x (∇ (Δ φ) x) -
        2 * Δ (fun y ↦ fderiv ℝ ϕ y (∇ φ y)) x +
        2 * fderiv ℝ (Δ ϕ) x (∇ φ x) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hϕ2 : ContDiff ℝ 2 ϕ := hϕ.of_le (by norm_num)
  have hΔϕ2 : ContDiff ℝ 2 (Δ ϕ) := hϕ.laplacian (m := 2) (by norm_num)
  have hgradφ3 : ContDiff ℝ 3 (∇ φ) := hφ.gradient_right (m := 3) (by norm_num)
  have hnorm2 : ContDiff ℝ 2 (fun y ↦ ‖∇ φ y‖ ^ 2) :=
    (hgradφ3.of_le (by norm_num)).norm_sq ℝ
  have hΔφ2 : ContDiff ℝ 2 (Δ φ) := hφ.laplacian (m := 2) (by norm_num)
  have hfderiv_pair2 : ContDiff ℝ 2 (fun y ↦ fderiv ℝ ϕ y (∇ φ y)) :=
    ((hϕ.fderiv_right (m := 3) (by norm_num)).of_le (by norm_num)).clm_apply
      (hgradφ3.of_le (by norm_num))
  set f₁ : EuclideanSpace ℝ (Fin n) → ℂ := Δ ϕ
  set f₂ : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ ‖∇ φ y‖ ^ 2 • ϕ y
  set f₃ : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ Δ φ y • ϕ y
  set f₄ : EuclideanSpace ℝ (Fin n) → ℂ := (2 : ℝ) • fun y ↦ fderiv ℝ ϕ y (∇ φ y)
  have hTϕ : (fun y ↦ conj ((Real.exp (φ y) : ℂ) *
        Δ (fun z ↦ conj (ϕ z) * (Real.exp (-φ z) : ℂ)) y)) =
      ((f₁ + f₂) - f₃) - f₄ := by
    ext y
    rw [conj_exp_mul_laplacian_conj_mul_exp_neg hφ2 hϕ2 y]
    simp [f₁, f₂, f₃, f₄, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
  have hc1 : ContDiffAt ℝ 2 f₁ x := hΔϕ2.contDiffAt
  have hc2 : ContDiffAt ℝ 2 f₂ x := hnorm2.contDiffAt.smul hϕ2.contDiffAt
  have hc3 : ContDiffAt ℝ 2 f₃ x := hΔφ2.contDiffAt.smul hϕ2.contDiffAt
  have hc4 : ContDiffAt ℝ 2 f₄ x := hfderiv_pair2.contDiffAt.const_smul (2 : ℝ)
  have hlap1 : Δ (((f₁ + f₂) - f₃) - f₄) x = Δ ((f₁ + f₂) - f₃) x - Δ f₄ x :=
    ((hc1.add hc2).sub hc3).laplacian_sub hc4
  have hlap2 : Δ ((f₁ + f₂) - f₃) x = Δ (f₁ + f₂) x - Δ f₃ x :=
    (hc1.add hc2).laplacian_sub hc3
  have hlap3 : Δ (f₁ + f₂) x = Δ f₁ x + Δ f₂ x := hc1.laplacian_add hc2
  rw [hTϕ, hlap1, hlap2, hlap3]
  dsimp only [f₁, f₂, f₃, f₄]
  rw [hnorm2.contDiffAt.laplacian_fun_smul hϕ2.contDiffAt,
    hΔφ2.contDiffAt.laplacian_fun_smul hϕ2.contDiffAt,
    InnerProductSpace.laplacian_smul (2 : ℝ) hfderiv_pair2.contDiffAt,
    conj_exp_mul_laplacian_conj_mul_exp_neg hφ2 hΔϕ2 x]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

end GeneralWeightCommutator

/-! ### 3. Euler Commutator Identity for the Laplacian -/

section EulerCommutator

private lemma laplacian_eq_sum_iteratedFDerivAlong {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : ContDiff ℝ 2 g) (y : EuclideanSpace ℝ (Fin n)) :
    Δ g y = ∑ i : Fin n,
      TauCeti.iteratedFDerivAlong ℝ
        [EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i] g y := by
  have hgd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hgd]
  simp only [TauCeti.iteratedFDerivAlong_cons, TauCeti.iteratedFDerivAlong_nil]

private theorem laplacian_fderiv_apply {n : ℕ} {ϕ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hϕ : ContDiff ℝ 3 ϕ) (v x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ fderiv ℝ ϕ y v) x = fderiv ℝ (Δ ϕ) x v := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hgv : ContDiff ℝ 2 (TauCeti.iteratedFDerivAlong ℝ [v] ϕ) :=
    hϕ.iteratedFDerivAlong [v] (by norm_num)
  have h1 : Δ (TauCeti.iteratedFDerivAlong ℝ [v] ϕ) x =
      ∑ i : Fin n, TauCeti.iteratedFDerivAlong ℝ [b i, b i, v] ϕ x := by
    rw [laplacian_eq_sum_iteratedFDerivAlong hgv x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrFun (TauCeti.iteratedFDerivAlong_append (𝕜 := ℝ) [b i, b i] [v] ϕ).symm x
  have hperm : ∀ i : Fin n,
      TauCeti.iteratedFDerivAlong ℝ [b i, b i, v] ϕ x =
        fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ [b i, b i] ϕ) x v := fun i ↦ by
    have hp : ([b i, b i, v] : List (EuclideanSpace ℝ (Fin n))).Perm [v, b i, b i] :=
      (List.Perm.cons (b i) (List.Perm.swap v (b i) [])).trans (List.Perm.swap v (b i) [b i])
    rw [congrFun (hp.iteratedFDerivAlong_eq hϕ (by norm_num)) x,
      TauCeti.iteratedFDerivAlong_cons_apply]
  have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ [b i, b i] ϕ) x := fun i _ ↦
    ((hϕ.iteratedFDerivAlong [b i, b i] (by norm_num)).differentiable one_ne_zero) x
  have hΔeq : Δ ϕ = fun y ↦ ∑ i : Fin n, TauCeti.iteratedFDerivAlong ℝ [b i, b i] ϕ y :=
    funext (laplacian_eq_sum_iteratedFDerivAlong (hϕ.of_le (by norm_num)))
  have hfun_v : (fun y ↦ fderiv ℝ ϕ y v) = TauCeti.iteratedFDerivAlong ℝ [v] ϕ := by
    ext y
    simp only [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
  rw [hfun_v, h1, Finset.sum_congr rfl fun i _ ↦ hperm i, hΔeq, fderiv_fun_sum hdiff, sum_apply]

private lemma laplacian_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin n) → ℂ) {x : EuclideanSpace ℝ (Fin n)}
    (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) x) :
    Δ (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, Δ (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha2 : ContDiffAt ℝ 2 (F a) x := hF a (Finset.mem_insert_self a s)
    have hs2 : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) x :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hsum2 : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, F i y) x :=
      ContDiffAt.sum hs2
    have hfun : (fun y ↦ ∑ i ∈ insert a s, F i y) = F a + fun y ↦ ∑ i ∈ s, F i y := by
      ext y
      simp [Finset.sum_insert ha]
    rw [hfun, ha2.laplacian_add hsum2, ih hs2, Finset.sum_insert ha]

private lemma clm_self_eq_sum_orthonormalBasis {n : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) (y : EuclideanSpace ℝ (Fin n)) :
    L y = ∑ i : ι, ⟪b i, y⟫_ℝ • L (b i) := by
  have hy : y = ∑ i : ι, (b.repr y) i • b i := (b.sum_repr y).symm
  calc L y = L (∑ i : ι, (b.repr y) i • b i) := congrArg L hy
    _ = ∑ i : ι, ⟪b i, y⟫_ℝ • L (b i) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.map_smul, b.repr_apply_apply]

/-- **Euler radial commutator identity for the Laplacian**: for a `C³` function
`ϕ : EuclideanSpace ℝ (Fin n) → ℂ`, `Δ(y ↦ Dϕ(y)(y))(x) = D(Δϕ)(x)(x) + 2 Δϕ(x)`. -/
theorem laplacian_fderiv_self {n : ℕ} {ϕ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hϕ : ContDiff ℝ 3 ϕ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ fderiv ℝ ϕ y y) x = fderiv ℝ (Δ ϕ) x x + 2 * Δ ϕ x := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdecomp : (fun y ↦ fderiv ℝ ϕ y y) =
      fun y ↦ ∑ i : Fin n, ⟪b i, y⟫_ℝ • fderiv ℝ ϕ y (b i) :=
    funext fun y ↦ clm_self_eq_sum_orthonormalBasis b (fderiv ℝ ϕ y) y
  have hℓ_eq : ∀ i : Fin n, (fun y ↦ ⟪b i, y⟫_ℝ) = ⇑(innerSL ℝ (b i)) := fun _ ↦ rfl
  have hℓ_grad : ∀ i : Fin n, ∇ (fun y ↦ ⟪b i, y⟫_ℝ) x = b i := fun i ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, hℓ_eq i, (innerSL ℝ (b i)).fderiv, innerSL_apply_apply]
  have hℓ_lap : ∀ i : Fin n, Δ (fun y ↦ ⟪b i, y⟫_ℝ) x = 0 := fun i ↦ by
    rw [hℓ_eq i, TauCeti.laplacian_eq_traceL,
      show fderiv ℝ ⇑(innerSL ℝ (b i)) = fun _ ↦ innerSL ℝ (b i) from
        funext fun _ ↦ (innerSL ℝ (b i)).fderiv,
      fderiv_const_apply, map_zero]
  have hterm2 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ContDiffAt ℝ 2 (fun y ↦ ⟪b i, y⟫_ℝ • fderiv ℝ ϕ y (b i)) x := fun i _ ↦
    ((innerSL ℝ (b i)).contDiff.contDiffAt (x := x)).smul
      (((hϕ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).contDiffAt)
  rw [hdecomp, laplacian_finset_sum Finset.univ _ hterm2]
  have hterm_eq : ∀ i : Fin n,
      Δ (fun y ↦ ⟪b i, y⟫_ℝ • fderiv ℝ ϕ y (b i)) x =
        ⟪b i, x⟫_ℝ • fderiv ℝ (Δ ϕ) x (b i) +
          (2 : ℝ) • fderiv ℝ (fun y ↦ fderiv ℝ ϕ y (b i)) x (b i) := fun i ↦ by
    have hℓ : ContDiffAt ℝ 2 (fun y ↦ ⟪b i, y⟫_ℝ) x := (innerSL ℝ (b i)).contDiff.contDiffAt
    have hg : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ ϕ y (b i)) x :=
      ((hϕ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).contDiffAt
    rw [hℓ.laplacian_fun_smul hg, laplacian_fderiv_apply hϕ (b i) x, hℓ_grad i, hℓ_lap i,
      zero_smul, add_zero]
  simp_rw [hterm_eq]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  have hsum1 : ∑ i : Fin n, ⟪b i, x⟫_ℝ • fderiv ℝ (Δ ϕ) x (b i) = fderiv ℝ (Δ ϕ) x x :=
    (clm_self_eq_sum_orthonormalBasis b (fderiv ℝ (Δ ϕ) x) x).symm
  have hsum2 : ∑ i : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ ϕ y (b i)) x (b i) = Δ ϕ x := by
    have hd : DifferentiableAt ℝ (fderiv ℝ ϕ) x :=
      ((hϕ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) x
    exact (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hd).symm
  rw [hsum1, hsum2, Complex.real_smul, Complex.ofReal_ofNat]

end EulerCommutator

/-! ### 4. Pointwise Gaussian Commutator and Gaussian Integration by Parts -/

section GaussianCommutator

/-- Pointwise Gaussian commutator identity: for `φ = gaussianWeight n` and a `C⁴` function
`ϕ : EuclideanSpace ℝ (Fin n) → ℂ`, let `T ψ(x) = conj (e^{‖x‖²} Δ(conj ψ · e^{-‖·‖²})(x))`; then
`Δ(T ϕ)(x) - T(Δ ϕ)(x) = 8n ϕ(x) + 16 Dϕ(x)(x) - 8 Δϕ(x)`. -/
theorem gaussian_commutator_eq {n : ℕ} {ϕ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hϕ : ContDiff ℝ 4 ϕ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ conj ((Real.exp (gaussianWeight n y) : ℂ) *
        Δ (fun z ↦ conj (ϕ z) * (Real.exp (-gaussianWeight n z) : ℂ)) y)) x -
      conj ((Real.exp (gaussianWeight n x) : ℂ) *
        Δ (fun z ↦ conj (Δ ϕ z) * (Real.exp (-gaussianWeight n z) : ℂ)) x) =
      8 * (n : ℂ) * ϕ x + 16 * fderiv ℝ ϕ x x - 8 * Δ ϕ x := by
  rw [laplacian_twistedAdj_sub_twistedAdj_laplacian_general (contDiff_gaussianWeight n) hϕ x,
    laplacian_norm_gradient_gaussianWeight_sq n x,
    gradient_norm_gradient_gaussianWeight_sq n x]
  have hΔφ_const : Δ (gaussianWeight n) = fun _ ↦ 2 * (n : ℝ) :=
    funext (laplacian_gaussianWeight n)
  have hgrad_Δφ : ∇ (Δ (gaussianWeight n)) x = 0 := by
    rw [hΔφ_const, gradient, fderiv_const_apply, map_zero]
  have hlap_Δφ : Δ (Δ (gaussianWeight n)) x = 0 := by
    rw [hΔφ_const, InnerProductSpace.laplacian_const, Pi.zero_apply]
  have hpair : (fun y ↦ fderiv ℝ ϕ y (∇ (gaussianWeight n) y)) =
      (2 : ℝ) • fun y ↦ fderiv ℝ ϕ y y := by
    ext y
    rw [gradient_gaussianWeight, ContinuousLinearMap.map_smul, Pi.smul_apply]
  have hself2 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ ϕ y y) x :=
    (((hϕ.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_id).of_le
      (by norm_num)).contDiffAt
  rw [hlap_Δφ, hgrad_Δφ, hpair, InnerProductSpace.laplacian_smul (2 : ℝ) hself2,
    laplacian_fderiv_self (hϕ.of_le (by norm_num)) x, gradient_gaussianWeight n x]
  simp only [ContinuousLinearMap.map_zero, ContinuousLinearMap.map_smul, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_zero]
  ring

private lemma inner_single_one_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x j := by
  have hb : (EuclideanSpace.basisFun (Fin n) ℝ) j = EuclideanSpace.single j (1 : ℝ) :=
    EuclideanSpace.basisFun_apply (Fin n) ℝ j
  rw [← hb, real_inner_comm, ← OrthonormalBasis.repr_apply_apply]
  rfl

private lemma hasFDerivAt_ofReal_exp_neg_gaussianWeight {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ (Real.exp (-gaussianWeight n y) : ℂ))
      (Complex.ofRealCLM.comp
        ((-Real.exp (-gaussianWeight n x)) • (toDual ℝ (EuclideanSpace ℝ (Fin n)))
          ((2 : ℝ) • x))) x := by
  have hgrad : HasGradientAt (gaussianWeight n) ((2 : ℝ) • x) x := by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (2 : ℝ) 0 x
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) / 2 * ‖y‖ ^ 2 + 0) =
        gaussianWeight n := by
      ext y
      rw [gaussianWeight_apply]
      ring
    rwa [hfun] at h
  have hnorm : HasFDerivAt (gaussianWeight n)
      ((toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hgrad
  have hexp_comp : HasFDerivAt (Real.exp ∘ fun y ↦ -gaussianWeight n y)
      (Real.exp (-gaussianWeight n x) •
        -((toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • x))) x :=
    HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp (-gaussianWeight n x)) hnorm.neg
  have hexp : HasFDerivAt (fun y ↦ Real.exp (-gaussianWeight n y))
      ((-Real.exp (-gaussianWeight n x)) •
        (toDual ℝ (EuclideanSpace ℝ (Fin n))) ((2 : ℝ) • x)) x := by
    simpa [Function.comp_def, smul_neg, neg_smul] using hexp_comp
  exact Complex.ofRealCLM.hasFDerivAt.comp x hexp

private lemma fderiv_partial_mul_exp_neg_gaussianWeight {n : ℕ}
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ)
    (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ fderiv ℝ ϕ y (EuclideanSpace.single j 1) *
        (Real.exp (-gaussianWeight n y) : ℂ)) x (EuclideanSpace.single j 1) =
      (fderiv ℝ (fun y ↦ fderiv ℝ ϕ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single j 1) -
          2 * (x j : ℂ) * fderiv ℝ ϕ x (EuclideanSpace.single j 1)) *
        (Real.exp (-gaussianWeight n x) : ℂ) := by
  set e := EuclideanSpace.single j (1 : ℝ)
  have hd1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ ϕ y e) x :=
    (((hϕ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)) x
  have hd2 := hasFDerivAt_ofReal_exp_neg_gaussianWeight x
  have hprod := (hd1.hasFDerivAt.mul hd2).fderiv
  have happ := DFunLike.congr_fun hprod e
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply,
    real_inner_smul_left, Complex.ofRealCLM_apply, smul_eq_mul] at happ
  rw [inner_single_one_right x j] at happ
  calc fderiv ℝ (fun y ↦ fderiv ℝ ϕ y e * (Real.exp (-gaussianWeight n y) : ℂ)) x e
      = fderiv ℝ ϕ x e * ((-Real.exp (-gaussianWeight n x) * (2 * x j) : ℝ) : ℂ) +
          (Real.exp (-gaussianWeight n x) : ℂ) * fderiv ℝ (fun y ↦ fderiv ℝ ϕ y e) x e := happ
    _ = (fderiv ℝ (fun y ↦ fderiv ℝ ϕ y e) x e - 2 * (x j : ℂ) * fderiv ℝ ϕ x e) *
          (Real.exp (-gaussianWeight n x) : ℂ) := by
        push_cast
        ring

private lemma fderiv_self_eq_sum_single {n : ℕ} (ϕ : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ ϕ x x = ∑ j : Fin n, (x j : ℂ) * fderiv ℝ ϕ x (EuclideanSpace.single j 1) := by
  rw [clm_self_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ) (fderiv ℝ ϕ x) x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj : (EuclideanSpace.basisFun (Fin n) ℝ) j = EuclideanSpace.single j 1 :=
    EuclideanSpace.basisFun_apply (Fin n) ℝ j
  rw [hbj, real_inner_comm, inner_single_one_right, Complex.real_smul]

private lemma conj_mul_self_eq_norm_sq {z : ℂ} : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Gaussian integration-by-parts identity: for a smooth compactly supported function
`ϕ : EuclideanSpace ℝ (Fin n) → ℂ`,
`∫ conj(ϕ(x)) (2 Dϕ(x)(x) - Δϕ(x)) e^{-‖x‖²} dx = ∫ |∇ϕ(x)|² e^{-‖x‖²} dx`. -/
theorem integral_conj_mul_two_fderiv_self_sub_laplacian_gaussian {n : ℕ}
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hsupp : HasCompactSupport ϕ) :
    ∫ x, conj (ϕ x) * (2 * fderiv ℝ ϕ x x - Δ ϕ x) * (Real.exp (-gaussianWeight n x) : ℂ) =
      ((∫ x, complexGradNormSq ϕ x * Real.exp (-gaussianWeight n x) : ℝ) : ℂ) := by
  set e : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j 1
  set g : Fin n → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun j y ↦ fderiv ℝ ϕ y (e j) * (Real.exp (-gaussianWeight n y) : ℂ)
  have hconj_ϕ : ContDiff ℝ ∞ (fun x ↦ conj (ϕ x)) := Complex.conjCLE.contDiff.comp hϕ
  have hsupp_conj : HasCompactSupport (fun x ↦ conj (ϕ x)) :=
    hsupp.comp_left (map_zero _)
  have hexp_smooth : ContDiff ℝ ∞ (fun y ↦ (Real.exp (-gaussianWeight n y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_gaussianWeight n).neg)
  have hg_smooth : ∀ j : Fin n, ContDiff ℝ ∞ (g j) := fun j ↦
    ((hϕ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).mul hexp_smooth
  have hg_supp : ∀ j : Fin n, HasCompactSupport (g j) := fun j ↦
    (hsupp.fderiv_apply (𝕜 := ℝ) (e j)).mul_right
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      conj (ϕ x) * (2 * fderiv ℝ ϕ x x - Δ ϕ x) * (Real.exp (-gaussianWeight n x) : ℂ) =
        ∑ j : Fin n, -(conj (ϕ x) * fderiv ℝ (g j) x (e j)) := fun x ↦ by
    have hlap : Δ ϕ x = ∑ j : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ ϕ y (e j)) x (e j) := by
      have hd : DifferentiableAt ℝ (fderiv ℝ ϕ) x :=
        ((hϕ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
      simpa [e, EuclideanSpace.basisFun_apply] using
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hd
    rw [fderiv_self_eq_sum_single ϕ x, hlap, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj := fderiv_partial_mul_exp_neg_gaussianWeight hϕ j x
    dsimp only [g, e] at hgj ⊢
    rw [hgj]
    ring
  have hint_lhs : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x ↦ -(conj (ϕ x) * fderiv ℝ (g j) x (e j))) volume := fun j _ ↦ by
    have hcont : Continuous (fun x ↦ -(conj (ϕ x) * fderiv ℝ (g j) x (e j))) :=
      (hconj_ϕ.continuous.mul
        (((hg_smooth j).continuous_fderiv (by simp)).clm_apply continuous_const)).neg
    exact hcont.integrable_of_hasCompactSupport (hsupp_conj.mul_right.neg)
  have hibp_step : ∀ j : Fin n,
      ∫ x, -(conj (ϕ x) * fderiv ℝ (g j) x (e j)) =
        ∫ x, ((‖fderiv ℝ ϕ x (e j)‖ ^ 2 * Real.exp (-gaussianWeight n x) : ℝ) : ℂ) := fun j ↦ by
    have hi1 : Integrable (fun x ↦ fderiv ℝ (fun y ↦ conj (ϕ y)) x (e j) * g j x) volume :=
      (((hconj_ϕ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        (hg_smooth j).continuous).integrable_of_hasCompactSupport (hg_supp j).mul_left
    have hi2 : Integrable (fun x ↦ conj (ϕ x) * fderiv ℝ (g j) x (e j)) volume :=
      (hconj_ϕ.continuous.mul (((hg_smooth j).continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hsupp_conj.mul_right
    have hi3 : Integrable (fun x ↦ conj (ϕ x) * g j x) volume :=
      (hconj_ϕ.continuous.mul (hg_smooth j).continuous).integrable_of_hasCompactSupport
        hsupp_conj.mul_right
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := e j)
      hi1 hi2 hi3
      (fun x _ ↦ (hconj_ϕ.differentiable (by simp)) x)
      (fun x _ ↦ ((hg_smooth j).differentiable (by simp)) x)
    rw [integral_neg, hibp, neg_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [g]
    rw [fderiv_conj_comp, ← mul_assoc, conj_mul_self_eq_norm_sq, Complex.ofReal_mul]
  have hint_rhs : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x ↦ ((‖fderiv ℝ ϕ x (e j)‖ ^ 2 * Real.exp (-gaussianWeight n x) : ℝ) : ℂ))
        volume := fun j _ ↦ by
    have hcont : Continuous
        (fun x ↦ ((‖fderiv ℝ ϕ x (e j)‖ ^ 2 * Real.exp (-gaussianWeight n x) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((((hϕ.continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2).mul
          (Real.continuous_exp.comp (contDiff_gaussianWeight n (k := ∞)).continuous.neg))
    have hcs : HasCompactSupport
        (fun x ↦ ((‖fderiv ℝ ϕ x (e j)‖ ^ 2 * Real.exp (-gaussianWeight n x) : ℝ) : ℂ)) := by
      refine (hsupp.fderiv_apply (𝕜 := ℝ) (e j)).mono fun x hx ↦ ?_
      simp only [Function.mem_support] at hx ⊢
      contrapose hx
      simp [hx]
    exact hcont.integrable_of_hasCompactSupport hcs
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ hint_lhs, Finset.sum_congr rfl fun j _ ↦ hibp_step j,
    ← integral_finsetSum Finset.univ hint_rhs]
  have hsum_eq : (fun x ↦ ∑ j : Fin n,
        ((‖fderiv ℝ ϕ x (e j)‖ ^ 2 * Real.exp (-gaussianWeight n x) : ℝ) : ℂ)) =
      fun x ↦ ((complexGradNormSq ϕ x *
        Real.exp (-gaussianWeight n x) : ℝ) : ℂ) := by
    ext x
    simp only [complexGradNormSq_apply, e, Finset.sum_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hsum_eq, integral_complex_ofReal]

/-- **Gaussian weighted commutator identity**: for every smooth compactly supported function
`ϕ : EuclideanSpace ℝ (Fin n) → ℂ`, the Gaussian-weighted inner product of `ϕ` against the
commutator `Δ(Δ_φ^* ϕ) - Δ_φ^*(Δ ϕ)` with `φ(x) = ‖x‖ ^ 2` equals
`8n ∫ ‖ϕ(x)‖² e^{-‖x‖²} dx + 8 ∫ |∇ϕ(x)|² e^{-‖x‖²} dx`. -/
theorem integral_gaussian_commutator_eq {n : ℕ}
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hsupp : HasCompactSupport ϕ) :
    ∫ x, conj (ϕ x) *
        (Δ (fun y ↦ conj ((Real.exp (gaussianWeight n y) : ℂ) *
            Δ (fun z ↦ conj (ϕ z) * (Real.exp (-gaussianWeight n z) : ℂ)) y)) x -
          conj ((Real.exp (gaussianWeight n x) : ℂ) *
            Δ (fun z ↦ conj (Δ ϕ z) * (Real.exp (-gaussianWeight n z) : ℂ)) x)) *
        (Real.exp (-gaussianWeight n x) : ℂ) =
      (((8 * (n : ℝ) * (∫ x, ‖ϕ x‖ ^ 2 * Real.exp (-gaussianWeight n x)) +
          8 * (∫ x, complexGradNormSq ϕ x *
            Real.exp (-gaussianWeight n x))) : ℝ) : ℂ) := by
  have hsupp_conj : HasCompactSupport (fun x ↦ conj (ϕ x)) := hsupp.comp_left (map_zero _)
  have hexp_cont : Continuous (fun x ↦ Real.exp (-gaussianWeight n x)) :=
    Real.continuous_exp.comp (contDiff_gaussianWeight n (k := ∞)).continuous.neg
  set F₁ : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ↦ (8 * (n : ℂ)) * ((‖ϕ x‖ ^ 2 * Real.exp (-gaussianWeight n x) : ℝ) : ℂ)
  set F₂ : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ↦ (8 : ℂ) * (conj (ϕ x) * (2 * fderiv ℝ ϕ x x - Δ ϕ x) *
      (Real.exp (-gaussianWeight n x) : ℂ))
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      conj (ϕ x) *
        (Δ (fun y ↦ conj ((Real.exp (gaussianWeight n y) : ℂ) *
            Δ (fun z ↦ conj (ϕ z) * (Real.exp (-gaussianWeight n z) : ℂ)) y)) x -
          conj ((Real.exp (gaussianWeight n x) : ℂ) *
            Δ (fun z ↦ conj (Δ ϕ z) * (Real.exp (-gaussianWeight n z) : ℂ)) x)) *
        (Real.exp (-gaussianWeight n x) : ℂ) = F₁ x + F₂ x := fun x ↦ by
    rw [gaussian_commutator_eq (hϕ.of_le (by simp)) x]
    dsimp only [F₁, F₂]
    calc conj (ϕ x) * (8 * (n : ℂ) * ϕ x + 16 * fderiv ℝ ϕ x x - 8 * Δ ϕ x) *
            (Real.exp (-gaussianWeight n x) : ℂ)
        = (8 * (n : ℂ)) * ((conj (ϕ x) * ϕ x) * (Real.exp (-gaussianWeight n x) : ℂ)) +
            (8 : ℂ) * (conj (ϕ x) * (2 * fderiv ℝ ϕ x x - Δ ϕ x) *
              (Real.exp (-gaussianWeight n x) : ℂ)) := by ring
      _ = (8 * (n : ℂ)) * ((‖ϕ x‖ ^ 2 * Real.exp (-gaussianWeight n x) : ℝ) : ℂ) +
            (8 : ℂ) * (conj (ϕ x) * (2 * fderiv ℝ ϕ x x - Δ ϕ x) *
              (Real.exp (-gaussianWeight n x) : ℂ)) := by
          rw [conj_mul_self_eq_norm_sq, Complex.ofReal_mul]
  have hi1 : Integrable F₁ volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact continuous_const.mul
        (Complex.continuous_ofReal.comp (((hϕ.continuous.norm).pow 2).mul hexp_cont))
    · refine hsupp.mono fun x hx ↦ ?_
      simp only [F₁, Function.mem_support] at hx ⊢
      contrapose hx
      simp [hx]
  have hi2 : Integrable F₂ volume := by
    have hself_cont : Continuous (fun x ↦ fderiv ℝ ϕ x x) :=
      (hϕ.continuous_fderiv (by simp)).clm_apply continuous_id
    have hlap_cont : Continuous (Δ ϕ) := (hϕ.of_le (by simp)).continuous_laplacian
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact continuous_const.mul
        (((Complex.conjCLE.continuous.comp hϕ.continuous).mul
          ((continuous_const.mul hself_cont).sub hlap_cont)).mul
          (Complex.continuous_ofReal.comp hexp_cont))
    · refine hsupp_conj.mono fun x hx ↦ ?_
      simp only [F₂, Function.mem_support] at hx ⊢
      contrapose hx
      simp [hx]
  simp_rw [hpt]
  rw [integral_add hi1 hi2]
  dsimp only [F₁, F₂]
  rw [integral_const_mul, integral_const_mul, integral_complex_ofReal,
    integral_conj_mul_two_fderiv_self_sub_laplacian_gaussian hϕ hsupp]
  push_cast
  ring

/-- Real-part formulation of `integral_gaussian_commutator_eq` in `ℝ`. -/
theorem re_integral_gaussian_commutator_eq {n : ℕ}
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hsupp : HasCompactSupport ϕ) :
    (∫ x, conj (ϕ x) *
        (Δ (fun y ↦ conj ((Real.exp (gaussianWeight n y) : ℂ) *
            Δ (fun z ↦ conj (ϕ z) * (Real.exp (-gaussianWeight n z) : ℂ)) y)) x -
          conj ((Real.exp (gaussianWeight n x) : ℂ) *
            Δ (fun z ↦ conj (Δ ϕ z) * (Real.exp (-gaussianWeight n z) : ℂ)) x)) *
        (Real.exp (-gaussianWeight n x) : ℂ)).re =
      8 * (n : ℝ) * (∫ x, ‖ϕ x‖ ^ 2 * Real.exp (-gaussianWeight n x)) +
        8 * (∫ x, complexGradNormSq ϕ x * Real.exp (-gaussianWeight n x)) := by
  rw [integral_gaussian_commutator_eq hϕ hsupp, Complex.ofReal_re]

/-- The Gaussian-weighted Dirichlet integral `∫ |∇ϕ(x)|² e^{-‖x‖²} dx` is nonnegative. -/
theorem integral_complexGradNormSq_mul_exp_neg_gaussianWeight_nonneg {n : ℕ}
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ ∫ x, complexGradNormSq ϕ x * Real.exp (-gaussianWeight n x) :=
  integral_nonneg fun x ↦
    mul_nonneg (complexGradNormSq_nonneg ϕ x) (Real.exp_nonneg _)

/-- Lower bound `8n ∫ ‖ϕ(x)‖² e^{-‖x‖²} dx ≤ Re ⟨ϕ, Δ(Δ_φ^* ϕ) - Δ_φ^*(Δ ϕ)⟩_φ` for smooth
compactly supported `ϕ`. -/
theorem eight_mul_le_re_integral_gaussian_commutator {n : ℕ}
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hsupp : HasCompactSupport ϕ) :
    8 * (n : ℝ) * (∫ x, ‖ϕ x‖ ^ 2 * Real.exp (-gaussianWeight n x)) ≤
      (∫ x, conj (ϕ x) *
          (Δ (fun y ↦ conj ((Real.exp (gaussianWeight n y) : ℂ) *
              Δ (fun z ↦ conj (ϕ z) * (Real.exp (-gaussianWeight n z) : ℂ)) y)) x -
            conj ((Real.exp (gaussianWeight n x) : ℂ) *
              Δ (fun z ↦ conj (Δ ϕ z) * (Real.exp (-gaussianWeight n z) : ℂ)) x)) *
          (Real.exp (-gaussianWeight n x) : ℂ)).re := by
  rw [re_integral_gaussian_commutator_eq hϕ hsupp]
  have hgrad := integral_complexGradNormSq_mul_exp_neg_gaussianWeight_nonneg ϕ
  linarith

end GaussianCommutator

end Papers.arxiv_2106_03938

end
