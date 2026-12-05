module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hasnaa Alzahrani, George Turkiyyah, Omar Knio, David Keyes, "Space-Fractional Diffusion with
Variable Order and Diffusivity: Discretization and Direct Solution Strategies", arXiv:2108.12772,
https://arxiv.org/abs/2108.12772. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variable-Order, Variable-Diffusivity Space-Fractional Diffusion Formulations

Formalization of the symmetric and non-symmetric space-fractional diffusion operators with
spatially varying diffusivity $\kappa(x)$ and fractional order $\beta(x)$, together with the
smooth 1D and 2D bump functions and benchmark coefficient profiles from Alzahrani, Turkiyyah,
Knio, and Keyes (`arXiv:2108.12772`).

## Main declarations

* **Symmetric nonlocal vector calculus and diffusion**:
  - `Papers.arxiv_2108_12772.nonlocalDiv`: generalized nonlocal divergence
    $\mathcal{D}(\nu)(x) = \int_{\mathbb{R}^n} (\nu(x, y) + \nu(y, x)) \cdot \alpha(x, y)\,dy$.
  - `Papers.arxiv_2108_12772.nonlocalGrad`: nonlocal gradient
    $\mathcal{D}^*(u)(x, y) = -(u(y) - u(x))\,\alpha(x, y)$ and its symmetry
    `nonlocalGrad_symm` for antisymmetric $\alpha$.
  - `Papers.arxiv_2108_12772.integral_nonlocalDiv_mul_eq_integral_inner_nonlocalGrad`:
    $L^2$-adjointness $\int \mathcal{D}(\nu)\,u = \iint \nu \cdot \mathcal{D}^*(u)$.
  - `Papers.arxiv_2108_12772.symmDiffOp`,
    `Papers.arxiv_2108_12772.nonlocalDiv_tensor_nonlocalGrad_eq`: contraction
    $\mathcal{D}(a \cdot \mathcal{D}^* u)(x) = -2 \int (u(y) - u(x))\,\gamma(x, y)\,dy$.
  - `Papers.arxiv_2108_12772.integral_symmDiffOp_mul_eq_double_integral`,
    `Papers.arxiv_2108_12772.integral_symmDiffOp_mul_comm`,
    `Papers.arxiv_2108_12772.integral_symmDiffOp_mul_self_nonneg`: nonlocal Green's
    first identity, operator symmetry, and energy nonnegativity.
  - `Papers.arxiv_2108_12772.geoMeanDiffusivity`,
    `Papers.arxiv_2108_12772.varOrderAlpha`,
    `Papers.arxiv_2108_12772.varOrderKernel`,
    `Papers.arxiv_2108_12772.inner_varOrderAlpha_eq_varOrderKernel`,
    `Papers.arxiv_2108_12772.symmFractionalOp`,
    `Papers.arxiv_2108_12772.symmFractionalOpOn`,
    `Papers.arxiv_2108_12772.symmFractionalOpOn_union_dirichlet`,
    `Papers.arxiv_2108_12772.symmFractionalOp_const`: variable-order,
    variable-diffusivity kernel specialization, homogeneous Dirichlet volume-constraint splitting,
    and constant-coefficient fractional Laplacian reduction.
* **Non-symmetric formulation**:
  - `Papers.arxiv_2108_12772.fracGradScale`,
    `Papers.arxiv_2108_12772.fracGradScale_pos`: dimension- and order-dependent
    scaling constant $\omega(x)$ and its positivity for $\beta(x) \in (0, 1)$.
  - `Papers.arxiv_2108_12772.fracGrad`,
    `Papers.arxiv_2108_12772.nonlocalFlux`,
    `Papers.arxiv_2108_12772.euclideanDiv`,
    `Papers.arxiv_2108_12772.nonSymmFractionalOp`,
    `Papers.arxiv_2108_12772.fracGrad_eq_setIntegral_of_support_subset`: fractional
    gradient, nonlocal flux, classical divergence, non-symmetric diffusion operator, and
    restriction to $\Omega$ under exterior vanishing.
* **Smooth bump functions and benchmark coefficient profiles**:
  - `Papers.arxiv_2108_12772.bump1D`, `contDiff_bump1D`: 1D smooth bump function
    with bounds, symmetry, positivity locus, and $C^\infty$ regularity.
  - `Papers.arxiv_2108_12772.rot2D`,
    `Papers.arxiv_2108_12772.bump2D`, `contDiff_bump2D`: rotated 2D product bump
    function with bounds and $C^\infty$ regularity.
  - `Papers.arxiv_2108_12772.kappa1DExample`,
    `Papers.arxiv_2108_12772.beta1DExample`,
    `Papers.arxiv_2108_12772.kappa2DExample`,
    `Papers.arxiv_2108_12772.beta2DExample`: 1D and 2D spatially varying diffusivity
    and fractional order benchmark profiles with positivity, order-range, derivative, and
    smoothness guarantees.

## Source correspondence

- ``: Section 2 overview of symmetric and non-symmetric formulations.
- ``: `symmDiffOp`, `nonlocalDiv_tensor_nonlocalGrad_eq`,
  `integral_symmDiffOp_mul_eq_double_integral`, `integral_symmDiffOp_mul_comm`,
  `integral_symmDiffOp_mul_self_nonneg`.
- ``: `geoMeanDiffusivity`, `geoMeanDiffusivity_symm`, `geoMeanDiffusivity_pos`,
  `geoMeanDiffusivity_eq_mul_sqrt`.
- ``: `varOrderAlpha`, `varOrderAlpha_antisymm`, `varOrderKernel`,
  `varOrderKernel_symm`, `varOrderKernel_pos`, `inner_varOrderAlpha_eq_varOrderKernel`.
- ``, ``: `symmFractionalOp`, `symmFractionalOpOn`,
  `symmFractionalOpOn_union_dirichlet`, `symmFractionalOp_const`.
- ``, ``: `fracGradScale`, `fracGradScale_pos`, `fracGrad`,
  `nonlocalFlux`, `euclideanDiv`, `nonSymmFractionalOp`,
  `fracGrad_eq_setIntegral_of_support_subset`.
- ``, ``: `bump1D`, `contDiff_bump1D`, `rot2D`, `bump2D`,
  `contDiff_bump2D`, `kappa1DExample`, `beta1DExample`, `kappa2DExample`, `beta2DExample`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2108_12772

/-! ### Symmetric nonlocal vector calculus and diffusion -/

section NonlocalVectorCalculus

variable {n : ℕ}

/-- Generalized nonlocal divergence operator
$$\mathcal{D}(\nu)(x) = \int_{\mathbb{R}^n} (\nu(x, y) + \nu(y, x)) \cdot \alpha(x, y)\,dy$$
acting on a two-point vector field $\nu : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}^n$
against an antisymmetric vector kernel $\alpha$. -/
noncomputable def nonlocalDiv
    (α ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, inner ℝ (ν x y + ν y x) (α x y)

/-- Definitional unfolding of `nonlocalDiv`. -/
theorem nonlocalDiv_def
    (α ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalDiv α ν x = ∫ y, inner ℝ (ν x y + ν y x) (α x y) :=
  rfl

/-- Generalized nonlocal gradient operator
$$\mathcal{D}^*(u)(x, y) = -(u(y) - u(x))\,\alpha(x, y)$$
acting on a scalar field $u : \mathbb{R}^n \to \mathbb{R}$. -/
noncomputable def nonlocalGrad
    (α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (-(u y - u x)) • α x y

/-- Definitional unfolding of `nonlocalGrad`. -/
theorem nonlocalGrad_def
    (α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    nonlocalGrad α u x y = (-(u y - u x)) • α x y :=
  rfl

@[simp, grind =]
theorem nonlocalGrad_self
    (α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalGrad α u x x = 0 := by
  simp [nonlocalGrad]

/-- If $\alpha$ is antisymmetric ($\alpha(y, x) = -\alpha(x, y)$), then the nonlocal gradient
$\mathcal{D}^*(u)(x, y)$ is symmetric in $(x, y)$. -/
theorem nonlocalGrad_symm
    {α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hα : ∀ x y, α y x = -α x y) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    nonlocalGrad α u y x = nonlocalGrad α u x y := by
  simp only [nonlocalGrad, hα y x, smul_neg, ← neg_smul]
  congr 1
  ring

/-- $L^2$-adjointness of `nonlocalDiv` and `nonlocalGrad`: for an antisymmetric kernel $\alpha$,
$$\int_{\mathbb{R}^n} \mathcal{D}(\nu)(x)\,u(x)\,dx
  = \int_{\mathbb{R}^n} \int_{\mathbb{R}^n} \nu(x, y) \cdot \mathcal{D}^*(u)(x, y)\,dy\,dx$$
whenever both constituent product integrands are integrable on
$\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem integral_nonlocalDiv_mul_eq_integral_inner_nonlocalGrad
    {α ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα : ∀ x y, α y x = -α x y)
    (hInt₁ : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        inner ℝ (ν p.1 p.2) (α p.1 p.2) * u p.1)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume))
    (hInt₂ : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        inner ℝ (ν p.2 p.1) (α p.1 p.2) * u p.1)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume)) :
    ∫ x, nonlocalDiv α ν x * u x = ∫ x, ∫ y, inner ℝ (ν x y) (nonlocalGrad α u x y) := by
  have h1_left : Integrable
      (fun x ↦ ∫ y, inner ℝ (ν x y) (α x y) * u x) :=
    hInt₁.integral_prod_left
  have h2_left : Integrable
      (fun x ↦ ∫ y, inner ℝ (ν y x) (α x y) * u x) :=
    hInt₂.integral_prod_left
  have h1_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Integrable (fun y ↦ inner ℝ (ν x y) (α x y) * u x) :=
    hInt₁.prod_right_ae
  have h2_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Integrable (fun y ↦ inner ℝ (ν y x) (α x y) * u x) :=
    hInt₂.prod_right_ae
  have hsplit :
      ∫ x, nonlocalDiv α ν x * u x =
        (∫ x, ∫ y, inner ℝ (ν x y) (α x y) * u x) +
        (∫ x, ∫ y, inner ℝ (ν y x) (α x y) * u x) := by
    rw [← integral_add h1_left h2_left]
    refine integral_congr_ae ?_
    filter_upwards [h1_ae, h2_ae] with x hx₁ hx₂
    rw [nonlocalDiv_def, ← integral_mul_const]
    have hpt :
        (fun y ↦ inner ℝ (ν x y + ν y x) (α x y) * u x) =
        (fun y ↦ inner ℝ (ν x y) (α x y) * u x + inner ℝ (ν y x) (α x y) * u x) := by
      ext y
      rw [inner_add_left, add_mul]
    rw [hpt, integral_add hx₁ hx₂]
  have hswap :
      (∫ x, ∫ y, inner ℝ (ν y x) (α x y) * u x) =
      ∫ x, ∫ y, -(inner ℝ (ν x y) (α x y) * u y) := by
    rw [integral_integral_swap hInt₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hα x y, inner_neg_right, neg_mul]
  have hInt₂_swap : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        -(inner ℝ (ν p.1 p.2) (α p.1 p.2) * u p.2))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) := by
    refine hInt₂.swap.congr (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    dsimp only [Function.comp_apply, Prod.swap_prod_mk]
    rw [hα x y, inner_neg_right, neg_mul]
  have h2'_left : Integrable
      (fun x ↦ ∫ y, -(inner ℝ (ν x y) (α x y) * u y)) :=
    hInt₂_swap.integral_prod_left
  have h2'_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Integrable (fun y ↦ -(inner ℝ (ν x y) (α x y) * u y)) :=
    hInt₂_swap.prod_right_ae
  rw [hsplit, hswap, ← integral_add h1_left h2'_left]
  refine integral_congr_ae ?_
  filter_upwards [h1_ae, h2'_ae] with x hx₁ hx₂
  rw [← integral_add hx₁ hx₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [nonlocalGrad_def, inner_smul_right]
  ring

/-- Generalized symmetric nonlocal diffusion operator
$$\mathcal{L}_\gamma u(x) = -2 \int_{\mathbb{R}^n} (u(y) - u(x))\,\gamma(x, y)\,dy.$$ -/
noncomputable def symmDiffOp
    (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -2 * ∫ y, (u y - u x) * γ x y

/-- Definitional unfolding of `symmDiffOp`. -/
theorem symmDiffOp_def
    (γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    symmDiffOp γ u x = -2 * ∫ y, (u y - u x) * γ x y :=
  rfl

/-- Contraction of the nonlocal divergence, a symmetric two-point linear endomorphism $a$, and the
nonlocal gradient produces `symmDiffOp` with scalar kernel
$\gamma(x, y) = \langle a(x, y)\,\alpha(x, y), \alpha(x, y) \rangle$. -/
theorem nonlocalDiv_tensor_nonlocalGrad_eq
    {α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hα : ∀ x y, α y x = -α x y)
    (ha : ∀ x y, a y x = a x y)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalDiv α (fun x y ↦ a x y (nonlocalGrad α u x y)) x =
      symmDiffOp (fun x y ↦ inner ℝ (a x y (α x y)) (α x y)) u x := by
  rw [nonlocalDiv_def, symmDiffOp_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ha x y, nonlocalGrad_symm hα u x y, nonlocalGrad_def, map_smul, inner_add_left,
    inner_smul_left]
  simp only [conj_trivial]
  ring

/-- Nonlocal Green's first identity: for a symmetric kernel $\gamma(y, x) = \gamma(x, y)$ and
integrable $(x, y) \mapsto (u(y) - u(x))\,v(x)\,\gamma(x, y)$,
$$\int_{\mathbb{R}^n} \mathcal{L}_\gamma u(x)\,v(x)\,dx
  = \int_{\mathbb{R}^n} \int_{\mathbb{R}^n} (u(y) - u(x))(v(y) - v(x))\,\gamma(x, y)\,dy\,dx.$$ -/
theorem integral_symmDiffOp_mul_eq_double_integral
    {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ∀ x y, γ y x = γ x y)
    (hInt : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (u p.2 - u p.1) * v p.1 * γ p.1 p.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume)) :
    ∫ x, symmDiffOp γ u x * v x = ∫ x, ∫ y, (u y - u x) * (v y - v x) * γ x y := by
  have h1_left : Integrable (fun x ↦ ∫ y, (u y - u x) * v x * γ x y) :=
    hInt.integral_prod_left
  have h1_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Integrable (fun y ↦ (u y - u x) * v x * γ x y) :=
    hInt.prod_right_ae
  have hInt_swap : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        -((u p.2 - u p.1) * v p.2 * γ p.1 p.2))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) := by
    refine hInt.swap.congr (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    dsimp only [Function.comp_apply, Prod.swap_prod_mk]
    rw [hγ x y]
    ring
  have h2_left : Integrable (fun x ↦ ∫ y, -((u y - u x) * v y * γ x y)) :=
    hInt_swap.integral_prod_left
  have h2_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Integrable (fun y ↦ -((u y - u x) * v y * γ x y)) :=
    hInt_swap.prod_right_ae
  have hI :
      ∫ x, symmDiffOp γ u x * v x =
        -2 * ∫ x, ∫ y, (u y - u x) * v x * γ x y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [symmDiffOp_def, mul_assoc, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ring
  have hswap :
      (∫ x, ∫ y, (u y - u x) * v x * γ x y) =
      ∫ x, ∫ y, -((u y - u x) * v y * γ x y) := by
    rw [integral_integral_swap hInt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hγ x y]
    ring
  have hneg :
      -2 * ∫ x, ∫ y, (u y - u x) * v x * γ x y =
        (∫ x, -(∫ y, (u y - u x) * v x * γ x y)) +
        (∫ x, -(∫ y, -((u y - u x) * v y * γ x y))) := by
    have hA :
        (∫ x, -(∫ y, (u y - u x) * v x * γ x y)) =
          -(∫ x, ∫ y, (u y - u x) * v x * γ x y) :=
      integral_neg _
    have hB :
        (∫ x, -(∫ y, -((u y - u x) * v y * γ x y))) =
          -(∫ x, ∫ y, (u y - u x) * v x * γ x y) := by
      rw [integral_neg, hswap]
    rw [hA, hB]
    ring
  have h1_neg : Integrable (fun x ↦ -(∫ y, (u y - u x) * v x * γ x y)) := h1_left.neg
  have h2_neg : Integrable (fun x ↦ -(∫ y, -((u y - u x) * v y * γ x y))) := h2_left.neg
  rw [hI, hneg, ← integral_add h1_neg h2_neg]
  refine integral_congr_ae ?_
  filter_upwards [h1_ae, h2_ae] with x hx₁ hx₂
  have hx₁' : Integrable (fun y ↦ -((u y - u x) * v x * γ x y)) := hx₁.neg
  have hx₂' : Integrable (fun y ↦ (u y - u x) * v y * γ x y) :=
    hx₂.neg.congr (Filter.Eventually.of_forall fun y ↦ neg_neg _)
  rw [← integral_neg, ← integral_neg]
  have hneg2 :
      (∫ y, - -((u y - u x) * v y * γ x y)) = ∫ y, (u y - u x) * v y * γ x y :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ neg_neg _)
  rw [hneg2, ← integral_add hx₁' hx₂']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  ring

/-- Symmetry of the bilinear form associated with `symmDiffOp` for a symmetric kernel $\gamma$. -/
theorem integral_symmDiffOp_mul_comm
    {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ∀ x y, γ y x = γ x y)
    (hInt_uv : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (u p.2 - u p.1) * v p.1 * γ p.1 p.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume))
    (hInt_vu : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (v p.2 - v p.1) * u p.1 * γ p.1 p.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume)) :
    ∫ x, symmDiffOp γ u x * v x = ∫ x, symmDiffOp γ v x * u x := by
  rw [integral_symmDiffOp_mul_eq_double_integral hγ hInt_uv,
    integral_symmDiffOp_mul_eq_double_integral hγ hInt_vu]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  ring

/-- Nonnegativity of the quadratic energy $\int \mathcal{L}_\gamma u(x)\,u(x)\,dx$ when $\gamma$
is symmetric and nonnegative. -/
theorem integral_symmDiffOp_mul_self_nonneg
    {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : ∀ x y, γ y x = γ x y)
    (hγ_nonneg : ∀ x y, 0 ≤ γ x y)
    (hInt : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (u p.2 - u p.1) * u p.1 * γ p.1 p.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume)) :
    0 ≤ ∫ x, symmDiffOp γ u x * u x := by
  rw [integral_symmDiffOp_mul_eq_double_integral hγ hInt]
  refine integral_nonneg fun x ↦ integral_nonneg fun y ↦ ?_
  have hsq : 0 ≤ (u y - u x) * (u y - u x) := mul_self_nonneg (u y - u x)
  exact mul_nonneg hsq (hγ_nonneg x y)

end NonlocalVectorCalculus

/-! ### Variable diffusivity and fractional order specialization -/

section VariableOrderKernel

variable {n : ℕ}

/-- Geometric-mean two-point diffusivity $a(x, y) = \sqrt{\kappa(x)\,\kappa(y)}$. -/
noncomputable def geoMeanDiffusivity
    (κ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (κ x * κ y)

/-- Definitional unfolding of `geoMeanDiffusivity`. -/
theorem geoMeanDiffusivity_def
    (κ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    geoMeanDiffusivity κ x y = Real.sqrt (κ x * κ y) :=
  rfl

/-- Symmetry of the geometric-mean diffusivity: $a(y, x) = a(x, y)$. -/
theorem geoMeanDiffusivity_symm
    (κ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    geoMeanDiffusivity κ y x = geoMeanDiffusivity κ x y := by
  simp only [geoMeanDiffusivity, mul_comm]

/-- Nonnegativity of `geoMeanDiffusivity`. -/
theorem geoMeanDiffusivity_nonneg
    (κ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ geoMeanDiffusivity κ x y :=
  Real.sqrt_nonneg _

/-- Strict positivity of `geoMeanDiffusivity` whenever $\kappa(x) \ge \delta > 0$ uniformly. -/
theorem geoMeanDiffusivity_pos
    {κ : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ x, δ ≤ κ x) (x y : EuclideanSpace ℝ (Fin n)) :
    0 < geoMeanDiffusivity κ x y := by
  rw [geoMeanDiffusivity_def]
  exact Real.sqrt_pos.mpr (mul_pos (lt_of_lt_of_le hδ (hκ x)) (lt_of_lt_of_le hδ (hκ y)))

/-- Separable factorization $\sqrt{\kappa(x)\kappa(y)} = \sqrt{\kappa(x)}\sqrt{\kappa(y)}$
for nonnegative diffusivity $\kappa \ge 0$. -/
theorem geoMeanDiffusivity_eq_mul_sqrt
    {κ : EuclideanSpace ℝ (Fin n) → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (x y : EuclideanSpace ℝ (Fin n)) :
    geoMeanDiffusivity κ x y = Real.sqrt (κ x) * Real.sqrt (κ y) := by
  rw [geoMeanDiffusivity_def, Real.sqrt_mul (hκ x)]

@[simp]
theorem geoMeanDiffusivity_const (c : ℝ) (hc : 0 ≤ c)
    (x y : EuclideanSpace ℝ (Fin n)) :
    geoMeanDiffusivity (fun _ ↦ c) x y = c := by
  rw [geoMeanDiffusivity_def, Real.sqrt_mul_self hc]

/-- Variable-order antisymmetric vector kernel
$$\alpha(x, y) = \|y - x\|^{-(\frac{n}{2} + \frac{\beta(x) + \beta(y)}{2} + 1)}\,(y - x).$$ -/
noncomputable def varOrderAlpha
    (β : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (‖y - x‖ ^ (-((n : ℝ) / 2 + (β x + β y) / 2 + 1))) • (y - x)

/-- Definitional unfolding of `varOrderAlpha`. -/
theorem varOrderAlpha_def
    (β : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    varOrderAlpha β x y = (‖y - x‖ ^ (-((n : ℝ) / 2 + (β x + β y) / 2 + 1))) • (y - x) :=
  rfl

/-- Antisymmetry of `varOrderAlpha`: $\alpha(y, x) = -\alpha(x, y)$. -/
theorem varOrderAlpha_antisymm
    (β : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    varOrderAlpha β y x = -varOrderAlpha β x y := by
  rw [varOrderAlpha_def, varOrderAlpha_def, norm_sub_rev, add_comm (β y) (β x), ← smul_neg,
    neg_sub]

/-- Variable-order, variable-diffusivity symmetric kernel
$$\gamma(x, y) = \frac{\sqrt{\kappa(x)\,\kappa(y)}}{\|y - x\|^{n + \beta(x) + \beta(y)}}.$$ -/
noncomputable def varOrderKernel
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  geoMeanDiffusivity κ x y / ‖y - x‖ ^ ((n : ℝ) + β x + β y)

/-- Definitional unfolding of `varOrderKernel`. -/
theorem varOrderKernel_def
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    varOrderKernel κ β x y = geoMeanDiffusivity κ x y / ‖y - x‖ ^ ((n : ℝ) + β x + β y) :=
  rfl

/-- Symmetry of `varOrderKernel`: $\gamma(y, x) = \gamma(x, y)$. -/
theorem varOrderKernel_symm
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    varOrderKernel κ β y x = varOrderKernel κ β x y := by
  rw [varOrderKernel_def, varOrderKernel_def, geoMeanDiffusivity_symm, norm_sub_rev]
  congr 2
  ring

/-- Nonnegativity of `varOrderKernel`. -/
theorem varOrderKernel_nonneg
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ varOrderKernel κ β x y :=
  div_nonneg (geoMeanDiffusivity_nonneg κ x y) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Strict positivity of `varOrderKernel` off the diagonal when $\kappa > 0$. -/
theorem varOrderKernel_pos
    {κ β : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : y ≠ x)
    (hκx : 0 < κ x) (hκy : 0 < κ y) :
    0 < varOrderKernel κ β x y := by
  rw [varOrderKernel_def, geoMeanDiffusivity_def]
  exact div_pos (Real.sqrt_pos.mpr (mul_pos hκx hκy))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _)

/-- Kernel contraction identity: for $y \neq x$,
$$\langle \sqrt{\kappa(x)\kappa(y)}\,\alpha(x, y), \alpha(x, y) \rangle
  = \frac{\sqrt{\kappa(x)\kappa(y)}}{\|y - x\|^{n + \beta(x) + \beta(y)}}.$$ -/
theorem inner_varOrderAlpha_eq_varOrderKernel
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : y ≠ x) :
    inner ℝ (geoMeanDiffusivity κ x y • varOrderAlpha β x y) (varOrderAlpha β x y) =
      varOrderKernel κ β x y := by
  have hr : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [varOrderAlpha_def, varOrderKernel_def, inner_smul_left, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  set e : ℝ := (n : ℝ) / 2 + (β x + β y) / 2 + 1
  have hmul :
      ‖y - x‖ ^ (-e) * (‖y - x‖ ^ (-e) * ‖y - x‖ ^ (2 : ℕ)) =
        (‖y - x‖ ^ ((n : ℝ) + β x + β y))⁻¹ := by
    rw [← Real.rpow_natCast ‖y - x‖ 2, ← Real.rpow_add hr, ← Real.rpow_add hr,
      ← Real.rpow_neg hr.le]
    congr 1
    simp only [e, Nat.cast_ofNat]
    ring
  rw [div_eq_mul_inv]
  calc
    geoMeanDiffusivity κ x y *
        (‖y - x‖ ^ (-e) * (‖y - x‖ ^ (-e) * ‖y - x‖ ^ (2 : ℕ)))
      = geoMeanDiffusivity κ x y * (‖y - x‖ ^ ((n : ℝ) + β x + β y))⁻¹ := by rw [hmul]

/-- Symmetric variable-order, variable-diffusivity space-fractional diffusion operator
$$\mathcal{L}_\beta u(x) = -2 \int_{\mathbb{R}^n} (u(y) - u(x))\,
  \frac{\sqrt{\kappa(x)\,\kappa(y)}}{\|y - x\|^{n + \beta(x) + \beta(y)}}\,dy.$$ -/
noncomputable def symmFractionalOp
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  symmDiffOp (varOrderKernel κ β) u x

/-- Definitional unfolding of `symmFractionalOp`. -/
theorem symmFractionalOp_def
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    symmFractionalOp κ β u x =
      -2 * ∫ y, (u y - u x) * varOrderKernel κ β x y :=
  rfl

/-- Domain-restricted symmetric fractional diffusion operator on a measurable interaction set $S$:
$$\mathcal{L}_{\beta, S} u(x) = -2 \int_S (u(y) - u(x))\,\gamma(x, y)\,dy.$$ -/
noncomputable def symmFractionalOpOn
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -2 * ∫ y in S, (u y - u x) * varOrderKernel κ β x y

/-- Definitional unfolding of `symmFractionalOpOn`. -/
theorem symmFractionalOpOn_def
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    symmFractionalOpOn S κ β u x =
      -2 * ∫ y in S, (u y - u x) * varOrderKernel κ β x y :=
  rfl

@[simp, grind =]
theorem symmFractionalOpOn_univ
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    symmFractionalOpOn Set.univ κ β u x = symmFractionalOp κ β u x := by
  simp [symmFractionalOpOn, symmFractionalOp, symmDiffOp]

/-- Homogeneous Dirichlet volume-constraint splitting over disjoint $\Omega$ and $\Omega_0$:
if $u(y) = 0$ for all $y \in \Omega_0$, then the interaction integral over $\Omega \cup \Omega_0$
splits into the interior interaction over $\Omega$ plus the positive diagonal reaction term
$2\,u(x) \int_{\Omega_0} \gamma(x, y)\,dy$. -/
theorem symmFractionalOpOn_union_dirichlet
    {Ω Ω₀ : Set (EuclideanSpace ℝ (Fin n))}
    {κ β u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hdisj : Disjoint Ω Ω₀) (hΩ₀ : MeasurableSet Ω₀)
    (hu₀ : ∀ y ∈ Ω₀, u y = 0)
    (hIntΩ : IntegrableOn (fun y ↦ (u y - u x) * varOrderKernel κ β x y) Ω)
    (hIntΩ₀ : IntegrableOn (fun y ↦ (u y - u x) * varOrderKernel κ β x y) Ω₀) :
    symmFractionalOpOn (Ω ∪ Ω₀) κ β u x =
      symmFractionalOpOn Ω κ β u x + 2 * u x * ∫ y in Ω₀, varOrderKernel κ β x y := by
  rw [symmFractionalOpOn_def, symmFractionalOpOn_def,
    setIntegral_union hdisj hΩ₀ hIntΩ hIntΩ₀, mul_add]
  congr 1
  have hcongr :
      ∫ y in Ω₀, (u y - u x) * varOrderKernel κ β x y =
        ∫ y in Ω₀, (-u x) * varOrderKernel κ β x y := by
    refine setIntegral_congr_fun hΩ₀ fun y hy ↦ ?_
    rw [hu₀ y hy, zero_sub]
  rw [hcongr, integral_const_mul]
  ring

/-- Constant-coefficient specialization: when $\kappa \equiv \kappa_0 \ge 0$ and
$\beta \equiv \beta_0$ are constant, `symmFractionalOp` reduces to the standard fractional
Laplacian integral with kernel $\kappa_0 / \|y - x\|^{n + 2\beta_0}$. -/
theorem symmFractionalOp_const
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) (β₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    symmFractionalOp (fun _ ↦ κ₀) (fun _ ↦ β₀) u x =
      -2 * κ₀ * ∫ y, (u y - u x) / ‖y - x‖ ^ ((n : ℝ) + 2 * β₀) := by
  rw [symmFractionalOp_def, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [varOrderKernel_def, geoMeanDiffusivity_const κ₀ hκ₀]
  have hexp : (n : ℝ) + β₀ + β₀ = (n : ℝ) + 2 * β₀ := by ring
  rw [hexp]
  ring

end VariableOrderKernel

/-! ### Non-symmetric formulation -/

section NonSymmetricFormulation

variable {n : ℕ}

/-- Dimension- and variable-order-dependent scaling factor for the fractional gradient:
$$\omega(x) = \frac{2^{\beta(x)}\,\Gamma\left(\frac{n + \beta(x) + 1}{2}\right)}
  {\pi^{n/2}\,\Gamma\left(\frac{1 - \beta(x)}{2}\right)}.$$ -/
noncomputable def fracGradScale (n : ℕ)
    (β : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 : ℝ) ^ (β x) * Real.Gamma (((n : ℝ) + β x + 1) / 2) /
    (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((1 - β x) / 2))

/-- Definitional unfolding of `fracGradScale`. -/
theorem fracGradScale_def (n : ℕ)
    (β : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fracGradScale n β x =
      (2 : ℝ) ^ (β x) * Real.Gamma (((n : ℝ) + β x + 1) / 2) /
        (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma ((1 - β x) / 2)) :=
  rfl

/-- Strict positivity of `fracGradScale` for $\beta(x) \in (0, 1)$. -/
theorem fracGradScale_pos (n : ℕ)
    {β : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hβ : β x ∈ Ioo (0 : ℝ) 1) :
    0 < fracGradScale n β x := by
  rw [fracGradScale_def]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have harg₁ : 0 < ((n : ℝ) + β x + 1) / 2 := by linarith [hβ.1]
  have harg₂ : 0 < (1 - β x) / 2 := by linarith [hβ.2]
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos harg₁))
    (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos harg₂))

/-- Variable-order fractional gradient
$$\nabla^\beta u(x) = \omega(x) \int_{\mathbb{R}^n}
  \frac{y - x}{\|y - x\|^{\beta(x) + n + 1}}\,u(y)\,dy.$$ -/
noncomputable def fracGrad
    (β : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  fracGradScale n β x •
    ∫ y, (u y / ‖y - x‖ ^ (β x + (n : ℝ) + 1)) • (y - x)

/-- Definitional unfolding of `fracGrad`. -/
theorem fracGrad_def
    (β : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fracGrad β u x =
      fracGradScale n β x •
        ∫ y, (u y / ‖y - x‖ ^ (β x + (n : ℝ) + 1)) • (y - x) :=
  rfl

/-- When $u$ vanishes outside a measurable domain $\Omega$, the fractional gradient integral over
$\mathbb{R}^n$ restricts to $\Omega$. -/
theorem fracGrad_eq_setIntegral_of_support_subset
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {β u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ y, y ∉ Ω → u y = 0) (x : EuclideanSpace ℝ (Fin n)) :
    fracGrad β u x =
      fracGradScale n β x •
        ∫ y in Ω, (u y / ‖y - x‖ ^ (β x + (n : ℝ) + 1)) • (y - x) := by
  rw [fracGrad_def]
  congr 1
  rw [← integral_indicator hΩ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Ω
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy, hu y hy]

/-- Nonlocal fractional flux $Q^\beta(x) = -\kappa(x)\,\nabla^\beta u(x)$. -/
noncomputable def nonlocalFlux
    (κ β u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (-κ x) • fracGrad β u x

/-- Definitional unfolding of `nonlocalFlux`. -/
theorem nonlocalFlux_def
    (κ β u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonlocalFlux κ β u x = (-κ x) • fracGrad β u x :=
  rfl

/-- Classical Euclidean divergence $\nabla \cdot F(x) = \sum_{i} \partial_i F_i(x)$ of a vector
field $F : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def euclideanDiv
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `euclideanDiv`. -/
theorem euclideanDiv_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanDiv F x =
      ∑ i : Fin n, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i 1) :=
  rfl

/-- Non-symmetric variable-order, variable-diffusivity space-fractional diffusion operator
$$\mathcal{N}_\beta u(x) = -\nabla \cdot Q^\beta(x) = -\nabla \cdot (-\kappa\,\nabla^\beta u)(x).$$
-/
noncomputable def nonSymmFractionalOp
    (κ β u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -euclideanDiv (nonlocalFlux κ β u) x

/-- Definitional unfolding of `nonSymmFractionalOp`. -/
theorem nonSymmFractionalOp_def
    (κ β u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nonSymmFractionalOp κ β u x = -euclideanDiv (nonlocalFlux κ β u) x :=
  rfl

end NonSymmetricFormulation

/-! ### Smooth 1D and 2D bump functions and benchmark coefficient profiles -/

section BumpFunctions

/-- One-dimensional compactly supported $C^\infty$ bump function centered at $c$ with support
width $\ell$:
$$\mathrm{bump}(x; c, \ell) =
  \begin{cases}
    \exp\left(-\frac{1}{1 - r^2}\right), & |r| < 1, \\
    0, & |r| \ge 1,
  \end{cases}
  \qquad r = \frac{x - c}{\ell / 2}.$$ -/
noncomputable def bump1D (c ℓ x : ℝ) : ℝ :=
  if |(x - c) / (ℓ / 2)| < 1 then Real.exp (-1 / (1 - ((x - c) / (ℓ / 2)) ^ 2)) else 0

/-- Definitional unfolding of `bump1D`. -/
theorem bump1D_def (c ℓ x : ℝ) :
    bump1D c ℓ x =
      if |(x - c) / (ℓ / 2)| < 1 then Real.exp (-1 / (1 - ((x - c) / (ℓ / 2)) ^ 2)) else 0 :=
  rfl

private lemma bump1D_eq_expNegInvGlue (c ℓ x : ℝ) :
    bump1D c ℓ x = expNegInvGlue (1 - ((x - c) / (ℓ / 2)) ^ 2) := by
  rw [bump1D_def, expNegInvGlue]
  have hiff : |(x - c) / (ℓ / 2)| < 1 ↔ ¬(1 - ((x - c) / (ℓ / 2)) ^ 2 ≤ 0) := by
    rw [not_le, sub_pos, sq_lt_one_iff_abs_lt_one]
  by_cases hr : |(x - c) / (ℓ / 2)| < 1
  · have hpos : ¬(1 - ((x - c) / (ℓ / 2)) ^ 2 ≤ 0) := hiff.mp hr
    simp only [hr, hpos, ↓reduceIte, neg_div, one_div]
  · have hle : 1 - ((x - c) / (ℓ / 2)) ^ 2 ≤ 0 := by
      by_contra h
      exact hr (hiff.mpr h)
    simp only [hr, hle, ↓reduceIte]

/-- Nonnegativity of `bump1D`. -/
theorem bump1D_nonneg (c ℓ x : ℝ) : 0 ≤ bump1D c ℓ x := by
  rw [bump1D_eq_expNegInvGlue]
  exact expNegInvGlue.nonneg _

/-- Upper bound $\mathrm{bump}(x; c, \ell) \le e^{-1}$. -/
theorem bump1D_le_exp_neg_one (c ℓ x : ℝ) : bump1D c ℓ x ≤ Real.exp (-1) := by
  rw [bump1D_def]
  split_ifs with hr
  · refine Real.exp_le_exp.mpr ?_
    have hsq_nonneg : 0 ≤ ((x - c) / (ℓ / 2)) ^ 2 := sq_nonneg _
    have hsq_lt : ((x - c) / (ℓ / 2)) ^ 2 < 1 :=
      (sq_lt_one_iff_abs_lt_one _).mpr hr
    have hden_pos : 0 < 1 - ((x - c) / (ℓ / 2)) ^ 2 := sub_pos.mpr hsq_lt
    have hden_le : 1 - ((x - c) / (ℓ / 2)) ^ 2 ≤ 1 := by linarith
    rw [neg_div, neg_le_neg_iff, one_div]
    exact (one_le_inv₀ hden_pos).mpr hden_le
  · exact (Real.exp_pos (-1)).le

/-- Strict positivity characterization of `bump1D`:
$\mathrm{bump}(x; c, \ell) > 0 \iff |(x - c) / (\ell / 2)| < 1$. -/
theorem bump1D_pos_iff (c ℓ x : ℝ) :
    0 < bump1D c ℓ x ↔ |(x - c) / (ℓ / 2)| < 1 := by
  rw [bump1D_def]
  split_ifs with hr
  · exact ⟨fun _ ↦ hr, fun _ ↦ Real.exp_pos _⟩
  · exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ (hr h).elim⟩

/-- Vanishing of `bump1D` outside its open support: $|(x - c) / (\ell / 2)| \ge 1$ implies
$\mathrm{bump}(x; c, \ell) = 0$. -/
theorem bump1D_eq_zero_of_abs_ge {c ℓ x : ℝ} (h : 1 ≤ |(x - c) / (ℓ / 2)|) :
    bump1D c ℓ x = 0 := by
  simp only [bump1D_def, not_lt.mpr h, ↓reduceIte]

/-- Symmetry of `bump1D` about its center $c$. -/
theorem bump1D_symm (c ℓ x : ℝ) : bump1D c ℓ (2 * c - x) = bump1D c ℓ x := by
  rw [bump1D_eq_expNegInvGlue, bump1D_eq_expNegInvGlue]
  congr 2
  have hsub : 2 * c - x - c = -(x - c) := by ring
  rw [hsub, neg_div, neg_sq]

@[simp]
theorem bump1D_center (c ℓ : ℝ) : bump1D c ℓ c = Real.exp (-1) := by
  simp [bump1D]

/-- Infinite smoothness of `bump1D c ℓ` for any $\ell > 0$. -/
theorem contDiff_bump1D {c ℓ : ℝ} (hℓ : 0 < ℓ) : ContDiff ℝ (⊤ : ℕ∞) (bump1D c ℓ) := by
  have hℓ2 : ℓ / 2 ≠ 0 := (half_pos hℓ).ne'
  have heq : bump1D c ℓ = fun x ↦ expNegInvGlue (1 - ((x - c) / (ℓ / 2)) ^ 2) :=
    funext (bump1D_eq_expNegInvGlue c ℓ)
  rw [heq]
  have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ 1 - ((x - c) / (ℓ / 2)) ^ 2) :=
    contDiff_const.sub (((contDiff_id.sub contDiff_const).div contDiff_const fun _ ↦ hℓ2).pow 2)
  exact (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp hinner

/-- Counterclockwise 2D rotation by angle $\theta$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot2D (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]

/-- Definitional unfolding of `rot2D`. -/
theorem rot2D_def (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ v =
      WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1,
        Real.sin θ * v 0 + Real.cos θ * v 1] :=
  rfl

@[simp, grind =]
theorem rot2D_apply_zero (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 :=
  rfl

@[simp, grind =]
theorem rot2D_apply_one (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 :=
  rfl

@[simp, grind =]
theorem rot2D_zero (v : EuclideanSpace ℝ (Fin 2)) : rot2D 0 v = v := by
  ext i
  fin_cases i <;> simp [rot2D]

/-- `rot2D θ` preserves the Euclidean norm. -/
theorem norm_rot2D (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖rot2D θ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, rot2D_apply_zero, rot2D_apply_one]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Composition of 2D rotations is addition of angles. -/
theorem rot2D_rot2D (θ₁ θ₂ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ₁ (rot2D θ₂ v) = rot2D (θ₁ + θ₂) v := by
  ext i
  fin_cases i
  · change rot2D θ₁ (rot2D θ₂ v) 0 = rot2D (θ₁ + θ₂) v 0
    simp only [rot2D_apply_zero, rot2D_apply_one, Real.cos_add, Real.sin_add]
    ring
  · change rot2D θ₁ (rot2D θ₂ v) 1 = rot2D (θ₁ + θ₂) v 1
    simp only [rot2D_apply_zero, rot2D_apply_one, Real.cos_add, Real.sin_add]
    ring

/-- Rotated 2D tensor-product bump function centered at $c$, with axis widths
$\ell = (\ell_0, \ell_1)$ and rotation angle $\theta$:
$$\mathrm{bump}_{2D}(x, c, \ell, \theta)
  = \mathrm{bump}((\mathrm{rot}_{-\theta}(x - c))_0; 0, \ell_0)\,
    \mathrm{bump}((\mathrm{rot}_{-\theta}(x - c))_1; 0, \ell_1).$$ -/
noncomputable def bump2D
    (c ℓ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bump1D 0 (ℓ 0) (rot2D (-θ) (x - c) 0) * bump1D 0 (ℓ 1) (rot2D (-θ) (x - c) 1)

/-- Definitional unfolding of `bump2D`. -/
theorem bump2D_def
    (c ℓ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    bump2D c ℓ θ x =
      bump1D 0 (ℓ 0) (rot2D (-θ) (x - c) 0) * bump1D 0 (ℓ 1) (rot2D (-θ) (x - c) 1) :=
  rfl

/-- Nonnegativity of `bump2D`. -/
theorem bump2D_nonneg
    (c ℓ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ bump2D c ℓ θ x :=
  mul_nonneg (bump1D_nonneg _ _ _) (bump1D_nonneg _ _ _)

/-- Upper bound $\mathrm{bump}_{2D}(x, c, \ell, \theta) \le e^{-2}$. -/
theorem bump2D_le_exp_neg_two
    (c ℓ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bump2D c ℓ θ x ≤ Real.exp (-2) := by
  rw [bump2D_def]
  have h1 := bump1D_le_exp_neg_one 0 (ℓ 0) (rot2D (-θ) (x - c) 0)
  have h2 := bump1D_le_exp_neg_one 0 (ℓ 1) (rot2D (-θ) (x - c) 1)
  have hmul :
      bump1D 0 (ℓ 0) (rot2D (-θ) (x - c) 0) * bump1D 0 (ℓ 1) (rot2D (-θ) (x - c) 1) ≤
        Real.exp (-1) * Real.exp (-1) :=
    mul_le_mul h1 h2 (bump1D_nonneg _ _ _) (Real.exp_pos (-1)).le
  calc
    bump1D 0 (ℓ 0) (rot2D (-θ) (x - c) 0) * bump1D 0 (ℓ 1) (rot2D (-θ) (x - c) 1)
        ≤ Real.exp (-1) * Real.exp (-1) := hmul
    _ = Real.exp (-2) := by rw [← Real.exp_add]; norm_num

private lemma contDiff_coord_fin2 (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).contDiff

/-- Infinite smoothness of `bump2D c ℓ θ` whenever both axis widths $\ell_0, \ell_1$ are
positive. -/
theorem contDiff_bump2D {c ℓ : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hℓ₀ : 0 < ℓ 0) (hℓ₁ : 0 < ℓ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (bump2D c ℓ θ) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x - c) 0) :=
    (contDiff_coord_fin2 0).sub contDiff_const
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x - c) 1) :=
    (contDiff_coord_fin2 1).sub contDiff_const
  have hr0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ rot2D (-θ) (x - c) 0) :=
    (contDiff_const.mul h0).sub (contDiff_const.mul h1)
  have hr1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ rot2D (-θ) (x - c) 1) :=
    (contDiff_const.mul h0).add (contDiff_const.mul h1)
  exact ((contDiff_bump1D hℓ₀).comp hr0).mul ((contDiff_bump1D hℓ₁).comp hr1)

/-! ### Benchmark 1D and 2D coefficient profiles -/

/-- 1D variable diffusivity benchmark profile $\kappa(x) = 1 + \mathrm{bump}(x; 0.5, 1.0)$. -/
noncomputable def kappa1DExample (x : ℝ) : ℝ :=
  1 + bump1D (1 / 2) 1 x

/-- Definitional unfolding of `kappa1DExample`. -/
theorem kappa1DExample_def (x : ℝ) : kappa1DExample x = 1 + bump1D (1 / 2) 1 x :=
  rfl

/-- Uniform lower bound $\kappa(x) \ge 1$ for `kappa1DExample`. -/
theorem one_le_kappa1DExample (x : ℝ) : 1 ≤ kappa1DExample x := by
  rw [kappa1DExample_def]
  linarith [bump1D_nonneg (1 / 2) 1 x]

/-- Infinite smoothness of `kappa1DExample`. -/
theorem contDiff_kappa1DExample : ContDiff ℝ (⊤ : ℕ∞) kappa1DExample :=
  contDiff_const.add (contDiff_bump1D one_pos)

/-- 1D variable fractional order benchmark profile $\beta(x) = 0.7 + 0.1\,x$. -/
noncomputable def beta1DExample (x : ℝ) : ℝ :=
  7 / 10 + (1 / 10) * x

/-- Definitional unfolding of `beta1DExample`. -/
theorem beta1DExample_def (x : ℝ) : beta1DExample x = 7 / 10 + (1 / 10) * x :=
  rfl

/-- Range containment $\beta(x) \in [0.5, 0.9] \subset (0, 1)$ on $[-2, 2]$ for `beta1DExample`. -/
theorem beta1DExample_mem_Icc {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) :
    beta1DExample x ∈ Icc (1 / 2 : ℝ) (9 / 10) := by
  rw [beta1DExample_def]
  constructor <;> linarith [hx.1, hx.2]

/-- Strict fractional-order admissibility $\beta(x) \in (0, 1)$ on $[-2, 2]$ for `beta1DExample`. -/
theorem beta1DExample_mem_Ioo {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2) :
    beta1DExample x ∈ Ioo (0 : ℝ) 1 := by
  have h := beta1DExample_mem_Icc hx
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Constant spatial derivative $\beta'(x) = 0.1$ for `beta1DExample`. -/
theorem deriv_beta1DExample (x : ℝ) : deriv beta1DExample x = 1 / 10 := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (7 / 10 : ℝ) + (1 / 10 : ℝ) * y)
      (0 + (1 / 10 : ℝ) * 1) x :=
    (hasDerivAt_const x (7 / 10 : ℝ)).add ((hasDerivAt_id x).const_mul (1 / 10 : ℝ))
  have h2 : HasDerivAt beta1DExample (1 / 10 : ℝ) x := by
    have hfun : (fun y : ℝ ↦ (7 / 10 : ℝ) + (1 / 10 : ℝ) * y) = beta1DExample := rfl
    have hval : (0 : ℝ) + (1 / 10 : ℝ) * 1 = 1 / 10 := by norm_num
    rwa [hfun, hval] at h1
  exact h2.deriv

/-- Infinite smoothness of `beta1DExample`. -/
theorem contDiff_beta1DExample : ContDiff ℝ (⊤ : ℕ∞) beta1DExample :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

/-- 2D variable diffusivity benchmark profile
$$\kappa(x) = 1 + 2.5\,\mathrm{bump}_{2D}(x, c_1, \ell_1, \theta_1)
  + 2.5\,\mathrm{bump}_{2D}(x, c_2, \ell_2, \theta_2)$$
with $c_1 = [0.2, 0.25]$, $c_2 = [-0.1, -0.2]$, $\ell_1 = [1.4, 1.4]$, $\ell_2 = [1.4, 1.8]$,
$\theta_1 = \pi / 4$, and $\theta_2 = -\pi / 10$. -/
noncomputable def kappa2DExample (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (5 / 2) * bump2D (WithLp.toLp 2 ![1 / 5, 1 / 4])
        (WithLp.toLp 2 ![7 / 5, 7 / 5]) (Real.pi / 4) x
    + (5 / 2) * bump2D (WithLp.toLp 2 ![-1 / 10, -1 / 5])
        (WithLp.toLp 2 ![7 / 5, 9 / 5]) (-Real.pi / 10) x

/-- Definitional unfolding of `kappa2DExample`. -/
theorem kappa2DExample_def (x : EuclideanSpace ℝ (Fin 2)) :
    kappa2DExample x =
      1 + (5 / 2) * bump2D (WithLp.toLp 2 ![1 / 5, 1 / 4])
            (WithLp.toLp 2 ![7 / 5, 7 / 5]) (Real.pi / 4) x
        + (5 / 2) * bump2D (WithLp.toLp 2 ![-1 / 10, -1 / 5])
            (WithLp.toLp 2 ![7 / 5, 9 / 5]) (-Real.pi / 10) x :=
  rfl

/-- Uniform lower bound $\kappa(x) \ge 1$ for `kappa2DExample`. -/
theorem one_le_kappa2DExample (x : EuclideanSpace ℝ (Fin 2)) : 1 ≤ kappa2DExample x := by
  rw [kappa2DExample_def]
  have h1 : 0 ≤ bump2D (WithLp.toLp 2 ![1 / 5, 1 / 4])
      (WithLp.toLp 2 ![7 / 5, 7 / 5]) (Real.pi / 4) x := bump2D_nonneg _ _ _ _
  have h2 : 0 ≤ bump2D (WithLp.toLp 2 ![-1 / 10, -1 / 5])
      (WithLp.toLp 2 ![7 / 5, 9 / 5]) (-Real.pi / 10) x := bump2D_nonneg _ _ _ _
  linarith

/-- Infinite smoothness of `kappa2DExample`. -/
theorem contDiff_kappa2DExample : ContDiff ℝ (⊤ : ℕ∞) kappa2DExample := by
  have hb₁ : ContDiff ℝ (⊤ : ℕ∞)
      (bump2D (WithLp.toLp 2 ![1 / 5, 1 / 4]) (WithLp.toLp 2 ![7 / 5, 7 / 5]) (Real.pi / 4)) :=
    contDiff_bump2D (by norm_num) (by norm_num)
  have hb₂ : ContDiff ℝ (⊤ : ℕ∞)
      (bump2D (WithLp.toLp 2 ![-1 / 10, -1 / 5]) (WithLp.toLp 2 ![7 / 5, 9 / 5])
        (-Real.pi / 10)) :=
    contDiff_bump2D (by norm_num) (by norm_num)
  exact (contDiff_const.add (contDiff_const.mul hb₁)).add (contDiff_const.mul hb₂)

/-- 2D variable fractional order benchmark profile
$$\beta(x) = 0.8 - 0.2\,\mathrm{bump}_{2D}(x, [0, 0], [2, 2], 0).$$ -/
noncomputable def beta2DExample (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 / 5 - (1 / 5) * bump2D (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![2, 2]) 0 x

/-- Definitional unfolding of `beta2DExample`. -/
theorem beta2DExample_def (x : EuclideanSpace ℝ (Fin 2)) :
    beta2DExample x =
      4 / 5 - (1 / 5) * bump2D (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![2, 2]) 0 x :=
  rfl

/-- Global fractional-order admissibility $\beta(x) \in (0, 1)$ everywhere on $\mathbb{R}^2$
for `beta2DExample`. -/
theorem beta2DExample_mem_Ioo (x : EuclideanSpace ℝ (Fin 2)) :
    beta2DExample x ∈ Ioo (0 : ℝ) 1 := by
  rw [beta2DExample_def]
  have hnonneg : 0 ≤ bump2D (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![2, 2]) 0 x :=
    bump2D_nonneg _ _ _ _
  have hle : bump2D (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![2, 2]) 0 x ≤ Real.exp (-2) :=
    bump2D_le_exp_neg_two _ _ _ _
  have hexp : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Infinite smoothness of `beta2DExample`. -/
theorem contDiff_beta2DExample : ContDiff ℝ (⊤ : ℕ∞) beta2DExample :=
  contDiff_const.sub (contDiff_const.mul (contDiff_bump2D (by norm_num) (by norm_num)))

end BumpFunctions

end Papers.arxiv_2108_12772
