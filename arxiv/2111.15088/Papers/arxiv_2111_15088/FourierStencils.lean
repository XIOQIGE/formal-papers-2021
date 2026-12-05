module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, "A novel multigrid method for
   elliptic distributed control problems", arXiv:2111.15088 (v1), https://arxiv.org/abs/2111.15088.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Local Fourier Analysis Stencils, $\ell^2(\mathbf{G}_h)$ Operators, and $Q_1$/FD Symbols

This module formalizes under standard Lean axioms the local Fourier analysis (LFA) framework and
the Fourier representations of bilinear $Q_1$ finite element mass/stiffness operators and the
five-point finite-difference Laplacian on infinite uniform grids:

1. **Infinite uniform grids and lattice Fourier modes**: fine grid $\mathbf{G}_h = h\mathbb{Z}^2$
   and coarse grid $\mathbf{G}_{2h} = 2h\mathbb{Z}^2 \subseteq \mathbf{G}_h$ in
   `EuclideanSpace ℝ (Fin 2)`, together with 1D and 2D lattice Fourier modes
   $\varphi(\boldsymbol{\theta}, \boldsymbol{x}) = e^{\imath (\theta_1 x_1 + \theta_2 x_2) / h}$,
   inner-product coordinate identity, tensor factorization, shift law, $2\pi$-periodicity, and unit
   modulus.
2. **Shift-invariant Toeplitz stencil operators on $\mathbf{G}_h$ and $\ell^2(\mathbf{G}_h)$, and
   LFA symbols**: finitely supported 1D and 2D stencils (`Stencil1D`, `Stencil2D`), pointwise
   Toeplitz action (`applyStencil1D`, `applyStencil2D`), isometric lattice shifts and bounded linear
   operators on $\ell^2(\mathbb{Z}^2; \mathbb{C})$ (`stencil2DL2Op`), tensor-product stencils
   (`tensorStencil`), stencil convolution (`convStencil2D`), Fourier symbols (`stencilSymbol1D`,
   `stencilSymbol2D`), eigenfunction identities, linearity, tensor factorization, and convolution
   multiplicativity.
3. **Standard-coarsening frequency domains and general LFA convergence factors**: low-, full-, and
   high-frequency domains $T^{\mathrm{low}} = [-\pi/2, \pi/2)^2$,
   $T^{\mathrm{full}} = [-\pi/2, 3\pi/2)^2$, and
   $T^{\mathrm{high}} = T^{\mathrm{full}} \setminus T^{\mathrm{low}}$, frequency witnesses, the
   compact cosine-pair image characterization of $T^{\mathrm{high}}$, real-valued complex matrix
   spectral radius `matrixSpectralRadius`, and LFA smoothing, optimal smoothing, and two-grid
   convergence factors (`lfaSmoothingFactor`, `optimalLFASmoothingFactor`, `lfaTwoGridFactorOn`,
   `lfaTwoGridFactor`).
4. **Concrete 1D/2D $Q_1$ and 5-point finite-difference stencils, symbols, and finite-box bridges**:
   1D $Q_1$ stiffness/mass stencils (`q1StiffnessStencil1D`, `q1MassStencil1D`), 2D 9-point $Q_1$
   stiffness/mass stencils (`q1StiffnessStencil2D`, `q1MassStencil2D`), 5-point finite-difference
   Laplacian (`fdLaplacianStencil2D`), diagonal-mass stencil (`diagMassStencil2D`), exact finite-box
   matrix entry and Dirichlet DST-I eigenvalue bridges to `Matrix.q1Mass2D`, `Matrix.q1Stiffness2D`,
   `Matrix.laplacian2D`, and `Matrix.diagPart`, and closed-form symbols (`q1StiffnessSymbol1D`,
   `q1MassSymbol1D`, `q1StiffnessSymbol2D`, `q1MassSymbol2D`, `fdLaplacianSymbol2D`,
   `diagMassSymbol2D`, `fdLaplacianInvSymbol2D`) including strict positivity and
   $\widetilde{A}_{fd}\widetilde{M} = \widetilde{M}\widetilde{A}_{fd} = a / \hat{a}$.

## Main declarations

- `Papers.arxiv_2111_15088.gridNode2D`, `Papers.arxiv_2111_15088.uniformGrid2D`,
  `Papers.arxiv_2111_15088.coarseUniformGrid2D`,
  `Papers.arxiv_2111_15088.coarseUniformGrid2D_subset_uniformGrid2D`,
  `Papers.arxiv_2111_15088.fourierMode1D`, `Papers.arxiv_2111_15088.fourierMode2D`,
  `Papers.arxiv_2111_15088.fourierMode2D_eq_exp_inner_gridNode2D`.
- `Papers.arxiv_2111_15088.Stencil1D`, `Papers.arxiv_2111_15088.Stencil2D`,
  `Papers.arxiv_2111_15088.applyStencil1D`, `Papers.arxiv_2111_15088.applyStencil2D`,
  `Papers.arxiv_2111_15088.shiftGridL2`, `Papers.arxiv_2111_15088.stencil2DL2Op`,
  `Papers.arxiv_2111_15088.tensorStencil`, `Papers.arxiv_2111_15088.convStencil2D`,
  `Papers.arxiv_2111_15088.stencilSymbol1D`, `Papers.arxiv_2111_15088.stencilSymbol2D`,
  `Papers.arxiv_2111_15088.applyStencil2D_fourierMode2D`,
  `Papers.arxiv_2111_15088.stencilSymbol2D_tensorStencil`,
  `Papers.arxiv_2111_15088.stencilSymbol2D_convStencil2D`.
- `Papers.arxiv_2111_15088.lowFreqDomain`, `Papers.arxiv_2111_15088.fullFreqDomain`,
  `Papers.arxiv_2111_15088.highFreqDomain`,
  `Papers.arxiv_2111_15088.cosPair_image_highFreqDomain`,
  `Papers.arxiv_2111_15088.matrixSpectralRadius`, `Papers.arxiv_2111_15088.lfaSmoothingFactor`,
  `Papers.arxiv_2111_15088.optimalLFASmoothingFactor`,
  `Papers.arxiv_2111_15088.lfaTwoGridFactorOn`, `Papers.arxiv_2111_15088.lfaTwoGridFactor`.
- `Papers.arxiv_2111_15088.q1StiffnessStencil1D`, `Papers.arxiv_2111_15088.q1MassStencil1D`,
  `Papers.arxiv_2111_15088.q1StiffnessStencil2D`, `Papers.arxiv_2111_15088.q1MassStencil2D`,
  `Papers.arxiv_2111_15088.fdLaplacianStencil2D`, `Papers.arxiv_2111_15088.diagMassStencil2D`,
  `Papers.arxiv_2111_15088.q1Mass2D_eq_q1MassStencil2D`,
  `Papers.arxiv_2111_15088.q1Stiffness2D_eq_q1StiffnessStencil2D`,
  `Papers.arxiv_2111_15088.laplacian2D_eq_fdLaplacianStencil2D`,
  `Papers.arxiv_2111_15088.q1StiffnessSymbol1D`, `Papers.arxiv_2111_15088.q1MassSymbol1D`,
  `Papers.arxiv_2111_15088.q1StiffnessSymbol2D`, `Papers.arxiv_2111_15088.q1MassSymbol2D`,
  `Papers.arxiv_2111_15088.fdLaplacianSymbol2D`, `Papers.arxiv_2111_15088.diagMassSymbol2D`,
  `Papers.arxiv_2111_15088.fdLaplacianInvSymbol2D`,
  `Papers.arxiv_2111_15088.q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq`.

## Source correspondence

- `mass_control.tex`, Section :
  - Infinite grids $\mathbf{G}_h$, $\mathbf{G}_{2h}$ and Fourier modes (lines 214–219):
    `gridNode2D`, `uniformGrid2D`, `coarseUniformGrid2D`, `fourierMode1D`, `fourierMode2D`,
    `fourierMode2D_eq_exp_inner_gridNode2D`.
  - Toeplitz operators on $\ell^2(\mathbf{G}_h)$ and symbol Definition
    (lines 220–229): `Stencil1D`, `Stencil2D`, `applyStencil1D`, `applyStencil2D`,
    `stencil2DL2Op`, `stencilSymbol1D`, `stencilSymbol2D`, `applyStencil2D_fourierMode2D`,
    `stencilSymbol2D_tensorStencil`, `stencilSymbol2D_convStencil2D`.
  - Frequency domains $T^{\mathrm{low}}$, $T^{\mathrm{high}}$ and LFA convergence factors
    ,  (lines 231–270): `lowFreqDomain`,
    `fullFreqDomain`, `highFreqDomain`, `cosPair_image_highFreqDomain`, `matrixSpectralRadius`,
    `lfaSmoothingFactor`, `optimalLFASmoothingFactor`, `lfaTwoGridFactorOn`, `lfaTwoGridFactor`.
  - Subsection 3.1, 1D/2D $Q_1$ stencils and symbols ,
    ,  (lines 272–318), 5-point FD
    Laplacian  and product identity
    (lines 319–341), and diagonal-mass symbol $a_D = 4h^2/9$ (line 479): `q1StiffnessStencil1D`,
    `q1MassStencil1D`, `q1StiffnessStencil2D`, `q1MassStencil2D`, `fdLaplacianStencil2D`,
    `diagMassStencil2D`, `q1StiffnessSymbol1D`, `q1MassSymbol1D`, `q1StiffnessSymbol2D`,
    `q1MassSymbol2D`, `fdLaplacianSymbol2D`, `diagMassSymbol2D`, `fdLaplacianInvSymbol2D`,
    `q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq`.

## Formalization Notes

None.
-/

public section

open Filter Polynomial Set
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2111_15088

/-! ### 1. Infinite Uniform Grids and Lattice Fourier Modes -/

section GridsAndFourierModes

/-- Two-dimensional uniform lattice node $\boldsymbol{x}_{\boldsymbol{k}} = (k_1 h, k_2 h)$ in
`EuclideanSpace ℝ (Fin 2)` for mesh width `h` and integer multi-index `k : ℤ × ℤ`. -/
noncomputable def gridNode2D (h : ℝ) (k : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(k.1 : ℝ) * h, (k.2 : ℝ) * h]
/-- Definitional expansion of `gridNode2D`. -/
theorem gridNode2D_def (h : ℝ) (k : ℤ × ℤ) :
    gridNode2D h k = WithLp.toLp 2 ![(k.1 : ℝ) * h, (k.2 : ℝ) * h] := by rfl
@[simp, grind =] theorem ofLp_gridNode2D (h : ℝ) (k : ℤ × ℤ) :
    (gridNode2D h k).ofLp = ![(k.1 : ℝ) * h, (k.2 : ℝ) * h] := by rfl
@[simp, grind =] theorem gridNode2D_apply_zero (h : ℝ) (k : ℤ × ℤ) :
    gridNode2D h k 0 = (k.1 : ℝ) * h := by rfl
@[simp, grind =] theorem gridNode2D_apply_one (h : ℝ) (k : ℤ × ℤ) :
    gridNode2D h k 1 = (k.2 : ℝ) * h := by rfl
@[simp, grind =] theorem gridNode2D_zero_right (h : ℝ) : gridNode2D h 0 = 0 := by
  apply PiLp.ext; intro i; fin_cases i <;> simp

/-- Additivity of `gridNode2D h` with respect to lattice multi-index shifts. -/
theorem gridNode2D_add (h : ℝ) (k κ : ℤ × ℤ) :
    gridNode2D h (k + κ) = gridNode2D h k + gridNode2D h κ := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [add_mul]

/-- Coarse-mesh node identity `gridNode2D (2 * h) k = gridNode2D h (2 * k.1, 2 * k.2)`. -/
theorem gridNode2D_two_mul (h : ℝ) (k : ℤ × ℤ) :
    gridNode2D (2 * h) k = gridNode2D h (2 * k.1, 2 * k.2) := by
  apply PiLp.ext; intro i; fin_cases i <;> simp <;> ring

/-- Infinite two-dimensional uniform grid $\mathbf{G}_h = \{\boldsymbol{k} h : \boldsymbol{k} \in
\mathbb{Z}^2\}$ of mesh width `h` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def uniformGrid2D (h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (gridNode2D h)
/-- Definitional expansion of `uniformGrid2D`. -/
theorem uniformGrid2D_def (h : ℝ) : uniformGrid2D h = Set.range (gridNode2D h) := by rfl
@[simp, grind =] theorem mem_uniformGrid2D_iff {h : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ uniformGrid2D h ↔ ∃ k : ℤ × ℤ, gridNode2D h k = x := by rfl
/-- The origin belongs to `uniformGrid2D h` for every `h`. -/
theorem zero_mem_uniformGrid2D (h : ℝ) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ uniformGrid2D h :=
  ⟨0, gridNode2D_zero_right h⟩

/-- Translation invariance of `uniformGrid2D h` under integer lattice shifts `gridNode2D h κ`. -/
theorem add_gridNode2D_mem_uniformGrid2D {h : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ uniformGrid2D h) (κ : ℤ × ℤ) :
    x + gridNode2D h κ ∈ uniformGrid2D h := by
  rcases hx with ⟨k, rfl⟩; exact ⟨k + κ, gridNode2D_add h k κ⟩

/-- Standard-coarsening infinite grid $\mathbf{G}_{2h}$ obtained by doubling the mesh width `h`. -/
noncomputable def coarseUniformGrid2D (h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  uniformGrid2D (2 * h)
/-- Definitional expansion of `coarseUniformGrid2D`. -/
theorem coarseUniformGrid2D_def (h : ℝ) : coarseUniformGrid2D h = uniformGrid2D (2 * h) := by rfl
@[simp, grind =] theorem mem_coarseUniformGrid2D_iff {h : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ coarseUniformGrid2D h ↔ ∃ k : ℤ × ℤ, gridNode2D (2 * h) k = x := by rfl

/-- **Coarse-grid nesting**: $\mathbf{G}_{2h} \subseteq \mathbf{G}_h$ for every mesh width `h`. -/
theorem coarseUniformGrid2D_subset_uniformGrid2D (h : ℝ) :
    coarseUniformGrid2D h ⊆ uniformGrid2D h := by
  rintro _ ⟨k, rfl⟩; exact ⟨(2 * k.1, 2 * k.2), (gridNode2D_two_mul h k).symm⟩

/-- One-dimensional lattice Fourier mode $e^{\imath \theta k}$ at frequency $\theta \in \mathbb{R}$
and integer grid index $k \in \mathbb{Z}$. -/
noncomputable def fourierMode1D (θ : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))
/-- Definitional expansion of `fourierMode1D`. -/
theorem fourierMode1D_def (θ : ℝ) (k : ℤ) :
    fourierMode1D θ k = Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) := by rfl
@[simp, grind =] theorem fourierMode1D_zero_right (θ : ℝ) : fourierMode1D θ 0 = 1 := by
  simp [fourierMode1D_def]
@[simp, grind =] theorem fourierMode1D_zero_left (k : ℤ) : fourierMode1D 0 k = 1 := by
  simp [fourierMode1D_def]

/-- Shift law `fourierMode1D θ (k + κ) = fourierMode1D θ k * fourierMode1D θ κ`. -/
theorem fourierMode1D_add (θ : ℝ) (k κ : ℤ) :
    fourierMode1D θ (k + κ) = fourierMode1D θ k * fourierMode1D θ κ := by
  rw [fourierMode1D_def, fourierMode1D_def, fourierMode1D_def, Int.cast_add, mul_add,
    Complex.exp_add]

/-- Symmetric pair sum identity $e^{\imath\theta} + e^{-\imath\theta} = 2\cos\theta$. -/
theorem fourierMode1D_one_add_neg_one (θ : ℝ) :
    fourierMode1D θ 1 + fourierMode1D θ (-1) = 2 * (Real.cos θ : ℂ) := by
  rw [fourierMode1D_def, fourierMode1D_def]
  simp only [Int.cast_one, mul_one, Int.cast_neg, mul_neg]
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    show -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  ring

/-- $2\pi$-periodicity of `fourierMode1D` in the frequency argument `θ`. -/
theorem fourierMode1D_add_two_pi (θ : ℝ) (k : ℤ) :
    fourierMode1D (θ + 2 * Real.pi) k = fourierMode1D θ k := by
  rw [fourierMode1D_def, fourierMode1D_def, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [show Complex.I * ((θ : ℂ) + 2 * (Real.pi : ℂ)) * (k : ℂ) =
      Complex.I * (θ : ℂ) * (k : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every 1D lattice Fourier mode has unit complex modulus `‖fourierMode1D θ k‖ = 1`. -/
@[simp, grind =] theorem norm_fourierMode1D (θ : ℝ) (k : ℤ) : ‖fourierMode1D θ k‖ = 1 := by
  rw [fourierMode1D_def,
    show Complex.I * (θ : ℂ) * (k : ℂ) = Complex.I * ((θ * (k : ℝ) : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Two-dimensional lattice Fourier mode $\varphi(\boldsymbol{\theta}, \boldsymbol{x}_k) =
\exp(\imath(\theta_1 k_1 + \theta_2 k_2))$ for frequency pair `θ : ℝ × ℝ` and `k : ℤ × ℤ`. -/
noncomputable def fourierMode2D (θ : ℝ × ℝ) (k : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * ((θ.1 : ℂ) * (k.1 : ℂ) + (θ.2 : ℂ) * (k.2 : ℂ)))
/-- Definitional expansion of `fourierMode2D`. -/
theorem fourierMode2D_def (θ : ℝ × ℝ) (k : ℤ × ℤ) :
    fourierMode2D θ k =
      Complex.exp (Complex.I * ((θ.1 : ℂ) * (k.1 : ℂ) + (θ.2 : ℂ) * (k.2 : ℂ))) := by rfl

/-- **Physical-grid inner-product representation of `fourierMode2D`**: for `h ≠ 0`,
`fourierMode2D θ k = exp(I * (⟪![θ.1, θ.2], gridNode2D h k⟫_ℝ / h))`. -/
theorem fourierMode2D_eq_exp_inner_gridNode2D {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) (k : ℤ × ℤ) :
    fourierMode2D θ k =
      Complex.exp (Complex.I * ((⟪WithLp.toLp 2 ![θ.1, θ.2], gridNode2D h k⟫_ℝ / h : ℝ) : ℂ)) := by
  have hinner :
      ⟪WithLp.toLp 2 ![θ.1, θ.2], gridNode2D h k⟫_ℝ / h = θ.1 * (k.1 : ℝ) + θ.2 * (k.2 : ℝ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [gridNode2D_apply_zero, gridNode2D_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    field_simp [hh]
  rw [fourierMode2D_def, hinner]; push_cast; rfl

/-- **Tensor factorization**:
`fourierMode2D θ k = fourierMode1D θ.1 k.1 * fourierMode1D θ.2 k.2`. -/
theorem fourierMode2D_eq_mul (θ : ℝ × ℝ) (k : ℤ × ℤ) :
    fourierMode2D θ k = fourierMode1D θ.1 k.1 * fourierMode1D θ.2 k.2 := by
  rw [fourierMode2D_def, fourierMode1D_def, fourierMode1D_def, ← Complex.exp_add]; congr 1; ring

@[simp, grind =] theorem fourierMode2D_zero_right (θ : ℝ × ℝ) : fourierMode2D θ 0 = 1 := by
  rw [fourierMode2D_eq_mul, Prod.fst_zero, Prod.snd_zero, fourierMode1D_zero_right,
    fourierMode1D_zero_right, mul_one]

@[simp, grind =] theorem fourierMode2D_zero_left (k : ℤ × ℤ) : fourierMode2D 0 k = 1 := by
  rw [fourierMode2D_eq_mul, Prod.fst_zero, Prod.snd_zero, fourierMode1D_zero_left,
    fourierMode1D_zero_left, mul_one]

/-- **Shift law**: `fourierMode2D θ (k + κ) = fourierMode2D θ k * fourierMode2D θ κ`. -/
theorem fourierMode2D_add (θ : ℝ × ℝ) (k κ : ℤ × ℤ) :
    fourierMode2D θ (k + κ) = fourierMode2D θ k * fourierMode2D θ κ := by
  rw [fourierMode2D_eq_mul, fourierMode2D_eq_mul, fourierMode2D_eq_mul, Prod.fst_add,
    Prod.snd_add, fourierMode1D_add, fourierMode1D_add]; ring

/-- $2\pi$-periodicity of `fourierMode2D` in `θ.1`. -/
theorem fourierMode2D_add_two_pi_fst (θ : ℝ × ℝ) (k : ℤ × ℤ) :
    fourierMode2D (θ.1 + 2 * Real.pi, θ.2) k = fourierMode2D θ k := by
  rw [fourierMode2D_eq_mul, fourierMode2D_eq_mul, fourierMode1D_add_two_pi]

/-- $2\pi$-periodicity of `fourierMode2D` in `θ.2`. -/
theorem fourierMode2D_add_two_pi_snd (θ : ℝ × ℝ) (k : ℤ × ℤ) :
    fourierMode2D (θ.1, θ.2 + 2 * Real.pi) k = fourierMode2D θ k := by
  rw [fourierMode2D_eq_mul, fourierMode2D_eq_mul, fourierMode1D_add_two_pi]

/-- Every 2D lattice Fourier mode has unit complex modulus `‖fourierMode2D θ k‖ = 1`. -/
@[simp, grind =] theorem norm_fourierMode2D (θ : ℝ × ℝ) (k : ℤ × ℤ) : ‖fourierMode2D θ k‖ = 1 := by
  rw [fourierMode2D_eq_mul, norm_mul, norm_fourierMode1D, norm_fourierMode1D, mul_one]

end GridsAndFourierModes

/-! ### 2. Toeplitz Stencil Operators on $\mathbf{G}_h$ and $\ell^2(\mathbf{G}_h)$, and Symbols -/

section StencilsAndSymbols

/-- Finitely supported real-coefficient one-dimensional Toeplitz stencil `ℤ →₀ ℝ`. -/
abbrev Stencil1D : Type := ℤ →₀ ℝ

/-- Finitely supported real-coefficient two-dimensional Toeplitz stencil `(ℤ × ℤ) →₀ ℝ`. -/
abbrev Stencil2D : Type := (ℤ × ℤ) →₀ ℝ

/-- Shift-invariant 1D Toeplitz stencil operator $(L_h w)_k = \sum_{\kappa} s_\kappa w_{k + \kappa}$
acting on a complex 1D grid function `w : ℤ → ℂ`. -/
noncomputable def applyStencil1D (s : Stencil1D) (w : ℤ → ℂ) (k : ℤ) : ℂ :=
  s.sum fun κ c ↦ (c : ℂ) * w (k + κ)
/-- Definitional expansion of `applyStencil1D`. -/
theorem applyStencil1D_def (s : Stencil1D) (w : ℤ → ℂ) (k : ℤ) :
    applyStencil1D s w k = s.sum fun κ c ↦ (c : ℂ) * w (k + κ) := by rfl
@[simp, grind =] theorem applyStencil1D_zero_left (w : ℤ → ℂ) (k : ℤ) :
    applyStencil1D 0 w k = 0 := by simp [applyStencil1D_def]
@[simp, grind =] theorem applyStencil1D_zero_right (s : Stencil1D) (k : ℤ) :
    applyStencil1D s 0 k = 0 := by simp [applyStencil1D_def]
@[simp, grind =] theorem applyStencil1D_single (κ : ℤ) (c : ℝ) (w : ℤ → ℂ) (k : ℤ) :
    applyStencil1D (Finsupp.single κ c) w k = (c : ℂ) * w (k + κ) := by
  rw [applyStencil1D_def, Finsupp.sum_single_index (by simp)]

/-- Additivity of `applyStencil1D` in the stencil argument. -/
theorem applyStencil1D_add_left (s₁ s₂ : Stencil1D) (w : ℤ → ℂ) (k : ℤ) :
    applyStencil1D (s₁ + s₂) w k = applyStencil1D s₁ w k + applyStencil1D s₂ w k := by
  rw [applyStencil1D_def, applyStencil1D_def, applyStencil1D_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Real scalar homogeneity of `applyStencil1D` in the stencil argument. -/
theorem applyStencil1D_smul_left (a : ℝ) (s : Stencil1D) (w : ℤ → ℂ) (k : ℤ) :
    applyStencil1D (a • s) w k = (a : ℂ) * applyStencil1D s w k := by
  rw [applyStencil1D_def, applyStencil1D_def,
    Finsupp.sum_smul_index (fun _ ↦ by simp), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Complex.ofReal_mul, mul_assoc]

/-- Shift-invariant 2D Toeplitz stencil operator
$(L_h w)_{\boldsymbol{k}} = \sum_{\boldsymbol{\kappa}} s_{\boldsymbol{\kappa}} w_{\boldsymbol{k} +
\boldsymbol{\kappa}}$ acting on a complex 2D grid function `w : ℤ × ℤ → ℂ`. -/
noncomputable def applyStencil2D (s : Stencil2D) (w : ℤ × ℤ → ℂ) (k : ℤ × ℤ) : ℂ :=
  s.sum fun κ c ↦ (c : ℂ) * w (k + κ)
/-- Definitional expansion of `applyStencil2D`. -/
theorem applyStencil2D_def (s : Stencil2D) (w : ℤ × ℤ → ℂ) (k : ℤ × ℤ) :
    applyStencil2D s w k = s.sum fun κ c ↦ (c : ℂ) * w (k + κ) := by rfl
@[simp, grind =] theorem applyStencil2D_zero_left (w : ℤ × ℤ → ℂ) (k : ℤ × ℤ) :
    applyStencil2D 0 w k = 0 := by simp [applyStencil2D_def]
@[simp, grind =] theorem applyStencil2D_zero_right (s : Stencil2D) (k : ℤ × ℤ) :
    applyStencil2D s 0 k = 0 := by simp [applyStencil2D_def]
@[simp, grind =] theorem applyStencil2D_single (κ : ℤ × ℤ) (c : ℝ) (w : ℤ × ℤ → ℂ) (k : ℤ × ℤ) :
    applyStencil2D (Finsupp.single κ c) w k = (c : ℂ) * w (k + κ) := by
  rw [applyStencil2D_def, Finsupp.sum_single_index (by simp)]

/-- Additivity of `applyStencil2D` in the stencil argument. -/
theorem applyStencil2D_add_left (s₁ s₂ : Stencil2D) (w : ℤ × ℤ → ℂ) (k : ℤ × ℤ) :
    applyStencil2D (s₁ + s₂) w k = applyStencil2D s₁ w k + applyStencil2D s₂ w k := by
  rw [applyStencil2D_def, applyStencil2D_def, applyStencil2D_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Real scalar homogeneity of `applyStencil2D` in the stencil argument. -/
theorem applyStencil2D_smul_left (a : ℝ) (s : Stencil2D) (w : ℤ × ℤ → ℂ) (k : ℤ × ℤ) :
    applyStencil2D (a • s) w k = (a : ℂ) * applyStencil2D s w k := by
  rw [applyStencil2D_def, applyStencil2D_def,
    Finsupp.sum_smul_index (fun _ ↦ by simp), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Complex.ofReal_mul, mul_assoc]

/-- Complex scalar homogeneity of `applyStencil2D` in the grid-function argument. -/
theorem applyStencil2D_mul_right (s : Stencil2D) (α : ℂ) (w : ℤ × ℤ → ℂ) (k : ℤ × ℤ) :
    applyStencil2D s (fun j ↦ α * w j) k = α * applyStencil2D s w k := by
  rw [applyStencil2D_def, applyStencil2D_def, Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma applyStencil2D_finset_sum_left {ι : Type*} (I : Finset ι) (f : ι → Stencil2D)
    (w : ℤ × ℤ → ℂ) (k : ℤ × ℤ) :
    applyStencil2D (∑ i ∈ I, f i) w k = ∑ i ∈ I, applyStencil2D (f i) w k := by
  let φ : Stencil2D →+ ℂ :=
    { toFun := fun s ↦ applyStencil2D s w k
      map_zero' := applyStencil2D_zero_left w k
      map_add' := fun s₁ s₂ ↦ applyStencil2D_add_left s₁ s₂ w k }
  exact map_sum φ f I

private lemma memℓp_two_shift (κ : ℤ × ℤ) (w : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) :
    Memℓp (fun k : ℤ × ℤ ↦ w (k + κ)) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  exact (Equiv.addRight κ).summable_iff.mpr ((lp.memℓp w).summable hp)

private lemma norm_shift_lp_two (κ : ℤ × ℤ) (w : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) :
    ‖(⟨fun k ↦ w (k + κ), memℓp_two_shift κ w⟩ : lp (fun _ : ℤ × ℤ ↦ ℂ) 2)‖ = ‖w‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]; congr 1
  exact (Equiv.addRight κ).tsum_eq (fun k : ℤ × ℤ ↦ ‖w k‖ ^ (2 : ℝ≥0∞).toReal)

/-- Linear isometric shift operator $w \mapsto (k \mapsto w(k + \kappa))$ on the discrete Hilbert
space $\ell^2(\mathbf{G}_h) \cong \ell^2(\mathbb{Z}^2; \mathbb{C})$. -/
noncomputable def shiftGridL2 (κ : ℤ × ℤ) :
    lp (fun _ : ℤ × ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 where
  toFun w := ⟨fun k ↦ w (k + κ), memℓp_two_shift κ w⟩
  invFun w := ⟨fun k ↦ w (k + (-κ)), memℓp_two_shift (-κ) w⟩
  left_inv w := by ext k; simp
  right_inv w := by ext k; simp
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  norm_map' w := norm_shift_lp_two κ w

@[simp, grind =] theorem shiftGridL2_apply (κ : ℤ × ℤ) (w : lp (fun _ : ℤ × ℤ ↦ ℂ) 2)
    (k : ℤ × ℤ) : shiftGridL2 κ w k = w (k + κ) := by rfl

/-- Continuous linear Toeplitz stencil operator on $\ell^2(\mathbf{G}_h) \cong \ell^2(\mathbb{Z}^2;
\mathbb{C})$ generated by a finitely supported 2D stencil `s : Stencil2D`. -/
noncomputable def stencil2DL2Op (s : Stencil2D) :
    lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 :=
  s.sum fun κ c ↦ (c : ℂ) • (shiftGridL2 κ).toLinearIsometry.toContinuousLinearMap
/-- Definitional expansion of `stencil2DL2Op`. -/
theorem stencil2DL2Op_def (s : Stencil2D) :
    stencil2DL2Op s =
      s.sum fun κ c ↦ (c : ℂ) • (shiftGridL2 κ).toLinearIsometry.toContinuousLinearMap := by rfl

@[simp, grind =] theorem stencil2DL2Op_apply_at (s : Stencil2D) (w : lp (fun _ : ℤ × ℤ ↦ ℂ) 2)
    (k : ℤ × ℤ) : stencil2DL2Op s w k = applyStencil2D s w k := by
  rw [stencil2DL2Op_def, applyStencil2D_def, Finsupp.sum, sum_apply]
  let ev : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 →+ ℂ :=
    { toFun := fun u ↦ u k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact map_sum ev _ s.support

/-- **Exact pointwise compatibility of `stencil2DL2Op` with `applyStencil2D`**: the underlying
complex grid function of `stencil2DL2Op s w` is `applyStencil2D s w`. -/
@[simp, grind =] theorem coe_stencil2DL2Op_apply (s : Stencil2D) (w : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) :
    ((stencil2DL2Op s w : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) : ℤ × ℤ → ℂ) = applyStencil2D s w := by
  funext k; exact stencil2DL2Op_apply_at s w k

/-- Explicit $\ell^1$-coefficient bound `‖stencil2DL2Op s‖ ≤ s.sum fun _ c ↦ |c|` on
$\ell^2(\mathbf{G}_h)$. -/
theorem opNorm_stencil2DL2Op_le (s : Stencil2D) :
    ‖stencil2DL2Op s‖ ≤ s.sum fun _ c ↦ |c| := by
  have hnn : 0 ≤ s.sum fun _ c ↦ |c| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun w ↦ ?_
  rw [stencil2DL2Op_def, Finsupp.sum, sum_apply, Finsupp.sum]
  calc
    ‖∑ κ ∈ s.support, ((s κ : ℂ) • (shiftGridL2 κ).toLinearIsometry.toContinuousLinearMap) w‖
      ≤ ∑ κ ∈ s.support,
          ‖((s κ : ℂ) • (shiftGridL2 κ).toLinearIsometry.toContinuousLinearMap) w‖ :=
        norm_sum_le _ _
    _ = ∑ κ ∈ s.support, |s κ| * ‖w‖ := by
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact congrArg (|s κ| * ·) ((shiftGridL2 κ).norm_map w)
    _ = (∑ κ ∈ s.support, |s κ|) * ‖w‖ := (Finset.sum_mul _ _ _).symm

/-- Tensor product $s_1 \otimes s_2$ of two 1D stencils, with entry $(s_1 \otimes s_2)(\kappa_1,
\kappa_2) = s_1(\kappa_1) s_2(\kappa_2)$. -/
noncomputable def tensorStencil (s₁ s₂ : Stencil1D) : Stencil2D :=
  Finsupp.onFinset (s₁.support ×ˢ s₂.support) (fun κ ↦ s₁ κ.1 * s₂ κ.2) fun _ hne ↦
    Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne),
      Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩
/-- Definitional expansion of `tensorStencil`. -/
theorem tensorStencil_def (s₁ s₂ : Stencil1D) :
    tensorStencil s₁ s₂ =
      Finsupp.onFinset (s₁.support ×ˢ s₂.support) (fun κ ↦ s₁ κ.1 * s₂ κ.2) (fun _ hne ↦
        Finset.mem_product.mpr ⟨Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hne),
          Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩) := by rfl
@[simp, grind =] theorem tensorStencil_apply (s₁ s₂ : Stencil1D) (κ : ℤ × ℤ) :
    tensorStencil s₁ s₂ κ = s₁ κ.1 * s₂ κ.2 := by rfl

/-- Convolution $s_1 * s_2$ of two 2D stencils representing the Toeplitz operator product $L_1 L_2$
on $\mathbf{G}_h$. -/
noncomputable def convStencil2D (s₁ s₂ : Stencil2D) : Stencil2D :=
  s₁.sum fun κ₁ c₁ ↦ s₂.sum fun κ₂ c₂ ↦ Finsupp.single (κ₁ + κ₂) (c₁ * c₂)
/-- Definitional expansion of `convStencil2D`. -/
theorem convStencil2D_def (s₁ s₂ : Stencil2D) :
    convStencil2D s₁ s₂ =
      s₁.sum fun κ₁ c₁ ↦ s₂.sum fun κ₂ c₂ ↦ Finsupp.single (κ₁ + κ₂) (c₁ * c₂) := by rfl

/-- Commutativity of 2D constant-coefficient Toeplitz stencil convolution. -/
theorem convStencil2D_comm (s₁ s₂ : Stencil2D) :
    convStencil2D s₁ s₂ = convStencil2D s₂ s₁ := by
  rw [convStencil2D_def, convStencil2D_def, Finsupp.sum, Finsupp.sum]
  simp only [Finsupp.sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm, mul_comm]

/-- **Composition law**: `applyStencil2D (convStencil2D s₁ s₂) w = applyStencil2D s₁
(applyStencil2D s₂ w)`. -/
theorem applyStencil2D_convStencil2D (s₁ s₂ : Stencil2D) (w : ℤ × ℤ → ℂ) :
    applyStencil2D (convStencil2D s₁ s₂) w = applyStencil2D s₁ (applyStencil2D s₂ w) := by
  funext k
  rw [convStencil2D_def, Finsupp.sum, applyStencil2D_finset_sum_left, applyStencil2D_def,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun κ₁ _ ↦ ?_
  rw [Finsupp.sum, applyStencil2D_finset_sum_left, applyStencil2D_def, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ₂ _ ↦ ?_
  rw [applyStencil2D_single, Complex.ofReal_mul, ← add_assoc, mul_assoc]

/-- **Operator-algebra homomorphism of `stencil2DL2Op`**: stencil convolution maps to composition
of bounded linear operators on $\ell^2(\mathbf{G}_h)$. -/
theorem stencil2DL2Op_convStencil2D (s₁ s₂ : Stencil2D) :
    stencil2DL2Op (convStencil2D s₁ s₂) = (stencil2DL2Op s₁).comp (stencil2DL2Op s₂) := by
  ext w k
  rw [ContinuousLinearMap.comp_apply, stencil2DL2Op_apply_at, stencil2DL2Op_apply_at,
    coe_stencil2DL2Op_apply, applyStencil2D_convStencil2D]

/-- LFA Fourier symbol $\widetilde{L}_h(\theta) = \sum_{\kappa} s_\kappa e^{\imath \theta \kappa}$
of a 1D Toeplitz stencil `s : Stencil1D`. -/
noncomputable def stencilSymbol1D (s : Stencil1D) (θ : ℝ) : ℂ :=
  s.sum fun κ c ↦ (c : ℂ) * fourierMode1D θ κ
/-- Definitional expansion of `stencilSymbol1D`. -/
theorem stencilSymbol1D_def (s : Stencil1D) (θ : ℝ) :
    stencilSymbol1D s θ = s.sum fun κ c ↦ (c : ℂ) * fourierMode1D θ κ := by rfl
@[simp, grind =] theorem stencilSymbol1D_zero (θ : ℝ) : stencilSymbol1D 0 θ = 0 := by
  simp [stencilSymbol1D_def]
@[simp, grind =] theorem stencilSymbol1D_single (κ : ℤ) (c : ℝ) (θ : ℝ) :
    stencilSymbol1D (Finsupp.single κ c) θ = (c : ℂ) * fourierMode1D θ κ := by
  rw [stencilSymbol1D_def, Finsupp.sum_single_index (by simp)]

/-- Additivity of `stencilSymbol1D` in the stencil argument. -/
theorem stencilSymbol1D_add (s₁ s₂ : Stencil1D) (θ : ℝ) :
    stencilSymbol1D (s₁ + s₂) θ = stencilSymbol1D s₁ θ + stencilSymbol1D s₂ θ := by
  rw [stencilSymbol1D_def, stencilSymbol1D_def, stencilSymbol1D_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Real scalar homogeneity of `stencilSymbol1D` in the stencil argument. -/
theorem stencilSymbol1D_smul (a : ℝ) (s : Stencil1D) (θ : ℝ) :
    stencilSymbol1D (a • s) θ = (a : ℂ) * stencilSymbol1D s θ := by
  rw [stencilSymbol1D_def, stencilSymbol1D_def,
    Finsupp.sum_smul_index (fun _ ↦ by simp), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Complex.ofReal_mul, mul_assoc]

/-- Real-linear combination law for `stencilSymbol1D`. -/
theorem stencilSymbol1D_linear_comb (a b : ℝ) (s₁ s₂ : Stencil1D) (θ : ℝ) :
    stencilSymbol1D (a • s₁ + b • s₂) θ =
      (a : ℂ) * stencilSymbol1D s₁ θ + (b : ℂ) * stencilSymbol1D s₂ θ := by
  rw [stencilSymbol1D_add, stencilSymbol1D_smul, stencilSymbol1D_smul]

/-- $2\pi$-periodicity of `stencilSymbol1D s` in `θ`. -/
theorem stencilSymbol1D_add_two_pi (s : Stencil1D) (θ : ℝ) :
    stencilSymbol1D s (θ + 2 * Real.pi) = stencilSymbol1D s θ := by
  rw [stencilSymbol1D_def, stencilSymbol1D_def]
  exact Finset.sum_congr rfl fun κ _ ↦ by dsimp only; rw [fourierMode1D_add_two_pi]

/-- **1D Fourier mode eigenfunction property**: `applyStencil1D s (fourierMode1D θ) k =
stencilSymbol1D s θ * fourierMode1D θ k`. -/
theorem applyStencil1D_fourierMode1D (s : Stencil1D) (θ : ℝ) (k : ℤ) :
    applyStencil1D s (fourierMode1D θ) k = stencilSymbol1D s θ * fourierMode1D θ k := by
  rw [applyStencil1D_def, stencilSymbol1D_def, Finsupp.sum_mul]
  exact Finset.sum_congr rfl fun κ _ ↦ by dsimp only; rw [fourierMode1D_add]; ring

/-- LFA Fourier symbol $\widetilde{L}_h(\boldsymbol{\theta}) = \sum_{\boldsymbol{\kappa}}
s_{\boldsymbol{\kappa}} e^{\imath \boldsymbol{\theta}\cdot\boldsymbol{\kappa}}$ of a 2D Toeplitz
stencil `s : Stencil2D`. -/
noncomputable def stencilSymbol2D (s : Stencil2D) (θ : ℝ × ℝ) : ℂ :=
  s.sum fun κ c ↦ (c : ℂ) * fourierMode2D θ κ
/-- Definitional expansion of `stencilSymbol2D`. -/
theorem stencilSymbol2D_def (s : Stencil2D) (θ : ℝ × ℝ) :
    stencilSymbol2D s θ = s.sum fun κ c ↦ (c : ℂ) * fourierMode2D θ κ := by rfl
@[simp, grind =] theorem stencilSymbol2D_zero (θ : ℝ × ℝ) : stencilSymbol2D 0 θ = 0 := by
  simp [stencilSymbol2D_def]
@[simp, grind =] theorem stencilSymbol2D_single (κ : ℤ × ℤ) (c : ℝ) (θ : ℝ × ℝ) :
    stencilSymbol2D (Finsupp.single κ c) θ = (c : ℂ) * fourierMode2D θ κ := by
  rw [stencilSymbol2D_def, Finsupp.sum_single_index (by simp)]

/-- Additivity of `stencilSymbol2D` in the stencil argument. -/
theorem stencilSymbol2D_add (s₁ s₂ : Stencil2D) (θ : ℝ × ℝ) :
    stencilSymbol2D (s₁ + s₂) θ = stencilSymbol2D s₁ θ + stencilSymbol2D s₂ θ := by
  rw [stencilSymbol2D_def, stencilSymbol2D_def, stencilSymbol2D_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Real scalar homogeneity of `stencilSymbol2D` in the stencil argument. -/
theorem stencilSymbol2D_smul (a : ℝ) (s : Stencil2D) (θ : ℝ × ℝ) :
    stencilSymbol2D (a • s) θ = (a : ℂ) * stencilSymbol2D s θ := by
  rw [stencilSymbol2D_def, stencilSymbol2D_def,
    Finsupp.sum_smul_index (fun _ ↦ by simp), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Complex.ofReal_mul, mul_assoc]

/-- Real-linear combination law for `stencilSymbol2D`. -/
theorem stencilSymbol2D_linear_comb (a b : ℝ) (s₁ s₂ : Stencil2D) (θ : ℝ × ℝ) :
    stencilSymbol2D (a • s₁ + b • s₂) θ =
      (a : ℂ) * stencilSymbol2D s₁ θ + (b : ℂ) * stencilSymbol2D s₂ θ := by
  rw [stencilSymbol2D_add, stencilSymbol2D_smul, stencilSymbol2D_smul]

/-- $2\pi$-periodicity of `stencilSymbol2D s` in `θ.1`. -/
theorem stencilSymbol2D_add_two_pi_fst (s : Stencil2D) (θ : ℝ × ℝ) :
    stencilSymbol2D s (θ.1 + 2 * Real.pi, θ.2) = stencilSymbol2D s θ := by
  rw [stencilSymbol2D_def, stencilSymbol2D_def]
  exact Finset.sum_congr rfl fun κ _ ↦ by dsimp only; rw [fourierMode2D_add_two_pi_fst]

/-- $2\pi$-periodicity of `stencilSymbol2D s` in `θ.2`. -/
theorem stencilSymbol2D_add_two_pi_snd (s : Stencil2D) (θ : ℝ × ℝ) :
    stencilSymbol2D s (θ.1, θ.2 + 2 * Real.pi) = stencilSymbol2D s θ := by
  rw [stencilSymbol2D_def, stencilSymbol2D_def]
  exact Finset.sum_congr rfl fun κ _ ↦ by dsimp only; rw [fourierMode2D_add_two_pi_snd]

/-- **2D Fourier mode eigenfunction property**: `applyStencil2D s (fourierMode2D θ) k =
stencilSymbol2D s θ * fourierMode2D θ k`. -/
theorem applyStencil2D_fourierMode2D (s : Stencil2D) (θ : ℝ × ℝ) (k : ℤ × ℤ) :
    applyStencil2D s (fourierMode2D θ) k = stencilSymbol2D s θ * fourierMode2D θ k := by
  rw [applyStencil2D_def, stencilSymbol2D_def, Finsupp.sum_mul]
  exact Finset.sum_congr rfl fun κ _ ↦ by dsimp only; rw [fourierMode2D_add]; ring

/-- **Tensor-product symbol factorization**: `stencilSymbol2D (tensorStencil s₁ s₂) θ =
stencilSymbol1D s₁ θ.1 * stencilSymbol1D s₂ θ.2`. -/
theorem stencilSymbol2D_tensorStencil (s₁ s₂ : Stencil1D) (θ : ℝ × ℝ) :
    stencilSymbol2D (tensorStencil s₁ s₂) θ =
      stencilSymbol1D s₁ θ.1 * stencilSymbol1D s₂ θ.2 := by
  rw [stencilSymbol2D_def, tensorStencil_def,
    Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ by simp),
    Finset.sum_product, stencilSymbol1D_def, stencilSymbol1D_def, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun κ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ₂ _ ↦ ?_
  simp only [Finsupp.onFinset_apply, Complex.ofReal_mul, fourierMode2D_eq_mul]; ring

/-- Commuted tensor-product symbol factorization `stencilSymbol2D (tensorStencil s₁ s₂) θ =
stencilSymbol1D s₂ θ.2 * stencilSymbol1D s₁ θ.1`. -/
theorem stencilSymbol2D_tensorStencil_comm (s₁ s₂ : Stencil1D) (θ : ℝ × ℝ) :
    stencilSymbol2D (tensorStencil s₁ s₂) θ =
      stencilSymbol1D s₂ θ.2 * stencilSymbol1D s₁ θ.1 := by
  rw [stencilSymbol2D_tensorStencil, mul_comm]

/-- **Convolution-product symbol theorem**: `stencilSymbol2D (convStencil2D s₁ s₂) θ =
stencilSymbol2D s₁ θ * stencilSymbol2D s₂ θ`. -/
theorem stencilSymbol2D_convStencil2D (s₁ s₂ : Stencil2D) (θ : ℝ × ℝ) :
    stencilSymbol2D (convStencil2D s₁ s₂) θ =
      stencilSymbol2D s₁ θ * stencilSymbol2D s₂ θ := by
  have h0 := congr_fun (applyStencil2D_convStencil2D s₁ s₂ (fourierMode2D θ)) 0
  rw [applyStencil2D_fourierMode2D, fourierMode2D_zero_right, mul_one,
    show applyStencil2D s₂ (fourierMode2D θ) = fun k ↦ stencilSymbol2D s₂ θ * fourierMode2D θ k
      from funext (applyStencil2D_fourierMode2D s₂ θ),
    applyStencil2D_mul_right, applyStencil2D_fourierMode2D, fourierMode2D_zero_right, mul_one,
    mul_comm] at h0
  exact h0

end StencilsAndSymbols

/-! ### 3. Standard-Coarsening Frequency Domains and General LFA Convergence Factors -/

section FrequencyDomainsAndLFA

open scoped Matrix.Norms.L2Operator

/-- Standard-coarsening low-frequency domain $T^{\mathrm{low}} = [-\pi/2, \pi/2)^2$. -/
noncomputable def lowFreqDomain : Set (ℝ × ℝ) :=
  Set.Ico (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ico (-Real.pi / 2) (Real.pi / 2)
/-- Definitional expansion of `lowFreqDomain`. -/
theorem lowFreqDomain_def :
    lowFreqDomain =
      Set.Ico (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ico (-Real.pi / 2) (Real.pi / 2) := by rfl
@[simp, grind =] theorem mem_lowFreqDomain_iff {θ : ℝ × ℝ} :
    θ ∈ lowFreqDomain ↔
      (-Real.pi / 2 ≤ θ.1 ∧ θ.1 < Real.pi / 2) ∧ (-Real.pi / 2 ≤ θ.2 ∧ θ.2 < Real.pi / 2) := by
  simp [lowFreqDomain_def]

/-- Full $2\pi$-period reference frequency cube $T^{\mathrm{full}} = [-\pi/2, 3\pi/2)^2$. -/
noncomputable def fullFreqDomain : Set (ℝ × ℝ) :=
  Set.Ico (-Real.pi / 2) (3 * Real.pi / 2) ×ˢ Set.Ico (-Real.pi / 2) (3 * Real.pi / 2)
/-- Definitional expansion of `fullFreqDomain`. -/
theorem fullFreqDomain_def :
    fullFreqDomain =
      Set.Ico (-Real.pi / 2) (3 * Real.pi / 2) ×ˢ Set.Ico (-Real.pi / 2) (3 * Real.pi / 2) := by
  rfl
@[simp, grind =] theorem mem_fullFreqDomain_iff {θ : ℝ × ℝ} :
    θ ∈ fullFreqDomain ↔
      (-Real.pi / 2 ≤ θ.1 ∧ θ.1 < 3 * Real.pi / 2) ∧
        (-Real.pi / 2 ≤ θ.2 ∧ θ.2 < 3 * Real.pi / 2) := by
  simp [fullFreqDomain_def]

/-- Standard-coarsening high-frequency domain
$T^{\mathrm{high}} = [-\pi/2, 3\pi/2)^2 \setminus [-\pi/2, \pi/2)^2$. -/
noncomputable def highFreqDomain : Set (ℝ × ℝ) := fullFreqDomain \ lowFreqDomain
/-- Definitional expansion of `highFreqDomain`. -/
theorem highFreqDomain_def : highFreqDomain = fullFreqDomain \ lowFreqDomain := by rfl
@[simp, grind =] theorem mem_highFreqDomain_iff {θ : ℝ × ℝ} :
    θ ∈ highFreqDomain ↔ θ ∈ fullFreqDomain ∧ θ ∉ lowFreqDomain := by rfl

/-- `lowFreqDomain` is contained in `fullFreqDomain`. -/
theorem lowFreqDomain_subset_fullFreqDomain : lowFreqDomain ⊆ fullFreqDomain := fun θ hθ ↦ by
  rw [mem_lowFreqDomain_iff] at hθ; rw [mem_fullFreqDomain_iff]
  have hpi := Real.pi_pos; exact ⟨⟨hθ.1.1, by linarith⟩, ⟨hθ.2.1, by linarith⟩⟩

/-- `(0, 0)` belongs to `lowFreqDomain`. -/
theorem zero_pair_mem_lowFreqDomain : ((0 : ℝ), (0 : ℝ)) ∈ lowFreqDomain := by
  rw [mem_lowFreqDomain_iff]; have hpi := Real.pi_pos
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `(-π / 2, -π / 2)` belongs to `lowFreqDomain`. -/
theorem neg_half_pi_pair_mem_lowFreqDomain : (-Real.pi / 2, -Real.pi / 2) ∈ lowFreqDomain := by
  rw [mem_lowFreqDomain_iff]; have hpi := Real.pi_pos
  exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩

/-- `lowFreqDomain` is nonempty. -/
theorem lowFreqDomain_nonempty : lowFreqDomain.Nonempty := ⟨(0, 0), zero_pair_mem_lowFreqDomain⟩

/-- `(π, π)` belongs to `highFreqDomain`. -/
theorem pi_pair_mem_highFreqDomain : (Real.pi, Real.pi) ∈ highFreqDomain := by
  rw [mem_highFreqDomain_iff, mem_fullFreqDomain_iff, mem_lowFreqDomain_iff]
  have hpi := Real.pi_pos
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h ↦ by linarith [h.1.2]⟩

/-- `(π / 2, π / 2)` belongs to `highFreqDomain`. -/
theorem half_pi_pair_mem_highFreqDomain : (Real.pi / 2, Real.pi / 2) ∈ highFreqDomain := by
  rw [mem_highFreqDomain_iff, mem_fullFreqDomain_iff, mem_lowFreqDomain_iff]
  have hpi := Real.pi_pos
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h ↦ by linarith [h.1.2]⟩

/-- `(π / 2, 0)` belongs to `highFreqDomain`. -/
theorem half_pi_zero_mem_highFreqDomain : (Real.pi / 2, (0 : ℝ)) ∈ highFreqDomain := by
  rw [mem_highFreqDomain_iff, mem_fullFreqDomain_iff, mem_lowFreqDomain_iff]
  have hpi := Real.pi_pos
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h ↦ by linarith [h.1.2]⟩

/-- `(0, π / 2)` belongs to `highFreqDomain`. -/
theorem zero_half_pi_mem_highFreqDomain : ((0 : ℝ), Real.pi / 2) ∈ highFreqDomain := by
  rw [mem_highFreqDomain_iff, mem_fullFreqDomain_iff, mem_lowFreqDomain_iff]
  have hpi := Real.pi_pos
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun h ↦ by linarith [h.2.2]⟩

/-- `highFreqDomain` is nonempty. -/
theorem highFreqDomain_nonempty : highFreqDomain.Nonempty :=
  ⟨(Real.pi, Real.pi), pi_pair_mem_highFreqDomain⟩

private lemma cos_nonpos_of_pi_div_two_le {t : ℝ} (hlo : Real.pi / 2 ≤ t)
    (hhi : t < 3 * Real.pi / 2) : Real.cos t ≤ 0 := by
  have ht : t = (t - Real.pi / 2) + Real.pi / 2 := by ring
  rw [ht, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t - Real.pi / 2) (by linarith)]

/-- **Exact compact cosine-pair image characterization of `highFreqDomain`**: under
$\boldsymbol{\theta} \mapsto (\cos\theta_1, \cos\theta_2)$, $T^{\mathrm{high}}$ maps onto
$[-1, 1]^2 \cap \{(c_1, c_2) : c_1 \le 0 \lor c_2 \le 0\}$. -/
theorem cosPair_image_highFreqDomain :
    (fun θ : ℝ × ℝ ↦ (Real.cos θ.1, Real.cos θ.2)) '' highFreqDomain =
      {c : ℝ × ℝ | c.1 ∈ Set.Icc (-1) 1 ∧ c.2 ∈ Set.Icc (-1) 1 ∧ (c.1 ≤ 0 ∨ c.2 ≤ 0)} := by
  ext c; constructor
  · rintro ⟨θ, hθ, rfl⟩
    rw [mem_highFreqDomain_iff, mem_fullFreqDomain_iff, mem_lowFreqDomain_iff] at hθ
    refine ⟨⟨Real.neg_one_le_cos θ.1, Real.cos_le_one θ.1⟩,
      ⟨Real.neg_one_le_cos θ.2, Real.cos_le_one θ.2⟩, ?_⟩
    by_cases h1 : θ.1 < Real.pi / 2
    · right
      have h2 : Real.pi / 2 ≤ θ.2 := by
        by_contra hlt; push Not at hlt; exact hθ.2 ⟨⟨hθ.1.1.1, h1⟩, ⟨hθ.1.2.1, hlt⟩⟩
      exact cos_nonpos_of_pi_div_two_le h2 hθ.1.2.2
    · left; exact cos_nonpos_of_pi_div_two_le (le_of_not_gt h1) hθ.1.1.2
  · rintro ⟨⟨hc1_lo, hc1_hi⟩, ⟨hc2_lo, hc2_hi⟩, hsign⟩
    refine ⟨(Real.arccos c.1, Real.arccos c.2), ?_,
      Prod.ext (Real.cos_arccos hc1_lo hc1_hi) (Real.cos_arccos hc2_lo hc2_hi)⟩
    rw [mem_highFreqDomain_iff, mem_fullFreqDomain_iff, mem_lowFreqDomain_iff]
    have hpi := Real.pi_pos
    have ha1_lo := Real.arccos_nonneg c.1; have ha1_hi := Real.arccos_le_pi c.1
    have ha2_lo := Real.arccos_nonneg c.2; have ha2_hi := Real.arccos_le_pi c.2
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun hlow ↦ ?_⟩
    rcases hsign with hc1_np | hc2_np
    · exact not_lt_of_ge (Real.pi_div_two_le_arccos.mpr hc1_np) hlow.1.2
    · exact not_lt_of_ge (Real.pi_div_two_le_arccos.mpr hc2_np) hlow.2.2

/-- Real-valued spectral radius `(spectralRadius ℂ M).toReal` of a complex matrix `M`. -/
noncomputable def matrixSpectralRadius {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) : ℝ := (spectralRadius ℂ M).toReal
/-- Definitional expansion of `matrixSpectralRadius`. -/
theorem matrixSpectralRadius_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    matrixSpectralRadius M = (spectralRadius ℂ M).toReal := by rfl
/-- `matrixSpectralRadius M` is nonnegative. -/
theorem matrixSpectralRadius_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    0 ≤ matrixSpectralRadius M := by exact ENNReal.toReal_nonneg

private lemma exists_mem_spectrum_nnnorm_eq_spectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (M : Matrix ι ι ℂ) :
    ∃ μ₀ ∈ spectrum ℂ M, (‖μ₀‖₊ : ℝ≥0∞) = spectralRadius ℂ M := by
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [degree_eq_natDegree (Matrix.charpoly_monic M).ne_zero, Matrix.charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨μ₁, hμ₁⟩ := (IsAlgClosed.splits M.charpoly).exists_eval_eq_zero hdeg
  exact spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    ⟨μ₁, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ₁⟩

/-- **Attainment of `matrixSpectralRadius` on `spectrum ℂ M`** over any nonempty finite `ι`. -/
theorem exists_mem_spectrum_norm_eq_matrixSpectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (M : Matrix ι ι ℂ) :
    ∃ μ ∈ spectrum ℂ M, ‖μ‖ = matrixSpectralRadius M := by
  obtain ⟨μ₀, hμ₀, heq⟩ := exists_mem_spectrum_nnnorm_eq_spectralRadius M
  exact ⟨μ₀, hμ₀, by rw [matrixSpectralRadius_def, ← heq, ENNReal.coe_toReal, coe_nnNorm]⟩

/-- Every element `μ ∈ spectrum ℂ M` satisfies `‖μ‖ ≤ matrixSpectralRadius M`. -/
theorem norm_le_matrixSpectralRadius_of_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    ‖μ‖ ≤ matrixSpectralRadius M := by
  obtain ⟨v, hv, _⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hne : Nonempty ι := by
    by_contra hE; rw [not_nonempty_iff] at hE; exact hv (Subsingleton.elim v 0)
  obtain ⟨μ₀, _, heq⟩ := exists_mem_spectrum_nnnorm_eq_spectralRadius M
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
  rw [← heq, ENNReal.coe_le_coe] at hle
  have hle' : ‖μ‖ ≤ ‖μ₀‖ := by exact_mod_cast hle
  rwa [matrixSpectralRadius_def, ← heq, ENNReal.coe_toReal, coe_nnNorm]

/-- Every eigenvalue `μ` of `M` (with `v ≠ 0`, `M *ᵥ v = μ • v`) satisfies
`‖μ‖ ≤ matrixSpectralRadius M`. -/
theorem norm_le_matrixSpectralRadius_of_eigenvalue {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0) (hMv : M *ᵥ v = μ • v) :
    ‖μ‖ ≤ matrixSpectralRadius M := by
  classical
  exact norm_le_matrixSpectralRadius_of_mem_spectrum
    (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hMv⟩)

/-- **Maximum-eigenvalue-modulus characterization of `matrixSpectralRadius`** for `[Nonempty ι]`. -/
theorem isGreatest_eigenvalue_norm_matrixSpectralRadius {ι : Type*} [Fintype ι]
    [Nonempty ι] (M : Matrix ι ι ℂ) :
    IsGreatest ((‖·‖) '' {μ : ℂ | ∃ v ≠ 0, M *ᵥ v = μ • v}) (matrixSpectralRadius M) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_matrixSpectralRadius M
    exact ⟨μ, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ, hnorm⟩
  · rintro _ ⟨μ, ⟨v, hv, hMv⟩, rfl⟩
    exact norm_le_matrixSpectralRadius_of_eigenvalue hv hMv

/-- Upper-bound criterion `matrixSpectralRadius M ≤ C ↔ ∀ μ ∈ spectrum ℂ M, ‖μ‖ ≤ C`. -/
theorem matrixSpectralRadius_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℂ) (C : ℝ) :
    matrixSpectralRadius M ≤ C ↔ ∀ μ ∈ spectrum ℂ M, ‖μ‖ ≤ C := by
  refine ⟨fun hC μ hμ ↦ (norm_le_matrixSpectralRadius_of_mem_spectrum hμ).trans hC, fun h ↦ ?_⟩
  obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_matrixSpectralRadius M
  exact hnorm ▸ h μ hμ

/-- Local Fourier analysis (LFA) smoothing factor
$\mu_{\mathrm{loc}}(\boldsymbol{p}) = \sup_{\boldsymbol{\theta} \in T^{\mathrm{high}}}
\rho(\widetilde{\mathcal{S}}(\boldsymbol{p}, \boldsymbol{\theta}))$. -/
noncomputable def lfaSmoothingFactor {P ι : Type*} [Fintype ι]
    (S_sym : P → ℝ × ℝ → Matrix ι ι ℂ) (p : P) : ℝ :=
  sSup ((fun θ ↦ matrixSpectralRadius (S_sym p θ)) '' highFreqDomain)
/-- Definitional expansion of `lfaSmoothingFactor`. -/
theorem lfaSmoothingFactor_def {P ι : Type*} [Fintype ι]
    (S_sym : P → ℝ × ℝ → Matrix ι ι ℂ) (p : P) :
    lfaSmoothingFactor S_sym p =
      sSup ((fun θ ↦ matrixSpectralRadius (S_sym p θ)) '' highFreqDomain) := by rfl

/-- `lfaSmoothingFactor S_sym p = μ` whenever `μ` is the greatest spectral radius on
`highFreqDomain`. -/
theorem lfaSmoothingFactor_eq_of_isGreatest {P ι : Type*} [Fintype ι]
    (S_sym : P → ℝ × ℝ → Matrix ι ι ℂ) (p : P) {μ : ℝ}
    (h : IsGreatest ((fun θ ↦ matrixSpectralRadius (S_sym p θ)) '' highFreqDomain) μ) :
    lfaSmoothingFactor S_sym p = μ := by exact h.csSup_eq

/-- Uniform upper-bound criterion for `lfaSmoothingFactor` over `highFreqDomain`. -/
theorem lfaSmoothingFactor_le_of_forall {P ι : Type*} [Fintype ι]
    (S_sym : P → ℝ × ℝ → Matrix ι ι ℂ) (p : P) {B : ℝ}
    (hB : ∀ θ ∈ highFreqDomain, matrixSpectralRadius (S_sym p θ) ≤ B) :
    lfaSmoothingFactor S_sym p ≤ B := by
  rw [lfaSmoothingFactor_def]
  exact csSup_le (highFreqDomain_nonempty.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact hB θ hθ)

/-- Optimal LFA smoothing factor $\mu_{\mathrm{opt}} = \inf_{\boldsymbol{p} \in \Upsilon}
\mu_{\mathrm{loc}}(\boldsymbol{p})$ over an allowable parameter set `Υ : Set P`. -/
noncomputable def optimalLFASmoothingFactor {P ι : Type*} [Fintype ι]
    (S_sym : P → ℝ × ℝ → Matrix ι ι ℂ) (Υ : Set P) : ℝ :=
  sInf (lfaSmoothingFactor S_sym '' Υ)
/-- Definitional expansion of `optimalLFASmoothingFactor`. -/
theorem optimalLFASmoothingFactor_def {P ι : Type*} [Fintype ι]
    (S_sym : P → ℝ × ℝ → Matrix ι ι ℂ) (Υ : Set P) :
    optimalLFASmoothingFactor S_sym Υ = sInf (lfaSmoothingFactor S_sym '' Υ) := by rfl

/-- `optimalLFASmoothingFactor S_sym Υ = μ` when `μ` is the least smoothing factor on `Υ`. -/
theorem optimalLFASmoothingFactor_eq_of_isLeast {P ι : Type*} [Fintype ι]
    (S_sym : P → ℝ × ℝ → Matrix ι ι ℂ) (Υ : Set P) {μ : ℝ}
    (h : IsLeast (lfaSmoothingFactor S_sym '' Υ) μ) :
    optimalLFASmoothingFactor S_sym Υ = μ := by exact h.csInf_eq

/-- LFA two-grid convergence factor $\sup_{\boldsymbol{\theta} \in \mathrm{dom}}
\rho(\widetilde{E}_h(\boldsymbol{\theta}))$ over a frequency domain `dom : Set (ℝ × ℝ)`. -/
noncomputable def lfaTwoGridFactorOn {ι : Type*} [Fintype ι]
    (E_sym : ℝ × ℝ → Matrix ι ι ℂ) (dom : Set (ℝ × ℝ)) : ℝ :=
  sSup ((fun θ ↦ matrixSpectralRadius (E_sym θ)) '' dom)
/-- Definitional expansion of `lfaTwoGridFactorOn`. -/
theorem lfaTwoGridFactorOn_def {ι : Type*} [Fintype ι]
    (E_sym : ℝ × ℝ → Matrix ι ι ℂ) (dom : Set (ℝ × ℝ)) :
    lfaTwoGridFactorOn E_sym dom =
      sSup ((fun θ ↦ matrixSpectralRadius (E_sym θ)) '' dom) := by rfl

/-- Standard-coarsening LFA two-grid convergence factor
$\rho = \sup_{\boldsymbol{\theta} \in T^{\mathrm{low}}} \rho(\widetilde{E}_h(\boldsymbol{\theta}))$
over `lowFreqDomain`. -/
noncomputable def lfaTwoGridFactor {ι : Type*} [Fintype ι]
    (E_sym : ℝ × ℝ → Matrix ι ι ℂ) : ℝ :=
  lfaTwoGridFactorOn E_sym lowFreqDomain
/-- Definitional expansion of `lfaTwoGridFactor`. -/
theorem lfaTwoGridFactor_def {ι : Type*} [Fintype ι]
    (E_sym : ℝ × ℝ → Matrix ι ι ℂ) :
    lfaTwoGridFactor E_sym = lfaTwoGridFactorOn E_sym lowFreqDomain := by rfl

end FrequencyDomainsAndLFA

/-! ### 4. Concrete $Q_1$ and 5-Point FD Stencils, Finite-Box Bridges, and Closed-Form Symbols -/

section ConcreteStencilsAndSymbols

/-- One-dimensional $Q_1$ stiffness stencil $K_1 = \frac{1}{h}\begin{bmatrix} -1 & 2 & -1
\end{bmatrix}$ supported on `{-1, 0, 1}`. -/
noncomputable def q1StiffnessStencil1D (h : ℝ) : Stencil1D :=
  Finsupp.single (-1) (-1 / h) + Finsupp.single 0 (2 / h) + Finsupp.single 1 (-1 / h)
/-- Definitional expansion of `q1StiffnessStencil1D`. -/
theorem q1StiffnessStencil1D_def (h : ℝ) :
    q1StiffnessStencil1D h =
      Finsupp.single (-1) (-1 / h) + Finsupp.single 0 (2 / h) + Finsupp.single 1 (-1 / h) := by
  rfl
/-- Exact piecewise entry formula for `q1StiffnessStencil1D h`. -/
theorem q1StiffnessStencil1D_apply (h : ℝ) (κ : ℤ) :
    q1StiffnessStencil1D h κ =
      if κ = 0 then 2 / h else if κ = -1 ∨ κ = 1 then -1 / h else 0 := by
  rw [q1StiffnessStencil1D_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> first | omega | ring

/-- One-dimensional $Q_1$ mass stencil $M_1 = \frac{h}{6}\begin{bmatrix} 1 & 4 & 1 \end{bmatrix}$
supported on `{-1, 0, 1}`. -/
noncomputable def q1MassStencil1D (h : ℝ) : Stencil1D :=
  Finsupp.single (-1) (h / 6) + Finsupp.single 0 (4 * h / 6) + Finsupp.single 1 (h / 6)
/-- Definitional expansion of `q1MassStencil1D`. -/
theorem q1MassStencil1D_def (h : ℝ) :
    q1MassStencil1D h =
      Finsupp.single (-1) (h / 6) + Finsupp.single 0 (4 * h / 6) + Finsupp.single 1 (h / 6) := by
  rfl
/-- Exact piecewise entry formula for `q1MassStencil1D h`. -/
theorem q1MassStencil1D_apply (h : ℝ) (κ : ℤ) :
    q1MassStencil1D h κ =
      if κ = 0 then 4 * h / 6 else if κ = -1 ∨ κ = 1 then h / 6 else 0 := by
  rw [q1MassStencil1D_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> first | omega | ring

/-- Two-dimensional bilinear $Q_1$ stiffness stencil $K = K_1 \otimes M_1 + M_1 \otimes K_1$. -/
noncomputable def q1StiffnessStencil2D (h : ℝ) : Stencil2D :=
  tensorStencil (q1StiffnessStencil1D h) (q1MassStencil1D h) +
    tensorStencil (q1MassStencil1D h) (q1StiffnessStencil1D h)
/-- Definitional expansion of `q1StiffnessStencil2D`. -/
theorem q1StiffnessStencil2D_def (h : ℝ) :
    q1StiffnessStencil2D h =
      tensorStencil (q1StiffnessStencil1D h) (q1MassStencil1D h) +
        tensorStencil (q1MassStencil1D h) (q1StiffnessStencil1D h) := by rfl

/-- Two-dimensional bilinear $Q_1$ mass stencil $M = M_1 \otimes M_1$. -/
noncomputable def q1MassStencil2D (h : ℝ) : Stencil2D :=
  tensorStencil (q1MassStencil1D h) (q1MassStencil1D h)
/-- Definitional expansion of `q1MassStencil2D`. -/
theorem q1MassStencil2D_def (h : ℝ) :
    q1MassStencil2D h = tensorStencil (q1MassStencil1D h) (q1MassStencil1D h) := by rfl

/-- Standard five-point finite-difference Laplacian stencil $A_{fd} = -\Delta_h$ with `4 / h ^ 2`
at `(0, 0)` and `-1 / h ^ 2` at `(±1, 0)` and `(0, ±1)`. -/
noncomputable def fdLaplacianStencil2D (h : ℝ) : Stencil2D :=
  Finsupp.single (0, 0) (4 / h ^ 2) + Finsupp.single (1, 0) (-1 / h ^ 2) +
    Finsupp.single (-1, 0) (-1 / h ^ 2) + Finsupp.single (0, 1) (-1 / h ^ 2) +
    Finsupp.single (0, -1) (-1 / h ^ 2)
/-- Definitional expansion of `fdLaplacianStencil2D`. -/
theorem fdLaplacianStencil2D_def (h : ℝ) :
    fdLaplacianStencil2D h =
      Finsupp.single (0, 0) (4 / h ^ 2) + Finsupp.single (1, 0) (-1 / h ^ 2) +
        Finsupp.single (-1, 0) (-1 / h ^ 2) + Finsupp.single (0, 1) (-1 / h ^ 2) +
        Finsupp.single (0, -1) (-1 / h ^ 2) := by rfl
/-- Exact 5-point entry formula for `fdLaplacianStencil2D h`. -/
theorem fdLaplacianStencil2D_apply (h : ℝ) (κ : ℤ × ℤ) :
    fdLaplacianStencil2D h κ =
      if κ = (0, 0) then 4 / h ^ 2
      else if κ = (1, 0) ∨ κ = (-1, 0) ∨ κ = (0, 1) ∨ κ = (0, -1) then -1 / h ^ 2
      else 0 := by
  rcases κ with ⟨a, b⟩; rw [fdLaplacianStencil2D_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq]
  split_ifs <;> first | omega | ring

@[simp, grind =] theorem q1MassStencil2D_zero_zero (h : ℝ) :
    q1MassStencil2D h (0, 0) = 4 * h ^ 2 / 9 := by
  rw [q1MassStencil2D_def, tensorStencil_apply, q1MassStencil1D_apply]; simp; ring

/-- Diagonal-part stencil of the 2D $Q_1$ mass operator $\mathrm{diag}(M)$, supported at `(0, 0)`
with entry `q1MassStencil2D h (0, 0) = 4 * h ^ 2 / 9`. -/
noncomputable def diagMassStencil2D (h : ℝ) : Stencil2D :=
  Finsupp.single (0, 0) (q1MassStencil2D h (0, 0))
/-- Definitional expansion of `diagMassStencil2D`. -/
theorem diagMassStencil2D_def (h : ℝ) :
    diagMassStencil2D h = Finsupp.single (0, 0) (q1MassStencil2D h (0, 0)) := by rfl
/-- Explicit single-offset formula `diagMassStencil2D h = Finsupp.single (0, 0) (4 * h ^ 2 / 9)`. -/
theorem diagMassStencil2D_eq_single (h : ℝ) :
    diagMassStencil2D h = Finsupp.single (0, 0) (4 * h ^ 2 / 9) := by
  rw [diagMassStencil2D_def, q1MassStencil2D_zero_zero]

/-- **Exact 9-point stencil entry formula for `q1MassStencil2D`**: `4 * h ^ 2 / 9` at `(0, 0)`,
`h ^ 2 / 9` at `(±1, 0), (0, ±1)`, `h ^ 2 / 36` at `(±1, ±1)`, and `0` elsewhere. -/
theorem q1MassStencil2D_apply_ninePoint (h : ℝ) (κ : ℤ × ℤ) :
    q1MassStencil2D h κ =
      if κ = (0, 0) then 4 * h ^ 2 / 9
      else if (κ.1 = 0 ∧ (κ.2 = -1 ∨ κ.2 = 1)) ∨
          ((κ.1 = -1 ∨ κ.1 = 1) ∧ κ.2 = 0) then h ^ 2 / 9
      else if (κ.1 = -1 ∨ κ.1 = 1) ∧ (κ.2 = -1 ∨ κ.2 = 1) then h ^ 2 / 36
      else 0 := by
  rcases κ with ⟨a, b⟩
  rw [q1MassStencil2D_def, tensorStencil_apply, q1MassStencil1D_apply, q1MassStencil1D_apply]
  simp only [Prod.mk.injEq]; split_ifs <;> first | omega | ring

/-- **Exact 9-point stencil entry formula for `q1StiffnessStencil2D`** (for `h ≠ 0`): `8 / 3` at
`(0, 0)`, `-1 / 3` at `(±1, 0), (0, ±1), (±1, ±1)`, and `0` elsewhere. -/
theorem q1StiffnessStencil2D_apply_ninePoint {h : ℝ} (hh : h ≠ 0) (κ : ℤ × ℤ) :
    q1StiffnessStencil2D h κ =
      if κ = (0, 0) then 8 / 3
      else if (κ.1 = -1 ∨ κ.1 = 0 ∨ κ.1 = 1) ∧ (κ.2 = -1 ∨ κ.2 = 0 ∨ κ.2 = 1) then -1 / 3
      else 0 := by
  rcases κ with ⟨a, b⟩
  rw [q1StiffnessStencil2D_def, Finsupp.add_apply, tensorStencil_apply, tensorStencil_apply,
    q1StiffnessStencil1D_apply, q1MassStencil1D_apply, q1MassStencil1D_apply,
    q1StiffnessStencil1D_apply]
  simp only [Prod.mk.injEq]; split_ifs <;> first | omega | (field_simp [hh]; ring)

/-- Finite-grid 1D bridge: `Matrix.p1Mass1D m h` coincides entrywise with `q1MassStencil1D h`. -/
theorem p1Mass1D_eq_q1MassStencil1D (m : ℕ) (h : ℝ) (i j : Fin m) :
    Matrix.p1Mass1D m h i j = q1MassStencil1D h ((j.1 : ℤ) - (i.1 : ℤ)) := by
  rw [Matrix.p1Mass1D_apply, Matrix.massTridiag_apply, q1MassStencil1D_apply]
  split_ifs <;> first | omega | ring

/-- Finite-grid 1D bridge: `Matrix.p1Stiffness1D m h` coincides entrywise with
`q1StiffnessStencil1D h`. -/
theorem p1Stiffness1D_eq_q1StiffnessStencil1D (m : ℕ) (h : ℝ) (i j : Fin m) :
    Matrix.p1Stiffness1D m h i j = q1StiffnessStencil1D h ((j.1 : ℤ) - (i.1 : ℤ)) := by
  rw [Matrix.p1Stiffness1D_apply, Matrix.poissonTridiag_apply, q1StiffnessStencil1D_apply]
  split_ifs <;> first | omega | ring

/-- **Finite-box 2D mass bridge**: `Matrix.q1Mass2D m h` is the restriction of `q1MassStencil2D h`
to `(Fin m × Fin m)²`. -/
theorem q1Mass2D_eq_q1MassStencil2D (m : ℕ) (h : ℝ) (i j : Fin m × Fin m) :
    Matrix.q1Mass2D m h i j =
      q1MassStencil2D h ((j.1.1 : ℤ) - (i.1.1 : ℤ), (j.2.1 : ℤ) - (i.2.1 : ℤ)) := by
  rw [Matrix.q1Mass2D_apply, q1MassStencil2D_def, tensorStencil_apply,
    p1Mass1D_eq_q1MassStencil1D, p1Mass1D_eq_q1MassStencil1D]

/-- **Finite-box 2D stiffness bridge**: `Matrix.q1Stiffness2D m h` is the restriction of
`q1StiffnessStencil2D h` to `(Fin m × Fin m)²`. -/
theorem q1Stiffness2D_eq_q1StiffnessStencil2D (m : ℕ) (h : ℝ) (i j : Fin m × Fin m) :
    Matrix.q1Stiffness2D m h i j =
      q1StiffnessStencil2D h ((j.1.1 : ℤ) - (i.1.1 : ℤ), (j.2.1 : ℤ) - (i.2.1 : ℤ)) := by
  rw [Matrix.q1Stiffness2D_apply, q1StiffnessStencil2D_def, Finsupp.add_apply,
    tensorStencil_apply, tensorStencil_apply, p1Stiffness1D_eq_q1StiffnessStencil1D,
    p1Mass1D_eq_q1MassStencil1D, p1Mass1D_eq_q1MassStencil1D,
    p1Stiffness1D_eq_q1StiffnessStencil1D]

/-- **Finite-box 2D 5-point Laplacian bridge**: `Matrix.laplacian2D m h` is the restriction of
`fdLaplacianStencil2D h` to `(Fin m × Fin m)²`. -/
theorem laplacian2D_eq_fdLaplacianStencil2D (m : ℕ) (h : ℝ) (i j : Fin m × Fin m) :
    Matrix.laplacian2D m h i j =
      fdLaplacianStencil2D h ((j.1.1 : ℤ) - (i.1.1 : ℤ), (j.2.1 : ℤ) - (i.2.1 : ℤ)) := by
  rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩
  rw [Matrix.laplacian2D_apply, Matrix.poissonTridiag_apply, Matrix.poissonTridiag_apply,
    fdLaplacianStencil2D_apply]
  have hone : ∀ a b : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) a b = if a.1 = b.1 then 1 else 0 :=
    fun a b ↦ by
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab, show a.1 ≠ b.1 from fun e ↦ hab (Fin.ext e)]
  rw [hone i₁ j₁, hone i₂ j₂]; simp only [Prod.mk.injEq]
  split_ifs <;> first | omega | ring

/-- Finite-box diagonal-mass bridge: `(Matrix.q1Mass2D m h).diagPart` is the restriction of
`diagMassStencil2D h` to `(Fin m × Fin m)²`. -/
theorem diagPart_q1Mass2D_eq_diagMassStencil2D (m : ℕ) (h : ℝ) (i j : Fin m × Fin m) :
    (Matrix.q1Mass2D m h).diagPart i j =
      diagMassStencil2D h ((j.1.1 : ℤ) - (i.1.1 : ℤ), (j.2.1 : ℤ) - (i.2.1 : ℤ)) := by
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagPart_apply_eq, q1Mass2D_eq_q1MassStencil2D, sub_self, sub_self,
      diagMassStencil2D_def, Finsupp.single_eq_same]
  · rw [Matrix.diagPart_apply_ne _ hij, diagMassStencil2D_def, Finsupp.single_apply]
    have hne : (0, 0) ≠ ((j.1.1 : ℤ) - (i.1.1 : ℤ), (j.2.1 : ℤ) - (i.2.1 : ℤ)) := fun heq ↦ by
      simp only [Prod.mk.injEq] at heq
      exact hij (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    simp [hne]

/-- Closed-form real 1D $Q_1$ stiffness symbol
$\widetilde{K}_1(\theta) = \frac{2}{h}(1 - \cos\theta)$. -/
noncomputable def q1StiffnessSymbol1D (h θ : ℝ) : ℝ := (2 / h) * (1 - Real.cos θ)
/-- Definitional expansion of `q1StiffnessSymbol1D`. -/
theorem q1StiffnessSymbol1D_def (h θ : ℝ) :
    q1StiffnessSymbol1D h θ = (2 / h) * (1 - Real.cos θ) := by rfl

/-- **Exact 1D $Q_1$ stiffness symbol formula**:
`stencilSymbol1D (q1StiffnessStencil1D h) θ = q1StiffnessSymbol1D h θ`. -/
theorem stencilSymbol1D_q1StiffnessStencil1D (h θ : ℝ) :
    stencilSymbol1D (q1StiffnessStencil1D h) θ = (q1StiffnessSymbol1D h θ : ℂ) := by
  rw [q1StiffnessStencil1D_def, stencilSymbol1D_add, stencilSymbol1D_add, stencilSymbol1D_single,
    stencilSymbol1D_single, stencilSymbol1D_single, fourierMode1D_zero_right,
    q1StiffnessSymbol1D_def]
  have hpair := fourierMode1D_one_add_neg_one θ
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination ((-1 : ℂ) / (h : ℂ)) * hpair

/-- Closed-form real 1D $Q_1$ mass symbol
$\widetilde{M}_1(\theta) = \frac{h}{3}(2 + \cos\theta)$. -/
noncomputable def q1MassSymbol1D (h θ : ℝ) : ℝ := (h / 3) * (2 + Real.cos θ)
/-- Definitional expansion of `q1MassSymbol1D`. -/
theorem q1MassSymbol1D_def (h θ : ℝ) :
    q1MassSymbol1D h θ = (h / 3) * (2 + Real.cos θ) := by rfl

/-- **Exact 1D $Q_1$ mass symbol formula**:
`stencilSymbol1D (q1MassStencil1D h) θ = q1MassSymbol1D h θ`. -/
theorem stencilSymbol1D_q1MassStencil1D (h θ : ℝ) :
    stencilSymbol1D (q1MassStencil1D h) θ = (q1MassSymbol1D h θ : ℂ) := by
  rw [q1MassStencil1D_def, stencilSymbol1D_add, stencilSymbol1D_add, stencilSymbol1D_single,
    stencilSymbol1D_single, stencilSymbol1D_single, fourierMode1D_zero_right, q1MassSymbol1D_def]
  have hpair := fourierMode1D_one_add_neg_one θ
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  linear_combination ((h : ℂ) / 6) * hpair

/-- Closed-form real 2D $Q_1$ stiffness symbol
$\widetilde{K}(\theta_1, \theta_2) = \frac{2}{3}(4 - \cos\theta_1 - \cos\theta_2 -
2\cos\theta_1\cos\theta_2)$. -/
noncomputable def q1StiffnessSymbol2D (θ : ℝ × ℝ) : ℝ :=
  (2 / 3) * (4 - Real.cos θ.1 - Real.cos θ.2 - 2 * Real.cos θ.1 * Real.cos θ.2)
/-- Definitional expansion of `q1StiffnessSymbol2D`. -/
theorem q1StiffnessSymbol2D_def (θ : ℝ × ℝ) :
    q1StiffnessSymbol2D θ =
      (2 / 3) * (4 - Real.cos θ.1 - Real.cos θ.2 - 2 * Real.cos θ.1 * Real.cos θ.2) := by rfl

/-- Sum-of-products 1D decomposition of `q1StiffnessSymbol2D` for `h ≠ 0`. -/
theorem q1StiffnessSymbol1D_mul_q1MassSymbol1D_add {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) :
    q1StiffnessSymbol1D h θ.2 * q1MassSymbol1D h θ.1 +
      q1MassSymbol1D h θ.2 * q1StiffnessSymbol1D h θ.1 = q1StiffnessSymbol2D θ := by
  rw [q1StiffnessSymbol1D_def, q1MassSymbol1D_def, q1MassSymbol1D_def, q1StiffnessSymbol1D_def,
    q1StiffnessSymbol2D_def]
  field_simp [hh]; ring

/-- **Exact 2D $Q_1$ stiffness symbol formula** for `h ≠ 0`:
`stencilSymbol2D (q1StiffnessStencil2D h) θ = q1StiffnessSymbol2D θ`. -/
theorem stencilSymbol2D_q1StiffnessStencil2D {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) :
    stencilSymbol2D (q1StiffnessStencil2D h) θ = (q1StiffnessSymbol2D θ : ℂ) := by
  rw [q1StiffnessStencil2D_def, stencilSymbol2D_add, stencilSymbol2D_tensorStencil_comm,
    stencilSymbol2D_tensorStencil_comm, stencilSymbol1D_q1StiffnessStencil1D,
    stencilSymbol1D_q1MassStencil1D, stencilSymbol1D_q1MassStencil1D,
    stencilSymbol1D_q1StiffnessStencil1D, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add]
  congr 1; linarith [q1StiffnessSymbol1D_mul_q1MassSymbol1D_add hh θ]

/-- Nonnegativity of `q1StiffnessSymbol2D θ` for all frequencies `θ : ℝ × ℝ`. -/
theorem q1StiffnessSymbol2D_nonneg (θ : ℝ × ℝ) : 0 ≤ q1StiffnessSymbol2D θ := by
  have heq : q1StiffnessSymbol2D θ =
      (2 / 3) * ((1 - Real.cos θ.1) * (2 + Real.cos θ.2) +
        (2 + Real.cos θ.1) * (1 - Real.cos θ.2)) := by rw [q1StiffnessSymbol2D_def]; ring
  rw [heq]
  nlinarith [Real.cos_le_one θ.1, Real.neg_one_le_cos θ.1, Real.cos_le_one θ.2,
    Real.neg_one_le_cos θ.2]

/-- Characterization `q1StiffnessSymbol2D θ = 0 ↔ Real.cos θ.1 = 1 ∧ Real.cos θ.2 = 1`. -/
theorem q1StiffnessSymbol2D_eq_zero_iff (θ : ℝ × ℝ) :
    q1StiffnessSymbol2D θ = 0 ↔ Real.cos θ.1 = 1 ∧ Real.cos θ.2 = 1 := by
  have heq : q1StiffnessSymbol2D θ =
      (2 / 3) * ((1 - Real.cos θ.1) * (2 + Real.cos θ.2) +
        (2 + Real.cos θ.1) * (1 - Real.cos θ.2)) := by rw [q1StiffnessSymbol2D_def]; ring
  rw [heq]
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; norm_num⟩
  have hc1_hi := Real.cos_le_one θ.1; have hc1_lo := Real.neg_one_le_cos θ.1
  have hc2_hi := Real.cos_le_one θ.2; have hc2_lo := Real.neg_one_le_cos θ.2
  have ht1 : 0 ≤ (1 - Real.cos θ.1) * (2 + Real.cos θ.2) := by nlinarith
  have ht2 : 0 ≤ (2 + Real.cos θ.1) * (1 - Real.cos θ.2) := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Strict positivity of `q1StiffnessSymbol2D θ` on `highFreqDomain`. -/
theorem q1StiffnessSymbol2D_pos_of_mem_highFreqDomain {θ : ℝ × ℝ} (hθ : θ ∈ highFreqDomain) :
    0 < q1StiffnessSymbol2D θ := by
  refine lt_of_le_of_ne (q1StiffnessSymbol2D_nonneg θ) fun h0 ↦ ?_
  obtain ⟨hc1, hc2⟩ := (q1StiffnessSymbol2D_eq_zero_iff θ).mp h0.symm
  have himg : (Real.cos θ.1, Real.cos θ.2) ∈
      (fun p : ℝ × ℝ ↦ (Real.cos p.1, Real.cos p.2)) '' highFreqDomain := ⟨θ, hθ, rfl⟩
  rw [cosPair_image_highFreqDomain] at himg
  rcases himg.2.2 with hle1 | hle2 <;> linarith

/-- Closed-form real 2D $Q_1$ mass symbol
$\widetilde{M}(\theta_1, \theta_2) = \frac{h^2}{9}(4 + 2\cos\theta_1 + 2\cos\theta_2 +
\cos\theta_1\cos\theta_2)$. -/
noncomputable def q1MassSymbol2D (h : ℝ) (θ : ℝ × ℝ) : ℝ :=
  (h ^ 2 / 9) * (4 + 2 * Real.cos θ.1 + 2 * Real.cos θ.2 + Real.cos θ.1 * Real.cos θ.2)
/-- Definitional expansion of `q1MassSymbol2D`. -/
theorem q1MassSymbol2D_def (h : ℝ) (θ : ℝ × ℝ) :
    q1MassSymbol2D h θ =
      (h ^ 2 / 9) * (4 + 2 * Real.cos θ.1 + 2 * Real.cos θ.2 + Real.cos θ.1 * Real.cos θ.2) := by
  rfl

/-- Factored form `(h ^ 2 / 9) * (2 + Real.cos θ.1) * (2 + Real.cos θ.2)` of `q1MassSymbol2D`. -/
theorem q1MassSymbol2D_eq_factored (h : ℝ) (θ : ℝ × ℝ) :
    q1MassSymbol2D h θ = (h ^ 2 / 9) * (2 + Real.cos θ.1) * (2 + Real.cos θ.2) := by
  rw [q1MassSymbol2D_def]; ring

/-- Product of 1D mass symbols:
`q1MassSymbol2D h θ = q1MassSymbol1D h θ.2 * q1MassSymbol1D h θ.1`. -/
theorem q1MassSymbol2D_eq_mul_q1MassSymbol1D (h : ℝ) (θ : ℝ × ℝ) :
    q1MassSymbol2D h θ = q1MassSymbol1D h θ.2 * q1MassSymbol1D h θ.1 := by
  rw [q1MassSymbol2D_def, q1MassSymbol1D_def, q1MassSymbol1D_def]; ring

/-- **Exact 2D $Q_1$ mass symbol formula**:
`stencilSymbol2D (q1MassStencil2D h) θ = q1MassSymbol2D h θ`. -/
theorem stencilSymbol2D_q1MassStencil2D (h : ℝ) (θ : ℝ × ℝ) :
    stencilSymbol2D (q1MassStencil2D h) θ = (q1MassSymbol2D h θ : ℂ) := by
  rw [q1MassStencil2D_def, stencilSymbol2D_tensorStencil_comm, stencilSymbol1D_q1MassStencil1D,
    stencilSymbol1D_q1MassStencil1D, ← Complex.ofReal_mul, q1MassSymbol2D_eq_mul_q1MassSymbol1D]

/-- **Universal strict positivity of `q1MassSymbol2D`** for `h ≠ 0` and all `θ : ℝ × ℝ`. -/
theorem q1MassSymbol2D_pos {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) : 0 < q1MassSymbol2D h θ := by
  rw [q1MassSymbol2D_eq_factored]
  have hsq : 0 < h ^ 2 / 9 := by positivity
  have hc1 : 0 < 2 + Real.cos θ.1 := by linarith [Real.neg_one_le_cos θ.1]
  have hc2 : 0 < 2 + Real.cos θ.2 := by linarith [Real.neg_one_le_cos θ.2]
  positivity

/-- Closed-form real symbol $\widetilde{A}_{fd}(\theta_1, \theta_2) =
\frac{4 - 2\cos\theta_1 - 2\cos\theta_2}{h^2}$ of the 5-point finite-difference Laplacian. -/
noncomputable def fdLaplacianSymbol2D (h : ℝ) (θ : ℝ × ℝ) : ℝ :=
  (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2) / h ^ 2
/-- Definitional expansion of `fdLaplacianSymbol2D`. -/
theorem fdLaplacianSymbol2D_def (h : ℝ) (θ : ℝ × ℝ) :
    fdLaplacianSymbol2D h θ = (4 - 2 * Real.cos θ.1 - 2 * Real.cos θ.2) / h ^ 2 := by rfl

/-- **Exact 5-point FD Laplacian symbol formula**:
`stencilSymbol2D (fdLaplacianStencil2D h) θ = fdLaplacianSymbol2D h θ`. -/
theorem stencilSymbol2D_fdLaplacianStencil2D (h : ℝ) (θ : ℝ × ℝ) :
    stencilSymbol2D (fdLaplacianStencil2D h) θ = (fdLaplacianSymbol2D h θ : ℂ) := by
  rw [fdLaplacianStencil2D_def, stencilSymbol2D_add, stencilSymbol2D_add, stencilSymbol2D_add,
    stencilSymbol2D_add, stencilSymbol2D_single, stencilSymbol2D_single, stencilSymbol2D_single,
    stencilSymbol2D_single, stencilSymbol2D_single]
  simp only [fourierMode2D_eq_mul, fourierMode1D_zero_right, mul_one, one_mul]
  have hp1 := fourierMode1D_one_add_neg_one θ.1
  have hp2 := fourierMode1D_one_add_neg_one θ.2
  rw [fdLaplacianSymbol2D_def]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination ((-1 : ℂ) / (h : ℂ) ^ 2) * hp1 + ((-1 : ℂ) / (h : ℂ) ^ 2) * hp2

/-- Nonnegativity of `fdLaplacianSymbol2D h θ` for all `h` and `θ`. -/
theorem fdLaplacianSymbol2D_nonneg (h : ℝ) (θ : ℝ × ℝ) : 0 ≤ fdLaplacianSymbol2D h θ := by
  rw [fdLaplacianSymbol2D_def]
  exact div_nonneg (by linarith [Real.cos_le_one θ.1, Real.cos_le_one θ.2]) (sq_nonneg h)

/-- Characterization `fdLaplacianSymbol2D h θ = 0 ↔ Real.cos θ.1 = 1 ∧ Real.cos θ.2 = 1` for
`h ≠ 0`. -/
theorem fdLaplacianSymbol2D_eq_zero_iff {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) :
    fdLaplacianSymbol2D h θ = 0 ↔ Real.cos θ.1 = 1 ∧ Real.cos θ.2 = 1 := by
  rw [fdLaplacianSymbol2D_def, div_eq_zero_iff, sq_eq_zero_iff]
  have hc1 := Real.cos_le_one θ.1; have hc2 := Real.cos_le_one θ.2
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ Or.inl (by linarith)⟩
  rcases h with hnum | hh0
  · exact ⟨by linarith, by linarith⟩
  · exact absurd hh0 hh

/-- **Strict positivity of `fdLaplacianSymbol2D` on `highFreqDomain`** for `h ≠ 0`. -/
theorem fdLaplacianSymbol2D_pos_of_mem_highFreqDomain {h : ℝ} (hh : h ≠ 0) {θ : ℝ × ℝ}
    (hθ : θ ∈ highFreqDomain) : 0 < fdLaplacianSymbol2D h θ := by
  refine lt_of_le_of_ne (fdLaplacianSymbol2D_nonneg h θ) fun h0 ↦ ?_
  obtain ⟨hc1, hc2⟩ := (fdLaplacianSymbol2D_eq_zero_iff hh θ).mp h0.symm
  have himg : (Real.cos θ.1, Real.cos θ.2) ∈
      (fun p : ℝ × ℝ ↦ (Real.cos p.1, Real.cos p.2)) '' highFreqDomain := ⟨θ, hθ, rfl⟩
  rw [cosPair_image_highFreqDomain] at himg
  rcases himg.2.2 with hle1 | hle2 <;> linarith

/-- Constant real symbol $a_D = 4 h^2 / 9$ of the diagonal mass operator $\mathrm{diag}(M)$. -/
noncomputable def diagMassSymbol2D (h : ℝ) : ℝ := 4 * h ^ 2 / 9
/-- Definitional expansion of `diagMassSymbol2D`. -/
theorem diagMassSymbol2D_def (h : ℝ) : diagMassSymbol2D h = 4 * h ^ 2 / 9 := by rfl

/-- **Exact diagonal-mass symbol formula**:
`stencilSymbol2D (diagMassStencil2D h) θ = diagMassSymbol2D h`. -/
theorem stencilSymbol2D_diagMassStencil2D (h : ℝ) (θ : ℝ × ℝ) :
    stencilSymbol2D (diagMassStencil2D h) θ = (diagMassSymbol2D h : ℂ) := by
  rw [diagMassStencil2D_eq_single, stencilSymbol2D_single,
    show ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) from rfl, fourierMode2D_zero_right, mul_one,
    diagMassSymbol2D_def]

/-- Strict positivity of `diagMassSymbol2D h` for `h ≠ 0`. -/
theorem diagMassSymbol2D_pos {h : ℝ} (hh : h ≠ 0) : 0 < diagMassSymbol2D h := by
  rw [diagMassSymbol2D_def]; positivity

/-- Mesh-independent ratio $a / a_D = \frac{1}{4}(4 + 2\cos\theta_1 + 2\cos\theta_2 +
\cos\theta_1\cos\theta_2)$ for `h ≠ 0`. -/
theorem q1MassSymbol2D_div_diagMassSymbol2D {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) :
    q1MassSymbol2D h θ / diagMassSymbol2D h =
      (1 / 4) * (4 + 2 * Real.cos θ.1 + 2 * Real.cos θ.2 + Real.cos θ.1 * Real.cos θ.2) := by
  rw [q1MassSymbol2D_def, diagMassSymbol2D_def]; field_simp [hh]

/-- Reciprocal 5-point Laplacian symbol $\hat{a} = (\widetilde{A}_{fd})^{-1}$. -/
noncomputable def fdLaplacianInvSymbol2D (h : ℝ) (θ : ℝ × ℝ) : ℝ := (fdLaplacianSymbol2D h θ)⁻¹
/-- Definitional expansion of `fdLaplacianInvSymbol2D`. -/
theorem fdLaplacianInvSymbol2D_def (h : ℝ) (θ : ℝ × ℝ) :
    fdLaplacianInvSymbol2D h θ = (fdLaplacianSymbol2D h θ)⁻¹ := by rfl

/-- Strict positivity of `fdLaplacianInvSymbol2D` on `highFreqDomain` for `h ≠ 0`. -/
theorem fdLaplacianInvSymbol2D_pos_of_mem_highFreqDomain {h : ℝ} (hh : h ≠ 0) {θ : ℝ × ℝ}
    (hθ : θ ∈ highFreqDomain) : 0 < fdLaplacianInvSymbol2D h θ :=
  inv_pos.mpr (fdLaplacianSymbol2D_pos_of_mem_highFreqDomain hh hθ)

/-- Commutativity $\widetilde{A}_{fd} \widetilde{M} = \widetilde{M} \widetilde{A}_{fd}$. -/
theorem fdLaplacianSymbol2D_mul_q1MassSymbol2D_comm (h : ℝ) (θ : ℝ × ℝ) :
    fdLaplacianSymbol2D h θ * q1MassSymbol2D h θ =
      q1MassSymbol2D h θ * fdLaplacianSymbol2D h θ := by exact mul_comm _ _

/-- Quotient representation $\widetilde{M} \widetilde{A}_{fd} = a / \hat{a}$. -/
theorem q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq_div_invSymbol (h : ℝ) (θ : ℝ × ℝ) :
    q1MassSymbol2D h θ * fdLaplacianSymbol2D h θ =
      q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ := by
  rw [fdLaplacianInvSymbol2D_def, div_inv_eq_mul]

/-- Quotient representation $\widetilde{A}_{fd} \widetilde{M} = a / \hat{a}$. -/
theorem fdLaplacianSymbol2D_mul_q1MassSymbol2D_eq_div_invSymbol (h : ℝ) (θ : ℝ × ℝ) :
    fdLaplacianSymbol2D h θ * q1MassSymbol2D h θ =
      q1MassSymbol2D h θ / fdLaplacianInvSymbol2D h θ := by
  rw [fdLaplacianSymbol2D_mul_q1MassSymbol2D_comm,
    q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq_div_invSymbol]

/-- **Mesh-independent closed-form product symbol identity**: for `h ≠ 0`,
$\widetilde{M}\widetilde{A}_{fd} = \frac{2}{9}(2 + \cos\theta_1)(2 + \cos\theta_2)
(2 - \cos\theta_1 - \cos\theta_2)$. -/
theorem q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) :
    q1MassSymbol2D h θ * fdLaplacianSymbol2D h θ =
      (2 / 9) * (2 + Real.cos θ.1) * (2 + Real.cos θ.2) *
        (2 - Real.cos θ.1 - Real.cos θ.2) := by
  rw [q1MassSymbol2D_eq_factored, fdLaplacianSymbol2D_def]; field_simp [hh]; ring

/-- Toeplitz convolution symbol identity for $A_{fd} M$ when `h ≠ 0`. -/
theorem stencilSymbol2D_conv_fdLaplacian_q1Mass {h : ℝ} (hh : h ≠ 0) (θ : ℝ × ℝ) :
    stencilSymbol2D (convStencil2D (fdLaplacianStencil2D h) (q1MassStencil2D h)) θ =
      (((2 / 9) * (2 + Real.cos θ.1) * (2 + Real.cos θ.2) *
        (2 - Real.cos θ.1 - Real.cos θ.2) : ℝ) : ℂ) := by
  rw [stencilSymbol2D_convStencil2D, stencilSymbol2D_fdLaplacianStencil2D,
    stencilSymbol2D_q1MassStencil2D, ← Complex.ofReal_mul,
    fdLaplacianSymbol2D_mul_q1MassSymbol2D_comm, q1MassSymbol2D_mul_fdLaplacianSymbol2D_eq hh]

/-- Discrete Dirichlet sine-mode frequency pair
$\boldsymbol{\theta}_k = \left(\frac{\pi(k_1 + 1)}{m + 1}, \frac{\pi(k_2 + 1)}{m + 1}\right)$ for
`k : Fin m × Fin m`. -/
noncomputable def dirichletFreq2D (m : ℕ) (k : Fin m × Fin m) : ℝ × ℝ :=
  (Real.pi * ((k.1.1 : ℝ) + 1) / ((m : ℝ) + 1), Real.pi * ((k.2.1 : ℝ) + 1) / ((m : ℝ) + 1))

/-- **Spectral finite-box bridge for `Matrix.q1Mass2D`**: Dirichlet DST-I eigenvalues of
`Matrix.q1Mass2D m h` equal `q1MassSymbol2D h (dirichletFreq2D m k)`. -/
theorem q1Mass2DEigenvalue_eq_q1MassSymbol2D (m : ℕ) (h : ℝ) (k : Fin m × Fin m) :
    Matrix.q1Mass2DEigenvalue m h k = q1MassSymbol2D h (dirichletFreq2D m k) := by
  rw [Matrix.q1Mass2DEigenvalue_apply, Matrix.massTridiagEigenvalue_apply,
    Matrix.massTridiagEigenvalue_apply, q1MassSymbol2D_eq_factored, dirichletFreq2D]; ring

/-- **Spectral finite-box bridge for `Matrix.q1Stiffness2D`**: for `h ≠ 0`, Dirichlet DST-I
eigenvalues of `Matrix.q1Stiffness2D m h` equal `q1StiffnessSymbol2D (dirichletFreq2D m k)`. -/
theorem q1Stiffness2DEigenvalue_eq_q1StiffnessSymbol2D (m : ℕ) {h : ℝ} (hh : h ≠ 0)
    (k : Fin m × Fin m) :
    Matrix.q1Stiffness2DEigenvalue m h k = q1StiffnessSymbol2D (dirichletFreq2D m k) := by
  rw [Matrix.q1Stiffness2DEigenvalue_eq_of_ne_zero m hh k, Matrix.poissonTridiagEigenvalue_apply,
    Matrix.poissonTridiagEigenvalue_apply, Matrix.massTridiagEigenvalue_apply,
    Matrix.massTridiagEigenvalue_apply, q1StiffnessSymbol2D_def, dirichletFreq2D]; ring

/-- **Spectral finite-box bridge for `Matrix.laplacian2D`**: Dirichlet DST-I eigenvalues of
`Matrix.laplacian2D m h` equal `fdLaplacianSymbol2D h (dirichletFreq2D m k)`. -/
theorem laplacian2DEigenvalue_eq_fdLaplacianSymbol2D (m : ℕ) (h : ℝ) (k : Fin m × Fin m) :
    Matrix.laplacian2DEigenvalue m h k = fdLaplacianSymbol2D h (dirichletFreq2D m k) := by
  rw [Matrix.laplacian2DEigenvalue_apply, Matrix.poissonTridiagEigenvalue_apply,
    Matrix.poissonTridiagEigenvalue_apply, fdLaplacianSymbol2D_def, dirichletFreq2D]; ring

end ConcreteStencilsAndSymbols

end Papers.arxiv_2111_15088
