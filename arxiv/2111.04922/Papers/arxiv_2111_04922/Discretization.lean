module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, "Novel mass-based multigrid
   relaxation schemes for the Stokes equations", arXiv:2111.04922 (arXiv:2111.04922v1),
   https://arxiv.org/abs/2111.04922. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Staggered MAC Discretization and Block-Structured Relaxation Schemes for the Stokes Equations

This file formalizes the continuous two-dimensional Stokes system, the marker-and-cell (MAC)
staggered finite-difference discretization, the bilinear finite-element mass stencil derivation,
the algebraic block saddle-point relaxation preconditioners (distributive, Braess-Sarazin, and
$\sigma$-Uzawa), and a concrete finite periodic $N \times N$ MAC grid realization from
`arXiv:2111.04922v1`.

## Main declarations

- `Papers.arxiv_2111_04922.stokesMomentum`, `Papers.arxiv_2111_04922.stokesDiv`,
  `Papers.arxiv_2111_04922.IsClassicalStokesSolution`, and
  `Papers.arxiv_2111_04922.isClassicalStokesSolution_poiseuille`: continuous planar Stokes
  differential operators, classical $C^2 \times C^1$ solution predicate, and non-constant planar
  Poiseuille flow witness.
- `Papers.arxiv_2111_04922.fivePointLaplacianOp`, `Papers.arxiv_2111_04922.staggeredDiffXOp`,
  `Papers.arxiv_2111_04922.staggeredDiffYOp`, `Papers.arxiv_2111_04922.macStokesOp`,
  `Papers.arxiv_2111_04922.macDistributiveRightOp`, and
  `Papers.arxiv_2111_04922.macStokesOp_macDistributiveRightOp`: MAC staggered grid difference
  operators and exact operator-level distributive factorization $\mathcal{L}_h P = \mathcal{K}$.
- `Papers.arxiv_2111_04922.bilinearMassOp`, `Papers.arxiv_2111_04922.nodalHat1D`,
  `Papers.arxiv_2111_04922.nodalBilinear2D`, and
  `Papers.arxiv_2111_04922.bilinearMassOp_eq_fem_stencil`: nine-point bilinear mass operator $Q$
  and its derivation from 1D and 2D piecewise-bilinear finite-element hat-basis inner products.
- `Papers.arxiv_2111_04922.saddleBlockMatrix`, `Papers.arxiv_2111_04922.relaxationStep`,
  `Papers.arxiv_2111_04922.errorPropMatrix`,
  `Papers.arxiv_2111_04922.distributivePrecondMatrix`,
  `Papers.arxiv_2111_04922.braessSarazinPrecondMatrix`,
  `Papers.arxiv_2111_04922.uzawaPrecondMatrix`,
  `Papers.arxiv_2111_04922.sigmaUzawaPrecondMatrix`, and
  `Papers.arxiv_2111_04922.vectorMassApprox`: block saddle-point matrices, damped relaxation
  error propagation, two-stage solver equivalences, and block-diagonal mass approximation.
- `Papers.arxiv_2111_04922.PeriodicMACCell`, `Papers.arxiv_2111_04922.periodicMACLaplacian`,
  `Papers.arxiv_2111_04922.periodicMACDiv`, `Papers.arxiv_2111_04922.periodicMACMass`,
  `Papers.arxiv_2111_04922.periodicMACDiv_mul_transpose`, and
  `Papers.arxiv_2111_04922.periodicMACVectorLaplacian_mul_div_transpose`: concrete finite
  periodic $N \times N$ MAC grid matrices satisfying the exact algebraic distributive hypotheses.

## Source correspondence

- `MAC_mass.tex`, Section 2 (`\label{sec:discretization}`):
  - Continuous 2D Stokes equations (`\label{Stokes1}`, `\label{Stokes2}`):
    `stokesMomentum`, `stokesDiv`, `IsClassicalStokesSolution`.
  - MAC staggered discretization (`\label{eq:Lh-operator}`):
    `fivePointLaplacianOp`, `staggeredDiffXOp`, `staggeredDiffYOp`, `macDivOp`, `macStokesOp`.
  - Block saddle-point system and damped relaxation (`\label{saddle-structure}`,
    `\label{eq:general relaxation-form}`, `\label{eq:Sh-general-form}`):
    `saddleBlockMatrix`, `relaxationStep`, `errorPropMatrix`, `relaxationStep_sub_exact`.
  - Distributive relaxation transformation and block preconditioner (`\label{DWJ-system}`,
    `\label{DWJ-Precondtion}`): `macDistributiveRightOp`, `macDistributedOp`,
    `macStokesOp_macDistributiveRightOp`, `distributiveRightMatrix`,
    `saddleBlockMatrix_mul_distributiveRightMatrix`, `distributivePrecondMatrix`,
    `distributivePrecondMatrix_mulVec_iff`.
  - Braess-Sarazin preconditioner and two-stage Schur-complement system (`\label{Precondtion}`,
    `\label{solution-of-precondtion}`): `braessSarazinPrecondMatrix`,
    `braessSarazinPrecondMatrix_mulVec_iff`.
  - Uzawa and $\sigma$-Uzawa preconditioners (`\label{Uzawa-Precondtion}`):
    `uzawaPrecondMatrix`, `sigmaUzawaPrecondMatrix`, `uzawaPrecondMatrix_mulVec_iff`,
    `sigmaUzawaPrecondMatrix_mulVec_iff`.
  - Bilinear finite-element mass stencil and vector mass approximation (`\label{eq:C-inverse-Q}`,
    `\label{eq:Ms2d}`): `vectorMassApprox`, `bilinearMassOp`, `nodalHat1D`, `nodalBilinear2D`,
    `bilinearMassOp_eq_fem_stencil`.
  - Periodic $N \times N$ MAC grid (Section 4, `\label{sec:Numer}`, coarsest $4 \times 4$ mesh):
    `PeriodicMACCell`, `periodicMACLaplacian`, `periodicMACNegDivX`, `periodicMACNegDivY`,
    `periodicMACDiv`, `periodicMACMass`, `periodicMAC_saddle_mul_distributiveRight`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2111_04922

/-! ### 1. Continuous Two-Dimensional Stokes Equations -/

/-- Planar velocity field $\boldsymbol{u} : \mathbb{R}^2 \to \mathbb{R}^2$ for two-dimensional
viscous Stokes flow. -/
abbrev StokesVelocity2D : Type := ℝ × ℝ → ℝ × ℝ

/-- Scalar pressure field $p : \mathbb{R}^2 \to \mathbb{R}$ for two-dimensional viscous Stokes
flow. -/
abbrev StokesPressure2D : Type := ℝ × ℝ → ℝ

/-- First partial derivative $\partial_x g$ of $g : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def partialX (g : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ g (s, xy.2)) xy.1

theorem partialX_def (g : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) :
    partialX g xy = deriv (fun s ↦ g (s, xy.2)) xy.1 := by rfl

@[simp, grind =] theorem partialX_apply (g : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialX g (x, y) = deriv (fun s ↦ g (s, y)) x := by rfl

/-- First partial derivative $\partial_y g$ of $g : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def partialY (g : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ g (xy.1, s)) xy.2

theorem partialY_def (g : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) :
    partialY g xy = deriv (fun s ↦ g (xy.1, s)) xy.2 := by rfl

@[simp, grind =] theorem partialY_apply (g : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialY g (x, y) = deriv (fun s ↦ g (x, s)) y := by rfl

/-- Second unmixed partial derivative $\partial_{xx} g$ of $g : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def partialXX (g : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) : ℝ := partialX (partialX g) xy

theorem partialXX_def (g : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) :
    partialXX g xy = partialX (partialX g) xy := by rfl

@[simp, grind =] theorem partialXX_apply (g : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialXX g (x, y) = partialX (partialX g) (x, y) := by rfl

/-- Second unmixed partial derivative $\partial_{yy} g$ of $g : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def partialYY (g : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) : ℝ := partialY (partialY g) xy

theorem partialYY_def (g : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) :
    partialYY g xy = partialY (partialY g) xy := by rfl

@[simp, grind =] theorem partialYY_apply (g : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialYY g (x, y) = partialY (partialY g) (x, y) := by rfl

/-- Planar scalar Laplacian $\Delta g = \partial_{xx} g + \partial_{yy} g$ on $\mathbb{R}^2$. -/
noncomputable def planarLaplacian (g : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) : ℝ :=
  partialXX g xy + partialYY g xy

theorem planarLaplacian_def (g : ℝ × ℝ → ℝ) (xy : ℝ × ℝ) :
    planarLaplacian g xy = partialXX g xy + partialYY g xy := by rfl

@[simp, grind =] theorem planarLaplacian_apply (g : ℝ × ℝ → ℝ) (x y : ℝ) :
    planarLaplacian g (x, y) = partialXX g (x, y) + partialYY g (x, y) := by rfl

/-- Continuous two-dimensional Stokes momentum operator $-\Delta \boldsymbol{u} + \nabla p$. -/
noncomputable def stokesMomentum (u : StokesVelocity2D) (p : StokesPressure2D)
    (xy : ℝ × ℝ) : ℝ × ℝ :=
  (-planarLaplacian (Prod.fst ∘ u) xy + partialX p xy,
    -planarLaplacian (Prod.snd ∘ u) xy + partialY p xy)

theorem stokesMomentum_def (u : StokesVelocity2D) (p : StokesPressure2D) (xy : ℝ × ℝ) :
    stokesMomentum u p xy =
      (-planarLaplacian (Prod.fst ∘ u) xy + partialX p xy,
        -planarLaplacian (Prod.snd ∘ u) xy + partialY p xy) := by rfl

@[simp, grind =] theorem stokesMomentum_apply (u : StokesVelocity2D) (p : StokesPressure2D)
    (x y : ℝ) :
    stokesMomentum u p (x, y) =
      (-planarLaplacian (Prod.fst ∘ u) (x, y) + partialX p (x, y),
        -planarLaplacian (Prod.snd ∘ u) (x, y) + partialY p (x, y)) := by rfl

/-- Continuous two-dimensional velocity divergence $\nabla \cdot \boldsymbol{u} =
\partial_x u_1 + \partial_y u_2$. -/
noncomputable def stokesDiv (u : StokesVelocity2D) (xy : ℝ × ℝ) : ℝ :=
  partialX (Prod.fst ∘ u) xy + partialY (Prod.snd ∘ u) xy

theorem stokesDiv_def (u : StokesVelocity2D) (xy : ℝ × ℝ) :
    stokesDiv u xy = partialX (Prod.fst ∘ u) xy + partialY (Prod.snd ∘ u) xy := by rfl

@[simp, grind =] theorem stokesDiv_apply (u : StokesVelocity2D) (x y : ℝ) :
    stokesDiv u (x, y) = partialX (Prod.fst ∘ u) (x, y) + partialY (Prod.snd ∘ u) (x, y) := by rfl

/-- Classical solution predicate for the two-dimensional steady Stokes equations
$-\Delta \boldsymbol{u} + \nabla p = \boldsymbol{f}$ and $\nabla \cdot \boldsymbol{u} = 0$,
requiring $C^2$ regularity of $\boldsymbol{u}$ and $C^1$ regularity of $p$ on $\mathbb{R}^2$. -/
def IsClassicalStokesSolution (u : StokesVelocity2D) (p : StokesPressure2D)
    (f : StokesVelocity2D) : Prop :=
  ContDiff ℝ 2 u ∧ ContDiff ℝ 1 p ∧
    (∀ xy, stokesMomentum u p xy = f xy) ∧ (∀ xy, stokesDiv u xy = 0)

theorem isClassicalStokesSolution_def (u : StokesVelocity2D) (p : StokesPressure2D)
    (f : StokesVelocity2D) :
    IsClassicalStokesSolution u p f =
      (ContDiff ℝ 2 u ∧ ContDiff ℝ 1 p ∧
        (∀ xy, stokesMomentum u p xy = f xy) ∧ (∀ xy, stokesDiv u xy = 0)) := by rfl

@[simp, grind =] theorem isClassicalStokesSolution_iff (u : StokesVelocity2D)
    (p : StokesPressure2D) (f : StokesVelocity2D) :
    IsClassicalStokesSolution u p f ↔
      ContDiff ℝ 2 u ∧ ContDiff ℝ 1 p ∧
        (∀ xy, stokesMomentum u p xy = f xy) ∧ (∀ xy, stokesDiv u xy = 0) := by rfl

/-- Parabolic planar Poiseuille velocity profile $\boldsymbol{u}(x, y) = (y^2, 0)$. -/
def poiseuilleVelocity (xy : ℝ × ℝ) : ℝ × ℝ := (xy.2 ^ 2, (0 : ℝ))

theorem poiseuilleVelocity_def (xy : ℝ × ℝ) :
    poiseuilleVelocity xy = (xy.2 ^ 2, (0 : ℝ)) := by rfl

@[simp, grind =] theorem poiseuilleVelocity_apply (x y : ℝ) :
    poiseuilleVelocity (x, y) = (y ^ 2, (0 : ℝ)) := by rfl

/-- Linear planar Poiseuille pressure profile $p(x, y) = 2x$ balancing the viscous shear of
`poiseuilleVelocity`. -/
def poiseuillePressure (xy : ℝ × ℝ) : ℝ := 2 * xy.1

theorem poiseuillePressure_def (xy : ℝ × ℝ) : poiseuillePressure xy = 2 * xy.1 := by rfl

@[simp, grind =] theorem poiseuillePressure_apply (x y : ℝ) :
    poiseuillePressure (x, y) = 2 * x := by rfl

/-- The Poiseuille velocity profile is genuinely non-constant on $\mathbb{R}^2$. -/
theorem poiseuilleVelocity_nonconstant :
    poiseuilleVelocity (0, 1) ≠ poiseuilleVelocity (0, 0) := by
  intro h
  have h1 : ((1 : ℝ) ^ 2) = (0 : ℝ) ^ 2 := congrArg Prod.fst h
  norm_num at h1

/-- The Poiseuille pair `(poiseuilleVelocity, poiseuillePressure)` is a classical $C^2 \times C^1$
solution of the homogeneous planar Stokes equations with zero body force. -/
theorem isClassicalStokesSolution_poiseuille :
    IsClassicalStokesSolution poiseuilleVelocity poiseuillePressure 0 := by
  rw [isClassicalStokesSolution_iff]
  refine ⟨(contDiff_snd.pow 2).prodMk contDiff_const, contDiff_const.mul contDiff_fst, ?_, ?_⟩
  · rintro ⟨x, y⟩
    have hux : ∀ x' y', partialX (Prod.fst ∘ poiseuilleVelocity) (x', y') = 0 := fun _ _ ↦ by
      simp [Function.comp_def]
    have huy : ∀ x' y', partialY (Prod.fst ∘ poiseuilleVelocity) (x', y') = 2 * y' := fun x' y' ↦ by
      simp only [partialY_apply, Function.comp_def, poiseuilleVelocity_apply]
      exact (by simpa using hasDerivAt_pow 2 y' : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * y') y').deriv
    have huyy : partialYY (Prod.fst ∘ poiseuilleVelocity) (x, y) = 2 := by
      rw [partialYY_apply, partialY_apply,
        show (fun s ↦ partialY (Prod.fst ∘ poiseuilleVelocity) (x, s)) = fun s ↦ 2 * s from
          funext (huy x)]
      exact (by simpa using (hasDerivAt_id y).const_mul (2 : ℝ) :
        HasDerivAt (fun s : ℝ ↦ 2 * s) 2 y).deriv
    have huxx : partialXX (Prod.fst ∘ poiseuilleVelocity) (x, y) = 0 := by
      rw [partialXX_apply, partialX_apply,
        show (fun s ↦ partialX (Prod.fst ∘ poiseuilleVelocity) (s, y)) = fun _ ↦ 0 from
          funext fun s ↦ hux s y, deriv_const]
    have hpx : partialX poiseuillePressure (x, y) = 2 := by
      simp only [partialX_apply, poiseuillePressure_apply]
      exact (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ) :
        HasDerivAt (fun s : ℝ ↦ 2 * s) 2 x).deriv
    have hpy : partialY poiseuillePressure (x, y) = 0 := by simp [poiseuillePressure_apply]
    have hvxx : partialXX (Prod.snd ∘ poiseuilleVelocity) (x, y) = 0 := by
      simp [partialXX_apply, partialX_apply, Function.comp_def]
    have hvyy : partialYY (Prod.snd ∘ poiseuilleVelocity) (x, y) = 0 := by
      simp [partialYY_apply, partialY_apply, Function.comp_def]
    rw [stokesMomentum_apply, planarLaplacian_apply, planarLaplacian_apply,
      huxx, huyy, hpx, hvxx, hvyy, hpy]
    ext <;> norm_num
  · rintro ⟨x, y⟩
    simp [Function.comp_def]

/-! ### 2. MAC Staggered Finite-Difference Operators and Bilinear Mass Stencil -/

/-- Complex-valued scalar grid function on $\mathbb{R}^2$, supporting both infinite-grid stencil
identities and local Fourier mode evaluation. -/
abbrev GridField2D : Type := ℝ × ℝ → ℂ

/-- Three-component MAC staggered field $(u_h, v_h, p_h)$ indexed by `Fin 3`. -/
abbrev MACField2D : Type := Fin 3 → GridField2D

/-- Standard five-point finite-difference negative Laplacian stencil $-\Delta_h$ on a uniform mesh
of step size $h$. -/
noncomputable def fivePointLaplacianOp (h : ℝ) (w : GridField2D) : GridField2D :=
  fun xy ↦ ((1 / h ^ 2 : ℝ) : ℂ) *
    (4 * w xy - w (xy.1 + h, xy.2) - w (xy.1 - h, xy.2) -
      w (xy.1, xy.2 + h) - w (xy.1, xy.2 - h))

theorem fivePointLaplacianOp_def (h : ℝ) (w : GridField2D) :
    fivePointLaplacianOp h w = fun xy ↦ ((1 / h ^ 2 : ℝ) : ℂ) *
      (4 * w xy - w (xy.1 + h, xy.2) - w (xy.1 - h, xy.2) -
        w (xy.1, xy.2 + h) - w (xy.1, xy.2 - h)) := by rfl

@[simp, grind =] theorem fivePointLaplacianOp_apply (h : ℝ) (w : GridField2D) (x y : ℝ) :
    fivePointLaplacianOp h w (x, y) = ((1 / h ^ 2 : ℝ) : ℂ) *
      (4 * w (x, y) - w (x + h, y) - w (x - h, y) - w (x, y + h) - w (x, y - h)) := by rfl

/-- Staggered half-mesh central difference operator $(\partial_x)_{h/2}$ along $x$. -/
noncomputable def staggeredDiffXOp (h : ℝ) (w : GridField2D) : GridField2D :=
  fun xy ↦ ((1 / h : ℝ) : ℂ) * (w (xy.1 + h / 2, xy.2) - w (xy.1 - h / 2, xy.2))

theorem staggeredDiffXOp_def (h : ℝ) (w : GridField2D) :
    staggeredDiffXOp h w =
      fun xy ↦ ((1 / h : ℝ) : ℂ) * (w (xy.1 + h / 2, xy.2) - w (xy.1 - h / 2, xy.2)) := by rfl

@[simp, grind =] theorem staggeredDiffXOp_apply (h : ℝ) (w : GridField2D) (x y : ℝ) :
    staggeredDiffXOp h w (x, y) =
      ((1 / h : ℝ) : ℂ) * (w (x + h / 2, y) - w (x - h / 2, y)) := by rfl

/-- Staggered half-mesh central difference operator $(\partial_y)_{h/2}$ along $y$. -/
noncomputable def staggeredDiffYOp (h : ℝ) (w : GridField2D) : GridField2D :=
  fun xy ↦ ((1 / h : ℝ) : ℂ) * (w (xy.1, xy.2 + h / 2) - w (xy.1, xy.2 - h / 2))

theorem staggeredDiffYOp_def (h : ℝ) (w : GridField2D) :
    staggeredDiffYOp h w =
      fun xy ↦ ((1 / h : ℝ) : ℂ) * (w (xy.1, xy.2 + h / 2) - w (xy.1, xy.2 - h / 2)) := by rfl

@[simp, grind =] theorem staggeredDiffYOp_apply (h : ℝ) (w : GridField2D) (x y : ℝ) :
    staggeredDiffYOp h w (x, y) =
      ((1 / h : ℝ) : ℂ) * (w (x, y + h / 2) - w (x, y - h / 2)) := by rfl

/-- Discrete MAC divergence operator $(\partial_x)_{h/2} u_h + (\partial_y)_{h/2} v_h$. -/
noncomputable def macDivOp (h : ℝ) (u v : GridField2D) : GridField2D :=
  fun xy ↦ staggeredDiffXOp h u xy + staggeredDiffYOp h v xy

theorem macDivOp_def (h : ℝ) (u v : GridField2D) :
    macDivOp h u v = fun xy ↦ staggeredDiffXOp h u xy + staggeredDiffYOp h v xy := by rfl

@[simp, grind =] theorem macDivOp_apply (h : ℝ) (u v : GridField2D) (x y : ℝ) :
    macDivOp h u v (x, y) = staggeredDiffXOp h u (x, y) + staggeredDiffYOp h v (x, y) := by rfl

/-- Staggered MAC Stokes operator $\mathcal{L}_h$ acting on $(u_h, v_h, p_h)$. -/
noncomputable def macStokesOp (h : ℝ) (z : MACField2D) : MACField2D :=
  ![fun xy ↦ fivePointLaplacianOp h (z 0) xy + staggeredDiffXOp h (z 2) xy,
    fun xy ↦ fivePointLaplacianOp h (z 1) xy + staggeredDiffYOp h (z 2) xy,
    fun xy ↦ -staggeredDiffXOp h (z 0) xy - staggeredDiffYOp h (z 1) xy]

theorem macStokesOp_def (h : ℝ) (z : MACField2D) :
    macStokesOp h z =
      ![fun xy ↦ fivePointLaplacianOp h (z 0) xy + staggeredDiffXOp h (z 2) xy,
        fun xy ↦ fivePointLaplacianOp h (z 1) xy + staggeredDiffYOp h (z 2) xy,
        fun xy ↦ -staggeredDiffXOp h (z 0) xy - staggeredDiffYOp h (z 1) xy] := by rfl

@[simp, grind =] theorem macStokesOp_zero (h : ℝ) (z : MACField2D) :
    macStokesOp h z 0 =
      fun xy ↦ fivePointLaplacianOp h (z 0) xy + staggeredDiffXOp h (z 2) xy := by rfl

@[simp, grind =] theorem macStokesOp_one (h : ℝ) (z : MACField2D) :
    macStokesOp h z 1 =
      fun xy ↦ fivePointLaplacianOp h (z 1) xy + staggeredDiffYOp h (z 2) xy := by rfl

@[simp, grind =] theorem macStokesOp_two (h : ℝ) (z : MACField2D) :
    macStokesOp h z 2 =
      fun xy ↦ -staggeredDiffXOp h (z 0) xy - staggeredDiffYOp h (z 1) xy := by rfl

/-- Distributive right-transformation operator $P$ mapping $(\hat{u}_h, \hat{v}_h, \hat{p}_h)$ to
$(\hat{u}_h + (\partial_x)_{h/2} \hat{p}_h, \hat{v}_h + (\partial_y)_{h/2} \hat{p}_h,
\Delta_h \hat{p}_h)$, where $\Delta_h = -(-\Delta_h)$. -/
noncomputable def macDistributiveRightOp (h : ℝ) (z : MACField2D) : MACField2D :=
  ![fun xy ↦ z 0 xy + staggeredDiffXOp h (z 2) xy,
    fun xy ↦ z 1 xy + staggeredDiffYOp h (z 2) xy,
    fun xy ↦ -fivePointLaplacianOp h (z 2) xy]

theorem macDistributiveRightOp_def (h : ℝ) (z : MACField2D) :
    macDistributiveRightOp h z =
      ![fun xy ↦ z 0 xy + staggeredDiffXOp h (z 2) xy,
        fun xy ↦ z 1 xy + staggeredDiffYOp h (z 2) xy,
        fun xy ↦ -fivePointLaplacianOp h (z 2) xy] := by rfl

@[simp, grind =] theorem macDistributiveRightOp_zero (h : ℝ) (z : MACField2D) :
    macDistributiveRightOp h z 0 = fun xy ↦ z 0 xy + staggeredDiffXOp h (z 2) xy := by rfl

@[simp, grind =] theorem macDistributiveRightOp_one (h : ℝ) (z : MACField2D) :
    macDistributiveRightOp h z 1 = fun xy ↦ z 1 xy + staggeredDiffYOp h (z 2) xy := by rfl

@[simp, grind =] theorem macDistributiveRightOp_two (h : ℝ) (z : MACField2D) :
    macDistributiveRightOp h z 2 = fun xy ↦ -fivePointLaplacianOp h (z 2) xy := by rfl

/-- Block lower-triangular distributed MAC operator $\mathcal{K} = \mathcal{L}_h P$. -/
noncomputable def macDistributedOp (h : ℝ) (z : MACField2D) : MACField2D :=
  ![fivePointLaplacianOp h (z 0),
    fivePointLaplacianOp h (z 1),
    fun xy ↦
      -staggeredDiffXOp h (z 0) xy - staggeredDiffYOp h (z 1) xy + fivePointLaplacianOp h (z 2) xy]

theorem macDistributedOp_def (h : ℝ) (z : MACField2D) :
    macDistributedOp h z =
      ![fivePointLaplacianOp h (z 0),
        fivePointLaplacianOp h (z 1),
        fun xy ↦ -staggeredDiffXOp h (z 0) xy - staggeredDiffYOp h (z 1) xy +
          fivePointLaplacianOp h (z 2) xy] := by rfl

@[simp, grind =] theorem macDistributedOp_zero (h : ℝ) (z : MACField2D) :
    macDistributedOp h z 0 = fivePointLaplacianOp h (z 0) := by rfl

@[simp, grind =] theorem macDistributedOp_one (h : ℝ) (z : MACField2D) :
    macDistributedOp h z 1 = fivePointLaplacianOp h (z 1) := by rfl

@[simp, grind =] theorem macDistributedOp_two (h : ℝ) (z : MACField2D) :
    macDistributedOp h z 2 = fun xy ↦
      -staggeredDiffXOp h (z 0) xy - staggeredDiffYOp h (z 1) xy +
        fivePointLaplacianOp h (z 2) xy := by rfl

/-- The five-point Laplacian stencil commutes with the staggered $x$-difference operator on any
uniform grid. -/
theorem fivePointLaplacianOp_staggeredDiffXOp_comm (h : ℝ) (w : GridField2D) :
    fivePointLaplacianOp h (staggeredDiffXOp h w) =
      staggeredDiffXOp h (fivePointLaplacianOp h w) := by
  ext ⟨x, y⟩
  simp only [fivePointLaplacianOp_apply, staggeredDiffXOp_apply]
  rw [show x + h - h / 2 = x + h / 2 by ring, show x - h + h / 2 = x - h / 2 by ring,
    show x + h / 2 - h = x - h / 2 by ring, show x - h / 2 + h = x + h / 2 by ring,
    show x + h + h / 2 = x + h / 2 + h by ring, show x - h - h / 2 = x - h / 2 - h by ring]
  ring

/-- The five-point Laplacian stencil commutes with the staggered $y$-difference operator on any
uniform grid. -/
theorem fivePointLaplacianOp_staggeredDiffYOp_comm (h : ℝ) (w : GridField2D) :
    fivePointLaplacianOp h (staggeredDiffYOp h w) =
      staggeredDiffYOp h (fivePointLaplacianOp h w) := by
  ext ⟨x, y⟩
  simp only [fivePointLaplacianOp_apply, staggeredDiffYOp_apply]
  rw [show y + h - h / 2 = y + h / 2 by ring, show y - h + h / 2 = y - h / 2 by ring,
    show y + h / 2 - h = y - h / 2 by ring, show y - h / 2 + h = y + h / 2 by ring,
    show y + h + h / 2 = y + h / 2 + h by ring, show y - h - h / 2 = y - h / 2 - h by ring]
  ring

/-- Applying the negative staggered divergence to the staggered gradient reproduces the five-point
Laplacian stencil: $-((\partial_x)_{h/2}^2 + (\partial_y)_{h/2}^2) w = -\Delta_h w$. -/
theorem neg_staggeredDiffXOp_self_sub_staggeredDiffYOp_self (h : ℝ) (w : GridField2D)
    (xy : ℝ × ℝ) :
    -staggeredDiffXOp h (staggeredDiffXOp h w) xy -
      staggeredDiffYOp h (staggeredDiffYOp h w) xy =
      fivePointLaplacianOp h w xy := by
  rcases xy with ⟨x, y⟩
  simp only [staggeredDiffXOp_apply, staggeredDiffYOp_apply, fivePointLaplacianOp_apply]
  have hh : ((1 / h ^ 2 : ℝ) : ℂ) = ((1 / h : ℝ) : ℂ) * ((1 / h : ℝ) : ℂ) := by
    exact_mod_cast (by ring : (1 / h ^ 2 : ℝ) = (1 / h) * (1 / h))
  rw [show x + h / 2 + h / 2 = x + h by ring, show x + h / 2 - h / 2 = x by ring,
    show x - h / 2 + h / 2 = x by ring, show x - h / 2 - h / 2 = x - h by ring,
    show y + h / 2 + h / 2 = y + h by ring, show y + h / 2 - h / 2 = y by ring,
    show y - h / 2 + h / 2 = y by ring, show y - h / 2 - h / 2 = y - h by ring, hh]
  ring

/-- Exact MAC distributive factorization $\mathcal{L}_h P = \mathcal{K}$ on staggered grid
fields. -/
theorem macStokesOp_macDistributiveRightOp (h : ℝ) (z : MACField2D) :
    macStokesOp h (macDistributiveRightOp h z) = macDistributedOp h z := by
  ext i ⟨x, y⟩
  fin_cases i
  · simp only [Fin.zero_eta, macStokesOp_zero, macDistributiveRightOp_zero,
      macDistributiveRightOp_two, macDistributedOp_zero]
    have hlin : fivePointLaplacianOp h (fun xy ↦ z 0 xy + staggeredDiffXOp h (z 2) xy) (x, y) =
        fivePointLaplacianOp h (z 0) (x, y) +
          fivePointLaplacianOp h (staggeredDiffXOp h (z 2)) (x, y) := by
      simp only [fivePointLaplacianOp_apply]; ring
    have hneg : staggeredDiffXOp h (fun xy ↦ -fivePointLaplacianOp h (z 2) xy) (x, y) =
        -staggeredDiffXOp h (fivePointLaplacianOp h (z 2)) (x, y) := by
      simp only [staggeredDiffXOp_apply]; ring
    rw [hlin, hneg, fivePointLaplacianOp_staggeredDiffXOp_comm]; ring
  · simp only [Fin.mk_one, macStokesOp_one, macDistributiveRightOp_one,
      macDistributiveRightOp_two, macDistributedOp_one]
    have hlin : fivePointLaplacianOp h (fun xy ↦ z 1 xy + staggeredDiffYOp h (z 2) xy) (x, y) =
        fivePointLaplacianOp h (z 1) (x, y) +
          fivePointLaplacianOp h (staggeredDiffYOp h (z 2)) (x, y) := by
      simp only [fivePointLaplacianOp_apply]; ring
    have hneg : staggeredDiffYOp h (fun xy ↦ -fivePointLaplacianOp h (z 2) xy) (x, y) =
        -staggeredDiffYOp h (fivePointLaplacianOp h (z 2)) (x, y) := by
      simp only [staggeredDiffYOp_apply]; ring
    rw [hlin, hneg, fivePointLaplacianOp_staggeredDiffYOp_comm]; ring
  · simp only [Fin.reduceFinMk, macStokesOp_two, macDistributiveRightOp_zero,
      macDistributiveRightOp_one, macDistributedOp_two]
    have hdx : staggeredDiffXOp h (fun xy ↦ z 0 xy + staggeredDiffXOp h (z 2) xy) (x, y) =
        staggeredDiffXOp h (z 0) (x, y) + staggeredDiffXOp h (staggeredDiffXOp h (z 2)) (x, y) := by
      simp only [staggeredDiffXOp_apply]; ring
    have hdy : staggeredDiffYOp h (fun xy ↦ z 1 xy + staggeredDiffYOp h (z 2) xy) (x, y) =
        staggeredDiffYOp h (z 1) (x, y) + staggeredDiffYOp h (staggeredDiffYOp h (z 2)) (x, y) := by
      simp only [staggeredDiffYOp_apply]; ring
    rw [hdx, hdy, ← neg_staggeredDiffXOp_self_sub_staggeredDiffYOp_self h (z 2) (x, y)]; ring

/-- Two-dimensional nine-point bilinear finite-element mass stencil operator $Q$ on a uniform mesh
of step size $h$. -/
noncomputable def bilinearMassOp (h : ℝ) (w : GridField2D) : GridField2D :=
  fun xy ↦ ((h ^ 2 / 36 : ℝ) : ℂ) *
    (16 * w xy +
      4 * (w (xy.1 + h, xy.2) + w (xy.1 - h, xy.2) +
        w (xy.1, xy.2 + h) + w (xy.1, xy.2 - h)) +
      (w (xy.1 + h, xy.2 + h) + w (xy.1 + h, xy.2 - h) +
        w (xy.1 - h, xy.2 + h) + w (xy.1 - h, xy.2 - h)))

theorem bilinearMassOp_def (h : ℝ) (w : GridField2D) :
    bilinearMassOp h w = fun xy ↦ ((h ^ 2 / 36 : ℝ) : ℂ) *
      (16 * w xy +
        4 * (w (xy.1 + h, xy.2) + w (xy.1 - h, xy.2) +
          w (xy.1, xy.2 + h) + w (xy.1, xy.2 - h)) +
        (w (xy.1 + h, xy.2 + h) + w (xy.1 + h, xy.2 - h) +
          w (xy.1 - h, xy.2 + h) + w (xy.1 - h, xy.2 - h))) := by rfl

@[simp, grind =] theorem bilinearMassOp_apply (h : ℝ) (w : GridField2D) (x y : ℝ) :
    bilinearMassOp h w (x, y) = ((h ^ 2 / 36 : ℝ) : ℂ) *
      (16 * w (x, y) +
        4 * (w (x + h, y) + w (x - h, y) + w (x, y + h) + w (x, y - h)) +
        (w (x + h, y + h) + w (x + h, y - h) + w (x - h, y + h) + w (x - h, y - h))) := by rfl

/-- One-dimensional piecewise-linear nodal finite-element hat basis function
$\phi_h(x) = \max(0, 1 - |x| / h)$ supported on $[-h, h]$. -/
noncomputable def nodalHat1D (h x : ℝ) : ℝ := max 0 (1 - |x| / h)

theorem nodalHat1D_def (h x : ℝ) : nodalHat1D h x = max 0 (1 - |x| / h) := by rfl

@[simp, grind =] theorem nodalHat1D_apply (h x : ℝ) : nodalHat1D h x = max 0 (1 - |x| / h) := by rfl

/-- Two-dimensional tensor-product bilinear nodal basis function
$\Phi_h(x, y) = \phi_h(x)\,\phi_h(y)$ supported on $[-h, h]^2$. -/
noncomputable def nodalBilinear2D (h : ℝ) (xy : ℝ × ℝ) : ℝ :=
  nodalHat1D h xy.1 * nodalHat1D h xy.2

theorem nodalBilinear2D_def (h : ℝ) (xy : ℝ × ℝ) :
    nodalBilinear2D h xy = nodalHat1D h xy.1 * nodalHat1D h xy.2 := by rfl

@[simp, grind =] theorem nodalBilinear2D_apply (h x y : ℝ) :
    nodalBilinear2D h (x, y) = nodalHat1D h x * nodalHat1D h y := by rfl

private lemma continuous_nodalHat1D (h : ℝ) : Continuous (nodalHat1D h) :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const h))

private lemma nodalHat1D_of_mem_Icc_neg {h x : ℝ} (hh : 0 < h) (hx : x ∈ Set.Icc (-h) 0) :
    nodalHat1D h x = 1 + x / h := by
  rw [nodalHat1D_apply, abs_of_nonpos hx.2]
  have hdiv : -1 ≤ x / h := (le_div_iff₀ hh).2 (by linarith [hx.1])
  rw [max_eq_right (by linarith [neg_div h x])]; ring

private lemma nodalHat1D_of_mem_Icc_pos {h x : ℝ} (hh : 0 < h) (hx : x ∈ Set.Icc 0 h) :
    nodalHat1D h x = 1 - x / h := by
  rw [nodalHat1D_apply, abs_of_nonneg hx.1]
  have hdiv : x / h ≤ 1 := (div_le_iff₀ hh).2 (by linarith [hx.2])
  exact max_eq_right (by linarith)

private lemma nodalHat1D_of_le_neg {h x : ℝ} (hh : 0 < h) (hx : x ≤ -h) :
    nodalHat1D h x = 0 := by
  rw [nodalHat1D_apply, abs_of_nonpos (by linarith)]
  have hdiv : 1 ≤ -x / h := (le_div_iff₀ hh).2 (by linarith)
  exact max_eq_left (by linarith)

private lemma nodalHat1D_of_ge {h x : ℝ} (hh : 0 < h) (hx : h ≤ x) :
    nodalHat1D h x = 0 := by
  rw [nodalHat1D_apply, abs_of_nonneg (by linarith)]
  have hdiv : 1 ≤ x / h := (le_div_iff₀ hh).2 (by linarith)
  exact max_eq_left (by linarith)

/-- Diagonal 1D finite-element mass integral $\int_{-h}^h \phi_h(x)^2\,dx = \frac{2h}{3}$ for
$h > 0$. -/
theorem integral_nodalHat1D_mul_self {h : ℝ} (hh : 0 < h) :
    ∫ x in (-h)..h, nodalHat1D h x * nodalHat1D h x = 2 * h / 3 := by
  have hcont : Continuous (fun x ↦ nodalHat1D h x * nodalHat1D h x) :=
    (continuous_nodalHat1D h).mul (continuous_nodalHat1D h)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-h) 0) (hcont.intervalIntegrable 0 h)]
  have hleft : (∫ x in (-h)..0, nodalHat1D h x * nodalHat1D h x) =
      ∫ x in (-h)..0, (1 + x / h) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [nodalHat1D_of_mem_Icc_neg hh hx]; ring
  have hright : (∫ x in (0 : ℝ)..h, nodalHat1D h x * nodalHat1D h x) =
      ∫ x in (0 : ℝ)..h, (1 - x / h) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [nodalHat1D_of_mem_Icc_pos hh hx]; ring
  have hF1 : ∀ x ∈ Set.uIcc (-h) 0,
      HasDerivAt (fun t ↦ t + t ^ 2 / h + t ^ 3 / (3 * h ^ 2)) ((1 + x / h) ^ 2) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / h) (2 * x / h) x := by
      simpa using (hasDerivAt_pow 2 x).div_const h
    have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / (3 * h ^ 2)) (3 * x ^ 2 / (3 * h ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).div_const (3 * h ^ 2)
    exact ((hd1.add hd2).add hd3).congr_deriv (by field_simp [hh.ne']; ring)
  have hF2 : ∀ x ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun t ↦ t - t ^ 2 / h + t ^ 3 / (3 * h ^ 2)) ((1 - x / h) ^ 2) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / h) (2 * x / h) x := by
      simpa using (hasDerivAt_pow 2 x).div_const h
    have hd3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / (3 * h ^ 2)) (3 * x ^ 2 / (3 * h ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).div_const (3 * h ^ 2)
    exact ((hd1.sub hd2).add hd3).congr_deriv (by field_simp [hh.ne']; ring)
  rw [hleft, hright,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF1
      (((continuous_const.add (continuous_id.div_const h)).pow 2).intervalIntegrable (-h) 0),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF2
      (((continuous_const.sub (continuous_id.div_const h)).pow 2).intervalIntegrable 0 h)]
  field_simp [hh.ne']; ring

/-- Off-diagonal right-neighbor 1D finite-element mass integral
$\int_{-h}^h \phi_h(x)\,\phi_h(x - h)\,dx = \frac{h}{6}$ for $h > 0$. -/
theorem integral_nodalHat1D_mul_sub {h : ℝ} (hh : 0 < h) :
    ∫ x in (-h)..h, nodalHat1D h x * nodalHat1D h (x - h) = h / 6 := by
  have hcont : Continuous (fun x ↦ nodalHat1D h x * nodalHat1D h (x - h)) :=
    (continuous_nodalHat1D h).mul
      ((continuous_nodalHat1D h).comp (continuous_id.sub continuous_const))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-h) 0) (hcont.intervalIntegrable 0 h)]
  have hleft : (∫ x in (-h)..0, nodalHat1D h x * nodalHat1D h (x - h)) =
      ∫ _x in (-h)..0, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hzero : nodalHat1D h (x - h) = 0 := nodalHat1D_of_le_neg hh (by linarith [hx.2])
    rw [hzero, mul_zero]
  have hright : (∫ x in (0 : ℝ)..h, nodalHat1D h x * nodalHat1D h (x - h)) =
      ∫ x in (0 : ℝ)..h, (1 - x / h) * (x / h) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [nodalHat1D_of_mem_Icc_pos hh hx,
      nodalHat1D_of_mem_Icc_neg hh ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      show 1 + (x - h) / h = x / h by field_simp [hh.ne']; ring]
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun t ↦ t ^ 2 / (2 * h) - t ^ 3 / (3 * h ^ 2))
        ((1 - x / h) * (x / h)) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * h)) (2 * x / (2 * h)) x := by
      simpa using (hasDerivAt_pow 2 x).div_const (2 * h)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / (3 * h ^ 2)) (3 * x ^ 2 / (3 * h ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).div_const (3 * h ^ 2)
    exact (hd1.sub hd2).congr_deriv (by field_simp [hh.ne'])
  rw [hleft, intervalIntegral.integral_zero, zero_add, hright,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_const.sub (continuous_id.div_const h)).mul
        (continuous_id.div_const h)).intervalIntegrable 0 h)]
  field_simp [hh.ne']; ring

/-- Off-diagonal left-neighbor 1D finite-element mass integral
$\int_{-h}^h \phi_h(x)\,\phi_h(x + h)\,dx = \frac{h}{6}$ for $h > 0$. -/
theorem integral_nodalHat1D_mul_add {h : ℝ} (hh : 0 < h) :
    ∫ x in (-h)..h, nodalHat1D h x * nodalHat1D h (x + h) = h / 6 := by
  have hcont : Continuous (fun x ↦ nodalHat1D h x * nodalHat1D h (x + h)) :=
    (continuous_nodalHat1D h).mul
      ((continuous_nodalHat1D h).comp (continuous_id.add continuous_const))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-h) 0) (hcont.intervalIntegrable 0 h)]
  have hleft : (∫ x in (-h)..0, nodalHat1D h x * nodalHat1D h (x + h)) =
      ∫ x in (-h)..0, (1 + x / h) * (-x / h) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [nodalHat1D_of_mem_Icc_neg hh hx,
      nodalHat1D_of_mem_Icc_pos hh ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      show 1 - (x + h) / h = -x / h by field_simp [hh.ne']; ring]
  have hright : (∫ x in (0 : ℝ)..h, nodalHat1D h x * nodalHat1D h (x + h)) =
      ∫ _x in (0 : ℝ)..h, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hzero : nodalHat1D h (x + h) = 0 := nodalHat1D_of_ge hh (by linarith [hx.1])
    rw [hzero, mul_zero]
  have hF : ∀ x ∈ Set.uIcc (-h) 0,
      HasDerivAt (fun t ↦ 0 - t ^ 2 / (2 * h) - t ^ 3 / (3 * h ^ 2))
        ((1 + x / h) * (-x / h)) x := by
    intro x _
    have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * h)) (2 * x / (2 * h)) x := by
      simpa using (hasDerivAt_pow 2 x).div_const (2 * h)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / (3 * h ^ 2)) (3 * x ^ 2 / (3 * h ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).div_const (3 * h ^ 2)
    have hderiv : (1 + x / h) * (-x / h) = 0 - 2 * x / (2 * h) - 3 * x ^ 2 / (3 * h ^ 2) := by
      rw [eq_comm]; field_simp [hh.ne']; ring
    exact ((hd0.sub hd1).sub hd2).congr_deriv hderiv.symm
  rw [hleft, hright, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (((continuous_const.add (continuous_id.div_const h)).mul
        (continuous_id.neg.div_const h)).intervalIntegrable (-h) 0)]
  field_simp [hh.ne']; ring

/-- Tensor-product factorization of 2D bilinear nodal basis inner products over $[-h, h]^2$ into a
product of 1D hat-basis integrals. -/
theorem integral_nodalBilinear2D_mul_shift (h dx dy : ℝ) :
    (∫ x in (-h)..h, ∫ y in (-h)..h,
      nodalBilinear2D h (x, y) * nodalBilinear2D h (x - dx, y - dy)) =
      (∫ x in (-h)..h, nodalHat1D h x * nodalHat1D h (x - dx)) *
        (∫ y in (-h)..h, nodalHat1D h y * nodalHat1D h (y - dy)) := by
  have hinner : ∀ x : ℝ,
      (∫ y in (-h)..h, nodalBilinear2D h (x, y) * nodalBilinear2D h (x - dx, y - dy)) =
        (nodalHat1D h x * nodalHat1D h (x - dx)) *
          (∫ y in (-h)..h, nodalHat1D h y * nodalHat1D h (y - dy)) := fun x ↦ by
    rw [show (fun y ↦ nodalBilinear2D h (x, y) * nodalBilinear2D h (x - dx, y - dy)) =
      fun y ↦ (nodalHat1D h x * nodalHat1D h (x - dx)) * (nodalHat1D h y * nodalHat1D h (y - dy))
      from funext fun y ↦ by simp only [nodalBilinear2D_apply]; ring,
      intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  exact intervalIntegral.integral_mul_const _ _

/-- Center weight $\frac{16 h^2}{36}$ of the 2D bilinear mass stencil $Q$. -/
theorem integral_nodalBilinear2D_center {h : ℝ} (hh : 0 < h) :
    (∫ x in (-h)..h, ∫ y in (-h)..h,
      nodalBilinear2D h (x, y) * nodalBilinear2D h (x, y)) = 16 * h ^ 2 / 36 := by
  simpa [sub_zero] using (integral_nodalBilinear2D_mul_shift h 0 0).trans
    (by simp only [sub_zero, integral_nodalHat1D_mul_self hh]; ring)

/-- Axial edge-neighbor weights $\frac{4 h^2}{36}$ of the 2D bilinear mass stencil $Q$. -/
theorem integral_nodalBilinear2D_axial {h : ℝ} (hh : 0 < h) :
    (∫ x in (-h)..h, ∫ y in (-h)..h,
        nodalBilinear2D h (x, y) * nodalBilinear2D h (x - h, y)) = 4 * h ^ 2 / 36 ∧
      (∫ x in (-h)..h, ∫ y in (-h)..h,
        nodalBilinear2D h (x, y) * nodalBilinear2D h (x + h, y)) = 4 * h ^ 2 / 36 ∧
      (∫ x in (-h)..h, ∫ y in (-h)..h,
        nodalBilinear2D h (x, y) * nodalBilinear2D h (x, y - h)) = 4 * h ^ 2 / 36 ∧
      (∫ x in (-h)..h, ∫ y in (-h)..h,
        nodalBilinear2D h (x, y) * nodalBilinear2D h (x, y + h)) = 4 * h ^ 2 / 36 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sub_zero] using (integral_nodalBilinear2D_mul_shift h h 0).trans
      (by simp only [sub_zero, integral_nodalHat1D_mul_sub hh, integral_nodalHat1D_mul_self hh]
          ring)
  · have h1 := integral_nodalBilinear2D_mul_shift h (-h) 0
    simp only [sub_neg_eq_add, sub_zero, integral_nodalHat1D_mul_add hh,
      integral_nodalHat1D_mul_self hh] at h1
    linarith [show (h / 6) * (2 * h / 3) = 4 * h ^ 2 / 36 by ring]
  · simpa [sub_zero] using (integral_nodalBilinear2D_mul_shift h 0 h).trans
      (by simp only [sub_zero, integral_nodalHat1D_mul_self hh, integral_nodalHat1D_mul_sub hh]
          ring)
  · have h1 := integral_nodalBilinear2D_mul_shift h 0 (-h)
    simp only [sub_zero, sub_neg_eq_add, integral_nodalHat1D_mul_self hh,
      integral_nodalHat1D_mul_add hh] at h1
    linarith [show (2 * h / 3) * (h / 6) = 4 * h ^ 2 / 36 by ring]

/-- Diagonal corner-neighbor weights $\frac{h^2}{36}$ of the 2D bilinear mass stencil $Q$. -/
theorem integral_nodalBilinear2D_corner {h : ℝ} (hh : 0 < h) :
    (∫ x in (-h)..h, ∫ y in (-h)..h,
        nodalBilinear2D h (x, y) * nodalBilinear2D h (x - h, y - h)) = h ^ 2 / 36 ∧
      (∫ x in (-h)..h, ∫ y in (-h)..h,
        nodalBilinear2D h (x, y) * nodalBilinear2D h (x - h, y + h)) = h ^ 2 / 36 ∧
      (∫ x in (-h)..h, ∫ y in (-h)..h,
        nodalBilinear2D h (x, y) * nodalBilinear2D h (x + h, y - h)) = h ^ 2 / 36 ∧
      (∫ x in (-h)..h, ∫ y in (-h)..h,
        nodalBilinear2D h (x, y) * nodalBilinear2D h (x + h, y + h)) = h ^ 2 / 36 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_nodalBilinear2D_mul_shift, integral_nodalHat1D_mul_sub hh]; ring
  · have h1 := integral_nodalBilinear2D_mul_shift h h (-h)
    simp only [sub_neg_eq_add, integral_nodalHat1D_mul_sub hh, integral_nodalHat1D_mul_add hh] at h1
    linarith [show (h / 6) * (h / 6) = h ^ 2 / 36 by ring]
  · have h1 := integral_nodalBilinear2D_mul_shift h (-h) h
    simp only [sub_neg_eq_add, integral_nodalHat1D_mul_add hh, integral_nodalHat1D_mul_sub hh] at h1
    linarith [show (h / 6) * (h / 6) = h ^ 2 / 36 by ring]
  · have h1 := integral_nodalBilinear2D_mul_shift h (-h) (-h)
    simp only [sub_neg_eq_add, integral_nodalHat1D_mul_add hh] at h1
    linarith [show (h / 6) * (h / 6) = h ^ 2 / 36 by ring]

/-- Exact finite-element derivation of `bilinearMassOp`: for $h > 0$, the nine-point stencil of
`bilinearMassOp` equals the $L^2([-h, h]^2)$ mass inner-product stencil of `nodalBilinear2D` with
its nine nodal translates on $\{-h, 0, h\}^2$. -/
theorem bilinearMassOp_eq_fem_stencil {h : ℝ} (hh : 0 < h) (w : GridField2D) (x y : ℝ) :
    bilinearMassOp h w (x, y) =
      (((∫ ξ in (-h)..h, ∫ η in (-h)..h,
          nodalBilinear2D h (ξ, η) * nodalBilinear2D h (ξ, η)) : ℝ) : ℂ) * w (x, y) +
      (((∫ ξ in (-h)..h, ∫ η in (-h)..h,
          nodalBilinear2D h (ξ, η) * nodalBilinear2D h (ξ - h, η)) : ℝ) : ℂ) * w (x + h, y) +
      (((∫ ξ in (-h)..h, ∫ η in (-h)..h,
          nodalBilinear2D h (ξ, η) * nodalBilinear2D h (ξ + h, η)) : ℝ) : ℂ) * w (x - h, y) +
      (((∫ ξ in (-h)..h, ∫ η in (-h)..h,
          nodalBilinear2D h (ξ, η) * nodalBilinear2D h (ξ, η - h)) : ℝ) : ℂ) * w (x, y + h) +
      (((∫ ξ in (-h)..h, ∫ η in (-h)..h,
          nodalBilinear2D h (ξ, η) * nodalBilinear2D h (ξ, η + h)) : ℝ) : ℂ) * w (x, y - h) +
      (((∫ ξ in (-h)..h, ∫ η in (-h)..h,
          nodalBilinear2D h (ξ, η) * nodalBilinear2D h (ξ - h, η - h)) : ℝ) : ℂ) *
        w (x + h, y + h) +
      (((∫ ξ in (-h)..h, ∫ η in (-h)..h,
          nodalBilinear2D h (ξ, η) * nodalBilinear2D h (ξ - h, η + h)) : ℝ) : ℂ) *
        w (x + h, y - h) +
      (((∫ ξ in (-h)..h, ∫ η in (-h)..h,
          nodalBilinear2D h (ξ, η) * nodalBilinear2D h (ξ + h, η - h)) : ℝ) : ℂ) *
        w (x - h, y + h) +
      (((∫ ξ in (-h)..h, ∫ η in (-h)..h,
          nodalBilinear2D h (ξ, η) * nodalBilinear2D h (ξ + h, η + h)) : ℝ) : ℂ) *
        w (x - h, y - h) := by
  obtain ⟨he, hw, hn, hs⟩ := integral_nodalBilinear2D_axial hh
  obtain ⟨hne, hse, hnw, hsw⟩ := integral_nodalBilinear2D_corner hh
  rw [bilinearMassOp_apply, integral_nodalBilinear2D_center hh, he, hw, hn, hs, hne, hse, hnw, hsw]
  push_cast; ring

/-! ### 3. Block Saddle-Point Systems and Two-Stage Preconditioner Solvers -/

section BlockDefinitions

variable {UIdx PIdx R : Type*} [CommRing R]

/-- Two-by-two block saddle-point matrix $\begin{pmatrix} A & B^T \\ B & 0 \end{pmatrix}$ for a
discretized velocity block $A$ and negative-divergence block $B$. -/
def saddleBlockMatrix (A : Matrix UIdx UIdx R) (B : Matrix PIdx UIdx R) :
    Matrix (UIdx ⊕ PIdx) (UIdx ⊕ PIdx) R :=
  Matrix.fromBlocks A Bᵀ B 0

theorem saddleBlockMatrix_def (A : Matrix UIdx UIdx R) (B : Matrix PIdx UIdx R) :
    saddleBlockMatrix A B = Matrix.fromBlocks A Bᵀ B 0 := by rfl

@[simp, grind =] theorem saddleBlockMatrix_inl_inl (A : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (i j : UIdx) :
    saddleBlockMatrix A B (Sum.inl i) (Sum.inl j) = A i j := by rfl

@[simp, grind =] theorem saddleBlockMatrix_inl_inr (A : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (i : UIdx) (j : PIdx) :
    saddleBlockMatrix A B (Sum.inl i) (Sum.inr j) = B j i := by rfl

@[simp, grind =] theorem saddleBlockMatrix_inr_inl (A : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (i : PIdx) (j : UIdx) :
    saddleBlockMatrix A B (Sum.inr i) (Sum.inl j) = B i j := by rfl

@[simp, grind =] theorem saddleBlockMatrix_inr_inr (A : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (i j : PIdx) :
    saddleBlockMatrix A B (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Block lower-triangular preconditioner $M_D = \begin{pmatrix} \alpha_D C & 0 \\ B & \alpha_D E
\end{pmatrix}$ for distributive relaxation. -/
def distributivePrecondMatrix (αD : R) (C : Matrix UIdx UIdx R) (B : Matrix PIdx UIdx R)
    (E : Matrix PIdx PIdx R) : Matrix (UIdx ⊕ PIdx) (UIdx ⊕ PIdx) R :=
  Matrix.fromBlocks (αD • C) 0 B (αD • E)

theorem distributivePrecondMatrix_def (αD : R) (C : Matrix UIdx UIdx R) (B : Matrix PIdx UIdx R)
    (E : Matrix PIdx PIdx R) :
    distributivePrecondMatrix αD C B E = Matrix.fromBlocks (αD • C) 0 B (αD • E) := by rfl

@[simp, grind =] theorem distributivePrecondMatrix_inl_inl (αD : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (E : Matrix PIdx PIdx R) (i j : UIdx) :
    distributivePrecondMatrix αD C B E (Sum.inl i) (Sum.inl j) = αD * C i j := by rfl

@[simp, grind =] theorem distributivePrecondMatrix_inl_inr (αD : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (E : Matrix PIdx PIdx R) (i : UIdx) (j : PIdx) :
    distributivePrecondMatrix αD C B E (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =] theorem distributivePrecondMatrix_inr_inl (αD : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (E : Matrix PIdx PIdx R) (i : PIdx) (j : UIdx) :
    distributivePrecondMatrix αD C B E (Sum.inr i) (Sum.inl j) = B i j := by rfl

@[simp, grind =] theorem distributivePrecondMatrix_inr_inr (αD : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (E : Matrix PIdx PIdx R) (i j : PIdx) :
    distributivePrecondMatrix αD C B E (Sum.inr i) (Sum.inr j) = αD * E i j := by rfl

/-- Braess-Sarazin saddle-point preconditioner $M_B = \begin{pmatrix} \alpha C & B^T \\ B & 0
\end{pmatrix}$. -/
def braessSarazinPrecondMatrix (α : R) (C : Matrix UIdx UIdx R) (B : Matrix PIdx UIdx R) :
    Matrix (UIdx ⊕ PIdx) (UIdx ⊕ PIdx) R :=
  Matrix.fromBlocks (α • C) Bᵀ B 0

theorem braessSarazinPrecondMatrix_def (α : R) (C : Matrix UIdx UIdx R) (B : Matrix PIdx UIdx R) :
    braessSarazinPrecondMatrix α C B = Matrix.fromBlocks (α • C) Bᵀ B 0 := by rfl

@[simp, grind =] theorem braessSarazinPrecondMatrix_inl_inl (α : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (i j : UIdx) :
    braessSarazinPrecondMatrix α C B (Sum.inl i) (Sum.inl j) = α * C i j := by rfl

@[simp, grind =] theorem braessSarazinPrecondMatrix_inl_inr (α : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (i : UIdx) (j : PIdx) :
    braessSarazinPrecondMatrix α C B (Sum.inl i) (Sum.inr j) = B j i := by rfl

@[simp, grind =] theorem braessSarazinPrecondMatrix_inr_inl (α : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (i : PIdx) (j : UIdx) :
    braessSarazinPrecondMatrix α C B (Sum.inr i) (Sum.inl j) = B i j := by rfl

@[simp, grind =] theorem braessSarazinPrecondMatrix_inr_inr (α : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (i j : PIdx) :
    braessSarazinPrecondMatrix α C B (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Block lower-triangular Uzawa preconditioner $M_U = \begin{pmatrix} \alpha C & 0 \\ B & -D
\end{pmatrix}$. -/
def uzawaPrecondMatrix (α : R) (C : Matrix UIdx UIdx R) (B : Matrix PIdx UIdx R)
    (D : Matrix PIdx PIdx R) : Matrix (UIdx ⊕ PIdx) (UIdx ⊕ PIdx) R :=
  Matrix.fromBlocks (α • C) 0 B (-D)

theorem uzawaPrecondMatrix_def (α : R) (C : Matrix UIdx UIdx R) (B : Matrix PIdx UIdx R)
    (D : Matrix PIdx PIdx R) :
    uzawaPrecondMatrix α C B D = Matrix.fromBlocks (α • C) 0 B (-D) := by rfl

@[simp, grind =] theorem uzawaPrecondMatrix_inl_inl (α : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (D : Matrix PIdx PIdx R) (i j : UIdx) :
    uzawaPrecondMatrix α C B D (Sum.inl i) (Sum.inl j) = α * C i j := by rfl

@[simp, grind =] theorem uzawaPrecondMatrix_inl_inr (α : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (D : Matrix PIdx PIdx R) (i : UIdx) (j : PIdx) :
    uzawaPrecondMatrix α C B D (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =] theorem uzawaPrecondMatrix_inr_inl (α : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (D : Matrix PIdx PIdx R) (i : PIdx) (j : UIdx) :
    uzawaPrecondMatrix α C B D (Sum.inr i) (Sum.inl j) = B i j := by rfl

@[simp, grind =] theorem uzawaPrecondMatrix_inr_inr (α : R) (C : Matrix UIdx UIdx R)
    (B : Matrix PIdx UIdx R) (D : Matrix PIdx PIdx R) (i j : PIdx) :
    uzawaPrecondMatrix α C B D (Sum.inr i) (Sum.inr j) = -D i j := by rfl

end BlockDefinitions

/-- Action of `saddleBlockMatrix` on a partitioned velocity-pressure vector $(u, p)$. -/
theorem saddleBlockMatrix_mulVec {UIdx PIdx R : Type*} [Fintype UIdx] [Fintype PIdx] [CommRing R]
    (A : Matrix UIdx UIdx R) (B : Matrix PIdx UIdx R) (u : UIdx → R) (p : PIdx → R) :
    saddleBlockMatrix A B *ᵥ Sum.elim u p = Sum.elim (A *ᵥ u + Bᵀ *ᵥ p) (B *ᵥ u) := by
  simp [saddleBlockMatrix_def, Matrix.fromBlocks_mulVec]

/-- Damped defect-correction relaxation step $\hat{x} = x + \omega M^{-1}(b - L x) =
x - \omega M^{-1}(L x - b)$ associated with error propagation matrix $I - \omega M^{-1} L$. -/
def relaxationStep {Idx R : Type*} [Fintype Idx] [CommRing R]
    (L Minv : Matrix Idx Idx R) (ω : R) (b x : Idx → R) : Idx → R :=
  x + ω • (Minv *ᵥ (b - L *ᵥ x))

theorem relaxationStep_def {Idx R : Type*} [Fintype Idx] [CommRing R]
    (L Minv : Matrix Idx Idx R) (ω : R) (b x : Idx → R) :
    relaxationStep L Minv ω b x = x + ω • (Minv *ᵥ (b - L *ᵥ x)) := by rfl

/-- Equivalent residual-subtraction form $x - \omega M^{-1}(L x - b)$ of `relaxationStep`. -/
theorem relaxationStep_eq_sub {Idx R : Type*} [Fintype Idx] [CommRing R]
    (L Minv : Matrix Idx Idx R) (ω : R) (b x : Idx → R) :
    relaxationStep L Minv ω b x = x - ω • (Minv *ᵥ (L *ᵥ x - b)) := by
  rw [relaxationStep_def, show b - L *ᵥ x = -(L *ᵥ x - b) from (neg_sub (L *ᵥ x) b).symm,
    Matrix.mulVec_neg, smul_neg, ← sub_eq_add_neg]

@[simp, grind =] theorem relaxationStep_apply {Idx R : Type*} [Fintype Idx] [CommRing R]
    (L Minv : Matrix Idx Idx R) (ω : R) (b x : Idx → R) (i : Idx) :
    relaxationStep L Minv ω b x i = x i + ω * (Minv *ᵥ (b - L *ᵥ x)) i := by rfl

/-- Error-propagation matrix $\mathcal{S} = I - \omega M^{-1} L$ of a damped preconditioned
relaxation scheme. -/
def errorPropMatrix {Idx R : Type*} [Fintype Idx] [DecidableEq Idx] [CommRing R]
    (ω : R) (Minv L : Matrix Idx Idx R) : Matrix Idx Idx R :=
  1 - ω • (Minv * L)

theorem errorPropMatrix_def {Idx R : Type*} [Fintype Idx] [DecidableEq Idx] [CommRing R]
    (ω : R) (Minv L : Matrix Idx Idx R) :
    errorPropMatrix ω Minv L = 1 - ω • (Minv * L) := by rfl

@[simp, grind =] theorem errorPropMatrix_apply {Idx R : Type*} [Fintype Idx] [DecidableEq Idx]
    [CommRing R] (ω : R) (Minv L : Matrix Idx Idx R) (i j : Idx) :
    errorPropMatrix ω Minv L i j = (1 : Matrix Idx Idx R) i j - ω * (Minv * L) i j := by rfl

/-- Error propagation identity for `relaxationStep`: when $L x^* = b$, the updated error
$\hat{x} - x^*$ equals $(I - \omega M^{-1} L)(x - x^*)$. -/
theorem relaxationStep_sub_exact {Idx R : Type*} [Fintype Idx] [DecidableEq Idx] [CommRing R]
    (L Minv : Matrix Idx Idx R) (ω : R) (xStar x : Idx → R) :
    relaxationStep L Minv ω (L *ᵥ xStar) x - xStar =
      errorPropMatrix ω Minv L *ᵥ (x - xStar) := by
  rw [relaxationStep_eq_sub, errorPropMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Discrete right-preconditioning matrix $P = \begin{pmatrix} I & B^T \\ 0 & -A_p \end{pmatrix}$
for distributive relaxation on a saddle-point system. -/
def distributiveRightMatrix {UIdx PIdx R : Type*} [DecidableEq UIdx] [CommRing R]
    (B : Matrix PIdx UIdx R) (Ap : Matrix PIdx PIdx R) :
    Matrix (UIdx ⊕ PIdx) (UIdx ⊕ PIdx) R :=
  Matrix.fromBlocks 1 Bᵀ 0 (-Ap)

theorem distributiveRightMatrix_def {UIdx PIdx R : Type*} [DecidableEq UIdx] [CommRing R]
    (B : Matrix PIdx UIdx R) (Ap : Matrix PIdx PIdx R) :
    distributiveRightMatrix B Ap = Matrix.fromBlocks 1 Bᵀ 0 (-Ap) := by rfl

@[simp, grind =] theorem distributiveRightMatrix_inl_inl {UIdx PIdx R : Type*} [DecidableEq UIdx]
    [CommRing R] (B : Matrix PIdx UIdx R) (Ap : Matrix PIdx PIdx R) (i j : UIdx) :
    distributiveRightMatrix B Ap (Sum.inl i) (Sum.inl j) = (1 : Matrix UIdx UIdx R) i j := by rfl

@[simp, grind =] theorem distributiveRightMatrix_inl_inr {UIdx PIdx R : Type*} [DecidableEq UIdx]
    [CommRing R] (B : Matrix PIdx UIdx R) (Ap : Matrix PIdx PIdx R) (i : UIdx) (j : PIdx) :
    distributiveRightMatrix B Ap (Sum.inl i) (Sum.inr j) = B j i := by rfl

@[simp, grind =] theorem distributiveRightMatrix_inr_inl {UIdx PIdx R : Type*} [DecidableEq UIdx]
    [CommRing R] (B : Matrix PIdx UIdx R) (Ap : Matrix PIdx PIdx R) (i : PIdx) (j : UIdx) :
    distributiveRightMatrix B Ap (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem distributiveRightMatrix_inr_inr {UIdx PIdx R : Type*} [DecidableEq UIdx]
    [CommRing R] (B : Matrix PIdx UIdx R) (Ap : Matrix PIdx PIdx R) (i j : PIdx) :
    distributiveRightMatrix B Ap (Sum.inr i) (Sum.inr j) = -Ap i j := by rfl

/-- Action of `distributiveRightMatrix` reconstructing $\delta x = P \delta \hat{x}$, i.e.,
$\delta u = \delta \hat{u} + B^T \delta \hat{p}$ and $\delta p = -A_p \delta \hat{p}$. -/
theorem distributiveRightMatrix_mulVec {UIdx PIdx R : Type*} [Fintype UIdx] [DecidableEq UIdx]
    [Fintype PIdx] [CommRing R] (B : Matrix PIdx UIdx R) (Ap : Matrix PIdx PIdx R)
    (δuHat : UIdx → R) (δpHat : PIdx → R) :
    distributiveRightMatrix B Ap *ᵥ Sum.elim δuHat δpHat =
      Sum.elim (δuHat + Bᵀ *ᵥ δpHat) (-(Ap *ᵥ δpHat)) := by
  simp [distributiveRightMatrix_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec]

/-- Block lower-triangular distributive matrix factorization: when $A B^T = B^T A_p$ and
$B B^T = A_p$, multiplying `saddleBlockMatrix A B` on the right by `distributiveRightMatrix B Ap`
eliminates the upper-right gradient block. -/
theorem saddleBlockMatrix_mul_distributiveRightMatrix {UIdx PIdx R : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype PIdx] [CommRing R]
    (A : Matrix UIdx UIdx R) (B : Matrix PIdx UIdx R) (Ap : Matrix PIdx PIdx R)
    (hComm : A * Bᵀ = Bᵀ * Ap) (hDivGrad : B * Bᵀ = Ap) :
    saddleBlockMatrix A B * distributiveRightMatrix B Ap = Matrix.fromBlocks A 0 B Ap := by
  rw [saddleBlockMatrix_def, distributiveRightMatrix_def, Matrix.fromBlocks_multiply]
  simp [hComm, hDivGrad]

/-- Two-stage block lower-triangular solver equivalence for `distributivePrecondMatrix`: when
$C C^{-1} = I$, $E E^{-1} = I$, and $\alpha_D \neq 0$ over a field, $M_D \delta \hat{x} = r$ holds
if and only if $\delta \hat{u} = \alpha_D^{-1} C^{-1} r_u$ and
$\delta \hat{p} = \alpha_D^{-1} E^{-1}(r_p - B \delta \hat{u})$. -/
theorem distributivePrecondMatrix_mulVec_iff {UIdx PIdx K : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype PIdx] [DecidableEq PIdx] [Field K]
    {αD : K} (hα : αD ≠ 0) {C Cinv : Matrix UIdx UIdx K} (hC : C * Cinv = 1)
    (B : Matrix PIdx UIdx K) {E Einv : Matrix PIdx PIdx K} (hE : E * Einv = 1)
    (δuHat rU : UIdx → K) (δpHat rp : PIdx → K) :
    distributivePrecondMatrix αD C B E *ᵥ Sum.elim δuHat δpHat = Sum.elim rU rp ↔
      δuHat = αD⁻¹ • (Cinv *ᵥ rU) ∧ δpHat = αD⁻¹ • (Einv *ᵥ (rp - B *ᵥ δuHat)) := by
  have hC' : Cinv * C = 1 := mul_eq_one_comm.mp hC
  have hE' : Einv * E = 1 := mul_eq_one_comm.mp hE
  rw [distributivePrecondMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_eq_iff]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
    Matrix.smul_mulVec]
  constructor
  · rintro ⟨hu, hp⟩
    have hu' : δuHat = αD⁻¹ • (Cinv *ᵥ rU) := by
      have h1 := congrArg (fun v ↦ αD⁻¹ • (Cinv *ᵥ v)) hu
      simpa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hC', smul_smul, inv_mul_cancel₀ hα] using h1
    refine ⟨hu', ?_⟩
    have h2 := congrArg (fun v ↦ αD⁻¹ • (Einv *ᵥ v)) (eq_sub_of_add_eq' hp)
    simpa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hE', smul_smul, inv_mul_cancel₀ hα] using h2
  · rintro ⟨rfl, hp⟩
    refine ⟨by simp [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hC, smul_smul,
      mul_inv_cancel₀ hα], ?_⟩
    set v := B *ᵥ (αD⁻¹ • (Cinv *ᵥ rU))
    rw [hp, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hE, Matrix.one_mulVec,
      smul_smul, mul_inv_cancel₀ hα, one_smul]
    exact add_sub_cancel v rp

/-- Two-stage Schur-complement solver equivalence for `braessSarazinPrecondMatrix`: when
$C C^{-1} = I$ and $\alpha \neq 0$ over a field, $M_B (\delta u, \delta p) = (r_u, r_p)$ holds if
and only if $(B C^{-1} B^T)\delta p = B C^{-1} r_u - \alpha r_p$ and
$\delta u = \alpha^{-1} C^{-1}(r_u - B^T \delta p)$. -/
theorem braessSarazinPrecondMatrix_mulVec_iff {UIdx PIdx K : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype PIdx] [Field K]
    {α : K} (hα : α ≠ 0) {C Cinv : Matrix UIdx UIdx K} (hC : C * Cinv = 1)
    (B : Matrix PIdx UIdx K) (δu rU : UIdx → K) (δp rp : PIdx → K) :
    braessSarazinPrecondMatrix α C B *ᵥ Sum.elim δu δp = Sum.elim rU rp ↔
      (B * Cinv * Bᵀ) *ᵥ δp = (B * Cinv) *ᵥ rU - α • rp ∧
        δu = α⁻¹ • (Cinv *ᵥ (rU - Bᵀ *ᵥ δp)) := by
  have hC' : Cinv * C = 1 := mul_eq_one_comm.mp hC
  have hmulB : ∀ v w, B *ᵥ (Cinv *ᵥ (v - Bᵀ *ᵥ w)) =
      (B * Cinv) *ᵥ v - (B * Cinv * Bᵀ) *ᵥ w := fun v w ↦ by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  rw [braessSarazinPrecondMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_eq_iff]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
    Matrix.smul_mulVec]
  constructor
  · rintro ⟨hu, hp⟩
    have hδu : δu = α⁻¹ • (Cinv *ᵥ (rU - Bᵀ *ᵥ δp)) := by
      have h1 := congrArg (fun v ↦ α⁻¹ • (Cinv *ᵥ v)) (eq_sub_of_add_eq hu)
      simpa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hC', smul_smul, inv_mul_cancel₀ hα] using h1
    refine ⟨?_, hδu⟩
    have hB : α • (B *ᵥ δu) = α • rp := congrArg (α • ·) hp
    rw [hδu, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hα, one_smul, hmulB] at hB
    ext k
    have hk := congrFun hB k
    simp only [Pi.sub_apply] at hk ⊢
    calc
      ((B * Cinv * Bᵀ) *ᵥ δp) k
        = ((B * Cinv) *ᵥ rU) k - (((B * Cinv) *ᵥ rU) k - ((B * Cinv * Bᵀ) *ᵥ δp) k) := by ring
      _ = ((B * Cinv) *ᵥ rU) k - (α • rp) k := by rw [hk]
  · rintro ⟨hschur, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hC, Matrix.one_mulVec,
        smul_smul, mul_inv_cancel₀ hα, one_smul, sub_add_cancel]
    · rw [Matrix.mulVec_smul, hmulB, hschur, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα,
        one_smul]

/-- Scalar-Schur $\sigma$-Uzawa preconditioner $M_U = \begin{pmatrix} \alpha C & 0 \\ B &
-\sigma^{-1} I \end{pmatrix}$ obtained by setting $D = \sigma^{-1} I$ in `uzawaPrecondMatrix`. -/
def sigmaUzawaPrecondMatrix {UIdx PIdx K : Type*} [DecidableEq PIdx] [Field K]
    (α : K) (C : Matrix UIdx UIdx K) (σ : K) (B : Matrix PIdx UIdx K) :
    Matrix (UIdx ⊕ PIdx) (UIdx ⊕ PIdx) K :=
  uzawaPrecondMatrix α C B (σ⁻¹ • (1 : Matrix PIdx PIdx K))

theorem sigmaUzawaPrecondMatrix_def {UIdx PIdx K : Type*} [DecidableEq PIdx] [Field K]
    (α : K) (C : Matrix UIdx UIdx K) (σ : K) (B : Matrix PIdx UIdx K) :
    sigmaUzawaPrecondMatrix α C σ B =
      uzawaPrecondMatrix α C B (σ⁻¹ • (1 : Matrix PIdx PIdx K)) := by rfl

@[simp, grind =] theorem sigmaUzawaPrecondMatrix_apply {UIdx PIdx K : Type*} [DecidableEq PIdx]
    [Field K] (α : K) (C : Matrix UIdx UIdx K) (σ : K) (B : Matrix PIdx UIdx K)
    (i j : UIdx ⊕ PIdx) :
    sigmaUzawaPrecondMatrix α C σ B i j =
      uzawaPrecondMatrix α C B (σ⁻¹ • (1 : Matrix PIdx PIdx K)) i j := by rfl

/-- Two-stage solver equivalence for `uzawaPrecondMatrix`: when $C C^{-1} = I$, $D D^{-1} = I$,
and $\alpha \neq 0$ over a field, $M_U (\delta u, \delta p) = (r_u, r_p)$ holds if and only if
$\delta u = \alpha^{-1} C^{-1} r_u$ and $\delta p = D^{-1}(B \delta u - r_p)$. -/
theorem uzawaPrecondMatrix_mulVec_iff {UIdx PIdx K : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype PIdx] [DecidableEq PIdx] [Field K]
    {α : K} (hα : α ≠ 0) {C Cinv : Matrix UIdx UIdx K} (hC : C * Cinv = 1)
    (B : Matrix PIdx UIdx K) {D Dinv : Matrix PIdx PIdx K} (hD : D * Dinv = 1)
    (δu rU : UIdx → K) (δp rp : PIdx → K) :
    uzawaPrecondMatrix α C B D *ᵥ Sum.elim δu δp = Sum.elim rU rp ↔
      δu = α⁻¹ • (Cinv *ᵥ rU) ∧ δp = Dinv *ᵥ (B *ᵥ δu - rp) := by
  have hC' : Cinv * C = 1 := mul_eq_one_comm.mp hC
  have hD' : Dinv * D = 1 := mul_eq_one_comm.mp hD
  rw [uzawaPrecondMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_eq_iff]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero,
    Matrix.smul_mulVec, Matrix.neg_mulVec]
  constructor
  · rintro ⟨hu, hp⟩
    have hu' : δu = α⁻¹ • (Cinv *ᵥ rU) := by
      have h1 := congrArg (fun v ↦ α⁻¹ • (Cinv *ᵥ v)) hu
      simpa [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hC', smul_smul, inv_mul_cancel₀ hα] using h1
    refine ⟨hu', ?_⟩
    have hsub : D *ᵥ δp = B *ᵥ δu - rp := by
      ext k
      have hk := congrFun hp k
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hk ⊢
      calc
        (D *ᵥ δp) k = (B *ᵥ δu) k - ((B *ᵥ δu) k + -(D *ᵥ δp) k) := by ring
        _ = (B *ᵥ δu) k - rp k := by rw [hk]
    simpa [Matrix.mulVec_mulVec, hD'] using congrArg (Dinv *ᵥ ·) hsub
  · rintro ⟨rfl, hp⟩
    refine ⟨by simp [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hC, smul_smul,
      mul_inv_cancel₀ hα], ?_⟩
    rw [hp, Matrix.mulVec_mulVec, hD, Matrix.one_mulVec]
    ext k
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring

/-- Two-stage solver equivalence for `sigmaUzawaPrecondMatrix`: when $C C^{-1} = I$,
$\alpha \neq 0$, and $\sigma \neq 0$, $M_U (\delta u, \delta p) = (r_u, r_p)$ holds if and only if
$\delta u = \alpha^{-1} C^{-1} r_u$ and $\delta p = \sigma (B \delta u - r_p)$. -/
theorem sigmaUzawaPrecondMatrix_mulVec_iff {UIdx PIdx K : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype PIdx] [DecidableEq PIdx] [Field K]
    {α σ : K} (hα : α ≠ 0) (hσ : σ ≠ 0) {C Cinv : Matrix UIdx UIdx K} (hC : C * Cinv = 1)
    (B : Matrix PIdx UIdx K) (δu rU : UIdx → K) (δp rp : PIdx → K) :
    sigmaUzawaPrecondMatrix α C σ B *ᵥ Sum.elim δu δp = Sum.elim rU rp ↔
      δu = α⁻¹ • (Cinv *ᵥ rU) ∧ δp = σ • (B *ᵥ δu - rp) := by
  have hD : (σ⁻¹ • (1 : Matrix PIdx PIdx K)) * (σ • (1 : Matrix PIdx PIdx K)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, inv_mul_cancel₀ hσ, one_smul]
  rw [sigmaUzawaPrecondMatrix_def, uzawaPrecondMatrix_mulVec_iff hα hC B hD]
  simp [Matrix.smul_mulVec]

/-- Block-diagonal vector mass approximation $C^{-1} = \begin{pmatrix} Q & 0 \\ 0 & Q
\end{pmatrix}$ approximating the inverse of the two-component discrete vector Laplacian. -/
def vectorMassApprox {CellIdx R : Type*} [CommRing R] (Q : Matrix CellIdx CellIdx R) :
    Matrix (CellIdx ⊕ CellIdx) (CellIdx ⊕ CellIdx) R :=
  Matrix.fromBlocks Q 0 0 Q

theorem vectorMassApprox_def {CellIdx R : Type*} [CommRing R] (Q : Matrix CellIdx CellIdx R) :
    vectorMassApprox Q = Matrix.fromBlocks Q 0 0 Q := by rfl

@[simp, grind =] theorem vectorMassApprox_inl_inl {CellIdx R : Type*} [CommRing R]
    (Q : Matrix CellIdx CellIdx R) (i j : CellIdx) :
    vectorMassApprox Q (Sum.inl i) (Sum.inl j) = Q i j := by rfl

@[simp, grind =] theorem vectorMassApprox_inl_inr {CellIdx R : Type*} [CommRing R]
    (Q : Matrix CellIdx CellIdx R) (i j : CellIdx) :
    vectorMassApprox Q (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =] theorem vectorMassApprox_inr_inl {CellIdx R : Type*} [CommRing R]
    (Q : Matrix CellIdx CellIdx R) (i j : CellIdx) :
    vectorMassApprox Q (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem vectorMassApprox_inr_inr {CellIdx R : Type*} [CommRing R]
    (Q : Matrix CellIdx CellIdx R) (i j : CellIdx) :
    vectorMassApprox Q (Sum.inr i) (Sum.inr j) = Q i j := by rfl

/-! ### 4. Concrete Finite Periodic $N \times N$ MAC Grid Realization -/

/-- Cell index type $(\mathbb{Z}/N\mathbb{Z}) \times (\mathbb{Z}/N\mathbb{Z})$ of a finite periodic
$N \times N$ MAC grid. -/
abbrev PeriodicMACCell (N : ℕ) : Type := ZMod N × ZMod N

private def periodicShiftMatrix (N : ℕ) (δ : PeriodicMACCell N) :
    Matrix (PeriodicMACCell N) (PeriodicMACCell N) ℝ :=
  Matrix.of fun p q ↦ if q = p + δ then 1 else 0

@[simp] private lemma periodicShiftMatrix_apply (N : ℕ) (δ p q : PeriodicMACCell N) :
    periodicShiftMatrix N δ p q = if q = p + δ then 1 else 0 := rfl

private lemma periodicShiftMatrix_zero (N : ℕ) : periodicShiftMatrix N 0 = 1 := by
  ext p q; simp [Matrix.one_apply, eq_comm]

private lemma periodicShiftMatrix_transpose (N : ℕ) (δ : PeriodicMACCell N) :
    (periodicShiftMatrix N δ)ᵀ = periodicShiftMatrix N (-δ) := by
  ext p q
  simp only [Matrix.transpose_apply, periodicShiftMatrix_apply]
  have heq : (p = q + δ) ↔ (q = p + -δ) :=
    ⟨fun h ↦ by rw [h, add_neg_cancel_right], fun h ↦ by rw [h, neg_add_cancel_right]⟩
  simp [heq]

private lemma periodicShiftMatrix_mul (N : ℕ) [NeZero N] (δ₁ δ₂ : PeriodicMACCell N) :
    periodicShiftMatrix N δ₁ * periodicShiftMatrix N δ₂ = periodicShiftMatrix N (δ₁ + δ₂) := by
  ext p r
  rw [Matrix.mul_apply, periodicShiftMatrix_apply]
  simp only [periodicShiftMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (p + δ₁)]
  · simp [add_assoc]
  · intro q _ hq; simp [hq]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma periodicShiftMatrix_comm (N : ℕ) [NeZero N] (δ₁ δ₂ : PeriodicMACCell N) :
    periodicShiftMatrix N δ₁ * periodicShiftMatrix N δ₂ =
      periodicShiftMatrix N δ₂ * periodicShiftMatrix N δ₁ := by
  rw [periodicShiftMatrix_mul, periodicShiftMatrix_mul, add_comm]

private lemma periodicShiftMatrix_mulVec (N : ℕ) [NeZero N] (δ : PeriodicMACCell N)
    (w : PeriodicMACCell N → ℝ) (p : PeriodicMACCell N) :
    (periodicShiftMatrix N δ *ᵥ w) p = w (p + δ) := by
  simp only [Matrix.mulVec, dotProduct, periodicShiftMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (p + δ)]
  · simp
  · intro q _ hq; simp [hq]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Periodic five-point discrete negative Laplacian matrix $A_p$ on `PeriodicMACCell N` with mesh
step $h$. -/
noncomputable def periodicMACLaplacian (N : ℕ) (h : ℝ) :
    Matrix (PeriodicMACCell N) (PeriodicMACCell N) ℝ :=
  (1 / h ^ 2) •
    ((4 : ℝ) • (1 : Matrix (PeriodicMACCell N) (PeriodicMACCell N) ℝ) -
      periodicShiftMatrix N (1, 0) - periodicShiftMatrix N (-1, 0) -
      periodicShiftMatrix N (0, 1) - periodicShiftMatrix N (0, -1))

theorem periodicMACLaplacian_def (N : ℕ) (h : ℝ) (p q : PeriodicMACCell N) :
    periodicMACLaplacian N h p q =
      (1 / h ^ 2) *
        (4 * (if p = q then 1 else 0) -
          (if q = p + (1, 0) then 1 else 0) - (if q = p + (-1, 0) then 1 else 0) -
          (if q = p + (0, 1) then 1 else 0) - (if q = p + (0, -1) then 1 else 0)) := by
  simp [periodicMACLaplacian, Matrix.one_apply]

@[simp, grind =] theorem periodicMACLaplacian_mulVec (N : ℕ) [NeZero N] (h : ℝ)
    (w : PeriodicMACCell N → ℝ) (i j : ZMod N) :
    (periodicMACLaplacian N h *ᵥ w) (i, j) =
      (1 / h ^ 2) *
        (4 * w (i, j) - w (i + 1, j) - w (i - 1, j) - w (i, j + 1) - w (i, j - 1)) := by
  simp only [periodicMACLaplacian, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    periodicShiftMatrix_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Prod.mk_add_mk,
    add_zero, ← sub_eq_add_neg]

/-- Periodic MAC negative $x$-divergence matrix $B_x$ mapping right-edge horizontal velocities to
cell centers on `PeriodicMACCell N`. -/
noncomputable def periodicMACNegDivX (N : ℕ) (h : ℝ) :
    Matrix (PeriodicMACCell N) (PeriodicMACCell N) ℝ :=
  (1 / h) • (periodicShiftMatrix N (-1, 0) - 1)

theorem periodicMACNegDivX_def (N : ℕ) (h : ℝ) (p q : PeriodicMACCell N) :
    periodicMACNegDivX N h p q =
      (1 / h) * ((if q = p + (-1, 0) then 1 else 0) - (if p = q then 1 else 0)) := by
  simp [periodicMACNegDivX, Matrix.one_apply]

@[simp, grind =] theorem periodicMACNegDivX_mulVec (N : ℕ) [NeZero N] (h : ℝ)
    (u : PeriodicMACCell N → ℝ) (i j : ZMod N) :
    (periodicMACNegDivX N h *ᵥ u) (i, j) = (1 / h) * (u (i - 1, j) - u (i, j)) := by
  simp only [periodicMACNegDivX, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    periodicShiftMatrix_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Prod.mk_add_mk,
    add_zero, ← sub_eq_add_neg]

/-- Periodic MAC negative $y$-divergence matrix $B_y$ mapping top-edge vertical velocities to cell
centers on `PeriodicMACCell N`. -/
noncomputable def periodicMACNegDivY (N : ℕ) (h : ℝ) :
    Matrix (PeriodicMACCell N) (PeriodicMACCell N) ℝ :=
  (1 / h) • (periodicShiftMatrix N (0, -1) - 1)

theorem periodicMACNegDivY_def (N : ℕ) (h : ℝ) (p q : PeriodicMACCell N) :
    periodicMACNegDivY N h p q =
      (1 / h) * ((if q = p + (0, -1) then 1 else 0) - (if p = q then 1 else 0)) := by
  simp [periodicMACNegDivY, Matrix.one_apply]

@[simp, grind =] theorem periodicMACNegDivY_mulVec (N : ℕ) [NeZero N] (h : ℝ)
    (v : PeriodicMACCell N → ℝ) (i j : ZMod N) :
    (periodicMACNegDivY N h *ᵥ v) (i, j) = (1 / h) * (v (i, j - 1) - v (i, j)) := by
  simp only [periodicMACNegDivY, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    periodicShiftMatrix_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Prod.mk_add_mk,
    add_zero, ← sub_eq_add_neg]

/-- Full periodic MAC negative-divergence block $B = \begin{pmatrix} B_x & B_y \end{pmatrix}$
acting on partitioned velocity fields $(u, v)$. -/
noncomputable def periodicMACDiv (N : ℕ) (h : ℝ) :
    Matrix (PeriodicMACCell N) (PeriodicMACCell N ⊕ PeriodicMACCell N) ℝ :=
  Matrix.of fun p ↦ Sum.elim (periodicMACNegDivX N h p) (periodicMACNegDivY N h p)

theorem periodicMACDiv_def (N : ℕ) (h : ℝ) :
    periodicMACDiv N h =
      Matrix.of fun p ↦ Sum.elim (periodicMACNegDivX N h p) (periodicMACNegDivY N h p) := by rfl

@[simp, grind =] theorem periodicMACDiv_inl (N : ℕ) (h : ℝ) (p q : PeriodicMACCell N) :
    periodicMACDiv N h p (Sum.inl q) = periodicMACNegDivX N h p q := by rfl

@[simp, grind =] theorem periodicMACDiv_inr (N : ℕ) (h : ℝ) (p q : PeriodicMACCell N) :
    periodicMACDiv N h p (Sum.inr q) = periodicMACNegDivY N h p q := by rfl

/-- Periodic nine-point bilinear finite-element mass matrix $Q$ on `PeriodicMACCell N` with mesh
step $h$. -/
noncomputable def periodicMACMass (N : ℕ) (h : ℝ) :
    Matrix (PeriodicMACCell N) (PeriodicMACCell N) ℝ :=
  (h ^ 2 / 36) •
    ((16 : ℝ) • (1 : Matrix (PeriodicMACCell N) (PeriodicMACCell N) ℝ) +
      (4 : ℝ) • (periodicShiftMatrix N (1, 0) + periodicShiftMatrix N (-1, 0) +
        periodicShiftMatrix N (0, 1) + periodicShiftMatrix N (0, -1)) +
      (periodicShiftMatrix N (1, 1) + periodicShiftMatrix N (1, -1) +
        periodicShiftMatrix N (-1, 1) + periodicShiftMatrix N (-1, -1)))

theorem periodicMACMass_def (N : ℕ) (h : ℝ) (p q : PeriodicMACCell N) :
    periodicMACMass N h p q =
      (h ^ 2 / 36) *
        (16 * (if p = q then 1 else 0) +
          4 * ((if q = p + (1, 0) then 1 else 0) + (if q = p + (-1, 0) then 1 else 0) +
            (if q = p + (0, 1) then 1 else 0) + (if q = p + (0, -1) then 1 else 0)) +
          ((if q = p + (1, 1) then 1 else 0) + (if q = p + (1, -1) then 1 else 0) +
            (if q = p + (-1, 1) then 1 else 0) + (if q = p + (-1, -1) then 1 else 0))) := by
  simp only [periodicMACMass, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    periodicShiftMatrix_apply, smul_eq_mul]

@[simp, grind =] theorem periodicMACMass_mulVec (N : ℕ) [NeZero N] (h : ℝ)
    (w : PeriodicMACCell N → ℝ) (i j : ZMod N) :
    (periodicMACMass N h *ᵥ w) (i, j) =
      (h ^ 2 / 36) *
        (16 * w (i, j) +
          4 * (w (i + 1, j) + w (i - 1, j) + w (i, j + 1) + w (i, j - 1)) +
          (w (i + 1, j + 1) + w (i + 1, j - 1) + w (i - 1, j + 1) + w (i - 1, j - 1))) := by
  simp only [periodicMACMass, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    periodicShiftMatrix_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Prod.mk_add_mk,
    add_zero, ← sub_eq_add_neg]

/-- Symmetry of the periodic five-point Laplacian matrix $A_p^T = A_p$. -/
theorem periodicMACLaplacian_transpose (N : ℕ) (h : ℝ) :
    (periodicMACLaplacian N h)ᵀ = periodicMACLaplacian N h := by
  simp only [periodicMACLaplacian, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_one, periodicShiftMatrix_transpose]
  ext p q
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Prod.neg_mk, neg_zero, neg_neg]
  ring

/-- Symmetry of the periodic nine-point bilinear mass matrix $Q^T = Q$. -/
theorem periodicMACMass_transpose (N : ℕ) (h : ℝ) :
    (periodicMACMass N h)ᵀ = periodicMACMass N h := by
  simp only [periodicMACMass, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_one, periodicShiftMatrix_transpose]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Prod.neg_mk, neg_zero, neg_neg]
  ring

/-- For every $N \ge 2$ and $h \ne 0$, the periodic MAC Laplacian matrix is non-zero. -/
theorem periodicMACLaplacian_ne_zero {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : h ≠ 0) :
    periodicMACLaplacian N h ≠ 0 := by
  intro hzero
  have h1ne0 : (1 : ZMod N) ≠ 0 := by
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero
  have hm1ne0 : (-1 : ZMod N) ≠ 0 := neg_ne_zero.mpr h1ne0
  have h10 : ((0 : ZMod N), (0 : ZMod N)) ≠ (0, 0) + (1, 0) := fun heq ↦
    h1ne0 (by simpa using (congrArg Prod.fst heq).symm)
  have hm10 : ((0 : ZMod N), (0 : ZMod N)) ≠ (0, 0) + (-1, 0) := fun heq ↦
    hm1ne0 (by simpa using (congrArg Prod.fst heq).symm)
  have h01 : ((0 : ZMod N), (0 : ZMod N)) ≠ (0, 0) + (0, 1) := fun heq ↦
    h1ne0 (by simpa using (congrArg Prod.snd heq).symm)
  have h0m1 : ((0 : ZMod N), (0 : ZMod N)) ≠ (0, 0) + (0, -1) := fun heq ↦
    hm1ne0 (by simpa using (congrArg Prod.snd heq).symm)
  have hentry := congrFun (congrFun hzero (0, 0)) (0, 0)
  rw [periodicMACLaplacian_def] at hentry
  simp only [↓reduceIte, h10, hm10, h01, h0m1, Matrix.zero_apply] at hentry
  rw [show (1 / h ^ 2 : ℝ) * (4 * 1 - 0 - 0 - 0 - 0) = 4 / h ^ 2 by ring] at hentry
  exact div_ne_zero (by norm_num) (pow_ne_zero 2 hh) hentry

/-- For every $N \ge 1$ and $h \ne 0$, the periodic bilinear mass matrix is non-zero. -/
theorem periodicMACMass_ne_zero {N : ℕ} [NeZero N] {h : ℝ} (hh : h ≠ 0) :
    periodicMACMass N h ≠ 0 := by
  intro hzero
  have hvec : (periodicMACMass N h *ᵥ fun _ ↦ (1 : ℝ)) (0, 0) = 0 := by
    simp [hzero]
  rw [periodicMACMass_mulVec] at hvec
  have hh2 : h ^ 2 = 0 := by linarith
  exact pow_ne_zero 2 hh hh2

/-- Exact discrete divergence-gradient identity $B B^T = A_p$ on the finite periodic $N \times N$
MAC grid. -/
theorem periodicMACDiv_mul_transpose (N : ℕ) [NeZero N] (h : ℝ) :
    periodicMACDiv N h * (periodicMACDiv N h)ᵀ = periodicMACLaplacian N h := by
  have hsplit : periodicMACDiv N h * (periodicMACDiv N h)ᵀ =
      periodicMACNegDivX N h * (periodicMACNegDivX N h)ᵀ +
        periodicMACNegDivY N h * (periodicMACNegDivY N h)ᵀ := by
    ext p q
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply, periodicMACDiv_inl,
      periodicMACDiv_inr]
  have hx : periodicMACNegDivX N h * (periodicMACNegDivX N h)ᵀ =
      (1 / h ^ 2) • ((2 : ℝ) • (1 : Matrix (PeriodicMACCell N) (PeriodicMACCell N) ℝ) -
        periodicShiftMatrix N (1, 0) - periodicShiftMatrix N (-1, 0)) := by
    simp only [periodicMACNegDivX, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_one, periodicShiftMatrix_transpose, Prod.neg_mk, neg_neg, neg_zero,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (1 / h) * (1 / h) = 1 / h ^ 2 by ring]
    congr 1
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one, periodicShiftMatrix_mul,
      show ((-1 : ZMod N), (0 : ZMod N)) + (1, 0) = 0 by ext <;> simp, periodicShiftMatrix_zero]
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hy : periodicMACNegDivY N h * (periodicMACNegDivY N h)ᵀ =
      (1 / h ^ 2) • ((2 : ℝ) • (1 : Matrix (PeriodicMACCell N) (PeriodicMACCell N) ℝ) -
        periodicShiftMatrix N (0, 1) - periodicShiftMatrix N (0, -1)) := by
    simp only [periodicMACNegDivY, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_one, periodicShiftMatrix_transpose, Prod.neg_mk, neg_neg, neg_zero,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (1 / h) * (1 / h) = 1 / h ^ 2 by ring]
    congr 1
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one, periodicShiftMatrix_mul,
      show ((0 : ZMod N), (-1 : ZMod N)) + (0, 1) = 0 by ext <;> simp, periodicShiftMatrix_zero]
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsplit, hx, hy, periodicMACLaplacian]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

private lemma periodicMACLaplacian_comm_shift (N : ℕ) [NeZero N] (h : ℝ)
    (δ : PeriodicMACCell N) :
    periodicMACLaplacian N h * periodicShiftMatrix N δ =
      periodicShiftMatrix N δ * periodicMACLaplacian N h := by
  simp only [periodicMACLaplacian, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    periodicShiftMatrix_comm]

/-- Exact discrete Laplacian-gradient commutation $A B^T = B^T A_p$ on the finite periodic
$N \times N$ MAC grid. -/
theorem periodicMACVectorLaplacian_mul_div_transpose (N : ℕ) [NeZero N] (h : ℝ) :
    Matrix.fromBlocks (periodicMACLaplacian N h) 0 0 (periodicMACLaplacian N h) *
      (periodicMACDiv N h)ᵀ =
      (periodicMACDiv N h)ᵀ * periodicMACLaplacian N h := by
  have hcommX : periodicMACLaplacian N h * (periodicMACNegDivX N h)ᵀ =
      (periodicMACNegDivX N h)ᵀ * periodicMACLaplacian N h := by
    simp only [periodicMACNegDivX, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_one, periodicShiftMatrix_transpose, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [mul_sub, sub_mul, mul_one, one_mul, periodicMACLaplacian_comm_shift]
  have hcommY : periodicMACLaplacian N h * (periodicMACNegDivY N h)ᵀ =
      (periodicMACNegDivY N h)ᵀ * periodicMACLaplacian N h := by
    simp only [periodicMACNegDivY, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_one, periodicShiftMatrix_transpose, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [mul_sub, sub_mul, mul_one, one_mul, periodicMACLaplacian_comm_shift]
  ext u q
  cases u with
  | inl p =>
    calc
      (Matrix.fromBlocks (periodicMACLaplacian N h) 0 0 (periodicMACLaplacian N h) *
          (periodicMACDiv N h)ᵀ) (Sum.inl p) q
        = (periodicMACLaplacian N h * (periodicMACNegDivX N h)ᵀ) p q := by
          simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
            periodicMACDiv_inl]
      _ = ((periodicMACNegDivX N h)ᵀ * periodicMACLaplacian N h) p q := by rw [hcommX]
      _ = ((periodicMACDiv N h)ᵀ * periodicMACLaplacian N h) (Sum.inl p) q := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, periodicMACDiv_inl]
  | inr p =>
    calc
      (Matrix.fromBlocks (periodicMACLaplacian N h) 0 0 (periodicMACLaplacian N h) *
          (periodicMACDiv N h)ᵀ) (Sum.inr p) q
        = (periodicMACLaplacian N h * (periodicMACNegDivY N h)ᵀ) p q := by
          simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
            periodicMACDiv_inr]
      _ = ((periodicMACNegDivY N h)ᵀ * periodicMACLaplacian N h) p q := by rw [hcommY]
      _ = ((periodicMACDiv N h)ᵀ * periodicMACLaplacian N h) (Sum.inr p) q := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, periodicMACDiv_inr]

/-- Concrete specialization of `saddleBlockMatrix_mul_distributiveRightMatrix` to the finite
periodic $N \times N$ MAC Stokes discretization (including the coarsest $4 \times 4$ mesh $N = 4$
used in the numerical multigrid experiments). -/
theorem periodicMAC_saddle_mul_distributiveRight (N : ℕ) [NeZero N] (h : ℝ) :
    saddleBlockMatrix
        (Matrix.fromBlocks (periodicMACLaplacian N h) 0 0 (periodicMACLaplacian N h))
        (periodicMACDiv N h) *
      distributiveRightMatrix (periodicMACDiv N h) (periodicMACLaplacian N h) =
      Matrix.fromBlocks
        (Matrix.fromBlocks (periodicMACLaplacian N h) 0 0 (periodicMACLaplacian N h))
        0 (periodicMACDiv N h) (periodicMACLaplacian N h) :=
  saddleBlockMatrix_mul_distributiveRightMatrix _ _ _
    (periodicMACVectorLaplacian_mul_div_transpose N h)
    (periodicMACDiv_mul_transpose N h)

end Papers.arxiv_2111_04922
