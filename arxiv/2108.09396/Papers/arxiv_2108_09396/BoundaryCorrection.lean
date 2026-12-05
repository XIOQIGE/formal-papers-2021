module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2108_09396.BoundaryTaylor

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Staggered-Grid Modified Helmholtz SPD Theory and Timestep Solvability (`arXiv:2108.09396`)

Formalization under standard Lean axioms of the 3D staggered-grid modified identity, modified
discrete Laplacian, symmetric positive definite boundary-corrected Helmholtz operator, unique
timestep solvability, and non-symmetry of naive `4 / 3` boundary row scaling from Andrew Kassen,
Aaron Barrett, Varun Shankar, and Aaron L. Fogelson, *Immersed boundary simulations of cell-cell
interactions in whole blood* (`arXiv:2108.09396`, Appendix A), re-exporting the 1D ghost-cell
Taylor analysis from `Papers.arxiv_2108_09396.BoundaryTaylor` and reusing
`Matrix.periodicLaplacian` and `Matrix.fvDirichletLaplacian` from
`PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_09396`:

* `StaggeredGrid3D`, `modifiedIdentityWeight`, `modifiedIdentity`, `staggeredDxx`,
  `staggeredDyy`, `staggeredDzz`, `staggeredDxx_mulVec`, `staggeredDyy_mulVec_zero`,
  `staggeredDyy_mulVec_last`, `staggeredDyy_mulVec_interior`, `staggeredDzz_mulVec`.
* `modifiedDiscreteLaplacian`, `modifiedHelmholtz`, `isSymm_modifiedDiscreteLaplacian`,
  `posDef_neg_modifiedDiscreteLaplacian`, `posDef_modifiedHelmholtz`, `isUnit_modifiedHelmholtz`.
* `modifiedTimestepRHS`, `modifiedTimestepRHS_def`, `modifiedTimestepRHS_apply`,
  `existsUnique_modifiedTimestep`.
* `naiveBoundaryScaledDyy`, `naiveBoundaryScaledLaplacian`, `not_isSymm_naiveBoundaryScale`,
  `isSymm_naiveBoundaryScale_two`, `lowerBoundaryScaledDyy`, `not_isSymm_lowerBoundaryScale`,
  `posDef_modifiedHelmholtz_witness`.

## Source correspondence

* `correction.tex` (Appendix A):
  * `\eqref{eq:ghost}`–`\eqref{eq:expansion}`: re-exported from `BoundaryTaylor`.
  * `\eqref{eq:mod-disc-lap}`: `modifiedIdentity`, `staggeredDxx`, `staggeredDyy`,
    `staggeredDzz`, `modifiedDiscreteLaplacian`, `modifiedHelmholtz`,
    `isSymm_modifiedDiscreteLaplacian`, `posDef_neg_modifiedDiscreteLaplacian`,
    `posDef_modifiedHelmholtz`, `not_isSymm_naiveBoundaryScale`.
  * Unnumbered modified timestepping stage (`correction.tex:59-61`): `modifiedTimestepRHS`,
    `existsUnique_modifiedTimestep`.

## Formalization Notes

See `Papers.arxiv_2108_09396.BoundaryTaylor` (`boundarySecondDiff_cubic_ne_printed`) for the
third-order sign note in Eq. `\eqref{eq:expansion}`.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2108_09396

/-! ### 1. Staggered-Grid Modified Discrete Laplacian, Helmholtz SPD Theory, and Timestepping -/

section ModifiedHelmholtzSPD

/-- Index type for a 3D staggered MAC velocity slice: periodic in `x` (`ZMod Nx`) and `z`
(`ZMod Nz`), and cell-centered in `y` (`Fin Ny`) between top and bottom Dirichlet walls. -/
abbrev StaggeredGrid3D (Nx Ny Nz : ℕ) : Type := ZMod Nx × Fin Ny × ZMod Nz

/-- Diagonal entry of the modified identity operator `Ĩ`: `3 / 4` on rows adjacent to the top or
bottom wall (`j = 0` or `j + 1 = Ny`) and `1` in the interior. -/
noncomputable def modifiedIdentityWeight (Ny : ℕ) (j : Fin Ny) : ℝ :=
  if j.1 = 0 ∨ j.1 + 1 = Ny then 3 / 4 else 1

/-- Definitional expansion of `modifiedIdentityWeight`. -/
theorem modifiedIdentityWeight_def (Ny : ℕ) :
    modifiedIdentityWeight Ny = fun j : Fin Ny ↦ if j.1 = 0 ∨ j.1 + 1 = Ny then 3 / 4 else 1 := by
  rfl

@[simp, grind =] theorem modifiedIdentityWeight_apply (Ny : ℕ) (j : Fin Ny) :
    modifiedIdentityWeight Ny j = if j.1 = 0 ∨ j.1 + 1 = Ny then 3 / 4 else 1 := by rfl

/-- Uniform positive lower bound `3 / 4 ≤ modifiedIdentityWeight Ny j`. -/
theorem modifiedIdentityWeight_ge (Ny : ℕ) (j : Fin Ny) :
    (3 / 4 : ℝ) ≤ modifiedIdentityWeight Ny j := by
  rw [modifiedIdentityWeight_apply]; split_ifs <;> norm_num

/-- Strict positivity `0 < modifiedIdentityWeight Ny j`. -/
theorem modifiedIdentityWeight_pos (Ny : ℕ) (j : Fin Ny) :
    0 < modifiedIdentityWeight Ny j :=
  lt_of_lt_of_le (by norm_num) (modifiedIdentityWeight_ge Ny j)

/-- The modified identity matrix `Ĩ` on `StaggeredGrid3D Nx Ny Nz`, having `3 / 4` on
near-boundary diagonal entries and `1` elsewhere. -/
noncomputable def modifiedIdentity (Nx Ny Nz : ℕ) :
    Matrix (StaggeredGrid3D Nx Ny Nz) (StaggeredGrid3D Nx Ny Nz) ℝ :=
  Matrix.diagonal fun p ↦ modifiedIdentityWeight Ny p.2.1

/-- Definitional expansion of `modifiedIdentity`. -/
theorem modifiedIdentity_def (Nx Ny Nz : ℕ) :
    modifiedIdentity Nx Ny Nz =
      Matrix.diagonal fun p : StaggeredGrid3D Nx Ny Nz ↦ modifiedIdentityWeight Ny p.2.1 := by rfl

@[simp, grind =] theorem modifiedIdentity_apply (Nx Ny Nz : ℕ)
    (p q : StaggeredGrid3D Nx Ny Nz) :
    modifiedIdentity Nx Ny Nz p q =
      if p = q then modifiedIdentityWeight Ny p.2.1 else 0 := by
  rw [modifiedIdentity, Matrix.diagonal_apply]

/-- Kronecker-product factorization `Ĩ = I_x ⊗ₖ (W_y ⊗ₖ I_z)`. -/
theorem modifiedIdentity_eq_kronecker (Nx Ny Nz : ℕ) :
    modifiedIdentity Nx Ny Nz =
      (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
        (Matrix.diagonal (modifiedIdentityWeight Ny) ⊗ₖ
          (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ)) := by
  rw [← Matrix.diagonal_one (n := ZMod Nx), ← Matrix.diagonal_one (n := ZMod Nz),
    Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal]
  simp only [one_mul, mul_one, modifiedIdentity]

/-- `modifiedIdentity` is symmetric. -/
theorem isSymm_modifiedIdentity (Nx Ny Nz : ℕ) : (modifiedIdentity Nx Ny Nz).IsSymm :=
  Matrix.diagonal_transpose _

/-- `modifiedIdentity` is symmetric positive definite. -/
theorem posDef_modifiedIdentity (Nx Ny Nz : ℕ) : (modifiedIdentity Nx Ny Nz).PosDef :=
  Matrix.PosDef.diagonal fun p ↦ modifiedIdentityWeight_pos Ny p.2.1

/-- The 3D periodic discrete second-derivative matrix `D_{xx} = -h⁻² (L_x ⊗ I_y ⊗ I_z)` on
`StaggeredGrid3D Nx Ny Nz`. -/
noncomputable def staggeredDxx (Nx Ny Nz : ℕ) [NeZero Nx] (h : ℝ) :
    Matrix (StaggeredGrid3D Nx Ny Nz) (StaggeredGrid3D Nx Ny Nz) ℝ :=
  -(1 / h ^ 2) • (Matrix.periodicLaplacian Nx ⊗ₖ
    ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ)))

/-- The 3D Dirichlet discrete second-derivative matrix `D_{yy} = -h⁻² (I_x ⊗ L_y ⊗ I_z)` on
`StaggeredGrid3D Nx Ny Nz`, built from `Matrix.fvDirichletLaplacian`. -/
noncomputable def staggeredDyy (Nx Ny Nz : ℕ) (h : ℝ) :
    Matrix (StaggeredGrid3D Nx Ny Nz) (StaggeredGrid3D Nx Ny Nz) ℝ :=
  -(1 / h ^ 2) • ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
    (Matrix.fvDirichletLaplacian Ny ⊗ₖ (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ)))

/-- The 3D periodic discrete second-derivative matrix `D_{zz} = -h⁻² (I_x ⊗ I_y ⊗ L_z)` on
`StaggeredGrid3D Nx Ny Nz`. -/
noncomputable def staggeredDzz (Nx Ny Nz : ℕ) [NeZero Nz] (h : ℝ) :
    Matrix (StaggeredGrid3D Nx Ny Nz) (StaggeredGrid3D Nx Ny Nz) ℝ :=
  -(1 / h ^ 2) • ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
    ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) ⊗ₖ Matrix.periodicLaplacian Nz))

private lemma sum_eq_single_id {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    (∑ x : α, (if a = x then (1 : ℝ) else 0) * f x) = f a := by
  rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [Ne.symm hx])
    (fun ha ↦ (ha (Finset.mem_univ _)).elim)]
  simp

private lemma kronecker_mid_one_mulVec {α β γ : Type*} [Fintype α]
    [Fintype β] [Fintype γ]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (C : Matrix γ γ ℝ) (u : α × β × γ → ℝ)
    (i : α) (j : β) (k : γ) :
    ((A ⊗ₖ (B ⊗ₖ C)) *ᵥ u) (i, j, k) =
      ∑ x : α, ∑ y : β, ∑ z : γ, A i x * (B j y * C k z) * u (x, y, z) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]

/-- Stencil action of `staggeredDxx`:
`(D_{xx} *ᵥ u)(i, j, k) = (u(i + 1, j, k) - 2 u(i, j, k) + u(i - 1, j, k)) / h²`. -/
theorem staggeredDxx_mulVec (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ)
    (u : StaggeredGrid3D Nx Ny Nz → ℝ) (i : ZMod Nx) (j : Fin Ny) (k : ZMod Nz) :
    (staggeredDxx Nx Ny Nz h *ᵥ u) (i, j, k) =
      (u (i + 1, j, k) - 2 * u (i, j, k) + u (i - 1, j, k)) / h ^ 2 := by
  rw [staggeredDxx, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, kronecker_mid_one_mulVec]
  have hs : ∑ x : ZMod Nx, ∑ y : Fin Ny, ∑ z : ZMod Nz,
      Matrix.periodicLaplacian Nx i x * ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) j y *
        (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ) k z) * u (x, y, z) =
      (Matrix.periodicLaplacian Nx *ᵥ fun x ↦ u (x, j, k)) i := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [Matrix.one_apply, mul_assoc, ← Finset.mul_sum, sum_eq_single_id j, sum_eq_single_id k]
  rw [hs, Matrix.periodicLaplacian_mulVec]
  ring

private lemma staggeredDyy_mulVec_slice (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ)
    (u : StaggeredGrid3D Nx Ny Nz → ℝ) (i : ZMod Nx) (j : Fin Ny) (k : ZMod Nz) :
    (staggeredDyy Nx Ny Nz h *ᵥ u) (i, j, k) =
      -(1 / h ^ 2) * (Matrix.fvDirichletLaplacian Ny *ᵥ fun y ↦ u (i, y, k)) j := by
  rw [staggeredDyy, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, kronecker_mid_one_mulVec]
  congr 1; simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [Ne.symm hx])
    (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte]; rw [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single k (fun z _ hz ↦ by simp [Ne.symm hz])
    (fun hk ↦ (hk (Finset.mem_univ _)).elim)]; simp

/-- Bottom-wall stencil of `staggeredDyy` for `Ny ≥ 2`, matching homogeneous linear
ghost-cell extrapolation `boundarySecondDiff h 0 (u(i, 0, k)) (u(i, 1, k))`. -/
theorem staggeredDyy_mulVec_zero {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Nz] (hNy : 2 ≤ Ny) (h : ℝ)
    (u : StaggeredGrid3D Nx Ny Nz → ℝ) (i : ZMod Nx) (k : ZMod Nz) :
    (staggeredDyy Nx Ny Nz h *ᵥ u) (i, ⟨0, by omega⟩, k) =
      boundarySecondDiff h 0 (u (i, ⟨0, by omega⟩, k)) (u (i, ⟨1, by omega⟩, k)) := by
  rw [staggeredDyy_mulVec_slice, Matrix.fvDirichletLaplacian_mulVec_zero hNy,
    boundarySecondDiff_apply]; ring

/-- Top-wall stencil of `staggeredDyy` for `Ny ≥ 2`, matching homogeneous linear
ghost-cell extrapolation `boundarySecondDiff h 0 (u(i, Ny - 1, k)) (u(i, Ny - 2, k))`. -/
theorem staggeredDyy_mulVec_last {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Nz] (hNy : 2 ≤ Ny) (h : ℝ)
    (u : StaggeredGrid3D Nx Ny Nz → ℝ) (i : ZMod Nx) (k : ZMod Nz) :
    (staggeredDyy Nx Ny Nz h *ᵥ u) (i, ⟨Ny - 1, by omega⟩, k) =
      boundarySecondDiff h 0 (u (i, ⟨Ny - 1, by omega⟩, k)) (u (i, ⟨Ny - 2, by omega⟩, k)) := by
  rw [staggeredDyy_mulVec_slice, Matrix.fvDirichletLaplacian_mulVec_last hNy,
    boundarySecondDiff_apply]; ring

/-- Interior stencil of `staggeredDyy` (`0 < j.1`, `j.1 + 1 < Ny`):
`(D_{yy} *ᵥ u)(i, j, k) = (u(i, j - 1, k) - 2 u(i, j, k) + u(i, j + 1, k)) / h²`. -/
theorem staggeredDyy_mulVec_interior {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Nz] (h : ℝ)
    (u : StaggeredGrid3D Nx Ny Nz → ℝ) (i : ZMod Nx) (j : Fin Ny)
    (hj0 : 0 < j.1) (hjN : j.1 + 1 < Ny) (k : ZMod Nz) :
    (staggeredDyy Nx Ny Nz h *ᵥ u) (i, j, k) =
      (u (i, ⟨j.1 - 1, by omega⟩, k) - 2 * u (i, j, k) + u (i, ⟨j.1 + 1, hjN⟩, k)) / h ^ 2 := by
  rw [staggeredDyy_mulVec_slice, Matrix.fvDirichletLaplacian_mulVec_interior _ j hj0 hjN]; ring

/-- Stencil action of `staggeredDzz`:
`(D_{zz} *ᵥ u)(i, j, k) = (u(i, j, k + 1) - 2 u(i, j, k) + u(i, j, k - 1)) / h²`. -/
theorem staggeredDzz_mulVec (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ)
    (u : StaggeredGrid3D Nx Ny Nz → ℝ) (i : ZMod Nx) (j : Fin Ny) (k : ZMod Nz) :
    (staggeredDzz Nx Ny Nz h *ᵥ u) (i, j, k) =
      (u (i, j, k + 1) - 2 * u (i, j, k) + u (i, j, k - 1)) / h ^ 2 := by
  rw [staggeredDzz, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, kronecker_mid_one_mulVec]
  have hs : ∑ x : ZMod Nx, ∑ y : Fin Ny, ∑ z : ZMod Nz,
      (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) i x *
        ((1 : Matrix (Fin Ny) (Fin Ny) ℝ) j y * Matrix.periodicLaplacian Nz k z) * u (x, y, z) =
      (Matrix.periodicLaplacian Nz *ᵥ fun z ↦ u (i, j, z)) k := by
    simp_rw [Matrix.one_apply, mul_assoc, ← Finset.mul_sum, sum_eq_single_id i,
      sum_eq_single_id j, Matrix.mulVec, dotProduct]
  rw [hs, Matrix.periodicLaplacian_mulVec]; ring

/-- The modified discrete Laplacian `Δ̃_h = Ĩ D_{xx} + D_{yy} + Ĩ D_{zz}` on
`StaggeredGrid3D Nx Ny Nz`. -/
noncomputable def modifiedDiscreteLaplacian (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ) :
    Matrix (StaggeredGrid3D Nx Ny Nz) (StaggeredGrid3D Nx Ny Nz) ℝ :=
  modifiedIdentity Nx Ny Nz * staggeredDxx Nx Ny Nz h +
    staggeredDyy Nx Ny Nz h +
    modifiedIdentity Nx Ny Nz * staggeredDzz Nx Ny Nz h

/-- Definitional expansion of `modifiedDiscreteLaplacian`. -/
theorem modifiedDiscreteLaplacian_def (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ) :
    modifiedDiscreteLaplacian Nx Ny Nz h =
      modifiedIdentity Nx Ny Nz * staggeredDxx Nx Ny Nz h +
        staggeredDyy Nx Ny Nz h +
        modifiedIdentity Nx Ny Nz * staggeredDzz Nx Ny Nz h := by rfl

/-- The modified implicit Helmholtz operator `Ĩ - (α k) Δ̃_h` arising in the boundary-corrected
timestepping scheme. -/
noncomputable def modifiedHelmholtz (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h α k : ℝ) :
    Matrix (StaggeredGrid3D Nx Ny Nz) (StaggeredGrid3D Nx Ny Nz) ℝ :=
  modifiedIdentity Nx Ny Nz - (α * k) • modifiedDiscreteLaplacian Nx Ny Nz h

/-- Definitional expansion of `modifiedHelmholtz`. -/
theorem modifiedHelmholtz_def (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h α k : ℝ) :
    modifiedHelmholtz Nx Ny Nz h α k =
      modifiedIdentity Nx Ny Nz - (α * k) • modifiedDiscreteLaplacian Nx Ny Nz h := by rfl

/-- Right-hand side `(Ĩ + (1 - α) k Δ̃_h) u^{n-1} + B_h γ + Ĩ f` of a stage of the
boundary-corrected staggered-grid timestepping scheme (`correction.tex:59-61`). -/
noncomputable def modifiedTimestepRHS {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Nz] (α k h : ℝ)
    (uPrev bdyTerm force : StaggeredGrid3D Nx Ny Nz → ℝ) : StaggeredGrid3D Nx Ny Nz → ℝ :=
  (modifiedIdentity Nx Ny Nz + ((1 - α) * k) • modifiedDiscreteLaplacian Nx Ny Nz h) *ᵥ uPrev +
    bdyTerm + modifiedIdentity Nx Ny Nz *ᵥ force

/-- Definitional expansion of `modifiedTimestepRHS`. -/
theorem modifiedTimestepRHS_def {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Nz] :
    modifiedTimestepRHS (Nx := Nx) (Ny := Ny) (Nz := Nz) =
      fun α k h uPrev bdyTerm force ↦
        (modifiedIdentity Nx Ny Nz +
            ((1 - α) * k) • modifiedDiscreteLaplacian Nx Ny Nz h) *ᵥ uPrev +
          bdyTerm + modifiedIdentity Nx Ny Nz *ᵥ force := by rfl

@[simp, grind =] theorem modifiedTimestepRHS_apply {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Nz]
    (α k h : ℝ) (uPrev bdyTerm force : StaggeredGrid3D Nx Ny Nz → ℝ)
    (p : StaggeredGrid3D Nx Ny Nz) :
    modifiedTimestepRHS α k h uPrev bdyTerm force p =
      ((modifiedIdentity Nx Ny Nz +
          ((1 - α) * k) • modifiedDiscreteLaplacian Nx Ny Nz h) *ᵥ uPrev) p +
        bdyTerm p + (modifiedIdentity Nx Ny Nz *ᵥ force) p := by rfl

private lemma modifiedIdentity_mul_staggeredDxx (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ) :
    modifiedIdentity Nx Ny Nz * staggeredDxx Nx Ny Nz h =
      -(1 / h ^ 2) • (Matrix.periodicLaplacian Nx ⊗ₖ
        (Matrix.diagonal (modifiedIdentityWeight Ny) ⊗ₖ
          (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ))) := by
  rw [modifiedIdentity_eq_kronecker, staggeredDxx, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

private lemma modifiedIdentity_mul_staggeredDzz (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ) :
    modifiedIdentity Nx Ny Nz * staggeredDzz Nx Ny Nz h =
      -(1 / h ^ 2) • ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
        (Matrix.diagonal (modifiedIdentityWeight Ny) ⊗ₖ Matrix.periodicLaplacian Nz)) := by
  rw [modifiedIdentity_eq_kronecker, staggeredDzz, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

private lemma isSymm_kronecker {m n : Type*} {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : (A ⊗ₖ B).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.kroneckerMap_transpose, hA.eq, hB.eq]

/-- Symmetry of the modified discrete Laplacian `Δ̃_h = Ĩ D_{xx} + D_{yy} + Ĩ D_{zz}`. -/
theorem isSymm_modifiedDiscreteLaplacian (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ) :
    (modifiedDiscreteLaplacian Nx Ny Nz h).IsSymm := by
  rw [modifiedDiscreteLaplacian_def, modifiedIdentity_mul_staggeredDxx, staggeredDyy,
    modifiedIdentity_mul_staggeredDzz]
  have h1z : (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ).IsSymm := Matrix.isSymm_one
  have h1x : (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ).IsSymm := Matrix.isSymm_one
  have hwy : (Matrix.diagonal (modifiedIdentityWeight Ny)).IsSymm := Matrix.diagonal_transpose _
  have h1 := isSymm_kronecker (Matrix.isSymm_periodicLaplacian Nx) (isSymm_kronecker hwy h1z)
  have h2 := isSymm_kronecker h1x (isSymm_kronecker (Matrix.isSymm_fvDirichletLaplacian Ny) h1z)
  have h3 := isSymm_kronecker h1x (isSymm_kronecker hwy (Matrix.isSymm_periodicLaplacian Nz))
  exact ((h1.smul _).add (h2.smul _)).add (h3.smul _)

private lemma sum_diag_eq {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) (a : α)
    (f : α → ℝ) :
    (∑ x : α, Matrix.diagonal d a x * f x) = d a * f a := by
  rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [Matrix.diagonal_apply_ne _ hx.symm])
    (fun ha ↦ (ha (Finset.mem_univ _)).elim), Matrix.diagonal_apply_eq]

private lemma sum_one_eq {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    (∑ x : α, (1 : Matrix α α ℝ) a x * f x) = f a := by
  rw [← Matrix.diagonal_one, sum_diag_eq, one_mul]

private lemma posSemidef_modifiedX (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] :
    (Matrix.periodicLaplacian Nx ⊗ₖ
      (Matrix.diagonal (modifiedIdentityWeight Ny) ⊗ₖ
        (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ))).PosSemidef := by
  have hwy : (Matrix.diagonal (modifiedIdentityWeight Ny)).IsSymm := Matrix.diagonal_transpose _
  have hsym := isSymm_kronecker (Matrix.isSymm_periodicLaplacian Nx)
    (isSymm_kronecker hwy (Matrix.isSymm_one (n := ZMod Nz) (α := ℝ)))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsym) ?_
  intro u
  simp only [star_trivial, dotProduct, kronecker_mid_one_mulVec, Fintype.sum_prod_type]
  have hquad : ∀ i : ZMod Nx, ∀ j : Fin Ny, ∀ k : ZMod Nz,
      u (i, j, k) * ∑ x : ZMod Nx, ∑ y : Fin Ny, ∑ z : ZMod Nz, Matrix.periodicLaplacian Nx i x *
        (Matrix.diagonal (modifiedIdentityWeight Ny) j y *
          (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ) k z) * u (x, y, z) =
      modifiedIdentityWeight Ny j *
        (u (i, j, k) * (Matrix.periodicLaplacian Nx *ᵥ fun x ↦ u (x, j, k)) i) := fun i j k ↦ by
    have hs : ∑ x : ZMod Nx, ∑ y : Fin Ny, ∑ z : ZMod Nz, Matrix.periodicLaplacian Nx i x *
        (Matrix.diagonal (modifiedIdentityWeight Ny) j y *
          (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ) k z) * u (x, y, z) =
        modifiedIdentityWeight Ny j * (Matrix.periodicLaplacian Nx *ᵥ fun x ↦ u (x, j, k)) i := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_diag_eq _ j, sum_one_eq k]; ring
    rw [hs]; ring
  simp_rw [hquad]; rw [Finset.sum_comm]; refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_nonneg fun k _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  exact mul_nonneg (modifiedIdentityWeight_pos Ny j).le <| by
    simpa only [star_trivial, dotProduct] using
      (Matrix.posSemidef_periodicLaplacian Nx).dotProduct_mulVec_nonneg (fun i ↦ u (i, j, k))

private lemma posSemidef_modifiedZ (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] :
    ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
      (Matrix.diagonal (modifiedIdentityWeight Ny) ⊗ₖ Matrix.periodicLaplacian Nz)).PosSemidef := by
  have hwy : (Matrix.diagonal (modifiedIdentityWeight Ny)).IsSymm := Matrix.diagonal_transpose _
  have hsym := isSymm_kronecker (Matrix.isSymm_one (n := ZMod Nx) (α := ℝ))
    (isSymm_kronecker hwy (Matrix.isSymm_periodicLaplacian Nz))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hsym) ?_
  intro u
  simp only [star_trivial, dotProduct, kronecker_mid_one_mulVec, Fintype.sum_prod_type]
  have hquad : ∀ i : ZMod Nx, ∀ j : Fin Ny, ∀ k : ZMod Nz,
      u (i, j, k) * ∑ x : ZMod Nx, ∑ y : Fin Ny, ∑ z : ZMod Nz,
        (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) i x * (Matrix.diagonal (modifiedIdentityWeight Ny) j y *
          Matrix.periodicLaplacian Nz k z) * u (x, y, z) =
      modifiedIdentityWeight Ny j *
        (u (i, j, k) * (Matrix.periodicLaplacian Nz *ᵥ fun z ↦ u (i, j, z)) k) := fun i j k ↦ by
    have hs : ∑ x : ZMod Nx, ∑ y : Fin Ny, ∑ z : ZMod Nz, (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) i x *
        (Matrix.diagonal (modifiedIdentityWeight Ny) j y *
          Matrix.periodicLaplacian Nz k z) * u (x, y, z) =
        modifiedIdentityWeight Ny j * (Matrix.periodicLaplacian Nz *ᵥ fun z ↦ u (i, j, z)) k := by
      simp_rw [mul_assoc, ← Finset.mul_sum, sum_one_eq i, sum_diag_eq _ j, Matrix.mulVec,
        dotProduct]
    rw [hs]; ring
  simp_rw [hquad]; refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  exact mul_nonneg (modifiedIdentityWeight_pos Ny j).le <| by
    simpa only [star_trivial, dotProduct] using
      (Matrix.posSemidef_periodicLaplacian Nz).dotProduct_mulVec_nonneg (fun k ↦ u (i, j, k))

private lemma posDef_staggeredYCore (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] :
    ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
      (Matrix.fvDirichletLaplacian Ny ⊗ₖ (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ))).PosDef := by
  have hsym := isSymm_kronecker (Matrix.isSymm_one (n := ZMod Nx) (α := ℝ))
    (isSymm_kronecker (Matrix.isSymm_fvDirichletLaplacian Ny)
      (Matrix.isSymm_one (n := ZMod Nz) (α := ℝ)))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsym) ?_
  intro u hu; obtain ⟨⟨i₀, j₀, k₀⟩, hp⟩ := Function.ne_iff.mp hu
  simp only [star_trivial, dotProduct, kronecker_mid_one_mulVec, Fintype.sum_prod_type]
  have hquad : ∀ i : ZMod Nx, ∀ j : Fin Ny, ∀ k : ZMod Nz,
      u (i, j, k) * ∑ x : ZMod Nx, ∑ y : Fin Ny, ∑ z : ZMod Nz,
        (1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) i x *
          (Matrix.fvDirichletLaplacian Ny j y * (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ) k z) *
          u (x, y, z) =
      u (i, j, k) * (Matrix.fvDirichletLaplacian Ny *ᵥ fun y ↦ u (i, y, k)) j := fun i j k ↦ by
    congr 1; simp_rw [mul_assoc, ← Finset.mul_sum, sum_one_eq i, sum_one_eq k, Matrix.mulVec,
      dotProduct]
  have hswap : ∀ i : ZMod Nx, ∑ j : Fin Ny, ∑ k : ZMod Nz,
      u (i, j, k) * (Matrix.fvDirichletLaplacian Ny *ᵥ fun y ↦ u (i, y, k)) j =
      ∑ k : ZMod Nz, dotProduct (fun y ↦ u (i, y, k))
        (Matrix.fvDirichletLaplacian Ny *ᵥ fun y ↦ u (i, y, k)) := fun i ↦ by
    rw [Finset.sum_comm]; rfl
  simp_rw [hquad, hswap]
  have hnn : ∀ i k, 0 ≤ dotProduct (fun y ↦ u (i, y, k))
      (Matrix.fvDirichletLaplacian Ny *ᵥ fun y ↦ u (i, y, k)) := fun i k ↦ by
    simpa only [star_trivial] using
      (Matrix.posDef_fvDirichletLaplacian Ny).posSemidef.dotProduct_mulVec_nonneg _
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hnn i k) ⟨i₀, Finset.mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun k _ ↦ hnn i₀ k) ⟨k₀, Finset.mem_univ _, ?_⟩
  simpa only [star_trivial] using
    (Matrix.posDef_fvDirichletLaplacian Ny).dotProduct_mulVec_pos fun h0 ↦ hp (congrFun h0 j₀)

/-- For `h > 0`, `-Δ̃_h` is symmetric positive definite on `StaggeredGrid3D Nx Ny Nz`. -/
theorem posDef_neg_modifiedDiscreteLaplacian (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz]
    {h : ℝ} (hh : 0 < h) : (-modifiedDiscreteLaplacian Nx Ny Nz h).PosDef := by
  have heq : -modifiedDiscreteLaplacian Nx Ny Nz h =
      (1 / h ^ 2) • (Matrix.periodicLaplacian Nx ⊗ₖ
        (Matrix.diagonal (modifiedIdentityWeight Ny) ⊗ₖ (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ))) +
      (1 / h ^ 2) • ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
        (Matrix.fvDirichletLaplacian Ny ⊗ₖ (1 : Matrix (ZMod Nz) (ZMod Nz) ℝ))) +
      (1 / h ^ 2) • ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ
        (Matrix.diagonal (modifiedIdentityWeight Ny) ⊗ₖ Matrix.periodicLaplacian Nz)) := by
    rw [modifiedDiscreteLaplacian_def, modifiedIdentity_mul_staggeredDxx, staggeredDyy,
      modifiedIdentity_mul_staggeredDzz]; simp only [neg_smul, neg_add, neg_neg]
  rw [heq]; have hinv : (0 : ℝ) < 1 / h ^ 2 := by positivity
  convert (((posDef_staggeredYCore Nx Ny Nz).smul hinv).add_posSemidef
    ((posSemidef_modifiedX Nx Ny Nz).smul hinv.le)).add_posSemidef
    ((posSemidef_modifiedZ Nx Ny Nz).smul hinv.le) using 1
  abel

/-- **Helmholtz SPD theorem**: for `h > 0`, `0 ≤ α`, and `0 ≤ k`, `Ĩ - (α k) Δ̃_h` is SPD. -/
theorem posDef_modifiedHelmholtz (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz]
    {h α k : ℝ} (hh : 0 < h) (hα : 0 ≤ α) (hk : 0 ≤ k) :
    (modifiedHelmholtz Nx Ny Nz h α k).PosDef := by
  have heq : modifiedHelmholtz Nx Ny Nz h α k =
      modifiedIdentity Nx Ny Nz + (α * k) • (-modifiedDiscreteLaplacian Nx Ny Nz h) := by
    rw [modifiedHelmholtz_def, smul_neg, sub_eq_add_neg]
  rw [heq]; exact (posDef_modifiedIdentity Nx Ny Nz).add_posSemidef
    ((posDef_neg_modifiedDiscreteLaplacian Nx Ny Nz hh).posSemidef.smul (mul_nonneg hα hk))

/-- Invertibility of `Ĩ - (α k) Δ̃_h` for `h > 0`, `0 ≤ α`, `0 ≤ k`. -/
theorem isUnit_modifiedHelmholtz (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz]
    {h α k : ℝ} (hh : 0 < h) (hα : 0 ≤ α) (hk : 0 ≤ k) :
    IsUnit (modifiedHelmholtz Nx Ny Nz h α k) :=
  (posDef_modifiedHelmholtz Nx Ny Nz hh hα hk).isUnit

/-- Unique solvability of the boundary-corrected staggered-grid timestepping stage
`(Ĩ - α k Δ̃_h) u^n = (Ĩ + (1 - α) k Δ̃_h) u^{n-1} + B_h γ + Ĩ f` (`correction.tex:59-61`). -/
theorem existsUnique_modifiedTimestep {Nx Ny Nz : ℕ} [NeZero Nx] [NeZero Nz]
    {h α k : ℝ} (hh : 0 < h) (hα : 0 ≤ α) (hk : 0 ≤ k)
    (uPrev bdyTerm force : StaggeredGrid3D Nx Ny Nz → ℝ) :
    ∃! uNext : StaggeredGrid3D Nx Ny Nz → ℝ,
      modifiedHelmholtz Nx Ny Nz h α k *ᵥ uNext =
        modifiedTimestepRHS α k h uPrev bdyTerm force := by
  have hpd := posDef_modifiedHelmholtz Nx Ny Nz hh hα hk
  obtain ⟨uNext, hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hpd.isUnit
    (modifiedTimestepRHS α k h uPrev bdyTerm force)
  exact ⟨uNext, hu, fun v hv ↦ hpd.mulVec_injective (hv.trans hu.symm)⟩

/-- Row-wise inverse modified-identity scaling (`4 / 3` at `j = 0` or `j + 1 = Ny`, `1` elsewhere)
applied to `D_{yy}` alone. -/
noncomputable def naiveBoundaryScaledDyy (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ) :
    Matrix (StaggeredGrid3D Nx Ny Nz) (StaggeredGrid3D Nx Ny Nz) ℝ :=
  Matrix.diagonal
      (fun p : StaggeredGrid3D Nx Ny Nz ↦
        if p.2.1.1 = 0 ∨ p.2.1.1 + 1 = Ny then (4 / 3 : ℝ) else 1) *
    staggeredDyy Nx Ny Nz h

/-- Naive boundary-corrected Laplacian `D_{xx} + D_{yy}^{4/3} + D_{zz}`. -/
noncomputable def naiveBoundaryScaledLaplacian (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ) :
    Matrix (StaggeredGrid3D Nx Ny Nz) (StaggeredGrid3D Nx Ny Nz) ℝ :=
  staggeredDxx Nx Ny Nz h + naiveBoundaryScaledDyy Nx Ny Nz h + staggeredDzz Nx Ny Nz h

private lemma staggeredDyy_entry_01 {Nx Ny Nz : ℕ} (hNy : 2 ≤ Ny) (h : ℝ) :
    staggeredDyy Nx Ny Nz h (0, ⟨0, by omega⟩, 0) (0, ⟨1, by omega⟩, 0) = 1 / h ^ 2 ∧
      staggeredDyy Nx Ny Nz h (0, ⟨1, by omega⟩, 0) (0, ⟨0, by omega⟩, 0) = 1 / h ^ 2 := by
  simp [staggeredDyy, Matrix.fvDirichletLaplacian_apply]

/-- Scaling both boundary rows (`j = 0` and `j + 1 = Ny`) of `D_{yy}` by `4 / 3` destroys
symmetry whenever `Ny ≥ 3` and `h ≠ 0`. -/
theorem not_isSymm_naiveBoundaryScale (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz]
    (hNy : 3 ≤ Ny) {h : ℝ} (hh : h ≠ 0) :
    ¬ (naiveBoundaryScaledLaplacian Nx Ny Nz h).IsSymm := by
  intro hsym
  let p : StaggeredGrid3D Nx Ny Nz := (0, ⟨0, by omega⟩, 0)
  let q : StaggeredGrid3D Nx Ny Nz := (0, ⟨1, by omega⟩, 0)
  have hne : (⟨0, by omega⟩ : Fin Ny) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hpq := congrArg (fun M : Matrix _ _ ℝ ↦ M p q) hsym.eq
  rw [Matrix.transpose_apply] at hpq
  change staggeredDxx Nx Ny Nz h q p +
      (naiveBoundaryScaledDyy Nx Ny Nz h) q p + staggeredDzz Nx Ny Nz h q p =
      staggeredDxx Nx Ny Nz h p q +
        (naiveBoundaryScaledDyy Nx Ny Nz h) p q + staggeredDzz Nx Ny Nz h p q at hpq
  have hx1 : staggeredDxx Nx Ny Nz h p q = 0 := by simp [staggeredDxx, p, q, hne]
  have hx2 : staggeredDxx Nx Ny Nz h q p = 0 := by simp [staggeredDxx, p, q, hne.symm]
  have hz1 : staggeredDzz Nx Ny Nz h p q = 0 := by simp [staggeredDzz, p, q, hne]
  have hz2 : staggeredDzz Nx Ny Nz h q p = 0 := by simp [staggeredDzz, p, q, hne.symm]
  have h01 := staggeredDyy_entry_01 (Nx := Nx) (Nz := Nz) (by omega : 2 ≤ Ny) h
  rw [hx1, hx2, hz1, hz2, zero_add, add_zero, zero_add, add_zero,
    naiveBoundaryScaledDyy, Matrix.diagonal_mul, Matrix.diagonal_mul] at hpq
  dsimp only [p, q] at hpq; rw [h01.1, h01.2] at hpq
  have hcond1 : ¬ ((1 : ℕ) = 0 ∨ 1 + 1 = Ny) := by omega
  simp only [hcond1, ↓reduceIte, one_mul] at hpq
  exact absurd (mul_right_cancel₀ (div_ne_zero one_ne_zero (pow_ne_zero 2 hh))
    (hpq.symm.trans (one_mul _).symm)) (by norm_num)

/-- Sharpness at `Ny = 2`: every row is a boundary row, so `naiveBoundaryScaledLaplacian` is
symmetric. -/
theorem isSymm_naiveBoundaryScale_two (Nx Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ) :
    (naiveBoundaryScaledLaplacian Nx 2 Nz h).IsSymm := by
  have hdiag : (Matrix.diagonal fun p : StaggeredGrid3D Nx 2 Nz ↦
      if p.2.1.1 = 0 ∨ p.2.1.1 + 1 = 2 then (4 / 3 : ℝ) else 1) = (4 / 3 : ℝ) • 1 := by
    ext p q; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rcases p.2.1 with ⟨j, hj⟩; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
  have hDyy : naiveBoundaryScaledDyy Nx 2 Nz h = (4 / 3 : ℝ) • staggeredDyy Nx 2 Nz h := by
    rw [naiveBoundaryScaledDyy, hdiag, Matrix.smul_mul, Matrix.one_mul]
  rw [naiveBoundaryScaledLaplacian, hDyy, staggeredDxx, staggeredDyy, staggeredDzz]
  have hx := isSymm_kronecker (Matrix.isSymm_periodicLaplacian Nx)
    (isSymm_kronecker (Matrix.isSymm_one (n := Fin 2)) (Matrix.isSymm_one (n := ZMod Nz)))
  have hy := isSymm_kronecker (Matrix.isSymm_one (n := ZMod Nx))
    (isSymm_kronecker (Matrix.isSymm_fvDirichletLaplacian 2) (Matrix.isSymm_one (n := ZMod Nz)))
  have hz := isSymm_kronecker (Matrix.isSymm_one (n := ZMod Nx))
    (isSymm_kronecker (Matrix.isSymm_one (n := Fin 2)) (Matrix.isSymm_periodicLaplacian Nz))
  exact ((hx.smul _).add ((hy.smul _).smul _)).add (hz.smul _)

/-- Scaling only the lower boundary row `j = 0` of `D_{yy}` by `4 / 3` (leaving `j ≥ 1`
unscaled). -/
noncomputable def lowerBoundaryScaledDyy (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz] (h : ℝ) :
    Matrix (StaggeredGrid3D Nx Ny Nz) (StaggeredGrid3D Nx Ny Nz) ℝ :=
  Matrix.diagonal (fun p : StaggeredGrid3D Nx Ny Nz ↦ if p.2.1.1 = 0 then (4 / 3 : ℝ) else 1) *
    staggeredDyy Nx Ny Nz h

/-- Scaling only the lower boundary row `j = 0` of `D_{yy}` by `4 / 3` destroys symmetry for
every `Ny ≥ 2` and `h ≠ 0`. -/
theorem not_isSymm_lowerBoundaryScale (Nx Ny Nz : ℕ) [NeZero Nx] [NeZero Nz]
    (hNy : 2 ≤ Ny) {h : ℝ} (hh : h ≠ 0) :
    ¬ (lowerBoundaryScaledDyy Nx Ny Nz h).IsSymm := by
  intro hsym
  let p : StaggeredGrid3D Nx Ny Nz := (0, ⟨0, by omega⟩, 0)
  let q : StaggeredGrid3D Nx Ny Nz := (0, ⟨1, by omega⟩, 0)
  have hpq := congrArg (fun M : Matrix _ _ ℝ ↦ M p q) hsym.eq
  have h01 := staggeredDyy_entry_01 (Nx := Nx) (Nz := Nz) hNy h
  rw [Matrix.transpose_apply, lowerBoundaryScaledDyy, Matrix.diagonal_mul,
    Matrix.diagonal_mul] at hpq
  dsimp only [p, q] at hpq; rw [h01.1, h01.2] at hpq
  simp only [one_ne_zero, ↓reduceIte, one_mul] at hpq
  exact absurd (mul_right_cancel₀ (div_ne_zero one_ne_zero (pow_ne_zero 2 hh))
    (hpq.symm.trans (one_mul _).symm)) (by norm_num)

end ModifiedHelmholtzSPD

/-! ### 2. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on a `2 × 3 × 2` staggered grid: `Ĩ - (1 / 2) Δ̃₁` is SPD and
invertible, every boundary-corrected stage has a unique solution, while naive `4 / 3` scaling is
not symmetric. -/
theorem posDef_modifiedHelmholtz_witness :
    (modifiedHelmholtz 2 3 2 1 1 (1 / 2)).PosDef ∧
      IsUnit (modifiedHelmholtz 2 3 2 1 1 (1 / 2)) ∧
      (∃! uNext : StaggeredGrid3D 2 3 2 → ℝ,
        modifiedHelmholtz 2 3 2 1 1 (1 / 2) *ᵥ uNext =
          modifiedTimestepRHS 1 (1 / 2) 1 0 0 0) ∧
      ¬ (naiveBoundaryScaledLaplacian 2 3 2 1).IsSymm :=
  ⟨posDef_modifiedHelmholtz 2 3 2 one_pos zero_le_one (by norm_num),
    isUnit_modifiedHelmholtz 2 3 2 one_pos zero_le_one (by norm_num),
    existsUnique_modifiedTimestep one_pos zero_le_one (by norm_num) 0 0 0,
    not_isSymm_naiveBoundaryScale 2 3 2 (by omega) one_ne_zero⟩

end Witnesses

end Papers.arxiv_2108_09396
