module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongjie Lu, "A sparse approximate inverse
   for triangular matrices based on Jacobi iteration", arXiv:2106.12836v2,
   https://arxiv.org/abs/2106.12836. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian3D
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.PreconditionedCG
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.LinearAlgebra.FastDiagonalization
import Mathlib.Analysis.Matrix.Order

/-!
# 3D Dirichlet Laplacian Discretization, Eigenpairs, and Iterative Solver Convergence

Formalization of the continuous and seven-point finite-difference 3D Dirichlet Laplacian
problems, exact eigenpairs, Rayleigh quotients, LOBPCG Ritz interlacing, and split- and
left-preconditioned Conjugate Gradient convergence theorems from Section 4 (Equations (8)–(9)
and Section 4.4) of Zhongjie Lu, *A sparse approximate inverse for triangular
matrices based on Jacobi iteration* (`arXiv:2106.12836v2`, updated `2021-11-18`; initial `v1`
submitted `2021-06-24`), under standard Lean axioms.

Built on `PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian3D`,
`PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.PreconditionedCG`,
`PaperLib.Analysis.Matrix.Interlacing`, and
`PaperLib.NumericalAnalysis.LinearAlgebra.FastDiagonalization`.

## Main declarations

* **Kronecker sums & 3D finite-difference Dirichlet Laplacian**: `posDef_kroneckerSum`,
  `posDef_kroneckerSum3`, `dirichletLaplacian3D`, `dirichletLaplacian3D_apply`,
  `dirichletLaplacian3D_apply_diag`, `dirichletLaplacian3D_apply_adj_fst`,
  `dirichletLaplacian3D_apply_adj_snd`, `dirichletLaplacian3D_apply_adj_trd`,
  `isSymm_dirichletLaplacian3D`, `posDef_dirichletLaplacian3D`, `isUnit_dirichletLaplacian3D`,
  `dirichletLaplacian3D_hundred`.
* **Discrete and continuous 3D Dirichlet eigenpairs**: `dirichletLaplacian3DEig`,
  `dirichletLaplacian3DMode`, `dirichletLaplacian3DEig_pos`, `dirichletLaplacian3DMode_ne_zero`,
  `mulVec_dirichletLaplacian3D_mode`, `dirichletEigenfunction3D`,
  `dirichletEigenfunction3D_eq_zero_on_boundary`, `dirichletEigenfunction3D_eq_zero_on_frontier`,
  `neg_laplacian_dirichletEigenfunction3D`, `dirichletEigenfunction3D_grid_eq_mode`.
* **Rayleigh quotient, LOBPCG interlacing, & CG/PCG convergence**:
  `dirichletLaplacian3D_rayleighQuotient_mode`, `dirichletLaplacian3D_ritz_interlace`,
  `dirichletLaplacian3D_cg_convergence`, `dirichletLaplacian3D_splitPrecond_cg_convergence`,
  `dirichletLaplacian3D_leftPrecond_cg_energy_minimality`,
  `dirichletLaplacian3D_leftPrecond_cg_chebyshev`,
  `dirichletLaplacian3D_leftPrecond_cg_l2CondNumber`,
  `dirichletLaplacian3D_leftPrecond_cg_termination`.

## Source correspondence

Corresponds to `SAIT.tex`, Section 4 (lines 615–668 & 943–961):
* Continuous Dirichlet problem, Equation (8) (lines 622–633): `dirichletEigenfunction3D`,
  `dirichletEigenfunction3D_eq_zero_on_boundary`, `dirichletEigenfunction3D_eq_zero_on_frontier`,
  `neg_laplacian_dirichletEigenfunction3D`.
* Seven-point 3D finite-difference discretization, Equation (9) (lines 634–648):
  `posDef_kroneckerSum`, `posDef_kroneckerSum3`, `dirichletLaplacian3D`,
  `isSymm_dirichletLaplacian3D`, `posDef_dirichletLaplacian3D`, `isUnit_dirichletLaplacian3D`,
  `dirichletLaplacian3DEig`, `dirichletLaplacian3DMode`, `mulVec_dirichletLaplacian3D_mode`,
  `dirichletEigenfunction3D_grid_eq_mode`, `dirichletLaplacian3D_hundred`.
* PCG and LOBPCG solvers (lines 649–651 & Section 4.4, lines 943–961):
  `dirichletLaplacian3D_rayleighQuotient_mode`, `dirichletLaplacian3D_ritz_interlace`,
  `dirichletLaplacian3D_cg_convergence`, `dirichletLaplacian3D_splitPrecond_cg_convergence`,
  `dirichletLaplacian3D_leftPrecond_cg_energy_minimality`,
  `dirichletLaplacian3D_leftPrecond_cg_chebyshev`,
  `dirichletLaplacian3D_leftPrecond_cg_l2CondNumber`,
  `dirichletLaplacian3D_leftPrecond_cg_termination`.
-/

public section

namespace Papers.arxiv_2106_12836

open InnerProductSpace
open scoped Matrix Kronecker MatrixOrder

/-! ### 1. Kronecker sums and 3D finite-difference Dirichlet Laplacian -/

section DiscreteOperator

/-- Two-factor Kronecker sum of positive-definite matrices is positive definite. -/
theorem posDef_kroneckerSum {a b R : Type*} [DecidableEq a] [DecidableEq b]
    [Ring R] [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R]
    {A : Matrix a a R} {B : Matrix b b R} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.kroneckerSum A B).PosDef := by
  have h3 : (Matrix.kroneckerSum3 (0 : Matrix (Fin 1) (Fin 1) R) A B).PosDef :=
    Matrix.PosDef.kroneckerSum3_of_posSemidef_left_posDef
      Matrix.PosSemidef.zero hA.posSemidef hB
  have heq : Matrix.kroneckerSum A B =
      (Matrix.kroneckerSum3 (0 : Matrix (Fin 1) (Fin 1) R) A B).submatrix
        (fun p : a × b ↦ ((0, p.1), p.2)) (fun p : a × b ↦ ((0, p.1), p.2)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.kroneckerSum3_apply, Matrix.kroneckerSum_apply]
  rw [heq]
  exact h3.submatrix fun p q h ↦ Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2

/-- Three-factor Kronecker sum of positive-definite matrices is positive definite. -/
theorem posDef_kroneckerSum3 {a b c R : Type*} [DecidableEq a] [DecidableEq b] [DecidableEq c]
    [Ring R] [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R]
    {A : Matrix a a R} {B : Matrix b b R} {C : Matrix c c R}
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    (Matrix.kroneckerSum3 A B C).PosDef :=
  Matrix.PosDef.kroneckerSum3_of_posSemidef_left_posDef hA.posSemidef hB.posSemidef hC

/-- Seven-point 3D finite-difference Dirichlet Laplacian on an interior `(m × m) × m` uniform grid
with spacing `h`. -/
noncomputable abbrev dirichletLaplacian3D (m : ℕ) (h : ℝ) :
    Matrix ((Fin m × Fin m) × Fin m) ((Fin m × Fin m) × Fin m) ℝ :=
  Matrix.dirichletLaplacian3DCube m h

/-- Definitional expansion of `dirichletLaplacian3D`. -/
theorem dirichletLaplacian3D_def (m : ℕ) (h : ℝ) :
    dirichletLaplacian3D m h =
      Matrix.kroneckerSum3 (Matrix.dirichletLaplacian1D m h)
        (Matrix.dirichletLaplacian1D m h) (Matrix.dirichletLaplacian1D m h) :=
  Matrix.dirichletLaplacian3DCube_def m h

/-- Entrywise seven-point stencil formula for `dirichletLaplacian3D`. -/
theorem dirichletLaplacian3D_apply (m : ℕ) (h : ℝ) (p q : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3D m h p q =
      (if p.2 = q.2 then
        (if p.1.2 = q.1.2 then Matrix.dirichletLaplacian1D m h p.1.1 q.1.1 else 0) +
          (if p.1.1 = q.1.1 then Matrix.dirichletLaplacian1D m h p.1.2 q.1.2 else 0)
      else 0) +
      (if p.1 = q.1 then Matrix.dirichletLaplacian1D m h p.2 q.2 else 0) :=
  Matrix.dirichletLaplacian3DCube_apply m h p q

/-- Main-diagonal entry `6 / h ^ 2` of `dirichletLaplacian3D`. -/
theorem dirichletLaplacian3D_apply_diag (m : ℕ) (h : ℝ) (p : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3D m h p p = 6 / h ^ 2 :=
  Matrix.dirichletLaplacian3DCube_apply_diag m h p

/-- Off-diagonal entry `-1 / h ^ 2` along adjacent first-axis grid neighbors. -/
theorem dirichletLaplacian3D_apply_adj_fst (m : ℕ) (h : ℝ) {i₁ j₁ : Fin m}
    (hadj : i₁.1 + 1 = j₁.1 ∨ j₁.1 + 1 = i₁.1) (i₂ i₃ : Fin m) :
    dirichletLaplacian3D m h ((i₁, i₂), i₃) ((j₁, i₂), i₃) = -1 / h ^ 2 :=
  Matrix.dirichletLaplacian3DCube_apply_adj_fst m h hadj i₂ i₃

/-- Off-diagonal entry `-1 / h ^ 2` along adjacent second-axis grid neighbors. -/
theorem dirichletLaplacian3D_apply_adj_snd (m : ℕ) (h : ℝ) (i₁ : Fin m) {i₂ j₂ : Fin m}
    (hadj : i₂.1 + 1 = j₂.1 ∨ j₂.1 + 1 = i₂.1) (i₃ : Fin m) :
    dirichletLaplacian3D m h ((i₁, i₂), i₃) ((i₁, j₂), i₃) = -1 / h ^ 2 :=
  Matrix.dirichletLaplacian3DCube_apply_adj_snd m h i₁ hadj i₃

/-- Off-diagonal entry `-1 / h ^ 2` along adjacent third-axis grid neighbors. -/
theorem dirichletLaplacian3D_apply_adj_trd (m : ℕ) (h : ℝ) (i₁ i₂ : Fin m) {i₃ j₃ : Fin m}
    (hadj : i₃.1 + 1 = j₃.1 ∨ j₃.1 + 1 = i₃.1) :
    dirichletLaplacian3D m h ((i₁, i₂), i₃) ((i₁, i₂), j₃) = -1 / h ^ 2 :=
  Matrix.dirichletLaplacian3DCube_apply_adj_trd m h i₁ i₂ hadj

/-- `dirichletLaplacian3D m h` is symmetric for every `m` and `h`. -/
theorem isSymm_dirichletLaplacian3D (m : ℕ) (h : ℝ) : (dirichletLaplacian3D m h).IsSymm :=
  Matrix.isSymm_dirichletLaplacian3DCube m h

/-- `dirichletLaplacian3D m h` is symmetric positive definite whenever `h ≠ 0`. -/
theorem posDef_dirichletLaplacian3D (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (dirichletLaplacian3D m h).PosDef :=
  Matrix.posDef_dirichletLaplacian3DCube m hh

/-- `dirichletLaplacian3D m h` is invertible (`IsUnit`) whenever `h ≠ 0`. -/
theorem isUnit_dirichletLaplacian3D (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (dirichletLaplacian3D m h) :=
  Matrix.isUnit_dirichletLaplacian3DCube m hh

/-- The `102 × 102 × 102` uniform-grid Dirichlet Laplacian on `[0, 1]³` (`m = 100` interior points
per axis, `h = 1 / 101`) has `10 ^ 6` rows/columns and is SPD and invertible. -/
theorem dirichletLaplacian3D_hundred :
    Fintype.card ((Fin 100 × Fin 100) × Fin 100) = 10 ^ 6 ∧
      (dirichletLaplacian3D 100 (1 / 101 : ℝ)).IsSymm ∧
      (dirichletLaplacian3D 100 (1 / 101 : ℝ)).PosDef ∧
      IsUnit (dirichletLaplacian3D 100 (1 / 101 : ℝ)) := by
  refine ⟨?_, isSymm_dirichletLaplacian3D 100 (1 / 101),
    posDef_dirichletLaplacian3D 100 (by norm_num), isUnit_dirichletLaplacian3D 100 (by norm_num)⟩
  simp [Fintype.card_prod]

end DiscreteOperator

/-! ### 2. Discrete and continuous 3D Dirichlet eigenpairs -/

section Eigenpairs

/-- Eigenvalues of `dirichletLaplacian3D m h` indexed by `(Fin m × Fin m) × Fin m`. -/
noncomputable abbrev dirichletLaplacian3DEig (m : ℕ) (h : ℝ) (k : (Fin m × Fin m) × Fin m) : ℝ :=
  Matrix.dirichletLaplacian3DCubeEig m h k

/-- Definitional expansion of `dirichletLaplacian3DEig`. -/
theorem dirichletLaplacian3DEig_def (m : ℕ) (h : ℝ) (k : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3DEig m h k =
      (1 / h ^ 2) * (Matrix.poissonTridiagEig m k.1.1 + Matrix.poissonTridiagEig m k.1.2 +
        Matrix.poissonTridiagEig m k.2) :=
  Matrix.dirichletLaplacian3DCubeEig_def m h k

/-- Product of 1D discrete sine modes forming an eigenvector of `dirichletLaplacian3D m h`. -/
noncomputable abbrev dirichletLaplacian3DMode (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    (Fin m × Fin m) × Fin m → ℝ :=
  Matrix.dirichletLaplacian3DCubeMode m k

/-- Definitional expansion of `dirichletLaplacian3DMode`. -/
theorem dirichletLaplacian3DMode_def (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3DMode m k =
      fun p ↦ Matrix.discreteSineMode m k.1.1 p.1.1 * Matrix.discreteSineMode m k.1.2 p.1.2 *
        Matrix.discreteSineMode m k.2 p.2 :=
  Matrix.dirichletLaplacian3DCubeMode_def m k

/-- Entrywise formula for `dirichletLaplacian3DMode`. -/
theorem dirichletLaplacian3DMode_apply (m : ℕ) (k p : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3DMode m k p =
      Matrix.discreteSineMode m k.1.1 p.1.1 * Matrix.discreteSineMode m k.1.2 p.1.2 *
        Matrix.discreteSineMode m k.2 p.2 :=
  Matrix.dirichletLaplacian3DCubeMode_apply m k p

/-- Every eigenvalue `dirichletLaplacian3DEig m h k` is strictly positive whenever `h ≠ 0`. -/
theorem dirichletLaplacian3DEig_pos (m : ℕ) {h : ℝ} (hh : h ≠ 0)
    (k : (Fin m × Fin m) × Fin m) :
    0 < dirichletLaplacian3DEig m h k :=
  Matrix.dirichletLaplacian3DCubeEig_pos m hh k

/-- Every 3D tensor sine mode `dirichletLaplacian3DMode m k` is nonzero. -/
theorem dirichletLaplacian3DMode_ne_zero (m : ℕ) (k : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3DMode m k ≠ 0 :=
  Matrix.dirichletLaplacian3DCubeMode_ne_zero m k

/-- Exact discrete sine eigenpair relation `dirichletLaplacian3D m h *ᵥ u = λ • u`. -/
theorem mulVec_dirichletLaplacian3D_mode (m : ℕ) (h : ℝ) (k : (Fin m × Fin m) × Fin m) :
    dirichletLaplacian3D m h *ᵥ dirichletLaplacian3DMode m k =
      dirichletLaplacian3DEig m h k • dirichletLaplacian3DMode m k :=
  Matrix.mulVec_dirichletLaplacian3DCube_mode m h k

/-- Continuous 3D Dirichlet eigenfunction `sin(k₁ π x) sin(k₂ π y) sin(k₃ π z)` on `[0, 1]³`. -/
noncomputable abbrev dirichletEigenfunction3D (k₁ k₂ k₃ : ℕ) (x y z : ℝ) : ℝ :=
  Matrix.dirichletEigenfunction3D k₁ k₂ k₃ x y z

/-- Definitional expansion of `dirichletEigenfunction3D`. -/
theorem dirichletEigenfunction3D_def (k₁ k₂ k₃ : ℕ) (x y z : ℝ) :
    dirichletEigenfunction3D k₁ k₂ k₃ x y z =
      Real.sin (k₁ * Real.pi * x) * Real.sin (k₂ * Real.pi * y) *
        Real.sin (k₃ * Real.pi * z) :=
  Matrix.dirichletEigenfunction3D_def k₁ k₂ k₃ x y z

/-- Every continuous 3D sine mode vanishes identically on the faces of `[0, 1]³`. -/
theorem dirichletEigenfunction3D_eq_zero_on_boundary (k₁ k₂ k₃ : ℕ) {x y z : ℝ}
    (hbd : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 ∨ z = 0 ∨ z = 1) :
    dirichletEigenfunction3D k₁ k₂ k₃ x y z = 0 :=
  Matrix.dirichletEigenfunction3D_eq_zero_on_boundary k₁ k₂ k₃ hbd

/-- Every continuous 3D sine mode vanishes on `frontier ([0, 1] × [0, 1] × [0, 1])`. -/
theorem dirichletEigenfunction3D_eq_zero_on_frontier (k₁ k₂ k₃ : ℕ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ frontier (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    dirichletEigenfunction3D k₁ k₂ k₃ p.1 p.2.1 p.2.2 = 0 :=
  Matrix.dirichletEigenfunction3D_eq_zero_on_frontier k₁ k₂ k₃ hp

/-- Continuous 3D Dirichlet Laplacian eigenvalue PDE `-Δ u = ((k₁² + k₂² + k₃²) π²) u`. -/
theorem neg_laplacian_dirichletEigenfunction3D (k₁ k₂ k₃ : ℕ) (x y z : ℝ) :
    -(deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfunction3D k₁ k₂ k₃ s y z) t) x +
        deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfunction3D k₁ k₂ k₃ x s z) t) y +
        deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfunction3D k₁ k₂ k₃ x y s) t) z) =
      ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2 + (k₃ : ℝ) ^ 2) * Real.pi ^ 2 *
        dirichletEigenfunction3D k₁ k₂ k₃ x y z :=
  Matrix.neg_laplacian_dirichletEigenfunction3D k₁ k₂ k₃ x y z

/-- Sampling `dirichletEigenfunction3D` at the interior grid points with `h = 1 / (m + 1)`
recovers `dirichletLaplacian3DMode` identically. -/
theorem dirichletEigenfunction3D_grid_eq_mode (m : ℕ) (k p : (Fin m × Fin m) × Fin m) :
    let h : ℝ := 1 / ((m : ℝ) + 1)
    dirichletEigenfunction3D (k.1.1.1 + 1) (k.1.2.1 + 1) (k.2.1 + 1)
      ((p.1.1.1 + 1 : ℝ) * h) ((p.1.2.1 + 1 : ℝ) * h) ((p.2.1 + 1 : ℝ) * h) =
      dirichletLaplacian3DMode m k p :=
  Matrix.dirichletEigenfunction3D_grid_eq_mode m k p

end Eigenpairs

/-! ### 3. Rayleigh quotient, LOBPCG interlacing, and CG / PCG convergence -/

section SolversAndInterlacing

/-- The Rayleigh quotient of `dirichletLaplacian3D m h` at `dirichletLaplacian3DMode m k` equals
the eigenvalue `dirichletLaplacian3DEig m h k`. -/
theorem dirichletLaplacian3D_rayleighQuotient_mode (m : ℕ) (h : ℝ)
    (k : (Fin m × Fin m) × Fin m) :
    Matrix.rayleighQuotient (dirichletLaplacian3D m h) (dirichletLaplacian3DMode m k) =
      dirichletLaplacian3DEig m h k :=
  Matrix.dirichletLaplacian3DCube_rayleighQuotient_mode m h k

/-- **LOBPCG Rayleigh–Ritz eigenvalue interlacing**: for any `r`-dimensional orthonormal trial
basis `U` (`Uᵀ * U = 1`), the Ritz compression `Uᵀ * dirichletLaplacian3D m h * U` interlaces
`dirichletLaplacian3D m h`. -/
theorem dirichletLaplacian3D_ritz_interlace (m r : ℕ) (h : ℝ)
    {U : Matrix ((Fin m × Fin m) × Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    Matrix.Interlaces
      (Matrix.isHermitian_conjTranspose_mul_mul U (isSymm_dirichletLaplacian3D m h))
      (isSymm_dirichletLaplacian3D m h) :=
  Matrix.Interlaces.conjTranspose_mul_mul (isSymm_dirichletLaplacian3D m h)
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hU)

private lemma posDef_splitPrecond_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (hA : A.PosDef) (hP : IsUnit P) :
    (P⁻¹ * A * (P⁻¹)ᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr
      (Matrix.isUnit_nonsing_inv_iff.mpr hP))

open scoped Matrix.Norms.L2Operator in
/-- Conjugate Gradient and split-preconditioned Conjugate Gradient Chebyshev convergence rates for
the 3D Dirichlet Laplacian system `dirichletLaplacian3D m h * x = b`. -/
theorem dirichletLaplacian3D_cg_convergence {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0)
    (b x₀ : EuclideanSpace ℝ ((Fin m × Fin m) × Fin m)) (k : ℕ) :
    let A := dirichletLaplacian3D m h
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.cgIterate b x₀ k - x_star) ≤
      2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ k *
        A.energyNorm (x₀ - x_star) ∧
    ∀ P : Matrix ((Fin m × Fin m) × Fin m) ((Fin m × Fin m) × Fin m) ℝ, IsUnit P →
      let A_P := P⁻¹ * A * (P⁻¹)ᵀ
      let y_star := A_P⁻¹.toEuclideanLin (P⁻¹.toEuclideanLin b)
      A_P.energyNorm (A_P.cgIterate (P⁻¹.toEuclideanLin b) x₀ k - y_star) ≤
        2 * ((Real.sqrt A_P.l2CondNumber - 1) / (Real.sqrt A_P.l2CondNumber + 1)) ^ k *
          A_P.energyNorm (x₀ - y_star) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hA : (dirichletLaplacian3D m h).PosDef := posDef_dirichletLaplacian3D m hh
  exact ⟨Matrix.energyNorm_cgIterate_sub_le_l2CondNumber hA b x₀ k, fun P hP ↦
    Matrix.energyNorm_cgIterate_sub_le_l2CondNumber
      (posDef_splitPrecond_aux hA hP) (P⁻¹.toEuclideanLin b) x₀ k⟩

open scoped Matrix.Norms.L2Operator in
/-- Split-preconditioned Conjugate Gradient convergence rate for `dirichletLaplacian3D m h` with
arbitrary transformed right-hand side `b'` and initial guess `x₀`. -/
theorem dirichletLaplacian3D_splitPrecond_cg_convergence {m : ℕ} (hm : 1 ≤ m) {h : ℝ}
    (hh : h ≠ 0) {P : Matrix ((Fin m × Fin m) × Fin m) ((Fin m × Fin m) × Fin m) ℝ}
    (hP : IsUnit P) (b' x₀ : EuclideanSpace ℝ ((Fin m × Fin m) × Fin m)) (k : ℕ) :
    let A_P := P⁻¹ * dirichletLaplacian3D m h * (P⁻¹)ᵀ
    let y_star := A_P⁻¹.toEuclideanLin b'
    A_P.energyNorm (A_P.cgIterate b' x₀ k - y_star) ≤
      2 * ((Real.sqrt A_P.l2CondNumber - 1) / (Real.sqrt A_P.l2CondNumber + 1)) ^ k *
        A_P.energyNorm (x₀ - y_star) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact Matrix.energyNorm_cgIterate_sub_le_l2CondNumber
    (posDef_splitPrecond_aux (posDef_dirichletLaplacian3D m hh) hP) b' x₀ k

/-- **Energy-norm minimality of left-preconditioned CG**: for any SPD preconditioner `P`,
`(dirichletLaplacian3D m h).pcgIterate P⁻¹ b x₀ k` attains `IsLeast` `A`-energy error over the
left-preconditioned affine Krylov subspace `x₀ + 𝒦_k(P⁻¹ A, P⁻¹ (b - A x₀))`. -/
theorem dirichletLaplacian3D_leftPrecond_cg_energy_minimality {m : ℕ} {h : ℝ} (hh : h ≠ 0)
    {P : Matrix ((Fin m × Fin m) × Fin m) ((Fin m × Fin m) × Fin m) ℝ} (hP : P.PosDef)
    (b x₀ : EuclideanSpace ℝ ((Fin m × Fin m) × Fin m)) (k : ℕ) :
    let A := dirichletLaplacian3D m h
    let x_star := A⁻¹.toEuclideanLin b
    let K_left := Module.End.krylovSubspace (P⁻¹ * A).toEuclideanLin
      (P⁻¹.toEuclideanLin (b - A.toEuclideanLin x₀)) k
    IsLeast ((fun x ↦ A.energyNorm (x - x_star)) '' {x | x - x₀ ∈ K_left})
      (A.energyNorm (A.pcgIterate P⁻¹ b x₀ k - x_star)) :=
  Matrix.isLeast_energyNorm_pcgIterate_sub_leftPrecond (posDef_dirichletLaplacian3D m hh) hP b x₀ k

/-- **Chebyshev convergence rate of left-preconditioned CG (spectral equivalence form)**: under
`μ ⟨w, P w⟩ ≤ ⟨w, A w⟩ ≤ L ⟨w, P w⟩`, the `A`-energy error of `(dirichletLaplacian3D m h).pcgIterate
P⁻¹ b x₀ k` satisfies the Chebyshev bound with condition number `L / μ`. -/
theorem dirichletLaplacian3D_leftPrecond_cg_chebyshev {m : ℕ} {h : ℝ} (hh : h ≠ 0)
    {P : Matrix ((Fin m × Fin m) × Fin m) ((Fin m × Fin m) × Fin m) ℝ} (hP : P.PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (h_rayleigh : ∀ w : EuclideanSpace ℝ ((Fin m × Fin m) × Fin m),
      μ * ⟪w, P.toEuclideanLin w⟫_ℝ ≤ ⟪w, (dirichletLaplacian3D m h).toEuclideanLin w⟫_ℝ ∧
      ⟪w, (dirichletLaplacian3D m h).toEuclideanLin w⟫_ℝ ≤ L * ⟪w, P.toEuclideanLin w⟫_ℝ)
    (b x₀ : EuclideanSpace ℝ ((Fin m × Fin m) × Fin m)) (k : ℕ) :
    let A := dirichletLaplacian3D m h
    let x_star := A⁻¹.toEuclideanLin b
    let κ := L / μ
    let q := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    A.energyNorm (A.pcgIterate P⁻¹ b x₀ k - x_star) ≤ 2 * q ^ k * A.energyNorm (x₀ - x_star) := by
  have hPinv_inv : (P⁻¹)⁻¹ = P :=
    Matrix.nonsing_inv_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP.isUnit)
  exact Matrix.energyNorm_pcgIterate_sub_le_chebyshev (posDef_dirichletLaplacian3D m hh)
    hP.inv hμ hμL (fun w ↦ by simpa only [hPinv_inv, RCLike.re_to_real] using h_rayleigh w)
    b x₀ k

open scoped Matrix.Norms.L2Operator in
/-- **Chebyshev convergence rate of left-preconditioned CG (`l2CondNumber` form)**: for any SPD
preconditioner `P`, the `A`-energy error of `(dirichletLaplacian3D m h).pcgIterate P⁻¹ b x₀ k`
contracts at the Chebyshev rate governed by `(A.pcgPrecondMatrix P⁻¹).l2CondNumber`. -/
theorem dirichletLaplacian3D_leftPrecond_cg_l2CondNumber {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0)
    {P : Matrix ((Fin m × Fin m) × Fin m) ((Fin m × Fin m) × Fin m) ℝ} (hP : P.PosDef)
    (b x₀ : EuclideanSpace ℝ ((Fin m × Fin m) × Fin m)) (k : ℕ) :
    let A := dirichletLaplacian3D m h
    let Ahat := A.pcgPrecondMatrix P⁻¹
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.pcgIterate P⁻¹ b x₀ k - x_star) ≤
      2 * ((Real.sqrt Ahat.l2CondNumber - 1) / (Real.sqrt Ahat.l2CondNumber + 1)) ^ k *
        A.energyNorm (x₀ - x_star) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let A := dirichletLaplacian3D m h
  let S := CFC.sqrt P⁻¹
  let Ahat := A.pcgPrecondMatrix P⁻¹
  have hA : A.PosDef := posDef_dirichletLaplacian3D m hh
  have hAhat : Ahat.PosDef := Matrix.posDef_pcgPrecondMatrix hA hP.inv
  have hSsq : S * S = P⁻¹ := CFC.sqrt_mul_sqrt_self P⁻¹ hP.inv.posSemidef.nonneg
  have hSdet : IsUnit S.det := by
    have hdet : S.det * S.det ≠ 0 := by rw [← Matrix.det_mul, hSsq]; exact hP.inv.det_pos.ne'
    exact (mul_ne_zero_iff.mp hdet).1.isUnit
  have hAdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have htoMul (M N : Matrix ((Fin m × Fin m) × Fin m) ((Fin m × Fin m) × Fin m) ℝ)
      (v : EuclideanSpace ℝ ((Fin m × Fin m) × Fin m)) :
      (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
  have hScancel (v : EuclideanSpace ℝ ((Fin m × Fin m) × Fin m)) :
      S⁻¹.toEuclideanLin (S.toEuclideanLin v) = v ∧
        S.toEuclideanLin (S⁻¹.toEuclideanLin v) = v :=
    ⟨by rw [← htoMul, Matrix.nonsing_inv_mul S hSdet]; simp [Matrix.toEuclideanLin],
     by rw [← htoMul, Matrix.mul_nonsing_inv S hSdet]; simp [Matrix.toEuclideanLin]⟩
  have hAhat_inv : Ahat⁻¹ = S⁻¹ * A⁻¹ * S⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [show Ahat * (S⁻¹ * A⁻¹ * S⁻¹) = S * (A * ((S * S⁻¹) * A⁻¹)) * S⁻¹ by
        simp only [Ahat, S, Matrix.pcgPrecondMatrix_def, Matrix.mul_assoc],
      Matrix.mul_nonsing_inv S hSdet, Matrix.one_mul, Matrix.mul_nonsing_inv A hAdet,
      Matrix.mul_one, Matrix.mul_nonsing_inv S hSdet]
  have hy_star : Ahat⁻¹.toEuclideanLin (S.toEuclideanLin b) =
      S⁻¹.toEuclideanLin (A⁻¹.toEuclideanLin b) := by
    rw [hAhat_inv, htoMul, htoMul, (hScancel b).1]
  have hlhs : A.energyNorm (A.pcgIterate P⁻¹ b x₀ k - A⁻¹.toEuclideanLin b) =
      Ahat.energyNorm (Ahat.cgIterate (S.toEuclideanLin b) (S⁻¹.toEuclideanLin x₀) k -
        Ahat⁻¹.toEuclideanLin (S.toEuclideanLin b)) := by
    rw [Matrix.pcgIterate_def, Matrix.energyNorm_pcgPrecondMatrix_eq, map_sub, hy_star,
      (hScancel (A⁻¹.toEuclideanLin b)).2]
  have hrhs : A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) =
      Ahat.energyNorm (S⁻¹.toEuclideanLin x₀ - Ahat⁻¹.toEuclideanLin (S.toEuclideanLin b)) := by
    rw [Matrix.energyNorm_pcgPrecondMatrix_eq, map_sub, hy_star, (hScancel x₀).2,
      (hScancel (A⁻¹.toEuclideanLin b)).2]
  change A.energyNorm (A.pcgIterate P⁻¹ b x₀ k - A⁻¹.toEuclideanLin b) ≤
    2 * ((Real.sqrt Ahat.l2CondNumber - 1) / (Real.sqrt Ahat.l2CondNumber + 1)) ^ k *
      A.energyNorm (x₀ - A⁻¹.toEuclideanLin b)
  rw [hlhs, hrhs]
  exact Matrix.energyNorm_cgIterate_sub_le_l2CondNumber hAhat (S.toEuclideanLin b)
    (S⁻¹.toEuclideanLin x₀) k

/-- **Finite termination of left-preconditioned CG**: for any SPD preconditioner `P`,
`(dirichletLaplacian3D m h).pcgIterate P⁻¹ b x₀ k` attains the exact solution
`(dirichletLaplacian3D m h)⁻¹.toEuclideanLin b` once `k` reaches the distinct eigenvalue count of
the preconditioned operator. -/
theorem dirichletLaplacian3D_leftPrecond_cg_termination {m : ℕ} {h : ℝ} (hh : h ≠ 0)
    {P : Matrix ((Fin m × Fin m) × Fin m) ((Fin m × Fin m) × Fin m) ℝ} (hP : P.PosDef)
    (b x₀ : EuclideanSpace ℝ ((Fin m × Fin m) × Fin m)) {k : ℕ}
    (hk : (Matrix.posDef_pcgPrecondMatrix (posDef_dirichletLaplacian3D m hh)
      hP.inv).isHermitian.distinctEigenvalueCount ≤ k) :
    (dirichletLaplacian3D m h).pcgIterate P⁻¹ b x₀ k =
      (dirichletLaplacian3D m h)⁻¹.toEuclideanLin b :=
  Matrix.pcgIterate_eq_of_distinctEigenvalueCount_le
    (posDef_dirichletLaplacian3D m hh) hP.inv b x₀ hk

end SolversAndInterlacing

end Papers.arxiv_2106_12836
