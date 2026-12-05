module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Multigrid as an exact solver",
   arXiv:2101.12005 (v1), https://arxiv.org/abs/2101.12005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid

/-!
# Definitions for Two-Grid Fourier Analysis of the 1D Dirichlet Poisson Problem

Core definitions for the 1D finite-difference Dirichlet Poisson discretization on `n = 2p + 3`
uniform grid points, weighted-Jacobi smoothing, linear prolongation and restriction, Galerkin
coarse-grid projection, and the two-grid error iteration matrix `R^{TG}`, built directly on
`Matrix.dirichletLaplacian1D`, `Matrix.discreteSineMode`, `Matrix.poissonTridiagEig`,
`Matrix.diagPart`, `Matrix.amgCoarseMatrix`, and `Matrix.amgErrorPropagation`.

## Main declarations

- `Papers.arxiv_2101_12005.fineDim`, `Papers.arxiv_2101_12005.coarseDim`,
  `Papers.arxiv_2101_12005.gridPointsCount`, `Papers.arxiv_2101_12005.gridSpacing`,
  `Papers.arxiv_2101_12005.coarseGridSpacing`, `Papers.arxiv_2101_12005.gridPoint`:
  1D grid dimensions and spacing `h = 1 / (n - 1)` for odd `n = 2p + 3`.
- `Papers.arxiv_2101_12005.fineStiffness`, `Papers.arxiv_2101_12005.fineSineMode`,
  `Papers.arxiv_2101_12005.fineEig`, `Papers.arxiv_2101_12005.compMode`,
  `Papers.arxiv_2101_12005.modeAngle`: fine stiffness matrix `A^h`, discrete sine eigenvectors,
  eigenvalues, complementary mode index `n - 1 - k`, and half-angle `k π h / 2`.
- `Papers.arxiv_2101_12005.stiffnessDiag`, `Papers.arxiv_2101_12005.stiffnessOffDiag`,
  `Papers.arxiv_2101_12005.weightedJacobiStep`,
  `Papers.arxiv_2101_12005.weightedJacobiUpdate`,
  `Papers.arxiv_2101_12005.weightedJacobiSmoother`,
  `Papers.arxiv_2101_12005.weightedJacobiStepEig`,
  `Papers.arxiv_2101_12005.weightedJacobiSmootherEig`: diagonal splitting `A = D + K`,
  weighted-Jacobi smoother `R_J^ω` and `S_J(ω₁, …, ω_m)`, and their Fourier eigenvalues.
- `Papers.arxiv_2101_12005.prolongation1D`, `Papers.arxiv_2101_12005.restriction1D`,
  `Papers.arxiv_2101_12005.coarseSineMode`, `Papers.arxiv_2101_12005.coarseStiffness`,
  `Papers.arxiv_2101_12005.coarseEig`, `Papers.arxiv_2101_12005.twoGridMatrix`: linear
  prolongation `I_{2h}^h`, transpose restriction `I_h^{2h}`, Galerkin coarse operator `A^{2h}`,
  and two-grid iteration matrix `R^{TG}`.
- `Papers.arxiv_2101_12005.twoGridCoeffOne`, `Papers.arxiv_2101_12005.twoGridCoeffTwo`,
  `Papers.arxiv_2101_12005.twoGridEigenvector`,
  `Papers.arxiv_2101_12005.twoGridEigenvectorReduced`, `Papers.arxiv_2101_12005.twoGridEig`:
  two-grid eigenvector coupling coefficients `c₁, c₂`, eigenvectors `b_k`, and eigenvalues
  `λ_k(R^{TG})`.

## Source correspondence

- `manuscript.tex` (`arXiv:2101.12005v1`):
  - Section 1 (``): `fineDim`, `coarseDim`, `gridPointsCount`, `gridSpacing`,
    `coarseGridSpacing`, `gridPoint`, `fineStiffness`, `fineSineMode`, `fineEig`.
  - Section 2 (``): `stiffnessDiag`, `stiffnessOffDiag`,
    `weightedJacobiStep`, `weightedJacobiUpdate`, `weightedJacobiSmoother`,
    `weightedJacobiStepEig`, `weightedJacobiSmootherEig`.
  - Section 3 (``, ``,
    ``, ``, ``,
    ``, ``, ``):
    `prolongation1D`, `restriction1D`, `coarseSineMode`, `coarseStiffness`, `coarseEig`,
    `twoGridMatrix`, `twoGridCoeffOne`, `twoGridCoeffTwo`, `twoGridEigenvector`,
    `twoGridEigenvectorReduced`, `twoGridEig`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2101_12005

/-! ### 1. Grid Geometry and Fine Finite-Difference Stiffness Matrix -/

/-- Number of interior fine grid points `n - 2 = 2p + 1` for odd total grid count `n = 2p + 3`. -/
def fineDim (p : ℕ) : ℕ := 2 * p + 1

/-- Definitional unfolding of `fineDim`. -/
theorem fineDim_def (p : ℕ) : fineDim p = 2 * p + 1 := by rfl

/-- Number of interior coarse grid points `(n - 3) / 2 = p` for `n = 2p + 3`. -/
def coarseDim (p : ℕ) : ℕ := p

/-- Definitional unfolding of `coarseDim`. -/
theorem coarseDim_def (p : ℕ) : coarseDim p = p := by rfl

/-- Total number of grid points `n = 2p + 3` (including both boundary points `x₀ = 0` and
`x_{n-1} = 1`). -/
def gridPointsCount (p : ℕ) : ℕ := 2 * p + 3

/-- Definitional unfolding of `gridPointsCount`. -/
theorem gridPointsCount_def (p : ℕ) : gridPointsCount p = 2 * p + 3 := by rfl

/-- Uniform fine grid mesh size `h = 1 / (n - 1) = 1 / (2p + 2)`. -/
noncomputable def gridSpacing (p : ℕ) : ℝ :=
  1 / (2 * (p : ℝ) + 2)

/-- Definitional unfolding of `gridSpacing`. -/
theorem gridSpacing_def (p : ℕ) : gridSpacing p = 1 / (2 * (p : ℝ) + 2) := by rfl

/-- Coarse grid mesh size `2h`. -/
noncomputable def coarseGridSpacing (p : ℕ) : ℝ :=
  2 * gridSpacing p

/-- Definitional unfolding of `coarseGridSpacing`. -/
theorem coarseGridSpacing_def (p : ℕ) : coarseGridSpacing p = 2 * gridSpacing p := by rfl

/-- Coordinates `x_j = j h` of the uniform grid points on `[0, 1]`. -/
noncomputable def gridPoint (p : ℕ) (j : ℕ) : ℝ :=
  (j : ℝ) * gridSpacing p

/-- Definitional unfolding of `gridPoint`. -/
theorem gridPoint_def (p : ℕ) (j : ℕ) : gridPoint p j = (j : ℝ) * gridSpacing p := by rfl

/-- Fine-grid 1D Dirichlet Poisson finite-difference matrix
`A^h = (1 / h²) tridiag(-1, 2, -1) ∈ ℝ^{(2p+1) × (2p+1)}`. -/
noncomputable def fineStiffness (p : ℕ) : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ :=
  Matrix.dirichletLaplacian1D (2 * p + 1) (gridSpacing p)

/-- Definitional unfolding of `fineStiffness`. -/
theorem fineStiffness_def (p : ℕ) :
    fineStiffness p = Matrix.dirichletLaplacian1D (2 * p + 1) (gridSpacing p) := by rfl

/-- Entry formula for `fineStiffness`. -/
@[simp, grind =]
theorem fineStiffness_apply (p : ℕ) (i j : Fin (2 * p + 1)) :
    fineStiffness p i j = (1 / gridSpacing p ^ 2) * Matrix.poissonTridiag (2 * p + 1) i j := by
  rfl

/-- Fine-grid discrete sine eigenvector `v_k^h` with `j`-th component
`sin(j k π / (n - 1))` (using 0-based indices `j, k : Fin (2p + 1)`). -/
noncomputable def fineSineMode (p : ℕ) (k : Fin (2 * p + 1)) : Fin (2 * p + 1) → ℝ :=
  Matrix.discreteSineMode (2 * p + 1) k

/-- Definitional unfolding of `fineSineMode`. -/
theorem fineSineMode_def (p : ℕ) (k : Fin (2 * p + 1)) :
    fineSineMode p k = Matrix.discreteSineMode (2 * p + 1) k := by rfl

/-- Entry formula for `fineSineMode`. -/
@[simp, grind =]
theorem fineSineMode_apply (p : ℕ) (k j : Fin (2 * p + 1)) :
    fineSineMode p k j =
      Real.sin ((((j.1 + 1) * (k.1 + 1) : ℕ) : ℝ) * Real.pi / ((2 * p + 1 : ℕ) + 1)) := by
  rfl

/-- Exact eigenvalue `λ_k(A^h) = (4 / h²) sin²(k π / (2(n - 1)))` of `fineStiffness p`. -/
noncomputable def fineEig (p : ℕ) (k : Fin (2 * p + 1)) : ℝ :=
  (1 / gridSpacing p ^ 2) * Matrix.poissonTridiagEig (2 * p + 1) k

/-- Definitional unfolding of `fineEig`. -/
theorem fineEig_def (p : ℕ) (k : Fin (2 * p + 1)) :
    fineEig p k = (1 / gridSpacing p ^ 2) * Matrix.poissonTridiagEig (2 * p + 1) k := by rfl

/-- Complementary Fourier mode index `n - 1 - k` (in 0-based `Fin (2p + 1)` indexing,
`Fin.rev k`). -/
def compMode (p : ℕ) (k : Fin (2 * p + 1)) : Fin (2 * p + 1) :=
  Fin.rev k

/-- Definitional unfolding of `compMode`. -/
theorem compMode_def (p : ℕ) (k : Fin (2 * p + 1)) : compMode p k = Fin.rev k := by rfl

/-- Value of `compMode p k` in `ℕ`. -/
@[simp, grind =]
theorem val_compMode (p : ℕ) (k : Fin (2 * p + 1)) :
    (compMode p k).1 = 2 * p - k.1 := by
  rw [compMode_def, Fin.val_rev]
  omega

/-- Involution property `compMode p (compMode p k) = k`. -/
@[simp, grind =]
theorem compMode_compMode (p : ℕ) (k : Fin (2 * p + 1)) :
    compMode p (compMode p k) = k := by
  rw [compMode_def, compMode_def, Fin.rev_rev]

/-- Half-angle `θ_k = k π / (2(n - 1)) = k π h / 2` (with 1-based mode index `k.1 + 1`). -/
noncomputable def modeAngle (p : ℕ) (k : Fin (2 * p + 1)) : ℝ :=
  ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((2 * p + 1 : ℕ) + 1))

/-- Definitional unfolding of `modeAngle`. -/
theorem modeAngle_def (p : ℕ) (k : Fin (2 * p + 1)) :
    modeAngle p k = ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((2 * p + 1 : ℕ) + 1)) := by rfl

/-! ### 2. Diagonal Splitting and Weighted-Jacobi Smoother -/

/-- Diagonal part `D` of `fineStiffness p` in the splitting `A = D + K`. -/
noncomputable def stiffnessDiag (p : ℕ) : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ :=
  (fineStiffness p).diagPart

/-- Definitional unfolding of `stiffnessDiag`. -/
theorem stiffnessDiag_def (p : ℕ) : stiffnessDiag p = (fineStiffness p).diagPart := by rfl

/-- Off-diagonal remainder `K = A - D` in the splitting `A = D + K`. -/
noncomputable def stiffnessOffDiag (p : ℕ) : Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ :=
  fineStiffness p - stiffnessDiag p

/-- Definitional unfolding of `stiffnessOffDiag`. -/
theorem stiffnessOffDiag_def (p : ℕ) :
    stiffnessOffDiag p = fineStiffness p - stiffnessDiag p := by rfl

/-- Single-step weighted-Jacobi iteration matrix `R_J^ω = I - ω D⁻¹ A^h`. -/
noncomputable def weightedJacobiStep (p : ℕ) (ω : ℝ) :
    Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ :=
  1 - ω • ((stiffnessDiag p)⁻¹ * fineStiffness p)

/-- Definitional unfolding of `weightedJacobiStep`. -/
theorem weightedJacobiStep_def (p : ℕ) (ω : ℝ) :
    weightedJacobiStep p ω = 1 - ω • ((stiffnessDiag p)⁻¹ * fineStiffness p) := by rfl

/-- Single-step weighted-Jacobi affine update `x ↦ (I - ω D⁻¹ A^h) x + ω D⁻¹ f`. -/
noncomputable def weightedJacobiUpdate (p : ℕ) (ω : ℝ) (f x : Fin (2 * p + 1) → ℝ) :
    Fin (2 * p + 1) → ℝ :=
  weightedJacobiStep p ω *ᵥ x + ω • ((stiffnessDiag p)⁻¹ *ᵥ f)

/-- Definitional unfolding of `weightedJacobiUpdate`. -/
theorem weightedJacobiUpdate_def (p : ℕ) (ω : ℝ) (f x : Fin (2 * p + 1) → ℝ) :
    weightedJacobiUpdate p ω f x =
      weightedJacobiStep p ω *ᵥ x + ω • ((stiffnessDiag p)⁻¹ *ᵥ f) := by
  rfl

/-- Multi-step weighted-Jacobi smoother `S_J(ω₁, …, ω_m) = R_J^{ω₁} ⋯ R_J^{ω_m}`. -/
noncomputable def weightedJacobiSmoother (p : ℕ) (ωs : List ℝ) :
    Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ :=
  (ωs.map (weightedJacobiStep p)).prod

/-- Definitional unfolding of `weightedJacobiSmoother`. -/
theorem weightedJacobiSmoother_def (p : ℕ) (ωs : List ℝ) :
    weightedJacobiSmoother p ωs = (ωs.map (weightedJacobiStep p)).prod := by rfl

@[simp, grind =]
theorem weightedJacobiSmoother_nil (p : ℕ) : weightedJacobiSmoother p [] = 1 := by rfl

@[simp, grind =]
theorem weightedJacobiSmoother_cons (p : ℕ) (ω : ℝ) (ωs : List ℝ) :
    weightedJacobiSmoother p (ω :: ωs) =
      weightedJacobiStep p ω * weightedJacobiSmoother p ωs := by
  rfl

/-- Eigenvalue `λ_k(R_J^ω) = 1 - 2ω sin²(k π h / 2)` of single-step weighted-Jacobi on `v_k^h`. -/
noncomputable def weightedJacobiStepEig (p : ℕ) (ω : ℝ) (k : Fin (2 * p + 1)) : ℝ :=
  1 - 2 * ω * Real.sin (modeAngle p k) ^ 2

/-- Definitional unfolding of `weightedJacobiStepEig`. -/
theorem weightedJacobiStepEig_def (p : ℕ) (ω : ℝ) (k : Fin (2 * p + 1)) :
    weightedJacobiStepEig p ω k = 1 - 2 * ω * Real.sin (modeAngle p k) ^ 2 := by rfl

/-- Eigenvalue `λ_k(S_J(ω₁, …, ω_m)) = ∏_{r=1}^m (1 - 2ω_r sin²(k π h / 2))` of multi-step
weighted-Jacobi on `v_k^h`. -/
noncomputable def weightedJacobiSmootherEig (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) : ℝ :=
  (ωs.map fun ω ↦ weightedJacobiStepEig p ω k).prod

/-- Definitional unfolding of `weightedJacobiSmootherEig`. -/
theorem weightedJacobiSmootherEig_def (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    weightedJacobiSmootherEig p ωs k = (ωs.map fun ω ↦ weightedJacobiStepEig p ω k).prod := by rfl

@[simp, grind =]
theorem weightedJacobiSmootherEig_nil (p : ℕ) (k : Fin (2 * p + 1)) :
    weightedJacobiSmootherEig p [] k = 1 := by rfl

@[simp, grind =]
theorem weightedJacobiSmootherEig_cons (p : ℕ) (ω : ℝ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    weightedJacobiSmootherEig p (ω :: ωs) k =
      weightedJacobiStepEig p ω k * weightedJacobiSmootherEig p ωs k := by rfl

/-! ### 3. Linear Prolongation, Restriction, Galerkin Coarse Matrix & Two-Grid Operator -/

/-- Linear interpolation (prolongation) matrix `I_{2h}^h ∈ ℝ^{(2p+1) × p}` whose `j`-th column
(`j : Fin p`, representing coarse node `2(j + 1)`) has weights `(1/2, 1, 1/2)` at fine rows
`2j, 2j + 1, 2j + 2`. -/
noncomputable def prolongation1D (p : ℕ) : Matrix (Fin (2 * p + 1)) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 2 then (1 / 2 : ℝ)
    else if i.1 = 2 * j.1 + 1 then 1
    else 0

/-- Definitional unfolding of `prolongation1D`. -/
theorem prolongation1D_def (p : ℕ) :
    prolongation1D p = Matrix.of fun i j ↦
      if i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 2 then (1 / 2 : ℝ)
      else if i.1 = 2 * j.1 + 1 then 1
      else 0 := by rfl

/-- Entry formula for `prolongation1D`. -/
@[simp, grind =]
theorem prolongation1D_apply (p : ℕ) (i : Fin (2 * p + 1)) (j : Fin p) :
    prolongation1D p i j =
      if i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 2 then (1 / 2 : ℝ)
      else if i.1 = 2 * j.1 + 1 then 1
      else 0 := by rfl

/-- Full-weighting restriction operator `I_h^{2h} = (I_{2h}^h)^T ∈ ℝ^{p × (2p+1)}`. -/
noncomputable def restriction1D (p : ℕ) : Matrix (Fin p) (Fin (2 * p + 1)) ℝ :=
  (prolongation1D p)ᵀ

/-- Definitional unfolding of `restriction1D`. -/
theorem restriction1D_def (p : ℕ) : restriction1D p = (prolongation1D p)ᵀ := by rfl

/-- Entry formula for `restriction1D`. -/
@[simp, grind =]
theorem restriction1D_apply (p : ℕ) (j : Fin p) (i : Fin (2 * p + 1)) :
    restriction1D p j i = prolongation1D p i j := by rfl

/-- Coarse-grid discrete sine eigenvector `v_k^{2h}` with `j`-th entry
`sin(2 j k π / (n - 1)) = sin(j k π / (p + 1))` (0-based `j, k : Fin p`). -/
noncomputable def coarseSineMode (p : ℕ) (k : Fin p) : Fin p → ℝ :=
  Matrix.discreteSineMode p k

/-- Definitional unfolding of `coarseSineMode`. -/
theorem coarseSineMode_def (p : ℕ) (k : Fin p) :
    coarseSineMode p k = Matrix.discreteSineMode p k := by rfl

/-- Entry formula for `coarseSineMode`. -/
@[simp, grind =]
theorem coarseSineMode_apply (p : ℕ) (k j : Fin p) :
    coarseSineMode p k j =
      Real.sin ((((j.1 + 1) * (k.1 + 1) : ℕ) : ℝ) * Real.pi / ((p : ℝ) + 1)) := by rfl

/-- Galerkin coarse-grid matrix `A^{2h} = I_h^{2h} A^h I_{2h}^h`. -/
noncomputable def coarseStiffness (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.amgCoarseMatrix (restriction1D p) (fineStiffness p) (prolongation1D p)

/-- Definitional unfolding of `coarseStiffness`. -/
theorem coarseStiffness_def (p : ℕ) :
    coarseStiffness p =
      Matrix.amgCoarseMatrix (restriction1D p) (fineStiffness p) (prolongation1D p) := by rfl

/-- Exact eigenvalue `λ_k(A^{2h}) = 2 λ_k(A^h) cos⁴(k π h / 2) + 2 λ_{n-1-k}(A^h) sin⁴(k π h / 2)`
of the Galerkin coarse-grid matrix `A^{2h}` for `1 ≤ k ≤ (n - 3) / 2`. -/
noncomputable def coarseEig (p : ℕ) (k : Fin p) : ℝ :=
  let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
  2 * fineEig p kf * Real.cos (modeAngle p kf) ^ 4 +
    2 * fineEig p (compMode p kf) * Real.sin (modeAngle p kf) ^ 4

/-- Definitional unfolding of `coarseEig`. -/
theorem coarseEig_def (p : ℕ) (k : Fin p) :
    coarseEig p k =
      let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
      2 * fineEig p kf * Real.cos (modeAngle p kf) ^ 4 +
        2 * fineEig p (compMode p kf) * Real.sin (modeAngle p kf) ^ 4 := by rfl

/-- Two-grid iteration matrix `R^{TG} = (I - I_{2h}^h (A^{2h})⁻¹ I_h^{2h} A^h) S_J^m` with
pre-smoothing weights `ωs`. -/
noncomputable def twoGridMatrix (p : ℕ) (ωs : List ℝ) :
    Matrix (Fin (2 * p + 1)) (Fin (2 * p + 1)) ℝ :=
  Matrix.amgErrorPropagation (restriction1D p) (fineStiffness p) (prolongation1D p) *
    weightedJacobiSmoother p ωs

/-- Definitional unfolding of `twoGridMatrix`. -/
theorem twoGridMatrix_def (p : ℕ) (ωs : List ℝ) :
    twoGridMatrix p ωs =
      Matrix.amgErrorPropagation (restriction1D p) (fineStiffness p) (prolongation1D p) *
        weightedJacobiSmoother p ωs := by rfl

/-! ### 4. Two-Grid Eigenvector Coupling Coefficients and Eigenvalues -/

/-- First root `c₁ = (cos²(k π h / 2) λ_k(A^h)) / (sin²(k π h / 2) λ_{n-1-k}(A^h))` of the
two-grid eigenvector quadratic equation. -/
noncomputable def twoGridCoeffOne (p : ℕ) (k : Fin (2 * p + 1)) : ℝ :=
  (Real.cos (modeAngle p k) ^ 2 * fineEig p k) /
    (Real.sin (modeAngle p k) ^ 2 * fineEig p (compMode p k))

/-- Definitional unfolding of `twoGridCoeffOne`. -/
theorem twoGridCoeffOne_def (p : ℕ) (k : Fin (2 * p + 1)) :
    twoGridCoeffOne p k =
      (Real.cos (modeAngle p k) ^ 2 * fineEig p k) /
        (Real.sin (modeAngle p k) ^ 2 * fineEig p (compMode p k)) := by rfl

/-- Second root `c₂ = -(sin²(k π h / 2) λ_k(S_J^m)) / (cos²(k π h / 2) λ_{n-1-k}(S_J^m))` of the
two-grid eigenvector quadratic equation. -/
noncomputable def twoGridCoeffTwo (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) : ℝ :=
  -((Real.sin (modeAngle p k) ^ 2 * weightedJacobiSmootherEig p ωs k) /
    (Real.cos (modeAngle p k) ^ 2 * weightedJacobiSmootherEig p ωs (compMode p k)))

/-- Definitional unfolding of `twoGridCoeffTwo`. -/
theorem twoGridCoeffTwo_def (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    twoGridCoeffTwo p ωs k =
      -((Real.sin (modeAngle p k) ^ 2 * weightedJacobiSmootherEig p ωs k) /
        (Real.cos (modeAngle p k) ^ 2 * weightedJacobiSmootherEig p ωs (compMode p k))) := by rfl

/-- Two-grid eigenvector `b_k`: `v_k + c₁ v_{n-1-k}` for `1 ≤ k ≤ (n - 1) / 2` (`k.1 ≤ p`) and
`v_k + c₂ v_{n-1-k}` for `(n - 1) / 2 < k ≤ n - 2` (`p < k.1`). -/
noncomputable def twoGridEigenvector (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    Fin (2 * p + 1) → ℝ :=
  if k.1 ≤ p then fineSineMode p k + twoGridCoeffOne p k • fineSineMode p (compMode p k)
  else fineSineMode p k + twoGridCoeffTwo p ωs k • fineSineMode p (compMode p k)

/-- Definitional unfolding of `twoGridEigenvector`. -/
theorem twoGridEigenvector_def (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    twoGridEigenvector p ωs k =
      if k.1 ≤ p then fineSineMode p k + twoGridCoeffOne p k • fineSineMode p (compMode p k)
      else fineSineMode p k + twoGridCoeffTwo p ωs k • fineSineMode p (compMode p k) := by rfl

/-- Compact form of the two-grid eigenvector after substituting `c₁ = 1`:
`v_k + v_{n-1-k}` for `1 ≤ k ≤ (n - 1) / 2` (`k.1 ≤ p`) and
`v_k + c₂ v_{n-1-k}` for `(n - 1) / 2 < k ≤ n - 2` (`p < k.1`). -/
noncomputable def twoGridEigenvectorReduced (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    Fin (2 * p + 1) → ℝ :=
  if k.1 ≤ p then fineSineMode p k + fineSineMode p (compMode p k)
  else fineSineMode p k + twoGridCoeffTwo p ωs k • fineSineMode p (compMode p k)

/-- Definitional unfolding of `twoGridEigenvectorReduced`. -/
theorem twoGridEigenvectorReduced_def (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    twoGridEigenvectorReduced p ωs k =
      if k.1 ≤ p then fineSineMode p k + fineSineMode p (compMode p k)
      else fineSineMode p k + twoGridCoeffTwo p ωs k • fineSineMode p (compMode p k) := by rfl

/-- Eigenvalue `λ_k(R^{TG})` of the two-grid iteration matrix:
`λ_k(S_J^m) sin²(k π h / 2) + λ_{n-1-k}(S_J^m) cos²(k π h / 2)` for `1 ≤ k ≤ (n - 1) / 2`
(`k.1 ≤ p`) and `0` for `(n - 1) / 2 < k ≤ n - 2` (`p < k.1`). -/
noncomputable def twoGridEig (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) : ℝ :=
  if k.1 ≤ p then
    weightedJacobiSmootherEig p ωs k * Real.sin (modeAngle p k) ^ 2 +
      weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2
  else 0

/-- Definitional unfolding of `twoGridEig`. -/
theorem twoGridEig_def (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    twoGridEig p ωs k =
      if k.1 ≤ p then
        weightedJacobiSmootherEig p ωs k * Real.sin (modeAngle p k) ^ 2 +
          weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2
      else 0 := by rfl

end Papers.arxiv_2101_12005
