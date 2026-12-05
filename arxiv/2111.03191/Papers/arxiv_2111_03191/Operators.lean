module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Greif, Yunhui He, "A note on using the
   mass matrix as a preconditioner for the Poisson equation", arXiv:2111.03191 (v1),
   https://arxiv.org/abs/2111.03191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic

/-!
# Finite-Difference Laplacians, Scaled Mass Preconditioners, and Simultaneous DST-I Diagonalization

Formalization of Section 1 and the operator setup of Section 2 of Greif and He
(`arXiv:2111.03191v1`): uniform mesh size
`h = 1 / (n + 1)`, the 1D, 2D, and 3D finite-difference Dirichlet Laplacian matrices `A₁, A₂, A₃`,
the 1D linear finite element mass matrix `M` and scaled preconditioners `M₁ = h M`,
`M₂ = M ⊗ M`, `M₃ = h⁻¹ M ⊗ M ⊗ M`, the preconditioned operators `T_d = M_d A_d` together with
their symmetric similarity transforms `M_d^{1/2} A_d M_d^{1/2}`, simultaneous orthogonal
diagonalization via Type-I Discrete Sine Transforms (`DST-I`), and the spectral condition-number
formula for orthogonally diagonalizable positive definite matrices.

## Main declarations

* `Papers.arxiv_2111_03191.meshStep`, `Papers.arxiv_2111_03191.meshStep_pos`:
  uniform interior grid spacing `h = 1 / (n + 1)`.
* `Papers.arxiv_2111_03191.laplacian1D`, `Papers.arxiv_2111_03191.laplacian2D`,
  `Papers.arxiv_2111_03191.laplacian3D`: 1D, 2D, and 3D finite-difference Dirichlet Laplacian
  matrices `A₁`, `A₂`, `A₃`.
* `Papers.arxiv_2111_03191.mass1D`, `Papers.arxiv_2111_03191.scaledMass1D`,
  `Papers.arxiv_2111_03191.scaledMass2D`, `Papers.arxiv_2111_03191.scaledMass3D`:
  1D linear finite element mass matrix `M` and scaled preconditioners `M₁`, `M₂`, `M₃`.
* `Papers.arxiv_2111_03191.precondLaplacian1D`, `Papers.arxiv_2111_03191.precondLaplacian2D`,
  `Papers.arxiv_2111_03191.precondLaplacian3D`,
  `Papers.arxiv_2111_03191.symmPrecondLaplacian1D`,
  `Papers.arxiv_2111_03191.symmPrecondLaplacian2D`,
  `Papers.arxiv_2111_03191.symmPrecondLaplacian3D`:
  preconditioned operators `T_d = M_d A_d` and symmetric similarity transforms
  `M_d^{1/2} A_d M_d^{1/2}`.
* `Papers.arxiv_2111_03191.dstMatrix3D`: 3D orthogonal involutive DST-I matrix.
* `Papers.arxiv_2111_03191.l2CondNumber_of_orthog_diag`: spectral `ℓ₂` condition number
  formula `κ₂(X) = (⨆ i, d i) / (⨅ i, d i)` for any matrix orthogonally diagonalized with
  strictly positive eigenvalues `d i`.

## Source correspondence

* `mass_CG.tex`, `\label{sec:intro}` and `\label{sec:convergence}`:
  * Mesh width `h = 1 / (n + 1)` (`mass_CG.tex:79`): `meshStep`.
  * `\label{eq:Laplace-stencil-1d}` (`mass_CG.tex:83-85`): `laplacian1D`, `laplacian1D_stencil`.
  * `\label{eq:Laplace-stencil-2d}` (`mass_CG.tex:86-93`): `laplacian2D`, `laplacian2D_stencil`.
  * `\label{eq:Laplace-stencil-3d}` (`mass_CG.tex:97-113`): `laplacian3D`, `laplacian3D_stencil`.
  * 1D mass matrix `M` and scaled preconditioners `M₁, M₂, M₃` (`mass_CG.tex:125-137`):
    `mass1D`, `scaledMass1D`, `scaledMass2D`, `scaledMass3D`.
  * Symmetric similarity transform `M_d^{1/2} A_d M_d^{1/2}` (`mass_CG.tex:140`):
    `massSqrt1D`, `massSqrt2D`, `massSqrt3D`, `symmPrecondLaplacian1D`,
    `symmPrecondLaplacian2D`, `symmPrecondLaplacian3D`.

## Formalization Notes

None.
-/

public section

open scoped Kronecker Matrix
open Filter Topology

namespace Papers.arxiv_2111_03191

/-! ### Uniform Mesh Width -/

section MeshStep

/-- Uniform interior grid spacing `h = 1 / (n + 1)` for `n` interior meshpoints per direction. -/
noncomputable def meshStep (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- Definitional unfolding of `meshStep`. -/
theorem meshStep_def (n : ℕ) : meshStep n = 1 / ((n : ℝ) + 1) := by
  unfold meshStep; rfl

/-- Evaluation lemma for `meshStep`. -/
@[simp, grind =]
theorem meshStep_apply (n : ℕ) : meshStep n = 1 / ((n : ℝ) + 1) := by
  unfold meshStep; rfl

/-- The uniform mesh width `meshStep n` is strictly positive for every `n : ℕ`. -/
theorem meshStep_pos (n : ℕ) : 0 < meshStep n := by
  rw [meshStep_def]; positivity

/-- The uniform mesh width `meshStep n` is nonzero for every `n : ℕ`. -/
theorem meshStep_ne_zero (n : ℕ) : meshStep n ≠ 0 :=
  (meshStep_pos n).ne'

/-- For `1 ≤ n`, `meshStep n ≤ 1 / 2`. -/
theorem meshStep_le_half {n : ℕ} (hn : 1 ≤ n) : meshStep n ≤ 1 / 2 := by
  rw [meshStep_def]
  have hn' : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
  exact one_div_le_one_div_of_le (by norm_num) hn'

/-- As `n → ∞`, the uniform mesh width `meshStep n` tends to `0`. -/
theorem tendsto_meshStep : Tendsto meshStep atTop (nhds 0) := by
  rw [show meshStep = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) from funext meshStep_def]
  exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

end MeshStep

/-! ### 1D, 2D, and 3D Finite-Difference Dirichlet Laplacian Matrices -/

section LaplacianOperators

/-- 1D finite-difference Dirichlet Laplacian `A₁ = h⁻² tridiag(-1, 2, -1)` on `Fin n`. -/
noncomputable def laplacian1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (meshStep n ^ 2)⁻¹ • Matrix.poissonTridiag n

/-- Definitional unfolding of `laplacian1D`. -/
theorem laplacian1D_def (n : ℕ) :
    laplacian1D n = (meshStep n ^ 2)⁻¹ • Matrix.poissonTridiag n := by
  unfold laplacian1D; rfl

/-- Entry formula for `laplacian1D`. -/
@[simp, grind =]
theorem laplacian1D_apply (n : ℕ) (i j : Fin n) :
    laplacian1D n i j = (meshStep n ^ 2)⁻¹ * Matrix.poissonTridiag n i j := by
  rw [laplacian1D_def]; rfl

/-- 1D stencil verification: diagonal `2 / h²`, immediate
off-diagonals `-1 / h²`, and `0` elsewhere. -/
theorem laplacian1D_stencil (n : ℕ) (i j : Fin n) :
    laplacian1D n i j =
      if i.1 = j.1 then 2 / meshStep n ^ 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -(1 / meshStep n ^ 2)
      else 0 := by
  simp only [laplacian1D_apply, Matrix.poissonTridiag_apply]
  split_ifs <;> ring

/-- 2D five-point finite-difference Dirichlet Laplacian `A₂ = h⁻² (T_n ⊗ I_n + I_n ⊗ T_n)`. -/
noncomputable def laplacian2D (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.laplacian2D n (meshStep n)

/-- Definitional unfolding of `laplacian2D`. -/
theorem laplacian2D_def (n : ℕ) :
    laplacian2D n = Matrix.laplacian2D n (meshStep n) := by
  unfold laplacian2D; rfl

/-- Entry formula for `laplacian2D`. -/
@[simp, grind =]
theorem laplacian2D_apply (n : ℕ) (i j : Fin n × Fin n) :
    laplacian2D n i j = Matrix.laplacian2D n (meshStep n) i j := by
  rw [laplacian2D_def]

/-- 2D five-point stencil verification: diagonal `4 / h²`,
4-neighbor off-diagonals `-1 / h²`, and `0` elsewhere. -/
theorem laplacian2D_stencil (n : ℕ) (i j : Fin n × Fin n) :
    laplacian2D n i j =
      if i = j then 4 / meshStep n ^ 2
      else if (i.1 = j.1 ∧ (i.2.1 + 1 = j.2.1 ∨ j.2.1 + 1 = i.2.1)) ∨
              (i.2 = j.2 ∧ (i.1.1 + 1 = j.1.1 ∨ j.1.1 + 1 = i.1.1)) then -(1 / meshStep n ^ 2)
      else 0 := by
  simp only [laplacian2D_apply, Matrix.laplacian2D_apply, Matrix.poissonTridiag_apply,
    Matrix.one_apply]
  by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2
  · have hij : i = j := Prod.ext h1 h2
    simp [hij]; ring
  · have hij : i ≠ j := fun h ↦ h2 (congrArg Prod.snd h)
    have h2' : i.2.1 ≠ j.2.1 := fun h ↦ h2 (Fin.ext h)
    by_cases hadj2 : i.2.1 + 1 = j.2.1 ∨ j.2.1 + 1 = i.2.1
    · simp [hij, h1, h2, h2', hadj2]
    · simp [hij, h2, h2', hadj2]
  · have hij : i ≠ j := fun h ↦ h1 (congrArg Prod.fst h)
    have h1' : i.1.1 ≠ j.1.1 := fun h ↦ h1 (Fin.ext h)
    by_cases hadj1 : i.1.1 + 1 = j.1.1 ∨ j.1.1 + 1 = i.1.1
    · simp [hij, h1, h2, h1', hadj1]
    · simp [hij, h1, h1', hadj1]
  · have hij : i ≠ j := fun h ↦ h1 (congrArg Prod.fst h)
    simp [hij, h1, h2]

/-- 3D seven-point finite-difference Dirichlet Laplacian
`A₃ = h⁻² ((T_n ⊗ I_n + I_n ⊗ T_n) ⊗ I_n + (I_n ⊗ I_n) ⊗ T_n)`. -/
noncomputable def laplacian3D (n : ℕ) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℝ :=
  (meshStep n ^ 2)⁻¹ •
    (((Matrix.poissonTridiag n ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) +
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.poissonTridiag n)) ⊗ₖ
      (1 : Matrix (Fin n) (Fin n) ℝ) +
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) ⊗ₖ
      Matrix.poissonTridiag n)

/-- Definitional unfolding of `laplacian3D`. -/
theorem laplacian3D_def (n : ℕ) :
    laplacian3D n = (meshStep n ^ 2)⁻¹ •
      (((Matrix.poissonTridiag n ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) +
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.poissonTridiag n)) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ) +
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) ⊗ₖ
        Matrix.poissonTridiag n) := by
  unfold laplacian3D; rfl

/-- Entry formula for `laplacian3D`. -/
@[simp, grind =]
theorem laplacian3D_apply (n : ℕ) (i j : (Fin n × Fin n) × Fin n) :
    laplacian3D n i j = (meshStep n ^ 2)⁻¹ *
      ((Matrix.poissonTridiag n i.1.1 j.1.1 * (1 : Matrix (Fin n) (Fin n) ℝ) i.1.2 j.1.2 +
        (1 : Matrix (Fin n) (Fin n) ℝ) i.1.1 j.1.1 * Matrix.poissonTridiag n i.1.2 j.1.2) *
          (1 : Matrix (Fin n) (Fin n) ℝ) i.2 j.2 +
       ((1 : Matrix (Fin n) (Fin n) ℝ) i.1.1 j.1.1 * (1 : Matrix (Fin n) (Fin n) ℝ) i.1.2 j.1.2) *
          Matrix.poissonTridiag n i.2 j.2) := by
  rw [laplacian3D_def]; rfl

/-- `laplacian1D n` is symmetric. -/
theorem isSymm_laplacian1D (n : ℕ) : (laplacian1D n).IsSymm :=
  (Matrix.isSymm_poissonTridiag n).smul _

/-- `laplacian2D n` is symmetric. -/
theorem isSymm_laplacian2D (n : ℕ) : (laplacian2D n).IsSymm :=
  Matrix.isSymm_laplacian2D n (meshStep n)

/-- `laplacian3D n` is symmetric. -/
theorem isSymm_laplacian3D (n : ℕ) : (laplacian3D n).IsSymm := by
  rw [Matrix.IsSymm, laplacian3D_def, Matrix.transpose_smul, Matrix.transpose_add,
    ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, Matrix.transpose_add,
    ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
    ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, (Matrix.isSymm_poissonTridiag n).eq]

end LaplacianOperators

/-! ### 1D Linear FEM Mass Matrix and Scaled Preconditioners -/

section MassOperators

/-- 1D linear finite element mass matrix `M = (h / 6) tridiag(1, 4, 1)` on `Fin n`. -/
noncomputable def mass1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.p1Mass1D n (meshStep n)

/-- Definitional unfolding of `mass1D`. -/
theorem mass1D_def (n : ℕ) : mass1D n = Matrix.p1Mass1D n (meshStep n) := by
  unfold mass1D; rfl

/-- Entry formula for `mass1D`. -/
@[simp, grind =]
theorem mass1D_apply (n : ℕ) (i j : Fin n) :
    mass1D n i j = (meshStep n / 6) * Matrix.massTridiag n i j := by
  rw [mass1D_def, Matrix.p1Mass1D_apply]

/-- Scaled 1D mass preconditioner `M₁ = h M = (h² / 6) tridiag(1, 4, 1)`. -/
noncomputable def scaledMass1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  meshStep n • mass1D n

/-- Definitional unfolding of `scaledMass1D`. -/
theorem scaledMass1D_def (n : ℕ) : scaledMass1D n = meshStep n • mass1D n := by
  unfold scaledMass1D; rfl

/-- Entry formula for `scaledMass1D`. -/
@[simp, grind =]
theorem scaledMass1D_apply (n : ℕ) (i j : Fin n) :
    scaledMass1D n i j = (meshStep n ^ 2 / 6) * Matrix.massTridiag n i j := by
  simp only [scaledMass1D_def, Matrix.smul_apply, mass1D_apply, smul_eq_mul]; ring

/-- Scaled 2D mass preconditioner `M₂ = M ⊗ M`. -/
noncomputable def scaledMass2D (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  mass1D n ⊗ₖ mass1D n

/-- Definitional unfolding of `scaledMass2D`. -/
theorem scaledMass2D_def (n : ℕ) : scaledMass2D n = mass1D n ⊗ₖ mass1D n := by
  unfold scaledMass2D; rfl

/-- Entry formula for `scaledMass2D`. -/
@[simp, grind =]
theorem scaledMass2D_apply (n : ℕ) (i j : Fin n × Fin n) :
    scaledMass2D n i j = mass1D n i.1 j.1 * mass1D n i.2 j.2 := by
  rw [scaledMass2D_def]; rfl

/-- Identification of `scaledMass2D n` with `Matrix.q1Mass2D n (meshStep n)`. -/
theorem scaledMass2D_eq_q1Mass2D (n : ℕ) :
    scaledMass2D n = Matrix.q1Mass2D n (meshStep n) := by
  rw [scaledMass2D_def, mass1D_def, Matrix.q1Mass2D_def]

/-- Scaled 3D mass preconditioner `M₃ = h⁻¹ (M ⊗ M ⊗ M)`. -/
noncomputable def scaledMass3D (n : ℕ) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℝ :=
  (meshStep n)⁻¹ • ((mass1D n ⊗ₖ mass1D n) ⊗ₖ mass1D n)

/-- Definitional unfolding of `scaledMass3D`. -/
theorem scaledMass3D_def (n : ℕ) :
    scaledMass3D n = (meshStep n)⁻¹ • ((mass1D n ⊗ₖ mass1D n) ⊗ₖ mass1D n) := by
  unfold scaledMass3D; rfl

/-- Entry formula for `scaledMass3D`. -/
@[simp, grind =]
theorem scaledMass3D_apply (n : ℕ) (i j : (Fin n × Fin n) × Fin n) :
    scaledMass3D n i j =
      (meshStep n)⁻¹ * ((mass1D n i.1.1 j.1.1 * mass1D n i.1.2 j.1.2) * mass1D n i.2 j.2) := by
  rw [scaledMass3D_def]; rfl

/-- `scaledMass1D n` is symmetric. -/
theorem isSymm_scaledMass1D (n : ℕ) : (scaledMass1D n).IsSymm :=
  (Matrix.isSymm_p1Mass1D n (meshStep n)).smul _

/-- `scaledMass2D n` is symmetric. -/
theorem isSymm_scaledMass2D (n : ℕ) : (scaledMass2D n).IsSymm := by
  rw [scaledMass2D_eq_q1Mass2D]; exact Matrix.isSymm_q1Mass2D n (meshStep n)

/-- `scaledMass3D n` is symmetric. -/
theorem isSymm_scaledMass3D (n : ℕ) : (scaledMass3D n).IsSymm := by
  rw [Matrix.IsSymm, scaledMass3D_def, Matrix.transpose_smul, ← Matrix.kroneckerMap_transpose,
    ← Matrix.kroneckerMap_transpose, mass1D_def, (Matrix.isSymm_p1Mass1D n (meshStep n)).eq]

end MassOperators

/-! ### Simultaneous 1D, 2D, and 3D DST-I Diagonalization -/

section SimultaneousDiagonalization

/-- 3D normalized orthogonal DST-I matrix `S_n^{(3D)} = (S_n ⊗ S_n) ⊗ S_n`. -/
noncomputable def dstMatrix3D (n : ℕ) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℝ :=
  Matrix.dstMatrix2D n ⊗ₖ Matrix.dstMatrix n

/-- Definitional unfolding of `dstMatrix3D`. -/
theorem dstMatrix3D_def (n : ℕ) :
    dstMatrix3D n = Matrix.dstMatrix2D n ⊗ₖ Matrix.dstMatrix n := by
  unfold dstMatrix3D; rfl

/-- Entry formula for `dstMatrix3D`. -/
@[simp, grind =]
theorem dstMatrix3D_apply (n : ℕ) (i j : (Fin n × Fin n) × Fin n) :
    dstMatrix3D n i j =
      Matrix.dstMatrix2D n i.1 j.1 * Matrix.dstMatrix n i.2 j.2 := by
  rw [dstMatrix3D_def]; rfl

/-- `dstMatrix3D n` is symmetric. -/
theorem isSymm_dstMatrix3D (n : ℕ) : (dstMatrix3D n).IsSymm := by
  rw [Matrix.IsSymm, dstMatrix3D_def, ← Matrix.kroneckerMap_transpose,
    (Matrix.isSymm_dstMatrix2D n).eq, (Matrix.isSymm_dstMatrix n).eq]

/-- `dstMatrix3D n` is involutive: `S_n^{(3D)} * S_n^{(3D)} = 1`. -/
theorem dstMatrix3D_mul_self (n : ℕ) : dstMatrix3D n * dstMatrix3D n = 1 := by
  rw [dstMatrix3D_def, ← Matrix.mul_kronecker_mul, Matrix.dstMatrix2D_mul_self,
    Matrix.dstMatrix_mul_self, Matrix.one_kronecker_one]

/-- `dstMatrix3D n` belongs to the real orthogonal group. -/
theorem dstMatrix3D_mem_orthogonalGroup (n : ℕ) :
    dstMatrix3D n ∈ Matrix.orthogonalGroup ((Fin n × Fin n) × Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, (isSymm_dstMatrix3D n).eq]
  exact dstMatrix3D_mul_self n

/-- `dstMatrix3D n` is invertible (`IsUnit`). -/
theorem isUnit_dstMatrix3D (n : ℕ) : IsUnit (dstMatrix3D n) :=
  ⟨⟨dstMatrix3D n, dstMatrix3D n, dstMatrix3D_mul_self n, dstMatrix3D_mul_self n⟩, rfl⟩

/-- `dstMatrix3D n` is its own inverse. -/
theorem inv_dstMatrix3D (n : ℕ) : (dstMatrix3D n)⁻¹ = dstMatrix3D n :=
  Matrix.inv_eq_right_inv (dstMatrix3D_mul_self n)

/-- Raw 1D DST-I eigenvalue of `laplacian1D n`. -/
noncomputable def laplacian1DRawEig (n : ℕ) (k : Fin n) : ℝ :=
  (meshStep n ^ 2)⁻¹ * Matrix.poissonTridiagEigenvalue n k

/-- Definitional unfolding of `laplacian1DRawEig`. -/
theorem laplacian1DRawEig_def (n : ℕ) (k : Fin n) :
    laplacian1DRawEig n k = (meshStep n ^ 2)⁻¹ * Matrix.poissonTridiagEigenvalue n k := by
  unfold laplacian1DRawEig; rfl

/-- Raw 2D DST-I eigenvalue of `laplacian2D n`. -/
noncomputable def laplacian2DRawEig (n : ℕ) (k : Fin n × Fin n) : ℝ :=
  Matrix.laplacian2DEigenvalue n (meshStep n) k

/-- Definitional unfolding of `laplacian2DRawEig`. -/
theorem laplacian2DRawEig_def (n : ℕ) (k : Fin n × Fin n) :
    laplacian2DRawEig n k = Matrix.laplacian2DEigenvalue n (meshStep n) k := by
  unfold laplacian2DRawEig; rfl

/-- Raw 3D DST-I eigenvalue of `laplacian3D n`. -/
noncomputable def laplacian3DRawEig (n : ℕ) (k : (Fin n × Fin n) × Fin n) : ℝ :=
  (meshStep n ^ 2)⁻¹ *
    (Matrix.poissonTridiagEigenvalue n k.1.1 +
     Matrix.poissonTridiagEigenvalue n k.1.2 +
     Matrix.poissonTridiagEigenvalue n k.2)

/-- Definitional unfolding of `laplacian3DRawEig`. -/
theorem laplacian3DRawEig_def (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    laplacian3DRawEig n k =
      (meshStep n ^ 2)⁻¹ *
        (Matrix.poissonTridiagEigenvalue n k.1.1 +
         Matrix.poissonTridiagEigenvalue n k.1.2 +
         Matrix.poissonTridiagEigenvalue n k.2) := by
  unfold laplacian3DRawEig; rfl

/-- Raw 1D DST-I eigenvalue of `scaledMass1D n`. -/
noncomputable def scaledMass1DRawEig (n : ℕ) (k : Fin n) : ℝ :=
  meshStep n * ((meshStep n / 6) * Matrix.massTridiagEigenvalue n k)

/-- Definitional unfolding of `scaledMass1DRawEig`. -/
theorem scaledMass1DRawEig_def (n : ℕ) (k : Fin n) :
    scaledMass1DRawEig n k =
      meshStep n * ((meshStep n / 6) * Matrix.massTridiagEigenvalue n k) := by
  unfold scaledMass1DRawEig; rfl

/-- Raw 2D DST-I eigenvalue of `scaledMass2D n`. -/
noncomputable def scaledMass2DRawEig (n : ℕ) (k : Fin n × Fin n) : ℝ :=
  Matrix.q1Mass2DEigenvalue n (meshStep n) k

/-- Definitional unfolding of `scaledMass2DRawEig`. -/
theorem scaledMass2DRawEig_def (n : ℕ) (k : Fin n × Fin n) :
    scaledMass2DRawEig n k = Matrix.q1Mass2DEigenvalue n (meshStep n) k := by
  unfold scaledMass2DRawEig; rfl

/-- Raw 3D DST-I eigenvalue of `scaledMass3D n`. -/
noncomputable def scaledMass3DRawEig (n : ℕ) (k : (Fin n × Fin n) × Fin n) : ℝ :=
  (meshStep n)⁻¹ *
    (((meshStep n / 6) * Matrix.massTridiagEigenvalue n k.1.1) *
     ((meshStep n / 6) * Matrix.massTridiagEigenvalue n k.1.2) *
     ((meshStep n / 6) * Matrix.massTridiagEigenvalue n k.2))

/-- Definitional unfolding of `scaledMass3DRawEig`. -/
theorem scaledMass3DRawEig_def (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    scaledMass3DRawEig n k =
      (meshStep n)⁻¹ *
        (((meshStep n / 6) * Matrix.massTridiagEigenvalue n k.1.1) *
         ((meshStep n / 6) * Matrix.massTridiagEigenvalue n k.1.2) *
         ((meshStep n / 6) * Matrix.massTridiagEigenvalue n k.2)) := by
  unfold scaledMass3DRawEig; rfl

/-- 1D DST-I diagonalization of `laplacian1D n`. -/
theorem dstMatrix_mul_laplacian1D_mul_dstMatrix (n : ℕ) :
    Matrix.dstMatrix n * laplacian1D n * Matrix.dstMatrix n =
      Matrix.diagonal (laplacian1DRawEig n) := by
  rw [laplacian1D_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.dstMatrix_mul_poissonTridiag_mul_dstMatrix]
  ext i j; by_cases hij : i = j <;> simp [hij, laplacian1DRawEig]

/-- 2D DST-I diagonalization of `laplacian2D n`. -/
theorem dstMatrix2D_mul_laplacian2D_mul_dstMatrix2D (n : ℕ) :
    Matrix.dstMatrix2D n * laplacian2D n * Matrix.dstMatrix2D n =
      Matrix.diagonal (laplacian2DRawEig n) :=
  Matrix.dstMatrix2D_mul_laplacian2D_mul_dstMatrix2D n (meshStep n)

/-- 3D DST-I diagonalization of `laplacian3D n`. -/
theorem dstMatrix3D_mul_laplacian3D_mul_dstMatrix3D (n : ℕ) :
    dstMatrix3D n * laplacian3D n * dstMatrix3D n =
      Matrix.diagonal (laplacian3DRawEig n) := by
  have h2d : Matrix.dstMatrix2D n *
      ((Matrix.poissonTridiag n ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) +
       ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.poissonTridiag n)) *
      Matrix.dstMatrix2D n =
      Matrix.diagonal (fun ab : Fin n × Fin n ↦
        Matrix.poissonTridiagEigenvalue n ab.1 + Matrix.poissonTridiagEigenvalue n ab.2) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.dstMatrix2D_def,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.dstMatrix_mul_self,
      Matrix.dstMatrix_mul_poissonTridiag_mul_dstMatrix, ← Matrix.diagonal_one,
      Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal]
    ext a b; by_cases hab : a = b <;> simp [hab]
  have hid2d : Matrix.dstMatrix2D n *
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
      Matrix.dstMatrix2D n = Matrix.diagonal (fun _ : Fin n × Fin n ↦ (1 : ℝ)) := by
    rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.dstMatrix2D_mul_self, Matrix.diagonal_one]
  rw [laplacian3D_def, dstMatrix3D_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.dstMatrix_mul_self,
    Matrix.dstMatrix_mul_poissonTridiag_mul_dstMatrix, h2d, hid2d,
    ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, laplacian3DRawEig]

/-- 1D DST-I diagonalization of `scaledMass1D n`. -/
theorem dstMatrix_mul_scaledMass1D_mul_dstMatrix (n : ℕ) :
    Matrix.dstMatrix n * scaledMass1D n * Matrix.dstMatrix n =
      Matrix.diagonal (scaledMass1DRawEig n) := by
  rw [scaledMass1D_def, mass1D_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.dstMatrix_mul_p1Mass1D_mul_dstMatrix]
  ext i j; by_cases hij : i = j <;> simp [hij, scaledMass1DRawEig]

/-- 2D DST-I diagonalization of `scaledMass2D n`. -/
theorem dstMatrix2D_mul_scaledMass2D_mul_dstMatrix2D (n : ℕ) :
    Matrix.dstMatrix2D n * scaledMass2D n * Matrix.dstMatrix2D n =
      Matrix.diagonal (scaledMass2DRawEig n) := by
  rw [scaledMass2D_eq_q1Mass2D]
  exact Matrix.dstMatrix2D_mul_q1Mass2D_mul_dstMatrix2D n (meshStep n)

/-- 3D DST-I diagonalization of `scaledMass3D n`. -/
theorem dstMatrix3D_mul_scaledMass3D_mul_dstMatrix3D (n : ℕ) :
    dstMatrix3D n * scaledMass3D n * dstMatrix3D n =
      Matrix.diagonal (scaledMass3DRawEig n) := by
  have h2d : Matrix.dstMatrix2D n * Matrix.q1Mass2D n (meshStep n) * Matrix.dstMatrix2D n =
      Matrix.diagonal (Matrix.q1Mass2DEigenvalue n (meshStep n)) :=
    Matrix.dstMatrix2D_mul_q1Mass2D_mul_dstMatrix2D n (meshStep n)
  rw [scaledMass3D_def, dstMatrix3D_def, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← scaledMass2D_def, scaledMass2D_eq_q1Mass2D, h2d, mass1D_def,
    Matrix.dstMatrix_mul_p1Mass1D_mul_dstMatrix, Matrix.diagonal_kronecker_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, scaledMass3DRawEig]

end SimultaneousDiagonalization

/-! ### Preconditioned Operators `T_d = M_d A_d` and Symmetric Similarity Transforms -/

section PreconditionedOperators

/-- Preconditioned 1D operator `T₁ = M₁ A₁`. -/
noncomputable def precondLaplacian1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  scaledMass1D n * laplacian1D n

/-- Definitional unfolding of `precondLaplacian1D`. -/
theorem precondLaplacian1D_def (n : ℕ) :
    precondLaplacian1D n = scaledMass1D n * laplacian1D n := by
  unfold precondLaplacian1D; rfl

/-- Preconditioned 2D operator `T₂ = M₂ A₂`. -/
noncomputable def precondLaplacian2D (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  scaledMass2D n * laplacian2D n

/-- Definitional unfolding of `precondLaplacian2D`. -/
theorem precondLaplacian2D_def (n : ℕ) :
    precondLaplacian2D n = scaledMass2D n * laplacian2D n := by
  unfold precondLaplacian2D; rfl

/-- Preconditioned 3D operator `T₃ = M₃ A₃`. -/
noncomputable def precondLaplacian3D (n : ℕ) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℝ :=
  scaledMass3D n * laplacian3D n

/-- Definitional unfolding of `precondLaplacian3D`. -/
theorem precondLaplacian3D_def (n : ℕ) :
    precondLaplacian3D n = scaledMass3D n * laplacian3D n := by
  unfold precondLaplacian3D; rfl

/-- Symmetric positive square root `M₁^{1/2}` of `scaledMass1D n`. -/
noncomputable def massSqrt1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.dstMatrix n * Matrix.diagonal (fun k ↦ Real.sqrt (scaledMass1DRawEig n k)) *
    Matrix.dstMatrix n

/-- Symmetric positive square root `M₂^{1/2}` of `scaledMass2D n`. -/
noncomputable def massSqrt2D (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.dstMatrix2D n * Matrix.diagonal (fun k ↦ Real.sqrt (scaledMass2DRawEig n k)) *
    Matrix.dstMatrix2D n

/-- Symmetric positive square root `M₃^{1/2}` of `scaledMass3D n`. -/
noncomputable def massSqrt3D (n : ℕ) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℝ :=
  dstMatrix3D n * Matrix.diagonal (fun k ↦ Real.sqrt (scaledMass3DRawEig n k)) *
    dstMatrix3D n

/-- Symmetric similarity-transformed 1D preconditioned operator `M₁^{1/2} A₁ M₁^{1/2}`. -/
noncomputable def symmPrecondLaplacian1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  massSqrt1D n * laplacian1D n * massSqrt1D n

/-- Symmetric similarity-transformed 2D preconditioned operator `M₂^{1/2} A₂ M₂^{1/2}`. -/
noncomputable def symmPrecondLaplacian2D (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  massSqrt2D n * laplacian2D n * massSqrt2D n

/-- Symmetric similarity-transformed 3D preconditioned operator `M₃^{1/2} A₃ M₃^{1/2}`. -/
noncomputable def symmPrecondLaplacian3D (n : ℕ) :
    Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℝ :=
  massSqrt3D n * laplacian3D n * massSqrt3D n

/-- Raw 1D DST-I eigenvalue of `precondLaplacian1D n`. -/
noncomputable def precondLaplacian1DRawEig (n : ℕ) (k : Fin n) : ℝ :=
  scaledMass1DRawEig n k * laplacian1DRawEig n k

/-- Definitional unfolding of `precondLaplacian1DRawEig`. -/
theorem precondLaplacian1DRawEig_def (n : ℕ) (k : Fin n) :
    precondLaplacian1DRawEig n k = scaledMass1DRawEig n k * laplacian1DRawEig n k := by
  unfold precondLaplacian1DRawEig; rfl

/-- Raw 2D DST-I eigenvalue of `precondLaplacian2D n`. -/
noncomputable def precondLaplacian2DRawEig (n : ℕ) (k : Fin n × Fin n) : ℝ :=
  scaledMass2DRawEig n k * laplacian2DRawEig n k

/-- Definitional unfolding of `precondLaplacian2DRawEig`. -/
theorem precondLaplacian2DRawEig_def (n : ℕ) (k : Fin n × Fin n) :
    precondLaplacian2DRawEig n k = scaledMass2DRawEig n k * laplacian2DRawEig n k := by
  unfold precondLaplacian2DRawEig; rfl

/-- Raw 3D DST-I eigenvalue of `precondLaplacian3D n`. -/
noncomputable def precondLaplacian3DRawEig (n : ℕ) (k : (Fin n × Fin n) × Fin n) : ℝ :=
  scaledMass3DRawEig n k * laplacian3DRawEig n k

/-- Definitional unfolding of `precondLaplacian3DRawEig`. -/
theorem precondLaplacian3DRawEig_def (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    precondLaplacian3DRawEig n k = scaledMass3DRawEig n k * laplacian3DRawEig n k := by
  unfold precondLaplacian3DRawEig; rfl

private lemma conj_prod_of_involutive {I : Type*} [Fintype I] [DecidableEq I]
    {S X Y : Matrix I I ℝ} {dX dY : I → ℝ}
    (hS : S * S = 1) (hX : S * X * S = Matrix.diagonal dX)
    (hY : S * Y * S = Matrix.diagonal dY) :
    S * (X * Y) * S = Matrix.diagonal (fun i ↦ dX i * dY i) := by
  calc S * (X * Y) * S = (S * X * 1) * Y * S := by simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = (S * X * (S * S)) * Y * S := by rw [hS]
    _ = (S * X * S) * (S * Y * S) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal dX * Matrix.diagonal dY := by rw [hX, hY]
    _ = Matrix.diagonal (fun i ↦ dX i * dY i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]

/-- 1D DST-I diagonalization of `precondLaplacian1D n`. -/
theorem dstMatrix_mul_precondLaplacian1D_mul_dstMatrix (n : ℕ) :
    Matrix.dstMatrix n * precondLaplacian1D n * Matrix.dstMatrix n =
      Matrix.diagonal (precondLaplacian1DRawEig n) :=
  conj_prod_of_involutive (Matrix.dstMatrix_mul_self n)
    (dstMatrix_mul_scaledMass1D_mul_dstMatrix n) (dstMatrix_mul_laplacian1D_mul_dstMatrix n)

/-- 2D DST-I diagonalization of `precondLaplacian2D n`. -/
theorem dstMatrix2D_mul_precondLaplacian2D_mul_dstMatrix2D (n : ℕ) :
    Matrix.dstMatrix2D n * precondLaplacian2D n * Matrix.dstMatrix2D n =
      Matrix.diagonal (precondLaplacian2DRawEig n) :=
  conj_prod_of_involutive (Matrix.dstMatrix2D_mul_self n)
    (dstMatrix2D_mul_scaledMass2D_mul_dstMatrix2D n)
    (dstMatrix2D_mul_laplacian2D_mul_dstMatrix2D n)

/-- 3D DST-I diagonalization of `precondLaplacian3D n`. -/
theorem dstMatrix3D_mul_precondLaplacian3D_mul_dstMatrix3D (n : ℕ) :
    dstMatrix3D n * precondLaplacian3D n * dstMatrix3D n =
      Matrix.diagonal (precondLaplacian3DRawEig n) :=
  conj_prod_of_involutive (dstMatrix3D_mul_self n)
    (dstMatrix3D_mul_scaledMass3D_mul_dstMatrix3D n)
    (dstMatrix3D_mul_laplacian3D_mul_dstMatrix3D n)

private lemma symm_sqrt_sandwich_eq_of_involutive {I : Type*} [Fintype I] [DecidableEq I]
    {S M A : Matrix I I ℝ} {dM dA : I → ℝ}
    (hS : S * S = 1) (hdM : ∀ i, 0 ≤ dM i)
    (hM : S * M * S = Matrix.diagonal dM) (hA : S * A * S = Matrix.diagonal dA) :
    let Mhalf := S * Matrix.diagonal (fun i ↦ Real.sqrt (dM i)) * S
    Mhalf * Mhalf = M ∧ Mhalf * A * Mhalf = M * A := by
  intro Mhalf
  have hM_eq : M = S * Matrix.diagonal dM * S := by
    calc M = 1 * M * 1 := by simp
      _ = (S * S) * M * (S * S) := by rw [hS]
      _ = S * (S * M * S) * S := by simp only [Matrix.mul_assoc]
      _ = S * Matrix.diagonal dM * S := by rw [hM]
  have hA_eq : A = S * Matrix.diagonal dA * S := by
    calc A = 1 * A * 1 := by simp
      _ = (S * S) * A * (S * S) := by rw [hS]
      _ = S * (S * A * S) * S := by simp only [Matrix.mul_assoc]
      _ = S * Matrix.diagonal dA * S := by rw [hA]
  have hsq_diag : Matrix.diagonal (fun i ↦ Real.sqrt (dM i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (dM i)) = Matrix.diagonal dM := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Real.mul_self_sqrt (hdM i)]
    · simp [hij]
  have hhalf_sq : Mhalf * Mhalf = M := by
    calc Mhalf * Mhalf = S * Matrix.diagonal (fun i ↦ Real.sqrt (dM i)) * (S * S) *
          Matrix.diagonal (fun i ↦ Real.sqrt (dM i)) * S := by
          dsimp [Mhalf]; simp only [Matrix.mul_assoc]
      _ = S * (Matrix.diagonal (fun i ↦ Real.sqrt (dM i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (dM i))) * S := by
          rw [hS]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = M := by rw [hsq_diag, hM_eq]
  have hsand : Mhalf * A * Mhalf = M * A := by
    calc Mhalf * A * Mhalf = S * Matrix.diagonal (fun i ↦ Real.sqrt (dM i)) * S *
          (S * Matrix.diagonal dA * S) * (S * Matrix.diagonal (fun i ↦ Real.sqrt (dM i)) * S) := by
          dsimp [Mhalf]; rw [hA_eq]
      _ = S * Matrix.diagonal (fun i ↦ Real.sqrt (dM i)) * (S * S) *
            Matrix.diagonal dA * (S * S) * Matrix.diagonal (fun i ↦ Real.sqrt (dM i)) * S := by
          simp only [Matrix.mul_assoc]
      _ = S * (Matrix.diagonal (fun i ↦ Real.sqrt (dM i)) * Matrix.diagonal dA *
            Matrix.diagonal (fun i ↦ Real.sqrt (dM i))) * S := by
          rw [hS]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = S * (Matrix.diagonal dM * Matrix.diagonal dA) * S := by
          congr 2; ext i j; by_cases hij : i = j
          · subst hij
            simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
            calc Real.sqrt (dM i) * dA i * Real.sqrt (dM i) =
                  (Real.sqrt (dM i) * Real.sqrt (dM i)) * dA i := by ring
              _ = dM i * dA i := by rw [Real.mul_self_sqrt (hdM i)]
          · simp [hij]
      _ = (S * Matrix.diagonal dM * S) * (S * Matrix.diagonal dA * S) := by
          calc S * (Matrix.diagonal dM * Matrix.diagonal dA) * S =
                S * Matrix.diagonal dM * 1 * Matrix.diagonal dA * S := by
                simp only [Matrix.mul_assoc, Matrix.mul_one]
            _ = S * Matrix.diagonal dM * (S * S) * Matrix.diagonal dA * S := by rw [hS]
            _ = (S * Matrix.diagonal dM * S) * (S * Matrix.diagonal dA * S) := by
                simp only [Matrix.mul_assoc]
      _ = M * A := by rw [← hM_eq, ← hA_eq]
  exact ⟨hhalf_sq, hsand⟩

private lemma scaledMass1DRawEig_nonneg (n : ℕ) (k : Fin n) : 0 ≤ scaledMass1DRawEig n k := by
  dsimp [scaledMass1DRawEig]
  have h1 := (meshStep_pos n).le
  have h2 := (Matrix.massTridiagEigenvalue_pos n k).le
  positivity

private lemma scaledMass2DRawEig_nonneg (n : ℕ) (k : Fin n × Fin n) : 0 ≤ scaledMass2DRawEig n k :=
  (Matrix.q1Mass2DEigenvalue_pos n (meshStep_ne_zero n) k).le

private lemma scaledMass3DRawEig_nonneg (n : ℕ) (k : (Fin n × Fin n) × Fin n) :
    0 ≤ scaledMass3DRawEig n k := by
  dsimp [scaledMass3DRawEig]
  have h1 := (meshStep_pos n).le
  have h2 := (Matrix.massTridiagEigenvalue_pos n k.1.1).le
  have h3 := (Matrix.massTridiagEigenvalue_pos n k.1.2).le
  have h4 := (Matrix.massTridiagEigenvalue_pos n k.2).le
  positivity

/-- Symmetric square-root identity `M₁^{1/2} * M₁^{1/2} = M₁` and similarity equivalence
`M₁^{1/2} A₁ M₁^{1/2} = M₁ A₁ = T₁` (`mass_CG.tex:140`). -/
theorem symmPrecondLaplacian1D_eq_precondLaplacian1D (n : ℕ) :
    massSqrt1D n * massSqrt1D n = scaledMass1D n ∧
      symmPrecondLaplacian1D n = precondLaplacian1D n :=
  symm_sqrt_sandwich_eq_of_involutive (Matrix.dstMatrix_mul_self n)
    (scaledMass1DRawEig_nonneg n) (dstMatrix_mul_scaledMass1D_mul_dstMatrix n)
    (dstMatrix_mul_laplacian1D_mul_dstMatrix n)

/-- Symmetric square-root identity `M₂^{1/2} * M₂^{1/2} = M₂` and similarity equivalence
`M₂^{1/2} A₂ M₂^{1/2} = M₂ A₂ = T₂` (`mass_CG.tex:140`). -/
theorem symmPrecondLaplacian2D_eq_precondLaplacian2D (n : ℕ) :
    massSqrt2D n * massSqrt2D n = scaledMass2D n ∧
      symmPrecondLaplacian2D n = precondLaplacian2D n :=
  symm_sqrt_sandwich_eq_of_involutive (Matrix.dstMatrix2D_mul_self n)
    (scaledMass2DRawEig_nonneg n) (dstMatrix2D_mul_scaledMass2D_mul_dstMatrix2D n)
    (dstMatrix2D_mul_laplacian2D_mul_dstMatrix2D n)

/-- Symmetric square-root identity `M₃^{1/2} * M₃^{1/2} = M₃` and similarity equivalence
`M₃^{1/2} A₃ M₃^{1/2} = M₃ A₃ = T₃` (`mass_CG.tex:140`). -/
theorem symmPrecondLaplacian3D_eq_precondLaplacian3D (n : ℕ) :
    massSqrt3D n * massSqrt3D n = scaledMass3D n ∧
      symmPrecondLaplacian3D n = precondLaplacian3D n :=
  symm_sqrt_sandwich_eq_of_involutive (dstMatrix3D_mul_self n)
    (scaledMass3DRawEig_nonneg n) (dstMatrix3D_mul_scaledMass3D_mul_dstMatrix3D n)
    (dstMatrix3D_mul_laplacian3D_mul_dstMatrix3D n)

end PreconditionedOperators

/-! ### Orthogonal-Diagonalization Spectral & Condition Number Calculus -/

section SpectralConditionNumber

open scoped Matrix.Norms.L2Operator

/-- If `X : Matrix I I ℝ` is orthogonally diagonalized by a symmetric involutive orthogonal matrix
`S` with strictly positive diagonal entries `d : I → ℝ`, then `X` is symmetric positive definite
and its `ℓ₂` condition number equals `(⨆ i, d i) / (⨅ i, d i)`. -/
theorem l2CondNumber_of_orthog_diag {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {S X : Matrix I I ℝ} {d : I → ℝ}
    (hS_symm : S.IsSymm) (hS_inv : S * S = 1)
    (hdiag : S * X * S = Matrix.diagonal d) (hd_pos : ∀ i, 0 < d i) :
    X.PosDef ∧ X.l2CondNumber = (⨆ i, d i) / (⨅ i, d i) := by
  have hS_unit : IsUnit S := ⟨⟨S, S, hS_inv, hS_inv⟩, rfl⟩
  have hS_orth : S ∈ Matrix.unitaryGroup I ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change S * Sᴴ = 1
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm.eq]
    exact hS_inv
  have hX_eq : X = Sᴴ * Matrix.diagonal d * S := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm.eq, ← hdiag]
    calc X = 1 * X * 1 := by simp
      _ = (S * S) * X * (S * S) := by rw [hS_inv]
      _ = S * (S * X * S) * S := by simp only [Matrix.mul_assoc]
  have hX_pd : X.PosDef := by
    rw [hX_eq]
    exact (Matrix.PosDef.diagonal hd_pos).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hS_unit)
  have hinv_diag : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
    Matrix.inv_eq_right_inv <| by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact mul_inv_cancel₀ (hd_pos i).ne'
      · simp [hij]
  have hfin : (Set.range d).Finite := Set.finite_range d
  have hne : (Set.range d).Nonempty := Set.range_nonempty d
  have hsup_mem : sSup (Set.range d) ∈ Set.range d := IsCompact.sSup_mem hfin.isCompact hne
  have hinf_mem : sInf (Set.range d) ∈ Set.range d := IsCompact.sInf_mem hfin.isCompact hne
  have hinf_pos : 0 < sInf (Set.range d) := by rcases hinf_mem with ⟨i, hi⟩; exact hi ▸ hd_pos i
  have hsup_nonneg : 0 ≤ sSup (Set.range d) := by
    rcases hsup_mem with ⟨i, hi⟩; exact hi ▸ (hd_pos i).le
  have hnorm_d : ‖d‖ = sSup (Set.range d) := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hsup_nonneg).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hd_pos i).le]; exact le_csSup hfin.bddAbove ⟨i, rfl⟩
    · rcases hsup_mem with ⟨j, hj⟩
      rw [← hj, ← Real.norm_of_nonneg (hd_pos j).le]; exact norm_le_pi_norm d j
  have hnorm_dinv : ‖fun i ↦ (d i)⁻¹‖ = (sInf (Set.range d))⁻¹ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hinf_pos.le)).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos i).le)]
      exact inv_anti₀ hinf_pos (csInf_le hfin.bddBelow ⟨i, rfl⟩)
    · rcases hinf_mem with ⟨j, hj⟩
      rw [← hj, ← Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos j).le)]
      exact norm_le_pi_norm (fun i ↦ (d i)⁻¹) j
  have hcond : X.l2CondNumber = (⨆ i, d i) / (⨅ i, d i) := by
    rw [← Matrix.l2CondNumber_unitary_mul_mul X hS_orth hS_orth, hdiag,
      Matrix.l2CondNumber_def, hinv_diag, Matrix.l2_opNorm_diagonal, Matrix.l2_opNorm_diagonal,
      hnorm_d, hnorm_dinv, div_eq_mul_inv, iSup, iInf]
  exact ⟨hX_pd, hcond⟩

end SpectralConditionNumber

end Papers.arxiv_2111_03191
