module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owe Axelsson, Maeddeh Pourbagher, Davod
   Khojasteh Salkuyeh, "Robust iteration methods for complex systems with an indefinite matrix
   term", arXiv:2110.00537, https://arxiv.org/abs/2110.00537. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2110_00537.ConvergenceIAndII
public import Papers.arxiv_2110_00537.ConvergenceIII
public import Papers.arxiv_2110_00537.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Numerical Examples and Scaling Bounds for Indefinite Complex Systems

Formalization of the three finite-difference test problems from Section 3 of
Axelsson, Pourbagher, and Salkuyeh (`arXiv:2110.00537`), together with positive definiteness
proofs, manufactured exact solutions, spectral scaling norm bounds, and convergence instantiations:

1. **Discrete 2D Dirichlet Laplacian**: `exLaplacian2D` (`h⁻² (T_m ⊕ T_m)`) and
   `exUnscaledLaplacian2D` (`T_m ⊕ T_m`), with symmetry and positive definiteness.
2. **Example 1**: damped wave / structural dynamics system
   `[(-\omega^2 M + K) + i \omega C] x = b` with `M = I`, `C = 5 \omega I + 0.02 K`,
   manufactured solution `(1 + i) e`, uniform `ℓ²` operator norm bound
   `‖T⁻¹ᐟ² W₂ T⁻¹ᐟ²‖ ≤ 1 / 5` for all `ω > 0`, `‖B̂‖ ≤ 1 / √2` and `‖B̂‖ ≤ 1 / √26` bounds, and
   unconditional convergence of Methods I, II, and III to `(1 + i) e`.
3. **Example 2 & Example 3**: 2D complex Helmholtz discretization
   `(K - \sigma_1 h^2 I + i \sigma_2 h^2 I) u = b`, exact scaling norm
   `‖T⁻¹ᐟ² W₂ T⁻¹ᐟ²‖ = \sigma_1 / \sigma_2`, manufactured solution `(1 + i) e`, adaptive
   Method III parameter `ex2Alpha`, asymptotic bounds for `σ₂ ≤ σ₁` and `σ₁ ≤ σ₂`, convergence
   instantiations, and the specialization `(\sigma_1, \sigma_2) = (100, 10)` with
   `‖T⁻¹ᐟ² W₂ T⁻¹ᐟ²‖ = 10`.

## Main declarations

- `Papers.arxiv_2110_00537.exMeshStep`, `Papers.arxiv_2110_00537.exMeshStep_def`,
  `Papers.arxiv_2110_00537.exMeshStep_pos`, `Papers.arxiv_2110_00537.exMeshStep_ne_zero`,
  `Papers.arxiv_2110_00537.onesVec`, `Papers.arxiv_2110_00537.onesVec_def`,
  `Papers.arxiv_2110_00537.onesVec_apply`.
- `Papers.arxiv_2110_00537.exLaplacian2D`, `Papers.arxiv_2110_00537.exLaplacian2D_def`,
  `Papers.arxiv_2110_00537.isSymm_exLaplacian2D`,
  `Papers.arxiv_2110_00537.posDef_exLaplacian2D`,
  `Papers.arxiv_2110_00537.exUnscaledLaplacian2D`,
  `Papers.arxiv_2110_00537.exUnscaledLaplacian2D_def`,
  `Papers.arxiv_2110_00537.isSymm_exUnscaledLaplacian2D`,
  `Papers.arxiv_2110_00537.posDef_exUnscaledLaplacian2D`.
- `Papers.arxiv_2110_00537.ex1W₁`, `Papers.arxiv_2110_00537.ex1W₁_def`,
  `Papers.arxiv_2110_00537.ex1W₂`, `Papers.arxiv_2110_00537.ex1W₂_def`,
  `Papers.arxiv_2110_00537.ex1T`, `Papers.arxiv_2110_00537.ex1T_def`,
  `Papers.arxiv_2110_00537.ex1Rhs`, `Papers.arxiv_2110_00537.ex1Rhs_def`,
  `Papers.arxiv_2110_00537.posDef_ex1W₁`, `Papers.arxiv_2110_00537.posDef_ex1W₂`,
  `Papers.arxiv_2110_00537.posDef_ex1T`, `Papers.arxiv_2110_00537.ex1_mulVec_manufactured`,
  `Papers.arxiv_2110_00537.scaledMat_ex1W₂_eq`,
  `Papers.arxiv_2110_00537.norm_scaledMat_ex1W₂_le`,
  `Papers.arxiv_2110_00537.ex1_methodI_hat_le_inv_sqrt_two`,
  `Papers.arxiv_2110_00537.ex1_methodI_hat_le_inv_sqrt_26`,
  `Papers.arxiv_2110_00537.ex1_methodI_converges`,
  `Papers.arxiv_2110_00537.ex1_methodII_converges`,
  `Papers.arxiv_2110_00537.ex1_methodIII_converges`.
- `Papers.arxiv_2110_00537.ex2W₁`, `Papers.arxiv_2110_00537.ex2W₁_def`,
  `Papers.arxiv_2110_00537.ex2W₂`, `Papers.arxiv_2110_00537.ex2W₂_def`,
  `Papers.arxiv_2110_00537.ex2T`, `Papers.arxiv_2110_00537.ex2T_def`,
  `Papers.arxiv_2110_00537.ex2Rhs`, `Papers.arxiv_2110_00537.ex2Rhs_def`,
  `Papers.arxiv_2110_00537.ex2Alpha`, `Papers.arxiv_2110_00537.ex2Alpha_def`,
  `Papers.arxiv_2110_00537.one_le_ex2Alpha`,
  `Papers.arxiv_2110_00537.posDef_ex2W₁`, `Papers.arxiv_2110_00537.posDef_ex2W₂`,
  `Papers.arxiv_2110_00537.posDef_ex2T`, `Papers.arxiv_2110_00537.ex2_mulVec_manufactured`,
  `Papers.arxiv_2110_00537.scaledMat_ex2W₂_eq`, `Papers.arxiv_2110_00537.norm_scaledMat_ex2W₂`,
  `Papers.arxiv_2110_00537.ex2_methodI_converges`,
  `Papers.arxiv_2110_00537.ex2_methodII_converges`,
  `Papers.arxiv_2110_00537.ex2_methodIII_converges`,
  `Papers.arxiv_2110_00537.ex2_methodIII_bound_of_ge`,
  `Papers.arxiv_2110_00537.ex2_methodIII_bound_of_le`.
- `Papers.arxiv_2110_00537.ex3W₁`, `Papers.arxiv_2110_00537.ex3W₁_def`,
  `Papers.arxiv_2110_00537.ex3W₂`, `Papers.arxiv_2110_00537.ex3W₂_def`,
  `Papers.arxiv_2110_00537.ex3T`, `Papers.arxiv_2110_00537.ex3T_def`,
  `Papers.arxiv_2110_00537.ex3Rhs`, `Papers.arxiv_2110_00537.ex3Rhs_def`,
  `Papers.arxiv_2110_00537.posDef_ex3W₁`, `Papers.arxiv_2110_00537.posDef_ex3W₂`,
  `Papers.arxiv_2110_00537.posDef_ex3T`, `Papers.arxiv_2110_00537.scaledMat_ex3W₂_eq`,
  `Papers.arxiv_2110_00537.norm_scaledMat_ex3W₂`,
  `Papers.arxiv_2110_00537.ex3_methodI_converges`,
  `Papers.arxiv_2110_00537.ex3_methodII_converges`,
  `Papers.arxiv_2110_00537.ex3_methodIII_converges`,
  `Papers.arxiv_2110_00537.ex3_methodIII_bound_at_ten`.

## Source correspondence

- `OA-MP-DKS.tex` (`arXiv:2110.00537`):
  - Section `\label{sec03}`, Example `\label{Ex1}` (lines 402–412): `exLaplacian2D`,
    `exMeshStep`, `ex1W₁`, `ex1W₂`, `ex1T`, `ex1Rhs`, `ex1_mulVec_manufactured`,
    `norm_scaledMat_ex1W₂_le`, `ex1_methodI_hat_le_inv_sqrt_two`,
    `ex1_methodI_hat_le_inv_sqrt_26`, `ex1_methodI_converges`,
    `ex1_methodII_converges`, `ex1_methodIII_converges`.
  - Section `\label{sec03}`, Example `\label{Ex2}` (lines 414–432): `exUnscaledLaplacian2D`,
    `ex2W₁`, `ex2W₂`, `ex2T`, `ex2Rhs`, `ex2Alpha`, `ex2_mulVec_manufactured`,
    `norm_scaledMat_ex2W₂`, `ex2_methodI_converges`, `ex2_methodII_converges`,
    `ex2_methodIII_converges`, `ex2_methodIII_bound_of_ge`, `ex2_methodIII_bound_of_le`.
  - Section `\label{sec03}`, Example `\label{Ex3}` (lines 435–445): `ex3W₁`, `ex3W₂`, `ex3T`,
    `ex3Rhs`, `norm_scaledMat_ex3W₂`, `ex3_methodI_converges`, `ex3_methodII_converges`,
    `ex3_methodIII_converges`, `ex3_methodIII_bound_at_ten`.
-/

public section

open Filter Matrix Complex
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2110_00537

private lemma posDef_ofReal_smul {ι : Type*}
    {M : Matrix ι ι ℂ} (hM : M.PosDef) {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • M).PosDef := by
  have heq : (c : ℂ) • M = c • M := by
    ext i j
    simp [Complex.real_smul]
  rw [heq]
  exact hM.smul hc

/-! ### 1. Discrete 2D Dirichlet Laplacians and Grid Helpers -/

section DiscreteLaplacian2D

/-- Uniform interior grid spacing `h = 1 / (m + 1)` on `[0, 1]` with `m` interior nodes. -/
noncomputable def exMeshStep (m : ℕ) : ℝ :=
  1 / ((m : ℝ) + 1)

/-- Definitional unfolding of `exMeshStep`. -/
theorem exMeshStep_def (m : ℕ) : exMeshStep m = 1 / ((m : ℝ) + 1) := by rfl

/-- The grid spacing `exMeshStep m` is strictly positive for all `m`. -/
theorem exMeshStep_pos (m : ℕ) : 0 < exMeshStep m := by
  rw [exMeshStep_def]
  positivity

/-- The grid spacing `exMeshStep m` is nonzero for all `m`. -/
theorem exMeshStep_ne_zero (m : ℕ) : exMeshStep m ≠ 0 :=
  (exMeshStep_pos m).ne'

/-- The all-ones vector `e = (1, 1, …, 1)ᵀ` in `ι → ℂ`. -/
def onesVec (ι : Type*) : ι → ℂ :=
  fun _ ↦ 1

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := by rfl

/-- Entrywise evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply (ι : Type*) (i : ι) : onesVec ι i = 1 := by rfl

/-- Scaled five-point 2D finite-difference Dirichlet Laplacian
`L_{m,h} ⊕ L_{m,h} = L_{m,h} ⊗ₖ I_m + I_m ⊗ₖ L_{m,h}` on `Fin m × Fin m`. -/
noncomputable def exLaplacian2D (m : ℕ) (h : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.kroneckerSum (Matrix.dirichletLaplacian1D m h) (Matrix.dirichletLaplacian1D m h)

/-- Definitional unfolding of `exLaplacian2D`. -/
theorem exLaplacian2D_def (m : ℕ) (h : ℝ) :
    exLaplacian2D m h =
      Matrix.kroneckerSum (Matrix.dirichletLaplacian1D m h) (Matrix.dirichletLaplacian1D m h) := by
  rfl

/-- `exLaplacian2D m h` is symmetric. -/
theorem isSymm_exLaplacian2D (m : ℕ) (h : ℝ) : (exLaplacian2D m h).IsSymm :=
  (Matrix.isSymm_dirichletLaplacian1D m h).kroneckerSum (Matrix.isSymm_dirichletLaplacian1D m h)

/-- `exLaplacian2D m h` is symmetric positive definite whenever `h ≠ 0`. -/
theorem posDef_exLaplacian2D (m : ℕ) {h : ℝ} (hh : h ≠ 0) : (exLaplacian2D m h).PosDef := by
  have h1D : (Matrix.dirichletLaplacian1D m h).PosDef := Matrix.posDef_dirichletLaplacian1D m hh
  rw [exLaplacian2D_def, Matrix.kroneckerSum_def]
  exact Matrix.PosDef.add
    (Matrix.PosDef.kronecker h1D Matrix.PosDef.one)
    (Matrix.PosDef.kronecker Matrix.PosDef.one h1D)

/-- Unscaled five-point 2D Dirichlet stiffness matrix `K = T_m ⊕ T_m = T_m ⊗ₖ I_m + I_m ⊗ₖ T_m`
on `Fin m × Fin m`, where `T_m = tridiag(-1, 2, -1)`. -/
def exUnscaledLaplacian2D (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.kroneckerSum (Matrix.poissonTridiag m) (Matrix.poissonTridiag m)

/-- Definitional unfolding of `exUnscaledLaplacian2D`. -/
theorem exUnscaledLaplacian2D_def (m : ℕ) :
    exUnscaledLaplacian2D m =
      Matrix.kroneckerSum (Matrix.poissonTridiag m) (Matrix.poissonTridiag m) := by
  rfl

/-- `exUnscaledLaplacian2D m` is symmetric. -/
theorem isSymm_exUnscaledLaplacian2D (m : ℕ) : (exUnscaledLaplacian2D m).IsSymm :=
  (Matrix.isSymm_poissonTridiag m).kroneckerSum (Matrix.isSymm_poissonTridiag m)

/-- `exUnscaledLaplacian2D m` is symmetric positive definite for all `m`. -/
theorem posDef_exUnscaledLaplacian2D (m : ℕ) : (exUnscaledLaplacian2D m).PosDef := by
  have h1D : (Matrix.poissonTridiag m).PosDef := Matrix.posDef_poissonTridiag m
  rw [exUnscaledLaplacian2D_def, Matrix.kroneckerSum_def]
  exact Matrix.PosDef.add
    (Matrix.PosDef.kronecker h1D Matrix.PosDef.one)
    (Matrix.PosDef.kronecker Matrix.PosDef.one h1D)

end DiscreteLaplacian2D

/-! ### 2. Example 1: Frequency-Domain Damped Wave / Structural Dynamics System -/

section Example1

/-- Stiffness term `W₁ = K` in Example 1, where `K` is the 5-point 2D Dirichlet Laplacian on the
unit square with mesh spacing `h = 1 / (m + 1)`. -/
noncomputable def ex1W₁ (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  realToComplexMatrix (exLaplacian2D m (exMeshStep m))

/-- Definitional unfolding of `ex1W₁`. -/
theorem ex1W₁_def (m : ℕ) :
    ex1W₁ m = realToComplexMatrix (exLaplacian2D m (exMeshStep m)) := by rfl

/-- Inertia term `W₂ = ω² I` in Example 1. -/
noncomputable def ex1W₂ (m : ℕ) (ω : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  ((ω ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)

/-- Definitional unfolding of `ex1W₂`. -/
theorem ex1W₂_def (m : ℕ) (ω : ℝ) :
    ex1W₂ m ω = ((ω ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) := by rfl

/-- Damping term `T = ω C = ω (5 ω I + 0.02 K)` in Example 1. -/
noncomputable def ex1T (m : ℕ) (ω : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  ((ω : ℂ)) • (((ω : ℂ)) • ((5 : ℂ) • 1) + ((0.02 : ℝ) : ℂ) • ex1W₁ m)

/-- Definitional unfolding of `ex1T`. -/
theorem ex1T_def (m : ℕ) (ω : ℝ) :
    ex1T m ω = ((ω : ℂ)) • (((ω : ℂ)) • ((5 : ℂ) • 1) + ((0.02 : ℝ) : ℂ) • ex1W₁ m) := by rfl

/-- Manufactured right-hand side `b = (1 + i) A e` for Example 1. -/
noncomputable def ex1Rhs (m : ℕ) (ω : ℝ) : (Fin m × Fin m) → ℂ :=
  (1 + Complex.I) • (systemMatrix (ex1W₁ m) (ex1W₂ m ω) (ex1T m ω) *ᵥ onesVec (Fin m × Fin m))

/-- Definitional unfolding of `ex1Rhs`. -/
theorem ex1Rhs_def (m : ℕ) (ω : ℝ) :
    ex1Rhs m ω =
      (1 + Complex.I) •
        (systemMatrix (ex1W₁ m) (ex1W₂ m ω) (ex1T m ω) *ᵥ onesVec (Fin m × Fin m)) := by
  rfl

/-- `ex1W₁ m` is Hermitian positive definite for every `m`. -/
theorem posDef_ex1W₁ (m : ℕ) : (ex1W₁ m).PosDef :=
  posDef_realToComplexMatrix (posDef_exLaplacian2D m (exMeshStep_ne_zero m))

/-- `ex1W₂ m ω` is Hermitian positive definite whenever `ω ≠ 0`. -/
theorem posDef_ex1W₂ (m : ℕ) {ω : ℝ} (hω : ω ≠ 0) : (ex1W₂ m ω).PosDef := by
  rw [ex1W₂_def]
  exact posDef_ofReal_smul Matrix.PosDef.one (sq_pos_of_ne_zero hω)

private lemma ex1T_eq_add (m : ℕ) (ω : ℝ) :
    ex1T m ω =
      ((5 * ω ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) +
        ((0.02 * ω : ℝ) : ℂ) • ex1W₁ m := by
  rw [ex1T_def, smul_add, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- `ex1T m ω` is Hermitian positive definite whenever `0 < ω`. -/
theorem posDef_ex1T (m : ℕ) {ω : ℝ} (hω : 0 < ω) : (ex1T m ω).PosDef := by
  rw [ex1T_eq_add]
  exact Matrix.PosDef.add
    (posDef_ofReal_smul Matrix.PosDef.one (by positivity : (0 : ℝ) < 5 * ω ^ 2))
    (posDef_ofReal_smul (posDef_ex1W₁ m) (by positivity : (0 : ℝ) < 0.02 * ω))

/-- In Example 1, `(1 + i) e` solves `[(-\omega^2 I + K) + i \omega C] x = ex1Rhs m ω`. -/
theorem ex1_mulVec_manufactured (m : ℕ) (ω : ℝ) :
    systemMatrix (ex1W₁ m) (ex1W₂ m ω) (ex1T m ω) *ᵥ ((1 + Complex.I) • onesVec (Fin m × Fin m)) =
      ex1Rhs m ω := by
  rw [ex1Rhs_def, Matrix.mulVec_smul]

/-- Explicit inverse formula `T⁻¹ᐟ² W₂ T⁻¹ᐟ² = ω² T⁻¹` for Example 1. -/
theorem scaledMat_ex1W₂_eq (m : ℕ) {ω : ℝ} (hω : 0 < ω) :
    scaledMat (ex1W₂ m ω) (posDef_ex1T m hω) = ((ω ^ 2 : ℝ) : ℂ) • (ex1T m ω)⁻¹ := by
  rw [scaledMat_def, ex1W₂_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    posDefInvSqrt_mul_self]

/-- **Uniform spectral scaling bound for Example 1**: for every grid size `m` and every driving
frequency `ω > 0`, `‖T⁻¹ᐟ² W₂ T⁻¹ᐟ²‖ ≤ 1 / 5`. -/
theorem norm_scaledMat_ex1W₂_le (m : ℕ) {ω : ℝ} (hω : 0 < ω) :
    ‖scaledMat (ex1W₂ m ω) (posDef_ex1T m hω)‖ ≤ 1 / 5 := by
  let hT := posDef_ex1T m hω
  let hS := scaledMat_posDef (posDef_ex1W₂ m hω.ne') hT
  rw [hS.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  let v : (Fin m × Fin m) → ℂ := ⇑(hS.isHermitian.eigenvectorBasis j)
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hS.isHermitian.eigenvectorBasis.orthonormal.ne_zero j
    ext ij
    exact congr_fun h0 ij
  have heig : scaledMat (ex1W₂ m ω) hT *ᵥ v = (hS.isHermitian.eigenvalues j : ℂ) • v := by
    simpa [v, RCLike.real_smul_eq_coe_smul] using hS.isHermitian.mulVec_eigenvectorBasis j
  have hT_mul : ex1T m ω *ᵥ (scaledMat (ex1W₂ m ω) hT *ᵥ v) = ((ω ^ 2 : ℝ) : ℂ) • v := by
    rw [scaledMat_ex1W₂_eq m hω, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hT.isUnit),
      Matrix.one_mulVec]
  rw [heig, Matrix.mulVec_smul] at hT_mul
  have hquad_eq :
      star v ⬝ᵥ (((hS.isHermitian.eigenvalues j : ℂ)) • (ex1T m ω *ᵥ v)) =
        star v ⬝ᵥ (((ω ^ 2 : ℝ) : ℂ) • v) :=
    congr_arg (dotProduct (star v)) hT_mul
  have hT_quad :
      star v ⬝ᵥ (ex1T m ω *ᵥ v) =
        ((5 * ω ^ 2 * Matrix.complexNormSq v +
            0.02 * ω * Matrix.complexQuadForm (exLaplacian2D m (exMeshStep m)) v : ℝ) : ℂ) := by
    rw [ex1T_eq_add, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
      Matrix.one_mulVec, Matrix.star_dotProduct_self_eq_ofReal_complexNormSq,
      ex1W₁_def, realToComplexMatrix_def,
      (isSymm_exLaplacian2D m (exMeshStep m)).star_dotProduct_map_ofReal_mulVec_eq_ofReal,
      smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hT_quad,
    Matrix.star_dotProduct_self_eq_ofReal_complexNormSq] at hquad_eq
  have hre :
      hS.isHermitian.eigenvalues j *
          (5 * ω ^ 2 * Matrix.complexNormSq v +
            0.02 * ω * Matrix.complexQuadForm (exLaplacian2D m (exMeshStep m)) v) =
        ω ^ 2 * Matrix.complexNormSq v := by
    have := congr_arg Complex.re hquad_eq
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at this
    exact this
  have hnorm_pos : 0 < Matrix.complexNormSq v := Matrix.complexNormSq_pos_iff.mpr hv_ne
  have hq_pos : 0 < Matrix.complexQuadForm (exLaplacian2D m (exMeshStep m)) v :=
    (posDef_exLaplacian2D m (exMeshStep_ne_zero m)).complexQuadForm_pos hv_ne
  have hlam_pos : 0 < hS.isHermitian.eigenvalues j := hS.eigenvalues_pos j
  rw [Real.norm_eq_abs, abs_of_pos hlam_pos]
  have hden_pos :
      0 < 5 * ω ^ 2 * Matrix.complexNormSq v +
        0.02 * ω * Matrix.complexQuadForm (exLaplacian2D m (exMeshStep m)) v := by
    positivity
  have h5_lt :
      5 * (ω ^ 2 * Matrix.complexNormSq v) <
        5 * ω ^ 2 * Matrix.complexNormSq v +
          0.02 * ω * Matrix.complexQuadForm (exLaplacian2D m (exMeshStep m)) v := by
    nlinarith
  nlinarith

/-- For `m ≥ 1` and `ω > 0`, Example 1 satisfies `‖B̂‖ ≤ 1 / √2` (`OA-MP-DKS.tex`, line 276 and
line 411: no scaling is needed). -/
theorem ex1_methodI_hat_le_inv_sqrt_two {m : ℕ} (hm : 1 ≤ m) {ω : ℝ} (hω : 0 < ω) :
    ‖methodIHat (ex1W₁ m) (ex1W₂ m ω) (posDef_ex1T m hω)‖ ≤ 1 / Real.sqrt 2 := by
  have : Nonempty (Fin m × Fin m) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  have hle : ‖scaledMat (ex1W₂ m ω) (posDef_ex1T m hω)‖ ≤ 1 :=
    (norm_scaledMat_ex1W₂_le m hω).trans (by norm_num)
  exact (methodIB_eigenvalue_le_inv_sqrt_two (posDef_ex1W₁ m) (posDef_ex1W₂ m hω.ne')
    (posDef_ex1T m hω) (Or.inr hle)).1

private lemma sqrt_inv_one_add_zpow_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hle : b ≤ c) :
    Real.sqrt ((1 + b ^ (-2 : ℤ))⁻¹ * (1 + a ^ (-2 : ℤ))⁻¹) ≤
      (Real.sqrt (1 + c ^ (-2 : ℤ)))⁻¹ := by
  have hb2_le : b ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hb.le hle 2
  have hbz_ge : c ^ (-2 : ℤ) ≤ b ^ (-2 : ℤ) := by
    simp only [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
    exact inv_anti₀ (sq_pos_of_pos hb) hb2_le
  have hb_inv : (1 + b ^ (-2 : ℤ))⁻¹ ≤ (1 + c ^ (-2 : ℤ))⁻¹ := by
    have hpos : 0 < 1 + c ^ (-2 : ℤ) := add_pos zero_lt_one (zpow_pos hc _)
    exact inv_anti₀ hpos (by linarith)
  have ha_nn : 0 ≤ (1 + a ^ (-2 : ℤ))⁻¹ :=
    inv_nonneg.mpr (add_nonneg zero_le_one (zpow_nonneg ha.le _))
  have ha_le : (1 + a ^ (-2 : ℤ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (zpow_nonneg ha.le _))
  have hprod :
      (1 + b ^ (-2 : ℤ))⁻¹ * (1 + a ^ (-2 : ℤ))⁻¹ ≤ (1 + c ^ (-2 : ℤ))⁻¹ := by
    calc (1 + b ^ (-2 : ℤ))⁻¹ * (1 + a ^ (-2 : ℤ))⁻¹
        ≤ (1 + c ^ (-2 : ℤ))⁻¹ * 1 :=
          mul_le_mul hb_inv ha_le ha_nn
            (inv_nonneg.mpr (add_nonneg zero_le_one (zpow_nonneg hc.le _)))
      _ = (1 + c ^ (-2 : ℤ))⁻¹ := mul_one _
  calc Real.sqrt ((1 + b ^ (-2 : ℤ))⁻¹ * (1 + a ^ (-2 : ℤ))⁻¹)
      ≤ Real.sqrt ((1 + c ^ (-2 : ℤ))⁻¹) := Real.sqrt_le_sqrt hprod
    _ = (Real.sqrt (1 + c ^ (-2 : ℤ)))⁻¹ := by
      rw [← one_div, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]

/-- For `m ≥ 1` and `ω > 0`, the uniform bound `‖Ŵ₂‖ ≤ 1 / 5` yields the sharper Method I/II
contraction bound `‖B̂‖ ≤ 1 / √26` (`OA-MP-DKS.tex`, line 242 and line 411). -/
theorem ex1_methodI_hat_le_inv_sqrt_26 {m : ℕ} (hm : 1 ≤ m) {ω : ℝ} (hω : 0 < ω) :
    ‖methodIHat (ex1W₁ m) (ex1W₂ m ω) (posDef_ex1T m hω)‖ ≤ 1 / Real.sqrt 26 := by
  have : Nonempty (Fin m × Fin m) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  have hW₁ := scaledMat_posDef (posDef_ex1W₁ m) (posDef_ex1T m hω)
  have hW₂ := scaledMat_posDef (posDef_ex1W₂ m hω.ne') (posDef_ex1T m hω)
  rw [methodIHat_def]
  have h1 := l2_opNorm_methodI_hat_le hW₁ hW₂
  have h2 := sqrt_inv_one_add_zpow_le (posDef_l2_opNorm_pos hW₁) (posDef_l2_opNorm_pos hW₂)
    (by norm_num : (0 : ℝ) < 1 / 5) (norm_scaledMat_ex1W₂_le m hω)
  have h3 : (Real.sqrt (1 + (1 / 5 : ℝ) ^ (-2 : ℤ)))⁻¹ = 1 / Real.sqrt 26 := by
    norm_num [one_div]
  exact (h1.trans h2).trans_eq h3

private lemma ex1_inv_mulVec_rhs (m : ℕ) {ω : ℝ} (hω : 0 < ω) :
    (systemMatrix (ex1W₁ m) (ex1W₂ m ω) (ex1T m ω))⁻¹ *ᵥ ex1Rhs m ω =
      (1 + Complex.I) • onesVec (Fin m × Fin m) := by
  have hA := isUnit_systemMatrix (posDef_ex1W₁ m) (posDef_ex1W₂ m hω.ne') (posDef_ex1T m hω)
  rw [← ex1_mulVec_manufactured m ω, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((systemMatrix _ _ _).isUnit_iff_isUnit_det.mp hA), one_mulVec]

/-- Method I converges to `(1 + i) e` for Example 1 for any `m` and `ω > 0`. -/
theorem ex1_methodI_converges (m : ℕ) {ω : ℝ} (hω : 0 < ω)
    (x₀ : (Fin m × Fin m) → ℂ) :
    Tendsto (fun k : ℕ ↦
        (methodISweep (ex1W₁ m) (ex1W₂ m ω) (ex1T m ω) (ex1Rhs m ω))^[k] x₀)
      atTop (nhds ((1 + Complex.I) • onesVec (Fin m × Fin m))) := by
  rw [← ex1_inv_mulVec_rhs m hω]
  exact methodI_converges (posDef_ex1W₁ m) (posDef_ex1W₂ m hω.ne') (posDef_ex1T m hω)
    (ex1Rhs m ω) x₀

/-- Method II converges to `(1 + i) e` for Example 1 for any `m` and `ω > 0`. -/
theorem ex1_methodII_converges (m : ℕ) {ω : ℝ} (hω : 0 < ω)
    (x₀ : (Fin m × Fin m) → ℂ) :
    Tendsto (fun k : ℕ ↦
        (methodIISweep (ex1W₁ m) (ex1W₂ m ω) (ex1T m ω) (ex1Rhs m ω))^[k] x₀)
      atTop (nhds ((1 + Complex.I) • onesVec (Fin m × Fin m))) := by
  rw [← ex1_inv_mulVec_rhs m hω]
  exact methodII_converges (posDef_ex1W₁ m) (posDef_ex1W₂ m hω.ne') (posDef_ex1T m hω)
    (ex1Rhs m ω) x₀

/-- Method III converges to `(1 + i) e` for Example 1 for any `m`, `ω > 0`, and
`1 ≤ α`. -/
theorem ex1_methodIII_converges (m : ℕ) {ω : ℝ} (hω : 0 < ω) {α : ℝ} (hα : 1 ≤ α)
    (x₀ : (Fin m × Fin m) → ℂ) :
    Tendsto (fun k : ℕ ↦
        (methodIIISweep (ex1W₁ m) (ex1W₂ m ω) (ex1T m ω) α (ex1Rhs m ω))^[k] x₀)
      atTop (nhds ((1 + Complex.I) • onesVec (Fin m × Fin m))) := by
  rw [← ex1_inv_mulVec_rhs m hω]
  exact methodIII_converges (posDef_ex1W₁ m) (posDef_ex1W₂ m hω.ne') (posDef_ex1T m hω) hα
    (ex1Rhs m ω) x₀

end Example1

/-! ### 3. Examples 2 and 3: 2D Complex Helmholtz Discretization -/

section Example2And3

/-- Unscaled 2D Dirichlet stiffness matrix `W₁ = K` in Examples 2 and 3. -/
noncomputable def ex2W₁ (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  realToComplexMatrix (exUnscaledLaplacian2D m)

/-- Definitional unfolding of `ex2W₁`. -/
theorem ex2W₁_def (m : ℕ) :
    ex2W₁ m = realToComplexMatrix (exUnscaledLaplacian2D m) := by rfl

/-- Mass shift `W₂ = σ₁ h² I` in Example 2. -/
noncomputable def ex2W₂ (m : ℕ) (σ₁ : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  ((σ₁ * exMeshStep m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)

/-- Definitional unfolding of `ex2W₂`. -/
theorem ex2W₂_def (m : ℕ) (σ₁ : ℝ) :
    ex2W₂ m σ₁ =
      ((σ₁ * exMeshStep m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) := by
  rfl

/-- Imaginary mass term `T = σ₂ h² I` in Example 2. -/
noncomputable def ex2T (m : ℕ) (σ₂ : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  ((σ₂ * exMeshStep m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)

/-- Definitional unfolding of `ex2T`. -/
theorem ex2T_def (m : ℕ) (σ₂ : ℝ) :
    ex2T m σ₂ =
      ((σ₂ * exMeshStep m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) := by
  rfl

/-- Manufactured right-hand side `b = (1 + i) A e` for Example 2. -/
noncomputable def ex2Rhs (m : ℕ) (σ₁ σ₂ : ℝ) : (Fin m × Fin m) → ℂ :=
  (1 + Complex.I) • (systemMatrix (ex2W₁ m) (ex2W₂ m σ₁) (ex2T m σ₂) *ᵥ onesVec (Fin m × Fin m))

/-- Definitional unfolding of `ex2Rhs`. -/
theorem ex2Rhs_def (m : ℕ) (σ₁ σ₂ : ℝ) :
    ex2Rhs m σ₁ σ₂ =
      (1 + Complex.I) •
        (systemMatrix (ex2W₁ m) (ex2W₂ m σ₁) (ex2T m σ₂) *ᵥ onesVec (Fin m × Fin m)) := by
  rfl

/-- `ex2W₁ m` is Hermitian positive definite for every `m`. -/
theorem posDef_ex2W₁ (m : ℕ) : (ex2W₁ m).PosDef :=
  posDef_realToComplexMatrix (posDef_exUnscaledLaplacian2D m)

/-- `ex2W₂ m σ₁` is Hermitian positive definite whenever `0 < σ₁`. -/
theorem posDef_ex2W₂ (m : ℕ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) : (ex2W₂ m σ₁).PosDef := by
  rw [ex2W₂_def]
  have hh := exMeshStep_pos m
  exact posDef_ofReal_smul Matrix.PosDef.one (by positivity)

/-- `ex2T m σ₂` is Hermitian positive definite whenever `0 < σ₂`. -/
theorem posDef_ex2T (m : ℕ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) : (ex2T m σ₂).PosDef := by
  rw [ex2T_def]
  have hh := exMeshStep_pos m
  exact posDef_ofReal_smul Matrix.PosDef.one (by positivity)

/-- In Example 2, `(1 + i) e` solves `(K - σ₁ h² I + i σ₂ h² I) x = ex2Rhs m σ₁ σ₂`. -/
theorem ex2_mulVec_manufactured (m : ℕ) (σ₁ σ₂ : ℝ) :
    systemMatrix (ex2W₁ m) (ex2W₂ m σ₁) (ex2T m σ₂) *ᵥ ((1 + Complex.I) • onesVec (Fin m × Fin m)) =
      ex2Rhs m σ₁ σ₂ := by
  rw [ex2Rhs_def, Matrix.mulVec_smul]

/-- Exact scaling identity `T⁻¹ᐟ² W₂ T⁻¹ᐟ² = (σ₁ / σ₂) I` in Example 2 for `σ₂ > 0`. -/
theorem scaledMat_ex2W₂_eq (m : ℕ) (σ₁ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) :
    scaledMat (ex2W₂ m σ₁) (posDef_ex2T m hσ₂) =
      ((σ₁ / σ₂ : ℝ) : ℂ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) := by
  let hT := posDef_ex2T m hσ₂
  have hh_ne : exMeshStep m ≠ 0 := exMeshStep_ne_zero m
  have hden_ne : ((σ₂ * exMeshStep m ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero hσ₂.ne' (pow_ne_zero 2 hh_ne))
  have hT_inv :
      (ex2T m σ₂)⁻¹ =
        ((σ₂ * exMeshStep m ^ 2 : ℝ) : ℂ)⁻¹ •
          (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) := by
    apply hT.isUnit.mul_left_cancel
    rw [Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hT.isUnit),
      ex2T_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hden_ne, one_smul]
  rw [scaledMat_def, ex2W₂_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    posDefInvSqrt_mul_self, hT_inv, smul_smul]
  congr 1
  push_cast
  have hσ₂_ne : (σ₂ : ℂ) ≠ 0 := by exact_mod_cast hσ₂.ne'
  have hh_c_ne : (exMeshStep m : ℂ) ≠ 0 := by exact_mod_cast hh_ne
  field_simp

/-- **Exact scaling norm for Example 2**: for `m ≥ 1`, `σ₁ > 0`, and `σ₂ > 0`,
`‖T⁻¹ᐟ² W₂ T⁻¹ᐟ²‖ = σ₁ / σ₂`. -/
theorem norm_scaledMat_ex2W₂ {m : ℕ} (hm : 1 ≤ m) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ‖scaledMat (ex2W₂ m σ₁) (posDef_ex2T m hσ₂)‖ = σ₁ / σ₂ := by
  have hne : Nonempty (Fin m × Fin m) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  rw [scaledMat_ex2W₂_eq m σ₁ hσ₂, norm_smul, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal,
    pi_norm_const, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hσ₁ hσ₂),
    norm_one, mul_one]

/-- Stiffness matrix `W₁ = K` in Example 3. -/
noncomputable def ex3W₁ (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  ex2W₁ m

/-- Definitional unfolding of `ex3W₁`. -/
theorem ex3W₁_def (m : ℕ) : ex3W₁ m = ex2W₁ m := by rfl

/-- Mass shift `W₂ = 100 h² I` in Example 3. -/
noncomputable def ex3W₂ (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  ex2W₂ m 100

/-- Definitional unfolding of `ex3W₂`. -/
theorem ex3W₂_def (m : ℕ) : ex3W₂ m = ex2W₂ m 100 := by rfl

/-- Imaginary mass term `T = 10 h² I` in Example 3. -/
noncomputable def ex3T (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  ex2T m 10

/-- Definitional unfolding of `ex3T`. -/
theorem ex3T_def (m : ℕ) : ex3T m = ex2T m 10 := by rfl

/-- Discretized source vector `b_{(i, j)} = h² exp(x_i + i y_j)` with
`x_i = (i + 1) h`, `y_j = (j + 1) h` for `-Δu - 100 u + 10 i u = e^{x + i y}` in Example 3. -/
noncomputable def ex3Rhs (m : ℕ) : (Fin m × Fin m) → ℂ :=
  fun ij ↦
    ((exMeshStep m ^ 2 : ℝ) : ℂ) *
      Complex.exp
        (((((ij.1.1 : ℝ) + 1) * exMeshStep m : ℝ) : ℂ) +
          Complex.I * ((((ij.2.1 : ℝ) + 1) * exMeshStep m : ℝ) : ℂ))

/-- Definitional unfolding of `ex3Rhs`. -/
theorem ex3Rhs_def (m : ℕ) :
    ex3Rhs m = fun ij ↦
      ((exMeshStep m ^ 2 : ℝ) : ℂ) *
        Complex.exp
          (((((ij.1.1 : ℝ) + 1) * exMeshStep m : ℝ) : ℂ) +
            Complex.I * ((((ij.2.1 : ℝ) + 1) * exMeshStep m : ℝ) : ℂ)) := by
  rfl

/-- `ex3W₁ m` is Hermitian positive definite for every `m`. -/
theorem posDef_ex3W₁ (m : ℕ) : (ex3W₁ m).PosDef :=
  posDef_ex2W₁ m

/-- `ex3W₂ m` is Hermitian positive definite for every `m`. -/
theorem posDef_ex3W₂ (m : ℕ) : (ex3W₂ m).PosDef :=
  posDef_ex2W₂ m (by norm_num)

/-- `ex3T m` is Hermitian positive definite for every `m`. -/
theorem posDef_ex3T (m : ℕ) : (ex3T m).PosDef :=
  posDef_ex2T m (by norm_num)

/-- Exact scaling identity `T⁻¹ᐟ² W₂ T⁻¹ᐟ² = 10 I` in Example 3. -/
theorem scaledMat_ex3W₂_eq (m : ℕ) :
    scaledMat (ex3W₂ m) (posDef_ex3T m) =
      (10 : ℂ) • (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) := by
  have h := scaledMat_ex2W₂_eq m 100 (by norm_num : (0 : ℝ) < 10)
  norm_num at h
  exact h

/-- **Exact scaling norm for Example 3**: for `m ≥ 1`, `‖T⁻¹ᐟ² W₂ T⁻¹ᐟ²‖ = 10`. -/
theorem norm_scaledMat_ex3W₂ {m : ℕ} (hm : 1 ≤ m) :
    ‖scaledMat (ex3W₂ m) (posDef_ex3T m)‖ = 10 := by
  have h := norm_scaledMat_ex2W₂ hm (by norm_num : (0 : ℝ) < 100) (by norm_num : (0 : ℝ) < 10)
  norm_num at h
  exact h

/-- Adaptive Method III scaling parameter `α = σ₁ / σ₂` when `σ₁ / σ₂ > 1` and `1` otherwise
(`OA-MP-DKS.tex`, Example `\label{Ex2}`, line 431). -/
noncomputable def ex2Alpha (σ₁ σ₂ : ℝ) : ℝ :=
  if 1 < σ₁ / σ₂ then σ₁ / σ₂ else 1

/-- Definitional unfolding of `ex2Alpha`. -/
theorem ex2Alpha_def (σ₁ σ₂ : ℝ) :
    ex2Alpha σ₁ σ₂ = if 1 < σ₁ / σ₂ then σ₁ / σ₂ else 1 := by rfl

/-- `1 ≤ ex2Alpha σ₁ σ₂` for all `σ₁, σ₂ : ℝ`. -/
theorem one_le_ex2Alpha (σ₁ σ₂ : ℝ) : 1 ≤ ex2Alpha σ₁ σ₂ := by
  rw [ex2Alpha_def]
  split_ifs with h
  · exact h.le
  · exact le_rfl

private lemma ex2Alpha_eq_div_of_le {σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hle : σ₂ ≤ σ₁) :
    ex2Alpha σ₁ σ₂ = σ₁ / σ₂ := by
  rw [ex2Alpha_def]
  have hge1 : 1 ≤ σ₁ / σ₂ := (one_le_div hσ₂).mpr hle
  split_ifs with h
  · rfl
  · exact le_antisymm hge1 (not_lt.mp h)

private lemma ex2Alpha_eq_one_of_le {σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hle : σ₁ ≤ σ₂) :
    ex2Alpha σ₁ σ₂ = 1 := by
  rw [ex2Alpha_def]
  have hle1 : σ₁ / σ₂ ≤ 1 := (div_le_one hσ₂).mpr hle
  simp [not_lt.mpr hle1]

private lemma ex2_inv_mulVec_rhs (m : ℕ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    (systemMatrix (ex2W₁ m) (ex2W₂ m σ₁) (ex2T m σ₂))⁻¹ *ᵥ ex2Rhs m σ₁ σ₂ =
      (1 + Complex.I) • onesVec (Fin m × Fin m) := by
  have hA := isUnit_systemMatrix (posDef_ex2W₁ m) (posDef_ex2W₂ m hσ₁) (posDef_ex2T m hσ₂)
  rw [← ex2_mulVec_manufactured m σ₁ σ₂, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((systemMatrix _ _ _).isUnit_iff_isUnit_det.mp hA), one_mulVec]

/-- Method I converges to `(1 + i) e` for Example 2 when `σ₁ > 0` and `σ₂ > 0`. -/
theorem ex2_methodI_converges (m : ℕ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (x₀ : (Fin m × Fin m) → ℂ) :
    Tendsto (fun k : ℕ ↦
        (methodISweep (ex2W₁ m) (ex2W₂ m σ₁) (ex2T m σ₂) (ex2Rhs m σ₁ σ₂))^[k] x₀)
      atTop (nhds ((1 + Complex.I) • onesVec (Fin m × Fin m))) := by
  rw [← ex2_inv_mulVec_rhs m hσ₁ hσ₂]
  exact methodI_converges (posDef_ex2W₁ m) (posDef_ex2W₂ m hσ₁) (posDef_ex2T m hσ₂)
    (ex2Rhs m σ₁ σ₂) x₀

/-- Method II converges to `(1 + i) e` for Example 2 when `σ₁ > 0` and
`σ₂ > 0`. -/
theorem ex2_methodII_converges (m : ℕ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (x₀ : (Fin m × Fin m) → ℂ) :
    Tendsto (fun k : ℕ ↦
        (methodIISweep (ex2W₁ m) (ex2W₂ m σ₁) (ex2T m σ₂) (ex2Rhs m σ₁ σ₂))^[k] x₀)
      atTop (nhds ((1 + Complex.I) • onesVec (Fin m × Fin m))) := by
  rw [← ex2_inv_mulVec_rhs m hσ₁ hσ₂]
  exact methodII_converges (posDef_ex2W₁ m) (posDef_ex2W₂ m hσ₁) (posDef_ex2T m hσ₂)
    (ex2Rhs m σ₁ σ₂) x₀

/-- Method III with adaptive parameter `ex2Alpha σ₁ σ₂` converges to `(1 + i) e` for Example 2
whenever `σ₁ > 0` and `σ₂ > 0`. -/
theorem ex2_methodIII_converges (m : ℕ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (x₀ : (Fin m × Fin m) → ℂ) :
    Tendsto (fun k : ℕ ↦
        (methodIIISweep (ex2W₁ m) (ex2W₂ m σ₁) (ex2T m σ₂) (ex2Alpha σ₁ σ₂)
          (ex2Rhs m σ₁ σ₂))^[k] x₀)
      atTop (nhds ((1 + Complex.I) • onesVec (Fin m × Fin m))) := by
  rw [← ex2_inv_mulVec_rhs m hσ₁ hσ₂]
  exact methodIII_converges (posDef_ex2W₁ m) (posDef_ex2W₂ m hσ₁) (posDef_ex2T m hσ₂)
    (one_le_ex2Alpha σ₁ σ₂) (ex2Rhs m σ₁ σ₂) x₀

/-- For Example 2 with `m ≥ 1` and `0 < σ₂ ≤ σ₁`, choosing `α = ex2Alpha σ₁ σ₂ = σ₁ / σ₂` yields
`‖methodIIIHat (ex2W₁ m) (ex2W₂ m σ₁) (posDef_ex2T m hσ₂) (ex2Alpha σ₁ σ₂)‖ ≤
1 - (4 * (σ₁ / σ₂))⁻¹`. -/
theorem ex2_methodIII_bound_of_ge {m : ℕ} (hm : 1 ≤ m) {σ₁ σ₂ : ℝ}
    (hσ₂ : 0 < σ₂) (hle : σ₂ ≤ σ₁) :
    ‖methodIIIHat (ex2W₁ m) (ex2W₂ m σ₁) (posDef_ex2T m hσ₂) (ex2Alpha σ₁ σ₂)‖ ≤
      1 - (4 * (σ₁ / σ₂))⁻¹ := by
  have hσ₁ : 0 < σ₁ := lt_of_lt_of_le hσ₂ hle
  have : Nonempty (Fin m × Fin m) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  have hnorm : ‖scaledMat (ex2W₂ m σ₁) (posDef_ex2T m hσ₂)‖ = σ₁ / σ₂ :=
    norm_scaledMat_ex2W₂ hm hσ₁ hσ₂
  have hge : 1 ≤ ‖scaledMat (ex2W₂ m σ₁) (posDef_ex2T m hσ₂)‖ := by
    rw [hnorm]
    exact (one_le_div hσ₂).mpr hle
  have hbd := methodIII_bound_at_scaled_norm (posDef_ex2W₁ m) (posDef_ex2W₂ m hσ₁)
    (posDef_ex2T m hσ₂) hge
  have hcomp := hbd.1.trans hbd.2
  rw [hnorm] at hcomp
  rw [ex2Alpha_eq_div_of_le hσ₂ hle]
  exact hcomp

/-- For Example 2 with `m ≥ 1` and `0 < σ₁ ≤ σ₂`, choosing `α = ex2Alpha σ₁ σ₂ = 1` yields
`‖methodIIIHat (ex2W₁ m) (ex2W₂ m σ₁) (posDef_ex2T m hσ₂) (ex2Alpha σ₁ σ₂)‖ ≤
(√(1 + (σ₁ / σ₂)⁻²))⁻¹ ≤ 1 / √2` (`OA-MP-DKS.tex`, lines 343 and 431). -/
theorem ex2_methodIII_bound_of_le {m : ℕ} (hm : 1 ≤ m) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂) :
    ‖methodIIIHat (ex2W₁ m) (ex2W₂ m σ₁) (posDef_ex2T m (lt_of_lt_of_le hσ₁ hle))
        (ex2Alpha σ₁ σ₂)‖ ≤
      (Real.sqrt (1 + (σ₁ / σ₂) ^ (-2 : ℤ)))⁻¹ ∧
      (Real.sqrt (1 + (σ₁ / σ₂) ^ (-2 : ℤ)))⁻¹ ≤ 1 / Real.sqrt 2 := by
  have hσ₂ : 0 < σ₂ := lt_of_lt_of_le hσ₁ hle
  have : Nonempty (Fin m × Fin m) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  have hnorm : ‖scaledMat (ex2W₂ m σ₁) (posDef_ex2T m hσ₂)‖ = σ₁ / σ₂ :=
    norm_scaledMat_ex2W₂ hm hσ₁ hσ₂
  have hbd := methodIII_bound_at_one (posDef_ex2W₁ m) (posDef_ex2W₂ m hσ₁) (posDef_ex2T m hσ₂)
  rw [hnorm] at hbd
  rw [ex2Alpha_eq_one_of_le hσ₂ hle]
  refine ⟨hbd, ?_⟩
  have hdiv_pos : 0 < σ₁ / σ₂ := div_pos hσ₁ hσ₂
  have hdiv_le : σ₁ / σ₂ ≤ 1 := (div_le_one hσ₂).mpr hle
  have hz : 1 ≤ (σ₁ / σ₂) ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, _root_.zpow_neg, zpow_natCast]
    have hsq : (σ₁ / σ₂) ^ 2 ≤ 1 := (pow_le_pow_left₀ hdiv_pos.le hdiv_le 2).trans_eq (one_pow 2)
    exact (one_le_inv₀ (sq_pos_of_pos hdiv_pos)).mpr hsq
  have h2_le : (2 : ℝ) ≤ 1 + (σ₁ / σ₂) ^ (-2 : ℤ) := by linarith only [hz]
  have hsqrt_le : Real.sqrt 2 ≤ Real.sqrt (1 + (σ₁ / σ₂) ^ (-2 : ℤ)) :=
    Real.sqrt_le_sqrt h2_le
  exact (inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hsqrt_le).trans_eq (inv_eq_one_div _)

/-- Method I converges unconditionally to `(systemMatrix (ex3W₁ m) (ex3W₂ m) (ex3T m))⁻¹ *ᵥ
ex3Rhs m` for Example 3. -/
theorem ex3_methodI_converges (m : ℕ) (x₀ : (Fin m × Fin m) → ℂ) :
    Tendsto (fun k : ℕ ↦
        (methodISweep (ex3W₁ m) (ex3W₂ m) (ex3T m) (ex3Rhs m))^[k] x₀)
      atTop (nhds ((systemMatrix (ex3W₁ m) (ex3W₂ m) (ex3T m))⁻¹ *ᵥ ex3Rhs m)) :=
  methodI_converges (posDef_ex3W₁ m) (posDef_ex3W₂ m) (posDef_ex3T m) (ex3Rhs m) x₀

/-- Method II converges unconditionally to `(systemMatrix (ex3W₁ m) (ex3W₂ m) (ex3T m))⁻¹ *ᵥ
ex3Rhs m` for Example 3. -/
theorem ex3_methodII_converges (m : ℕ) (x₀ : (Fin m × Fin m) → ℂ) :
    Tendsto (fun k : ℕ ↦
        (methodIISweep (ex3W₁ m) (ex3W₂ m) (ex3T m) (ex3Rhs m))^[k] x₀)
      atTop (nhds ((systemMatrix (ex3W₁ m) (ex3W₂ m) (ex3T m))⁻¹ *ᵥ ex3Rhs m)) :=
  methodII_converges (posDef_ex3W₁ m) (posDef_ex3W₂ m) (posDef_ex3T m) (ex3Rhs m) x₀

/-- Method III converges unconditionally to `(systemMatrix (ex3W₁ m) (ex3W₂ m) (ex3T m))⁻¹ *ᵥ
ex3Rhs m` for Example 3 and every `1 ≤ α` (including `α = 1` and `α = 10`). -/
theorem ex3_methodIII_converges (m : ℕ) {α : ℝ} (hα : 1 ≤ α) (x₀ : (Fin m × Fin m) → ℂ) :
    Tendsto (fun k : ℕ ↦
        (methodIIISweep (ex3W₁ m) (ex3W₂ m) (ex3T m) α (ex3Rhs m))^[k] x₀)
      atTop (nhds ((systemMatrix (ex3W₁ m) (ex3W₂ m) (ex3T m))⁻¹ *ᵥ ex3Rhs m)) :=
  methodIII_converges (posDef_ex3W₁ m) (posDef_ex3W₂ m) (posDef_ex3T m) hα (ex3Rhs m) x₀

/-- In Example 3 with `m ≥ 1` and `α = 10 = σ₁ / σ₂`, `‖methodIIIHat‖ ≤ 39 / 40`. -/
theorem ex3_methodIII_bound_at_ten {m : ℕ} (hm : 1 ≤ m) :
    ‖methodIIIHat (ex3W₁ m) (ex3W₂ m) (posDef_ex3T m) 10‖ ≤ 39 / 40 := by
  have h := ex2_methodIII_bound_of_ge hm (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (10 : ℝ) ≤ 100)
  have hα : ex2Alpha 100 10 = 10 := by
    rw [ex2Alpha_eq_div_of_le (by norm_num) (by norm_num)]
    norm_num
  rw [hα] at h
  norm_num at h
  exact h

end Example2And3

end Papers.arxiv_2110_00537
