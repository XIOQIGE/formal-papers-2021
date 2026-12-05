module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Langer, Olaf Steinbach, Huidong
   Yang, "Robust discretization and solvers for elliptic optimal control problems with energy
   regularization", arXiv:2102.03515, https://arxiv.org/abs/2102.03515. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Topology.Algebra.Module.Basic

/-!
# AMG and BDDC Preconditioners for Singularly Perturbed Reaction-Diffusion Systems

Formalization of Section 3 (`\section{AMG and BDDC Preconditioners}`, lines 457–625) of
Ulrich Langer, Olaf Steinbach, and Huidong Yang, *Robust discretization and solvers for elliptic
optimal control problems with energy regularization* (`arXiv:2102.03515v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **AMG preconditioner (Subsection 3.1, ``)**:
   - Galerkin coarse operator `amgCoarseOperator A P = Pᵀ * A * P` (`isSymm_amgCoarseOperator`,
     `posDef_amgCoarseOperator`).
   - Symmetrized `m`-step two-grid iteration `amgTwoGridIteration A P S m` and symmetric AMG
     preconditioner inverse `amgPreconditionerInv A P S = S * P * A_c⁻¹ * Pᵀ * S`
     (`\eqref{eq:amgpre}`), proving symmetry, quadratic nonnegativity, and strict quadratic
     positivity (`isSymm_amgPreconditionerInv`, `posSemidef_amgPreconditionerInv`,
     `dotProduct_mulVec_amgPreconditionerInv_nonneg`, `dotProduct_mulVec_amgPreconditionerInv_pos`).
   - Singularly perturbed reaction-diffusion system matrix
     `reactionDiffusionMatrix ρ K M = ρ • K + M`: SPD for `0 < ρ`, convergence to `M` as `ρ → 0`,
     and uniform Rayleigh-quotient bounds across `ρ ∈ (0, 1]`.
2. **Two-level BDDC preconditioner (Subsection 3.2, ``)**:
   - Reordered interior/interface block matrix `reorderedBlockMatrix A_II A_IC A_CI A_CC`
     (`\eqref{eq:dmpsys}`) and subdomain block-diagonal interior matrix
     `blockDiagInterior A_sub = diag[A_II^1, ..., A_II^p]` (`isUnit_blockDiagInterior_iff`,
     `blockDiagInterior_inv`).
   - Interface Schur complement `interfaceSchurComplement` and reduced right-hand side
     `interfaceSchurRhs` (`\eqref{eq:schur}`), exact system reduction
     (`reorderedBlockSystem_iff_schurComplement`), and symmetry/SPD inheritance
     (`isSymm_interfaceSchurComplement`, `posDef_interfaceSchurComplement`).
   - Local saddle-point system `bddcLocalSaddleMatrix S_Ci C_i` (with nonsingularity
     `isUnit_bddcLocalSaddleMatrix_of_posDef` guarding the subdomain inverse), `Matrix.fromRows`
     coarse-basis characterization (`bddcCoarseBasis_fromRows_iff`), coarse basis energy identity
     `Φ_iᵀ * S_Ci * Φ_i = -(R_Pi_iᵀ * Λ_i)`, coarse correction `bddcCoarseCorrection`
     (`\eqref{eq:coarsecorr}`), subdomain correction `bddcSubdomainCorrection`, and two-level BDDC
     preconditioner inverse `bddcPreconditionerInv R_C T_sub T_0 = R_Cᵀ * (T_sub + T_0) * R_C`.

## Main declarations

- Subsection 3.1: `amgCoarseOperator`, `isSymm_amgCoarseOperator`, `posDef_amgCoarseOperator`,
  `amgTwoGridIteration`, `amgTwoGridIteration_eq`, `amgPreconditionerInv`,
  `isSymm_amgPreconditionerInv`, `posSemidef_amgPreconditionerInv`,
  `dotProduct_mulVec_amgPreconditionerInv_nonneg`, `dotProduct_mulVec_amgPreconditionerInv_pos`,
  `reactionDiffusionMatrix`, `isSymm_reactionDiffusionMatrix`, `posDef_reactionDiffusionMatrix`,
  `tendsto_reactionDiffusionMatrix_zero`, `reactionDiffusionMatrix_rayleigh_sandwich`,
  `reactionDiffusionMatrix_rayleigh_quotient_bounds`.
- Subsection 3.2: `reorderedBlockMatrix`, `blockDiagInterior`, `isUnit_blockDiagInterior_iff`,
  `blockDiagInterior_inv`, `interfaceSchurComplement`, `interfaceSchurRhs`,
  `reorderedBlockSystem_iff_schurComplement`, `isSymm_interfaceSchurComplement`,
  `posDef_interfaceSchurComplement`, `bddcLocalSaddleMatrix`,
  `isUnit_bddcLocalSaddleMatrix_of_posDef`, `bddcCoarseBasis_augmented_iff`,
  `bddcCoarseBasis_fromRows_iff`, `bddcCoarseBasis_energy_eq`, `bddcCoarseCorrection`,
  `isSymm_bddcCoarseCorrection`, `posSemidef_bddcCoarseCorrection`, `bddcSubdomainCorrection`,
  `isSymm_bddcSubdomainCorrection`, `posSemidef_bddcSubdomainCorrection`, `bddcPreconditionerInv`,
  `isSymm_bddcPreconditionerInv`, `posSemidef_bddcPreconditionerInv`,
  `isSymm_and_posSemidef_bddcPreconditionerInv_twoLevel`,
  `exists_reactionDiffusion_amg_bddc_witness`.

## Source correspondence

- `precondreactiondiff.tex`:
  - Section 2 (`\eqref{eq:linsys}`, lines 433–435): `reactionDiffusionMatrix`.
  - Subsection 3.1 (``, lines 463–511): `amgCoarseOperator`, `amgTwoGridIteration`,
    `amgPreconditionerInv` (`\eqref{eq:amgpre}`), `tendsto_reactionDiffusionMatrix_zero`,
    `reactionDiffusionMatrix_rayleigh_sandwich`.
  - Subsection 3.2 (``, lines 512–625): `reorderedBlockMatrix`,
    `blockDiagInterior` (`\eqref{eq:dmpsys}`), `interfaceSchurComplement`, `interfaceSchurRhs`
    (`\eqref{eq:schur}`), `bddcLocalSaddleMatrix`, `isUnit_bddcLocalSaddleMatrix_of_posDef`,
    `bddcCoarseBasis_fromRows_iff`, `bddcCoarseBasis_energy_eq`, `bddcCoarseCorrection`
    (`\eqref{eq:coarsecorr}`), `bddcSubdomainCorrection`, `bddcPreconditionerInv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_03515

open Matrix Filter Topology

/-! ### Subsection 3.1: The AMG preconditioner (``) -/

section AMGPreconditioner

variable {I J R : Type*}

/-- Galerkin coarse-grid operator `A_c = Pᵀ * A * P` (``). -/
def amgCoarseOperator [Fintype I] [Semiring R] (A : Matrix I I R) (P : Matrix I J R) :
    Matrix J J R :=
  Matrix.amgCoarseMatrix Pᵀ A P

/-- Definitional expansion of `amgCoarseOperator`. -/
theorem amgCoarseOperator_def [Fintype I] [Semiring R] (A : Matrix I I R) (P : Matrix I J R) :
    amgCoarseOperator A P = Pᵀ * A * P := by
  rw [amgCoarseOperator, Matrix.amgCoarseMatrix_def]

/-- Symmetry of the Galerkin coarse-grid operator `A_c = Pᵀ * A * P` when `A` is symmetric. -/
theorem isSymm_amgCoarseOperator [Fintype I] [CommSemiring R] {A : Matrix I I R}
    (hA : A.IsSymm) (P : Matrix I J R) : (amgCoarseOperator A P).IsSymm := by
  rw [amgCoarseOperator_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq,
    Matrix.mul_assoc]

/-- Positive definiteness of `A_c = Pᵀ * A * P` when `A` is SPD and `P.mulVec` is injective. -/
theorem posDef_amgCoarseOperator [Fintype I] [Fintype J] {A : Matrix I I ℝ} (hA : A.PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) :
    (amgCoarseOperator A P).PosDef := by
  rw [amgCoarseOperator_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same hP

/-- Two-grid AMG iteration operator `M_{amg} = S ^ m * (1 - P * A_c⁻¹ * Pᵀ * A) * S ^ m`
with `m` pre- and post-smoothing steps (``). -/
noncomputable def amgTwoGridIteration [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [CommRing R] (A : Matrix I I R) (P : Matrix I J R) (S : Matrix I I R) (m : ℕ) :
    Matrix I I R :=
  Matrix.twoGridErrorMatrix A P S S m

/-- Definitional expansion of `amgTwoGridIteration`. -/
theorem amgTwoGridIteration_def [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [CommRing R] (A : Matrix I I R) (P : Matrix I J R) (S : Matrix I I R) (m : ℕ) :
    amgTwoGridIteration A P S m = Matrix.twoGridErrorMatrix A P S S m := by rfl

/-- Explicit algebraic formula `M_{amg} = S ^ m * (1 - P * A_c⁻¹ * Pᵀ * A) * S ^ m`. -/
theorem amgTwoGridIteration_eq [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [CommRing R] (A : Matrix I I R) (P : Matrix I J R) (S : Matrix I I R) (m : ℕ) :
    amgTwoGridIteration A P S m =
      S ^ m * (1 - P * (amgCoarseOperator A P)⁻¹ * Pᵀ * A) * S ^ m := by
  rw [amgTwoGridIteration_def, Matrix.twoGridErrorMatrix_def, Matrix.amgErrorPropagation_def,
    Matrix.amgCoarseCorrection_def]
  rfl

/-- `A`-self-adjointness symmetry of `A * M_{amg}` when `A` is symmetric and `A * S = Sᵀ * A`. -/
theorem isSymm_mul_amgTwoGridIteration [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [CommRing R] {A : Matrix I I R} (hA : A.IsSymm) (P : Matrix I J R) {S : Matrix I I R}
    (hS : A * S = Sᵀ * A) (m : ℕ) :
    (A * amgTwoGridIteration A P S m).IsSymm :=
  Matrix.isSymm_mul_twoGridErrorMatrix hA P hS m

/-- Symmetric two-grid AMG preconditioner inverse `P_{AMG}⁻¹ = S * P * A_c⁻¹ * Pᵀ * S`
(`\eqref{eq:amgpre}`). -/
noncomputable def amgPreconditionerInv [Fintype I] [Fintype J] [DecidableEq J] [CommRing R]
    (A : Matrix I I R) (P : Matrix I J R) (S : Matrix I I R) : Matrix I I R :=
  S * P * (amgCoarseOperator A P)⁻¹ * Pᵀ * S

/-- Definitional expansion of `amgPreconditionerInv`. -/
theorem amgPreconditionerInv_def [Fintype I] [Fintype J] [DecidableEq J] [CommRing R]
    (A : Matrix I I R) (P : Matrix I J R) (S : Matrix I I R) :
    amgPreconditionerInv A P S = S * P * (amgCoarseOperator A P)⁻¹ * Pᵀ * S := by rfl

/-- Symmetry of `P_{AMG}⁻¹ = S * P * A_c⁻¹ * Pᵀ * S` when `S` and `A` are symmetric. -/
theorem isSymm_amgPreconditionerInv [Fintype I] [Fintype J] [DecidableEq J] [CommRing R]
    {A : Matrix I I R} (hA : A.IsSymm) (P : Matrix I J R) {S : Matrix I I R} (hS : S.IsSymm) :
    (amgPreconditionerInv A P S).IsSymm := by
  have hAc : (amgCoarseOperator A P)⁻¹ᵀ = (amgCoarseOperator A P)⁻¹ := by
    rw [transpose_nonsing_inv, (isSymm_amgCoarseOperator hA P).eq]
  rw [amgPreconditionerInv_def, IsSymm, transpose_mul, transpose_mul, transpose_mul,
    transpose_mul, transpose_transpose, hS.eq, hAc]
  simp only [Matrix.mul_assoc]

/-- Positive semi-definiteness of `P_{AMG}⁻¹` when `A` is SPD and `S` is symmetric. -/
theorem posSemidef_amgPreconditionerInv [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℝ} (hA : A.PosDef) (P : Matrix I J ℝ) {S : Matrix I I ℝ} (hS : S.IsSymm) :
    (amgPreconditionerInv A P S).PosSemidef := by
  have hAc_psd : (amgCoarseOperator A P)⁻¹.PosSemidef := by
    rw [amgCoarseOperator_def]
    have h1 : (Pᵀ * A * P).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hA.posSemidef.conjTranspose_mul_mul_same P
    exact h1.inv
  have hfactor : amgPreconditionerInv A P S =
      (S * P) * (amgCoarseOperator A P)⁻¹ * (S * P)ᴴ := by
    rw [amgPreconditionerInv_def, conjTranspose_eq_transpose_of_trivial, transpose_mul, hS.eq]
    simp only [Matrix.mul_assoc]
  rw [hfactor]
  exact hAc_psd.mul_mul_conjTranspose_same (S * P)

/-- Quadratic nonnegativity `0 ≤ x ⬝ᵥ (P_{AMG}⁻¹ *ᵥ x)` when `A` is SPD and `S` is symmetric. -/
theorem dotProduct_mulVec_amgPreconditionerInv_nonneg [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℝ} (hA : A.PosDef) (P : Matrix I J ℝ) {S : Matrix I I ℝ} (hS : S.IsSymm)
    (x : I → ℝ) :
    0 ≤ x ⬝ᵥ (amgPreconditionerInv A P S *ᵥ x) := by
  simpa only [star_trivial] using
    (posSemidef_amgPreconditionerInv hA P hS).dotProduct_mulVec_nonneg x

/-- Strict quadratic positivity `0 < x ⬝ᵥ (P_{AMG}⁻¹ *ᵥ x)` when `A` is SPD, `P.mulVec` is
injective, `S` is symmetric, and `Pᵀ *ᵥ (S *ᵥ x) ≠ 0`. -/
theorem dotProduct_mulVec_amgPreconditionerInv_pos [Fintype I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℝ} (hA : A.PosDef) {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec)
    {S : Matrix I I ℝ} (hS : S.IsSymm) {x : I → ℝ} (hx : Pᵀ *ᵥ (S *ᵥ x) ≠ 0) :
    0 < x ⬝ᵥ (amgPreconditionerInv A P S *ᵥ x) := by
  have hquad : x ⬝ᵥ (amgPreconditionerInv A P S *ᵥ x) =
      (Pᵀ *ᵥ (S *ᵥ x)) ⬝ᵥ ((amgCoarseOperator A P)⁻¹ *ᵥ (Pᵀ *ᵥ (S *ᵥ x))) := by
    let y := (amgCoarseOperator A P)⁻¹ *ᵥ (Pᵀ *ᵥ (S *ᵥ x))
    calc x ⬝ᵥ (amgPreconditionerInv A P S *ᵥ x)
        = x ⬝ᵥ (S *ᵥ (P *ᵥ y)) := by
            rw [amgPreconditionerInv_def, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
              ← mulVec_mulVec]
      _ = (S *ᵥ x) ⬝ᵥ (P *ᵥ y) := by
            rw [Matrix.dotProduct_mulVec x S (P *ᵥ y), ← (Matrix.vecMul_transpose S x), hS.eq]
      _ = (Pᵀ *ᵥ (S *ᵥ x)) ⬝ᵥ y := by
            rw [Matrix.dotProduct_mulVec (S *ᵥ x) P y, Matrix.mulVec_transpose P (S *ᵥ x)]
  rw [hquad]
  simpa only [star_trivial] using (posDef_amgCoarseOperator hA hP).inv.dotProduct_mulVec_pos hx

end AMGPreconditioner

/-! ### Singularly perturbed reaction-diffusion system matrix (`A = ρ • K + M`) -/

section ReactionDiffusionSystem

variable {I : Type*}

/-- Singularly perturbed reaction-diffusion finite element matrix `A = ρ • K + M`
(`\eqref{eq:linsys}`, lines 435, 507–510). -/
def reactionDiffusionMatrix (ρ : ℝ) (K M : Matrix I I ℝ) : Matrix I I ℝ :=
  ρ • K + M

/-- Definitional expansion of `reactionDiffusionMatrix`. -/
theorem reactionDiffusionMatrix_def (ρ : ℝ) (K M : Matrix I I ℝ) :
    reactionDiffusionMatrix ρ K M = ρ • K + M := by rfl

/-- Symmetry of `reactionDiffusionMatrix ρ K M` when `K` and `M` are symmetric. -/
theorem isSymm_reactionDiffusionMatrix {K M : Matrix I I ℝ} (hK : K.IsSymm) (hM : M.IsSymm)
    (ρ : ℝ) : (reactionDiffusionMatrix ρ K M).IsSymm := by
  rw [reactionDiffusionMatrix_def, IsSymm, transpose_add, transpose_smul, hK.eq, hM.eq]

/-- Positive definiteness of `reactionDiffusionMatrix ρ K M` for `0 < ρ` when `K` is positive
semi-definite and `M` is positive definite. -/
theorem posDef_reactionDiffusionMatrix {ρ : ℝ} (hρ : 0 < ρ) {K M : Matrix I I ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) : (reactionDiffusionMatrix ρ K M).PosDef := by
  rw [reactionDiffusionMatrix_def]
  exact PosDef.posSemidef_add (hK.smul hρ.le) hM

/-- Convergence `reactionDiffusionMatrix ρ K M → M` as `ρ → 0` (entrywise and in the matrix
topology). -/
theorem tendsto_reactionDiffusionMatrix_zero (K M : Matrix I I ℝ) :
    Tendsto (fun ρ : ℝ ↦ reactionDiffusionMatrix ρ K M) (nhds 0) (nhds M) := by
  have hcont : Continuous (fun ρ : ℝ ↦ ρ • K + M) :=
    (continuous_id.smul continuous_const).add continuous_const
  simpa only [reactionDiffusionMatrix_def, zero_smul, zero_add] using hcont.tendsto (0 : ℝ)

/-- Uniform quadratic-form conditioning sandwich across `ρ ∈ Set.Ioc 0 1` (lines 507–510). -/
theorem reactionDiffusionMatrix_rayleigh_sandwich [Fintype I] {K M : Matrix I I ℝ}
    (hK : K.PosSemidef) {c_min c_max : ℝ} (x : I → ℝ)
    (hM_low : c_min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x))
    (hKM_high : x ⬝ᵥ ((K + M) *ᵥ x) ≤ c_max * (x ⬝ᵥ x))
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1) :
    c_min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (reactionDiffusionMatrix ρ K M *ᵥ x) ∧
      x ⬝ᵥ (reactionDiffusionMatrix ρ K M *ᵥ x) ≤ c_max * (x ⬝ᵥ x) := by
  have hKx : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg x
  have hquad : x ⬝ᵥ (reactionDiffusionMatrix ρ K M *ᵥ x) =
      ρ * (x ⬝ᵥ (K *ᵥ x)) + x ⬝ᵥ (M *ᵥ x) := by
    rw [reactionDiffusionMatrix_def, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  have hsum : x ⬝ᵥ ((K + M) *ᵥ x) = x ⬝ᵥ (K *ᵥ x) + x ⬝ᵥ (M *ᵥ x) := by
    rw [add_mulVec, dotProduct_add]
  rw [hquad]
  refine ⟨by linarith [mul_nonneg hρ.1.le hKx], ?_⟩
  have hle : ρ * (x ⬝ᵥ (K *ᵥ x)) ≤ x ⬝ᵥ (K *ᵥ x) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ.2 hKx
  linarith [hsum ▸ hKM_high]

/-- Uniform Rayleigh-quotient bounds `[c_min, c_max]` for nonzero `x ≠ 0` across `ρ ∈ (0, 1]`. -/
theorem reactionDiffusionMatrix_rayleigh_quotient_bounds [Fintype I] {K M : Matrix I I ℝ}
    (hK : K.PosSemidef) {c_min c_max : ℝ} {x : I → ℝ} (hx : x ≠ 0)
    (hM_low : c_min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x))
    (hKM_high : x ⬝ᵥ ((K + M) *ᵥ x) ≤ c_max * (x ⬝ᵥ x))
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1) :
    c_min ≤ (x ⬝ᵥ (reactionDiffusionMatrix ρ K M *ᵥ x)) / (x ⬝ᵥ x) ∧
      (x ⬝ᵥ (reactionDiffusionMatrix ρ K M *ᵥ x)) / (x ⬝ᵥ x) ≤ c_max := by
  classical
  have hxx : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial, one_mulVec] using
      (PosDef.one (n := I) (R := ℝ)).dotProduct_mulVec_pos hx
  obtain ⟨hlo, hhi⟩ := reactionDiffusionMatrix_rayleigh_sandwich hK x hM_low hKM_high hρ
  exact ⟨(le_div_iff₀ hxx).mpr hlo, (div_le_iff₀ hxx).mpr hhi⟩

end ReactionDiffusionSystem

/-! ### Subsection 3.2: The BDDC preconditioner (``) -/

section BDDCReorderedAndSchur

variable {n_I n_C R : Type*}

/-- Reordered interior/interface block matrix
`\tilde{A} = [[A_{II}, A_{IC}], [A_{CI}, A_{CC}]]` (`\eqref{eq:dmpsys}`). -/
def reorderedBlockMatrix (A_II : Matrix n_I n_I R) (A_IC : Matrix n_I n_C R)
    (A_CI : Matrix n_C n_I R) (A_CC : Matrix n_C n_C R) :
    Matrix (n_I ⊕ n_C) (n_I ⊕ n_C) R :=
  Matrix.fromBlocks A_II A_IC A_CI A_CC

/-- Definitional expansion of `reorderedBlockMatrix`. -/
theorem reorderedBlockMatrix_def (A_II : Matrix n_I n_I R) (A_IC : Matrix n_I n_C R)
    (A_CI : Matrix n_C n_I R) (A_CC : Matrix n_C n_C R) :
    reorderedBlockMatrix A_II A_IC A_CI A_CC = Matrix.fromBlocks A_II A_IC A_CI A_CC := by rfl

/-- Subdomain block-diagonal interior matrix `diag[A_{II}^1, ..., A_{II}^p]`
(`\eqref{eq:dmpsys}`, line 536). -/
def blockDiagInterior {p : ℕ} {n : Type*} (A_sub : Fin p → Matrix n n ℝ) :
    Matrix (Fin p × n) (Fin p × n) ℝ :=
  fun ⟨i, r⟩ ⟨j, c⟩ ↦ if i = j then A_sub i r c else 0

/-- Entry evaluation of `blockDiagInterior`. -/
@[simp]
theorem blockDiagInterior_apply {p : ℕ} {n : Type*} (A_sub : Fin p → Matrix n n ℝ)
    (i j : Fin p) (r c : n) :
    blockDiagInterior A_sub (i, r) (j, c) = if i = j then A_sub i r c else 0 := by rfl

/-- Block-diagonal product formula for `blockDiagInterior`. -/
theorem blockDiagInterior_mul {p : ℕ} {n : Type*} [Fintype n]
    (A_sub B_sub : Fin p → Matrix n n ℝ) :
    blockDiagInterior A_sub * blockDiagInterior B_sub =
      blockDiagInterior (fun i ↦ A_sub i * B_sub i) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagInterior_apply, mul_ite, ite_mul,
    zero_mul, mul_zero]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    split_ifs with h1 h2
    · exact False.elim (hij (h2.trans h1))
    · rfl
    · rfl

/-- Block-diagonal identity matrix equals `1`. -/
theorem blockDiagInterior_one {p : ℕ} {n : Type*} [DecidableEq n] :
    blockDiagInterior (fun _ : Fin p ↦ (1 : Matrix n n ℝ)) = 1 := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [blockDiagInterior_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- `blockDiagInterior A_sub` is a unit if and only if every subdomain block `A_sub i` is a unit. -/
theorem isUnit_blockDiagInterior_iff {p : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A_sub : Fin p → Matrix n n ℝ) :
    IsUnit (blockDiagInterior A_sub) ↔ ∀ i : Fin p, IsUnit (A_sub i) := by
  refine ⟨fun hU i ↦ ?_, fun hAll ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hU
    let B : Matrix n n ℝ := fun r c ↦ (↑u⁻¹ : Matrix (Fin p × n) (Fin p × n) ℝ) (i, r) (i, c)
    have hL : B * A_sub i = 1 := by
      ext r c
      have h1 : ((↑u⁻¹ : Matrix (Fin p × n) (Fin p × n) ℝ) * blockDiagInterior A_sub)
          (i, r) (i, c) = (1 : Matrix (Fin p × n) (Fin p × n) ℝ) (i, r) (i, c) := by
        rw [← hu, Units.inv_mul]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagInterior_apply,
        Matrix.one_apply, Prod.mk.injEq, true_and] at h1
      change (∑ x : n, B r x * A_sub i x c) = if r = c then 1 else 0
      simpa [B] using h1
    have hR : A_sub i * B = 1 := by
      ext r c
      have h1 : (blockDiagInterior A_sub * (↑u⁻¹ : Matrix (Fin p × n) (Fin p × n) ℝ))
          (i, r) (i, c) = (1 : Matrix (Fin p × n) (Fin p × n) ℝ) (i, r) (i, c) := by
        rw [← hu, Units.mul_inv]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagInterior_apply,
        Matrix.one_apply, Prod.mk.injEq, true_and] at h1
      change (∑ x : n, A_sub i r x * B x c) = if r = c then 1 else 0
      simpa [B] using h1
    exact isUnit_iff_exists.mpr ⟨B, hR, hL⟩
  · refine isUnit_iff_exists.mpr ⟨blockDiagInterior (fun i ↦ (A_sub i)⁻¹), ?_, ?_⟩
    · rw [blockDiagInterior_mul, ← blockDiagInterior_one]
      exact congr_arg blockDiagInterior (funext fun i ↦
        mul_nonsing_inv _ ((A_sub i).isUnit_iff_isUnit_det.mp (hAll i)))
    · rw [blockDiagInterior_mul, ← blockDiagInterior_one]
      exact congr_arg blockDiagInterior (funext fun i ↦
        nonsing_inv_mul _ ((A_sub i).isUnit_iff_isUnit_det.mp (hAll i)))

/-- Explicit block-diagonal inverse
`(diag[A_{II}^1, ..., A_{II}^p])⁻¹ = diag[(A_{II}^1)⁻¹, ..., (A_{II}^p)⁻¹]`. -/
theorem blockDiagInterior_inv {p : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {A_sub : Fin p → Matrix n n ℝ} (h : ∀ i : Fin p, IsUnit (A_sub i)) :
    (blockDiagInterior A_sub)⁻¹ = blockDiagInterior (fun i ↦ (A_sub i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [blockDiagInterior_mul, ← blockDiagInterior_one]
  exact congr_arg blockDiagInterior (funext fun i ↦
    nonsing_inv_mul _ ((A_sub i).isUnit_iff_isUnit_det.mp (h i)))

/-- Interface Schur complement `S_C = A_{CC} - A_{CI} * A_{II}⁻¹ * A_{IC}` (`\eqref{eq:schur}`). -/
noncomputable def interfaceSchurComplement [Fintype n_I] [DecidableEq n_I] [CommRing R]
    (A_II : Matrix n_I n_I R) (A_IC : Matrix n_I n_C R)
    (A_CI : Matrix n_C n_I R) (A_CC : Matrix n_C n_C R) : Matrix n_C n_C R :=
  A_CC - A_CI * A_II⁻¹ * A_IC

/-- Definitional expansion of `interfaceSchurComplement`. -/
theorem interfaceSchurComplement_def [Fintype n_I] [DecidableEq n_I] [CommRing R]
    (A_II : Matrix n_I n_I R) (A_IC : Matrix n_I n_C R)
    (A_CI : Matrix n_C n_I R) (A_CC : Matrix n_C n_C R) :
    interfaceSchurComplement A_II A_IC A_CI A_CC = A_CC - A_CI * A_II⁻¹ * A_IC := by rfl

/-- Reduced interface right-hand side `g = f_C - (A_{CI} * A_{II}⁻¹) *ᵥ f_I`
(`\eqref{eq:schur}`). -/
noncomputable def interfaceSchurRhs [Fintype n_I] [DecidableEq n_I] [CommRing R]
    (A_II : Matrix n_I n_I R) (A_CI : Matrix n_C n_I R)
    (f_I : n_I → R) (f_C : n_C → R) : n_C → R :=
  f_C - (A_CI * A_II⁻¹) *ᵥ f_I

/-- Definitional expansion of `interfaceSchurRhs`. -/
theorem interfaceSchurRhs_def [Fintype n_I] [DecidableEq n_I] [CommRing R]
    (A_II : Matrix n_I n_I R) (A_CI : Matrix n_C n_I R)
    (f_I : n_I → R) (f_C : n_C → R) :
    interfaceSchurRhs A_II A_CI f_I f_C = f_C - (A_CI * A_II⁻¹) *ᵥ f_I := by rfl

/-- Exact equivalence between the reordered block system `\eqref{eq:dmpsys}` and the Schur
complement system `S_C *ᵥ u_C = g` (`\eqref{eq:schur}`) with interior recovery. -/
theorem reorderedBlockSystem_iff_schurComplement [Fintype n_I] [Fintype n_C] [DecidableEq n_I]
    [CommRing R] {A_II : Matrix n_I n_I R} (hII : IsUnit A_II)
    (A_IC : Matrix n_I n_C R) (A_CI : Matrix n_C n_I R) (A_CC : Matrix n_C n_C R)
    (u_I f_I : n_I → R) (u_C f_C : n_C → R) :
    reorderedBlockMatrix A_II A_IC A_CI A_CC *ᵥ Sum.elim u_I u_C = Sum.elim f_I f_C ↔
      interfaceSchurComplement A_II A_IC A_CI A_CC *ᵥ u_C =
        interfaceSchurRhs A_II A_CI f_I f_C ∧
        u_I = A_II⁻¹ *ᵥ (f_I - A_IC *ᵥ u_C) := by
  have hdet : IsUnit A_II.det := A_II.isUnit_iff_isUnit_det.mp hII
  have hblock : reorderedBlockMatrix A_II A_IC A_CI A_CC *ᵥ Sum.elim u_I u_C = Sum.elim f_I f_C ↔
      A_II *ᵥ u_I + A_IC *ᵥ u_C = f_I ∧ A_CI *ᵥ u_I + A_CC *ᵥ u_C = f_C := by
    rw [reorderedBlockMatrix_def, fromBlocks_mulVec]
    refine ⟨fun h ↦ ⟨congr_arg (· ∘ Sum.inl) h, congr_arg (· ∘ Sum.inr) h⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    ext (i | j)
    · exact congr_fun h1 i
    · exact congr_fun h2 j
  have hI_iff : A_II *ᵥ u_I + A_IC *ᵥ u_C = f_I ↔ u_I = A_II⁻¹ *ᵥ (f_I - A_IC *ᵥ u_C) := by
    refine ⟨fun h1 ↦ ?_, fun hu ↦ ?_⟩
    · have hmul := congr_arg (A_II⁻¹ *ᵥ ·) (eq_sub_of_add_eq h1)
      rwa [mulVec_mulVec, nonsing_inv_mul A_II hdet, one_mulVec] at hmul
    · rw [hu, mulVec_mulVec, mul_nonsing_inv A_II hdet, one_mulVec, sub_add_cancel]
  rw [hblock, hI_iff]
  refine ⟨fun ⟨hu, h2⟩ ↦ ⟨?_, hu⟩, fun ⟨hS, hu⟩ ↦ ⟨hu, ?_⟩⟩
  · rw [interfaceSchurComplement_def, interfaceSchurRhs_def, sub_mulVec]
    rw [hu, mulVec_mulVec, mulVec_sub, mulVec_mulVec] at h2
    linear_combination h2
  · rw [hu, mulVec_mulVec, mulVec_sub, mulVec_mulVec]
    rw [interfaceSchurComplement_def, interfaceSchurRhs_def, sub_mulVec] at hS
    linear_combination hS

/-- Symmetry of the interface Schur complement `S_C` when the reordered block matrix is
symmetric. -/
theorem isSymm_interfaceSchurComplement [Fintype n_I] [DecidableEq n_I] [CommRing R]
    {A_II : Matrix n_I n_I R} {A_IC : Matrix n_I n_C R}
    {A_CI : Matrix n_C n_I R} {A_CC : Matrix n_C n_C R}
    (hA : (reorderedBlockMatrix A_II A_IC A_CI A_CC).IsSymm) :
    (interfaceSchurComplement A_II A_IC A_CI A_CC).IsSymm := by
  have hT : fromBlocks A_IIᵀ A_CIᵀ A_ICᵀ A_CCᵀ = fromBlocks A_II A_IC A_CI A_CC := by
    simpa only [reorderedBlockMatrix_def, IsSymm, fromBlocks_transpose] using hA
  have hII : A_IIᵀ = A_II := by
    ext i j; exact congr_fun (congr_fun hT (Sum.inl i)) (Sum.inl j)
  have hIC : A_CIᵀ = A_IC := by
    ext i j; exact congr_fun (congr_fun hT (Sum.inl i)) (Sum.inr j)
  have hCI : A_ICᵀ = A_CI := by
    ext i j; exact congr_fun (congr_fun hT (Sum.inr i)) (Sum.inl j)
  have hCC : A_CCᵀ = A_CC := by
    ext i j; exact congr_fun (congr_fun hT (Sum.inr i)) (Sum.inr j)
  rw [interfaceSchurComplement_def, IsSymm, transpose_sub, transpose_mul, transpose_mul,
    transpose_nonsing_inv, hII, hIC, hCI, hCC, Matrix.mul_assoc]

/-- The top-left interior block `A_{II}` of an SPD reordered block matrix is SPD. -/
theorem posDef_topLeft_of_reorderedBlockMatrix [Finite n_I] [Finite n_C]
    {A_II : Matrix n_I n_I ℝ} {A_IC : Matrix n_I n_C ℝ}
    {A_CI : Matrix n_C n_I ℝ} {A_CC : Matrix n_C n_C ℝ}
    (hA : (reorderedBlockMatrix A_II A_IC A_CI A_CC).PosDef) :
    A_II.PosDef := by
  have := Fintype.ofFinite n_I
  have := Fintype.ofFinite n_C
  have hsymm : A_II.IsHermitian := by
    have hT : fromBlocks A_IIᵀ A_CIᵀ A_ICᵀ A_CCᵀ = fromBlocks A_II A_IC A_CI A_CC := by
      simpa only [reorderedBlockMatrix_def, conjTranspose_eq_transpose_of_trivial,
        fromBlocks_transpose] using hA.1.eq
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j; exact congr_fun (congr_fun hT (Sum.inl i)) (Sum.inl j)
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hw_ne : (Sum.elim v (0 : n_C → ℝ)) ≠ 0 := fun h0 ↦
    hv (funext fun i ↦ congr_fun h0 (Sum.inl i))
  have hquad : Sum.elim v (0 : n_C → ℝ) ⬝ᵥ
      (reorderedBlockMatrix A_II A_IC A_CI A_CC *ᵥ Sum.elim v 0) = v ⬝ᵥ (A_II *ᵥ v) := by
    rw [reorderedBlockMatrix_def, fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [star_trivial, ← hquad]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hw_ne

/-- Positive definiteness of the interface Schur complement `S_C` when the reordered block matrix
`\tilde{A}` is SPD. -/
theorem posDef_interfaceSchurComplement [Fintype n_I] [Finite n_C] [DecidableEq n_I]
    {A_II : Matrix n_I n_I ℝ} {A_IC : Matrix n_I n_C ℝ}
    {A_CI : Matrix n_C n_I ℝ} {A_CC : Matrix n_C n_C ℝ}
    (hA : (reorderedBlockMatrix A_II A_IC A_CI A_CC).PosDef) :
    (interfaceSchurComplement A_II A_IC A_CI A_CC).PosDef := by
  have := Fintype.ofFinite n_C
  have hII_pd : A_II.PosDef := posDef_topLeft_of_reorderedBlockMatrix hA
  have hII_det : IsUnit A_II.det := A_II.isUnit_iff_isUnit_det.mp hII_pd.isUnit
  have hAsymm : (reorderedBlockMatrix A_II A_IC A_CI A_CC).IsSymm := by
    rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact hA.1.eq
  have hS_herm : (interfaceSchurComplement A_II A_IC A_CI A_CC).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_interfaceSchurComplement hAsymm).eq
  refine PosDef.of_dotProduct_mulVec_pos hS_herm fun v hv ↦ ?_
  let u_I : n_I → ℝ := -(A_II⁻¹ *ᵥ (A_IC *ᵥ v))
  let w : n_I ⊕ n_C → ℝ := Sum.elim u_I v
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (funext fun j ↦ congr_fun h0 (Sum.inr j))
  have hblock1 : A_II *ᵥ u_I + A_IC *ᵥ v = 0 := by
    simp only [u_I, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv A_II hII_det,
      Matrix.one_mul, neg_add_cancel]
  have hblock2 : A_CI *ᵥ u_I + A_CC *ᵥ v =
      interfaceSchurComplement A_II A_IC A_CI A_CC *ᵥ v := by
    rw [interfaceSchurComplement_def, sub_mulVec]
    simp only [u_I, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]
    abel
  have hquad : w ⬝ᵥ (reorderedBlockMatrix A_II A_IC A_CI A_CC *ᵥ w) =
      v ⬝ᵥ (interfaceSchurComplement A_II A_IC A_CI A_CC *ᵥ v) := by
    rw [reorderedBlockMatrix_def, fromBlocks_mulVec]
    change w ⬝ᵥ Sum.elim (A_II *ᵥ u_I + A_IC *ᵥ v) (A_CI *ᵥ u_I + A_CC *ᵥ v) =
      v ⬝ᵥ (interfaceSchurComplement A_II A_IC A_CI A_CC *ᵥ v)
    rw [hblock1, hblock2]
    simp [w, dotProduct, Fintype.sum_sum_type]
  rw [star_trivial, ← hquad]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hw_ne

end BDDCReorderedAndSchur

/-! ### Two-level BDDC coarse basis, subdomain correction, and preconditioner -/

section BDDCLocalAndCoarse

/-- Local augmented saddle-point matrix `[[S_C^i, (C^i)ᵀ], [C^i, 0]]` on subdomain `i`
(``, lines 577–580, 609–612). -/
def bddcLocalSaddleMatrix {n_loc n_prim R : Type*} [Zero R]
    (S_Ci : Matrix n_loc n_loc R) (C_i : Matrix n_prim n_loc R) :
    Matrix (n_loc ⊕ n_prim) (n_loc ⊕ n_prim) R :=
  Matrix.fromBlocks S_Ci C_iᵀ C_i 0

/-- Definitional expansion of `bddcLocalSaddleMatrix`. -/
theorem bddcLocalSaddleMatrix_def {n_loc n_prim R : Type*} [Zero R]
    (S_Ci : Matrix n_loc n_loc R) (C_i : Matrix n_prim n_loc R) :
    bddcLocalSaddleMatrix S_Ci C_i = Matrix.fromBlocks S_Ci C_iᵀ C_i 0 := by rfl

/-- Symmetry of `bddcLocalSaddleMatrix S_Ci C_i` when `S_Ci` is symmetric. -/
theorem isSymm_bddcLocalSaddleMatrix {n_loc n_prim R : Type*} [Zero R]
    {S_Ci : Matrix n_loc n_loc R} (hS : S_Ci.IsSymm) (C_i : Matrix n_prim n_loc R) :
    (bddcLocalSaddleMatrix S_Ci C_i).IsSymm := by
  rw [bddcLocalSaddleMatrix_def, IsSymm, fromBlocks_transpose, hS.eq, transpose_transpose,
    transpose_zero]

/-- Invertibility of the local BDDC saddle-point matrix `[[S_C^i, (C^i)ᵀ], [C^i, 0]]` when
`S_C^i` is symmetric positive definite and the primal constraint matrix `C^i` has full row rank,
guarding the matrix inverse in `bddcSubdomainCorrection`. -/
theorem isUnit_bddcLocalSaddleMatrix_of_posDef {n_loc n_prim : Type*}
    [Fintype n_loc] [DecidableEq n_loc] [Fintype n_prim] [DecidableEq n_prim]
    {S_Ci : Matrix n_loc n_loc ℝ} (hS : S_Ci.PosDef)
    {C_i : Matrix n_prim n_loc ℝ} (hC : C_i.HasFullRowRank) :
    IsUnit (bddcLocalSaddleMatrix S_Ci C_i) := by
  have hS_det : IsUnit S_Ci.det := S_Ci.isUnit_iff_isUnit_det.mp hS.isUnit
  have hschur_det : IsUnit (-(Matrix.schurComplement1 S_Ci C_i)).det :=
    (-(Matrix.schurComplement1 S_Ci C_i)).isUnit_iff_isUnit_det.mp
      (hS.isUnit_schurComplement1 hC).neg
  rw [bddcLocalSaddleMatrix_def, Matrix.isUnit_iff_isUnit_det]
  let _ : Invertible S_Ci := Matrix.invertibleOfIsUnitDet S_Ci hS_det
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, zero_sub, ← Matrix.schurComplement1_def]
  exact hS_det.mul hschur_det

/-- Block-matrix equivalence for the local BDDC coarse-basis saddle-point system
`[[S_C^i, (C^i)ᵀ], [C^i, 0]] * [Φ^i; Λ^i] = [0; R_Π^i]` (lines 576–590). -/
theorem bddcCoarseBasis_augmented_iff {n_loc n_prim n_0 R : Type*}
    [Fintype n_loc] [Fintype n_prim] [CommRing R]
    (S_Ci : Matrix n_loc n_loc R) (C_i : Matrix n_prim n_loc R)
    (Φ_i : Matrix n_loc n_0 R) (Λ_i : Matrix n_prim n_0 R) (R_Pi_i : Matrix n_prim n_0 R) :
    bddcLocalSaddleMatrix S_Ci C_i *
        fromBlocks Φ_i (0 : Matrix n_loc PUnit R) Λ_i (0 : Matrix n_prim PUnit R) =
      fromBlocks (0 : Matrix n_loc n_0 R) (0 : Matrix n_loc PUnit R)
        R_Pi_i (0 : Matrix n_prim PUnit R) ↔
      S_Ci * Φ_i + C_iᵀ * Λ_i = 0 ∧ C_i * Φ_i = R_Pi_i := by
  rw [bddcLocalSaddleMatrix_def, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, and_true, true_and]

/-- `Matrix.fromRows` characterization of the local BDDC coarse-basis saddle-point system
`[[S_C^i, (C^i)ᵀ], [C^i, 0]] * [Φ^i; Λ^i] = [0; R_Π^i]` (lines 576–590). -/
theorem bddcCoarseBasis_fromRows_iff {n_loc n_prim n_0 R : Type*}
    [Fintype n_loc] [Fintype n_prim] [CommRing R]
    (S_Ci : Matrix n_loc n_loc R) (C_i : Matrix n_prim n_loc R)
    (Φ_i : Matrix n_loc n_0 R) (Λ_i : Matrix n_prim n_0 R) (R_Pi_i : Matrix n_prim n_0 R) :
    bddcLocalSaddleMatrix S_Ci C_i * Matrix.fromRows Φ_i Λ_i =
      Matrix.fromRows (0 : Matrix n_loc n_0 R) R_Pi_i ↔
      S_Ci * Φ_i + C_iᵀ * Λ_i = 0 ∧ C_i * Φ_i = R_Pi_i := by
  rw [bddcLocalSaddleMatrix_def, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_inj.eq_iff,
    Matrix.zero_mul, add_zero]

/-- Coarse energy identity `(Φ^i)ᵀ * S_C^i * Φ^i = -((R_Π^i)ᵀ * Λ^i)` for any solution
`(Φ^i, Λ^i)` of `S_C^i * Φ^i + (C^i)ᵀ * Λ^i = 0` and `C^i * Φ^i = R_Π^i`. -/
theorem bddcCoarseBasis_energy_eq {n_loc n_prim n_0 R : Type*}
    [Fintype n_loc] [Fintype n_prim] [CommRing R]
    {S_Ci : Matrix n_loc n_loc R} {C_i : Matrix n_prim n_loc R}
    {Φ_i : Matrix n_loc n_0 R} {Λ_i : Matrix n_prim n_0 R} {R_Pi_i : Matrix n_prim n_0 R}
    (h1 : S_Ci * Φ_i + C_iᵀ * Λ_i = 0) (h2 : C_i * Φ_i = R_Pi_i) :
    Φ_iᵀ * S_Ci * Φ_i = -(R_Pi_iᵀ * Λ_i) := by
  have hSΦ : S_Ci * Φ_i = -(C_iᵀ * Λ_i) := eq_neg_of_add_eq_zero_left h1
  calc Φ_iᵀ * S_Ci * Φ_i
      = Φ_iᵀ * (S_Ci * Φ_i) := by rw [Matrix.mul_assoc]
    _ = Φ_iᵀ * -(C_iᵀ * Λ_i) := by rw [hSΦ]
    _ = -((Φ_iᵀ * C_iᵀ) * Λ_i) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
    _ = -((C_i * Φ_i)ᵀ * Λ_i) := by rw [transpose_mul]
    _ = -(R_Pi_iᵀ * Λ_i) := by rw [h2]

/-- Coarse-level correction operator `T_0 = Φ * (Φᵀ * S_C * Φ)⁻¹ * Φᵀ` (`\eqref{eq:coarsecorr}`). -/
noncomputable def bddcCoarseCorrection {n_C n_0 R : Type*} [Fintype n_C] [Fintype n_0]
    [DecidableEq n_0] [CommRing R] (S_C : Matrix n_C n_C R) (Φ : Matrix n_C n_0 R) :
    Matrix n_C n_C R :=
  Φ * (Φᵀ * S_C * Φ)⁻¹ * Φᵀ

/-- Definitional expansion of `bddcCoarseCorrection`. -/
theorem bddcCoarseCorrection_def {n_C n_0 R : Type*} [Fintype n_C] [Fintype n_0]
    [DecidableEq n_0] [CommRing R] (S_C : Matrix n_C n_C R) (Φ : Matrix n_C n_0 R) :
    bddcCoarseCorrection S_C Φ = Φ * (Φᵀ * S_C * Φ)⁻¹ * Φᵀ := by rfl

/-- Symmetry of the coarse-level correction operator `T_0` when `S_C` is symmetric. -/
theorem isSymm_bddcCoarseCorrection {n_C n_0 R : Type*} [Fintype n_C] [Fintype n_0]
    [DecidableEq n_0] [CommRing R] {S_C : Matrix n_C n_C R} (hS : S_C.IsSymm)
    (Φ : Matrix n_C n_0 R) : (bddcCoarseCorrection S_C Φ).IsSymm := by
  have hΦSΦ : (Φᵀ * S_C * Φ)ᵀ = Φᵀ * S_C * Φ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]
  rw [bddcCoarseCorrection_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, hΦSΦ]
  simp only [Matrix.mul_assoc]

/-- Positive semi-definiteness of `T_0 = Φ * (Φᵀ * S_C * Φ)⁻¹ * Φᵀ` when `S_C` is SPD. -/
theorem posSemidef_bddcCoarseCorrection {n_C n_0 : Type*} [Fintype n_C] [Fintype n_0]
    [DecidableEq n_0] {S_C : Matrix n_C n_C ℝ} (hS : S_C.PosDef) (Φ : Matrix n_C n_0 ℝ) :
    (bddcCoarseCorrection S_C Φ).PosSemidef := by
  have hΦSΦ : (Φᵀ * S_C * Φ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hS.posSemidef.conjTranspose_mul_mul_same Φ
  rw [bddcCoarseCorrection_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hΦSΦ.inv.mul_mul_conjTranspose_same Φ

end BDDCLocalAndCoarse

section BDDCSubdomainAndPreconditioner

variable {N : ℕ} {n_C : Type*} {n_loc n_prim : Fin N → Type*}
variable [∀ i, Fintype (n_loc i)] [∀ i, DecidableEq (n_loc i)]
variable [∀ i, Fintype (n_prim i)] [∀ i, DecidableEq (n_prim i)]

/-- Subdomain correction operator
`T_{sub} = ∑_{i=1}^N [(R_C^i)ᵀ, 0] * [[S_C^i, (C^i)ᵀ], [C^i, 0]]⁻¹ * [R_C^i; 0]`
(``, lines 608–616). -/
noncomputable def bddcSubdomainCorrection (R_C : ∀ i : Fin N, Matrix (n_loc i) n_C ℝ)
    (S_C_sub : ∀ i : Fin N, Matrix (n_loc i) (n_loc i) ℝ)
    (C_sub : ∀ i : Fin N, Matrix (n_prim i) (n_loc i) ℝ) : Matrix n_C n_C ℝ :=
  ∑ i : Fin N, Matrix.fromCols (R_C i)ᵀ (0 : Matrix n_C (n_prim i) ℝ) *
    (bddcLocalSaddleMatrix (S_C_sub i) (C_sub i))⁻¹ *
    Matrix.fromRows (R_C i) (0 : Matrix (n_prim i) n_C ℝ)

/-- Definitional expansion of `bddcSubdomainCorrection`. -/
theorem bddcSubdomainCorrection_def (R_C : ∀ i : Fin N, Matrix (n_loc i) n_C ℝ)
    (S_C_sub : ∀ i : Fin N, Matrix (n_loc i) (n_loc i) ℝ)
    (C_sub : ∀ i : Fin N, Matrix (n_prim i) (n_loc i) ℝ) :
    bddcSubdomainCorrection R_C S_C_sub C_sub =
      ∑ i : Fin N, Matrix.fromCols (R_C i)ᵀ (0 : Matrix n_C (n_prim i) ℝ) *
        (bddcLocalSaddleMatrix (S_C_sub i) (C_sub i))⁻¹ *
        Matrix.fromRows (R_C i) (0 : Matrix (n_prim i) n_C ℝ) := by rfl

/-- Symmetry of `T_{sub}` when every local Schur complement `S_C^i` is symmetric. -/
theorem isSymm_bddcSubdomainCorrection (R_C : ∀ i : Fin N, Matrix (n_loc i) n_C ℝ)
    {S_C_sub : ∀ i : Fin N, Matrix (n_loc i) (n_loc i) ℝ} (hS : ∀ i : Fin N, (S_C_sub i).IsSymm)
    (C_sub : ∀ i : Fin N, Matrix (n_prim i) (n_loc i) ℝ) :
    (bddcSubdomainCorrection R_C S_C_sub C_sub).IsSymm := by
  rw [bddcSubdomainCorrection_def, IsSymm, transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hKinv : (bddcLocalSaddleMatrix (S_C_sub i) (C_sub i))⁻¹ᵀ =
      (bddcLocalSaddleMatrix (S_C_sub i) (C_sub i))⁻¹ := by
    rw [transpose_nonsing_inv, (isSymm_bddcLocalSaddleMatrix (hS i) (C_sub i)).eq]
  rw [transpose_mul, transpose_mul, hKinv]
  have hR1 : (Matrix.fromRows (R_C i) (0 : Matrix (n_prim i) n_C ℝ))ᵀ =
      Matrix.fromCols (R_C i)ᵀ (0 : Matrix n_C (n_prim i) ℝ) := by ext r (c | c) <;> rfl
  have hR2 : (Matrix.fromCols (R_C i)ᵀ (0 : Matrix n_C (n_prim i) ℝ))ᵀ =
      Matrix.fromRows (R_C i) (0 : Matrix (n_prim i) n_C ℝ) := by ext (r | r) c <;> rfl
  rw [hR1, hR2, Matrix.mul_assoc]

/-- Positive semi-definiteness of `T_{sub}` when every local Schur complement `S_C^i` is SPD. -/
theorem posSemidef_bddcSubdomainCorrection [Finite n_C]
    (R_C : ∀ i : Fin N, Matrix (n_loc i) n_C ℝ)
    {S_C_sub : ∀ i : Fin N, Matrix (n_loc i) (n_loc i) ℝ}
    (hS : ∀ i : Fin N, (S_C_sub i).PosDef)
    (C_sub : ∀ i : Fin N, Matrix (n_prim i) (n_loc i) ℝ) :
    (bddcSubdomainCorrection R_C S_C_sub C_sub).PosSemidef := by
  have := Fintype.ofFinite n_C
  rw [bddcSubdomainCorrection_def]
  refine posSemidef_sum Finset.univ fun i _ ↦ ?_
  set K_i := bddcLocalSaddleMatrix (S_C_sub i) (C_sub i)
  set E_i := Matrix.fromRows (R_C i) (0 : Matrix (n_prim i) n_C ℝ)
  have hET : E_iᵀ = Matrix.fromCols (R_C i)ᵀ (0 : Matrix n_C (n_prim i) ℝ) := by
    ext r (c | c) <;> rfl
  have hK_symm : K_i.IsSymm := by
    have hSi : (S_C_sub i).IsSymm := by
      rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]; exact (hS i).1.eq
    exact isSymm_bddcLocalSaddleMatrix hSi (C_sub i)
  by_cases hK : IsUnit K_i
  · have hdet : IsUnit K_i.det := K_i.isUnit_iff_isUnit_det.mp hK
    have hsymm : (E_iᵀ * K_i⁻¹ * E_i).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
        transpose_transpose, transpose_nonsing_inv, hK_symm.eq, Matrix.mul_assoc]
    rw [← hET]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
    set z : n_loc i ⊕ n_prim i → ℝ := K_i⁻¹ *ᵥ (E_i *ᵥ x)
    let z₁ : n_loc i → ℝ := z ∘ Sum.inl
    let z₂ : n_prim i → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim z₁ z₂ := by ext (a | b) <;> rfl
    have hKz : K_i *ᵥ z = E_i *ᵥ x := by
      rw [show z = K_i⁻¹ *ᵥ (E_i *ᵥ x) from rfl, mulVec_mulVec, mul_nonsing_inv K_i hdet,
        one_mulVec]
    dsimp only [K_i] at hKz
    rw [hz_eq, bddcLocalSaddleMatrix_def, fromBlocks_mulVec] at hKz
    have h1 : S_C_sub i *ᵥ z₁ + (C_sub i)ᵀ *ᵥ z₂ = R_C i *ᵥ x := by
      simpa [E_i] using congr_arg (fun v ↦ v ∘ Sum.inl) hKz
    have h2 : C_sub i *ᵥ z₁ = 0 := by
      simpa [E_i] using congr_arg (fun v ↦ v ∘ Sum.inr) hKz
    have hquad : x ⬝ᵥ ((E_iᵀ * K_i⁻¹ * E_i) *ᵥ x) = z₁ ⬝ᵥ (S_C_sub i *ᵥ z₁) := by
      calc x ⬝ᵥ ((E_iᵀ * K_i⁻¹ * E_i) *ᵥ x)
          = x ⬝ᵥ (E_iᵀ *ᵥ z) := by simp only [z, mulVec_mulVec, Matrix.mul_assoc]
        _ = (E_i *ᵥ x) ⬝ᵥ z := by
              rw [Matrix.dotProduct_mulVec x E_iᵀ z, ← Matrix.vecMul_transpose E_i x]
        _ = (R_C i *ᵥ x) ⬝ᵥ z₁ := by
              rw [hz_eq]; simp [E_i, dotProduct, Fintype.sum_sum_type]
        _ = (S_C_sub i *ᵥ z₁ + (C_sub i)ᵀ *ᵥ z₂) ⬝ᵥ z₁ := by rw [← h1]
        _ = (S_C_sub i *ᵥ z₁) ⬝ᵥ z₁ + ((C_sub i)ᵀ *ᵥ z₂) ⬝ᵥ z₁ := add_dotProduct _ _ _
        _ = z₁ ⬝ᵥ (S_C_sub i *ᵥ z₁) + z₂ ⬝ᵥ (C_sub i *ᵥ z₁) := by
              rw [dotProduct_comm (S_C_sub i *ᵥ z₁) z₁, dotProduct_comm ((C_sub i)ᵀ *ᵥ z₂) z₁,
                Matrix.dotProduct_mulVec z₁ (C_sub i)ᵀ z₂,
                ← Matrix.vecMul_transpose (C_sub i) z₁, dotProduct_comm _ z₂]
        _ = z₁ ⬝ᵥ (S_C_sub i *ᵥ z₁) := by rw [h2, dotProduct_zero, add_zero]
    rw [star_trivial, hquad]
    simpa only [star_trivial] using (hS i).posSemidef.dotProduct_mulVec_nonneg z₁
  · have hK0 : K_i⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit K_i (fun hd ↦ hK (K_i.isUnit_iff_isUnit_det.mpr hd))
    rw [hK0, Matrix.mul_zero, Matrix.zero_mul]
    exact PosSemidef.zero

end BDDCSubdomainAndPreconditioner

section BDDCPreconditioner

/-- Two-level BDDC preconditioner inverse `P_{BDDC}⁻¹ = R_Cᵀ * (T_{sub} + T_0) * R_C`
(``, line 561). -/
def bddcPreconditionerInv {n_C n_ext R : Type*} [Fintype n_ext] [Add R] [Semiring R]
    (R_C : Matrix n_ext n_C R) (T_sub T_0 : Matrix n_ext n_ext R) : Matrix n_C n_C R :=
  R_Cᵀ * (T_sub + T_0) * R_C

/-- Definitional expansion of `bddcPreconditionerInv`. -/
theorem bddcPreconditionerInv_def {n_C n_ext R : Type*} [Fintype n_ext] [Add R] [Semiring R]
    (R_C : Matrix n_ext n_C R) (T_sub T_0 : Matrix n_ext n_ext R) :
    bddcPreconditionerInv R_C T_sub T_0 = R_Cᵀ * (T_sub + T_0) * R_C := by rfl

/-- Symmetry of `P_{BDDC}⁻¹ = R_Cᵀ * (T_{sub} + T_0) * R_C` when `T_{sub}` and `T_0` are
symmetric. -/
theorem isSymm_bddcPreconditionerInv {n_C n_ext R : Type*} [Fintype n_ext] [CommSemiring R]
    (R_C : Matrix n_ext n_C R) {T_sub T_0 : Matrix n_ext n_ext R} (hsub : T_sub.IsSymm)
    (h0 : T_0.IsSymm) : (bddcPreconditionerInv R_C T_sub T_0).IsSymm := by
  rw [bddcPreconditionerInv_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    transpose_add, hsub.eq, h0.eq, Matrix.mul_assoc]

/-- Positive semi-definiteness of `P_{BDDC}⁻¹ = R_Cᵀ * (T_{sub} + T_0) * R_C` when `T_{sub}` and
`T_0` are positive semi-definite. -/
theorem posSemidef_bddcPreconditionerInv {n_C n_ext : Type*} [Finite n_C] [Fintype n_ext]
    (R_C : Matrix n_ext n_C ℝ) {T_sub T_0 : Matrix n_ext n_ext ℝ} (hsub : T_sub.PosSemidef)
    (h0 : T_0.PosSemidef) : (bddcPreconditionerInv R_C T_sub T_0).PosSemidef := by
  rw [bddcPreconditionerInv_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hsub.add h0).conjTranspose_mul_mul_same R_C

/-- Combined symmetry and positive semi-definiteness of `R_Cᵀ * (T_{sub} + T_0) * R_C` when
`S_C` and every local Schur complement `S_C^i` are SPD. -/
theorem isSymm_and_posSemidef_bddcPreconditionerInv_twoLevel {N : ℕ} {n_C n_ext n_0 : Type*}
    {n_loc n_prim : Fin N → Type*} [Finite n_C] [Fintype n_ext] [Fintype n_0] [DecidableEq n_0]
    [∀ i, Fintype (n_loc i)] [∀ i, DecidableEq (n_loc i)]
    [∀ i, Fintype (n_prim i)] [∀ i, DecidableEq (n_prim i)]
    (R_C : Matrix n_ext n_C ℝ) (R_C_sub : ∀ i : Fin N, Matrix (n_loc i) n_ext ℝ)
    {S_C : Matrix n_ext n_ext ℝ} (hSC : S_C.PosDef) (Φ : Matrix n_ext n_0 ℝ)
    {S_C_sub : ∀ i : Fin N, Matrix (n_loc i) (n_loc i) ℝ}
    (hSC_sub : ∀ i : Fin N, (S_C_sub i).PosDef)
    (C_sub : ∀ i : Fin N, Matrix (n_prim i) (n_loc i) ℝ) :
    let P_inv := bddcPreconditionerInv R_C
      (bddcSubdomainCorrection R_C_sub S_C_sub C_sub) (bddcCoarseCorrection S_C Φ)
    P_inv.IsSymm ∧ P_inv.PosSemidef := by
  have hsub_psd := posSemidef_bddcSubdomainCorrection R_C_sub hSC_sub C_sub
  have h0_psd := posSemidef_bddcCoarseCorrection hSC Φ
  exact ⟨isSymm_bddcPreconditionerInv R_C hsub_psd.isHermitian.eq h0_psd.isHermitian.eq,
    posSemidef_bddcPreconditionerInv R_C hsub_psd h0_psd⟩

end BDDCPreconditioner

section NonVacuityWitness

/-- Concrete non-degenerate `Fin 2` and coupled `4 × 4` block non-vacuity witness confirming joint
satisfiability of the AMG, reaction-diffusion (`ρ = 1 / 2 ∈ (0, 1]`), BDDC Schur-complement, and
local BDDC saddle-point invertibility hypotheses. -/
theorem exists_reactionDiffusion_amg_bddc_witness :
    ∃ (K M : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 1) ℝ)
      (A_II A_IC A_CI A_CC : Matrix (Fin 2) (Fin 2) ℝ)
      (S_Ci : Matrix (Fin 2) (Fin 2) ℝ) (C_i : Matrix (Fin 1) (Fin 2) ℝ),
      K ≠ 0 ∧ K.PosSemidef ∧ M ≠ 1 ∧ M.PosDef ∧ Function.Injective P.mulVec ∧
      (reactionDiffusionMatrix (1 / 2) K M).PosDef ∧
      (amgCoarseOperator (reactionDiffusionMatrix (1 / 2) K M) P).PosDef ∧
      A_IC ≠ 0 ∧ A_CI ≠ 0 ∧
      (reorderedBlockMatrix A_II A_IC A_CI A_CC).PosDef ∧
      (interfaceSchurComplement A_II A_IC A_CI A_CC).PosDef ∧
      S_Ci.PosDef ∧ C_i.HasFullRowRank ∧ IsUnit (bddcLocalSaddleMatrix S_Ci C_i) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
  have hK_ne : K ≠ 0 := by
    intro h0; have := congr_fun (congr_fun h0 0) 0; norm_num [K] at this
  have hK_psd : K.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [K]
    · rw [star_trivial]
      have hq : x ⬝ᵥ (K *ᵥ x) = (x 0 - x 1) ^ 2 := by
        simp [K, dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hq]; exact sq_nonneg _
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  have hM_ne : M ≠ 1 := by
    intro h1; have := congr_fun (congr_fun h1 0) 0; norm_num [M] at this
  have hM_pd : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
    · rw [star_trivial]
      have hq : x ⬝ᵥ (M *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
        simp [M, dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hq]
      by_cases h0 : x 0 = 0
      · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
        nlinarith [sq_pos_of_ne_zero h1]
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  let P : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  have hinj : Function.Injective P.mulVec := by
    intro x y hxy; ext j; fin_cases j
    simpa [P, mulVec, dotProduct] using congr_fun hxy 0
  let A_II : Matrix (Fin 2) (Fin 2) ℝ := !![4, -1; -1, 4]
  let A_IC : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -1]
  have hIC_ne : A_IC ≠ 0 := by
    intro h0; have := congr_fun (congr_fun h0 0) 0; norm_num [A_IC] at this
  have hblk : (reorderedBlockMatrix A_II A_IC A_IC A_II).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_
    · rw [reorderedBlockMatrix_def, IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> norm_num [A_II, A_IC]
    · rw [star_trivial, reorderedBlockMatrix_def]
      set u0 := w (Sum.inl 0); set u1 := w (Sum.inl 1)
      set v0 := w (Sum.inr 0); set v1 := w (Sum.inr 1)
      have hq : w ⬝ᵥ (fromBlocks A_II A_IC A_IC A_II *ᵥ w) =
          (u0 - u1) ^ 2 + (v0 - v1) ^ 2 + (u0 - v0) ^ 2 + (u1 - v1) ^ 2 +
            2 * (u0 ^ 2 + u1 ^ 2 + v0 ^ 2 + v1 ^ 2) := by
        simp [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, A_II, A_IC,
          u0, u1, v0, v1]
        ring
      rw [hq]
      have hpos : 0 < u0 ^ 2 + u1 ^ 2 + v0 ^ 2 + v1 ^ 2 := by
        by_contra hle
        push Not at hle
        have hsq : u0 = 0 ∧ u1 = 0 ∧ v0 = 0 ∧ v1 = 0 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg v0, sq_nonneg v1]
        exact hw (funext fun x ↦ by
          rcases x with (i | i) <;> fin_cases i
          · exact hsq.1
          · exact hsq.2.1
          · exact hsq.2.2.1
          · exact hsq.2.2.2)
      nlinarith [sq_nonneg (u0 - u1), sq_nonneg (v0 - v1), sq_nonneg (u0 - v0),
        sq_nonneg (u1 - v1)]
  let C_i : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
  have hCi : C_i.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
    intro x y hxy; ext j; fin_cases j
    simpa [C_i, mulVec, dotProduct] using congr_fun hxy 0
  have hA := posDef_reactionDiffusionMatrix (by norm_num : (0 : ℝ) < 1 / 2) hK_psd hM_pd
  have hSC := posDef_interfaceSchurComplement hblk
  exact ⟨K, M, P, A_II, A_IC, A_IC, A_II, interfaceSchurComplement A_II A_IC A_IC A_II, C_i,
    hK_ne, hK_psd, hM_ne, hM_pd, hinj, hA, posDef_amgCoarseOperator hA hinj, hIC_ne, hIC_ne,
    hblk, hSC, hSC, hCi, isUnit_bddcLocalSaddleMatrix_of_posDef hSC hCi⟩

end NonVacuityWitness
end Papers.arxiv_2102_03515
