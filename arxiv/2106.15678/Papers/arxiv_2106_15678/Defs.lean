module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Pushpak Nandanoori, Subhrajit Sinha,
   Enoch Yeung, "Data-Driven Operator Theoretic Methods for Phase Space Learning and Analysis",
   arXiv:2106.15678v1, https://arxiv.org/abs/2106.15678v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Preliminaries, EDMD Least-Squares Operators, Observables, and Shared Definitions

This module formalizes the foundational definitions and preliminary results of
Sai Pushpak Nandanoori, Subhrajit Sinha, and Enoch Yeung, *Data-Driven Operator Theoretic
Methods for Phase Space Learning and Analysis* (`arXiv:2106.15678v1`), under standard Lean
axioms:

1. **Invariant subsets and Koopman operators** (`Sections/DMD_methods.tex`):
   positive invariance `IsPositivelyInvariant` bridged to `Set.MapsTo`, power iteration and
   positivity of `Dynamics.Semigroup.discreteKoopmanLinearMap` and `ContinuousMap.compRightAlgHom`
   on ordered codomains.
2. **Extended Dynamic Mode Decomposition (EDMD) and Moore–Penrose optimality**
   (`Sections/DMD_methods.tex`, Subsection 2.1):
   snapshot data matrices `snapshotMatrix`, matrix Moore–Penrose pseudoinverse
   `matrixMoorePenrose` (built on `LinearMap.moorePenroseInverse`), the explicit EDMD operator
   `edmdOperator` (`Y_pr† * Y_fw`) and DMD specialization `dmdOperator`, together with global
   Frobenius-norm least-squares optimality and minimum-norm uniqueness.
3. **Koopman eigenfunctions, Koopman mode decomposition, and state-space relations**
   (`Sections/Observables.tex`):
   eigenfunction trajectory scaling, finite and infinite (`tsum`) Koopman mode expansions,
   fixed-point and periodic-orbit invariance identities, and state-inclusive projection recovery.
4. **Shared phase-space learning carriers** (`Sections/global_phase_space.tex`):
   multi-step local Koopman prediction error `koopmanPredError` (and `koopmanPredErrorENNReal`),
   exact local Koopman-invariant dictionaries `IsKoopmanInvariantOn`, and indicator-weighted
   stitched observables `stitchedObservable` (paired with `Matrix.blockDiagonal'` and
   `MulAction.IsEquivariant`).

## Main declarations

- `Papers.arxiv_2106_15678.IsPositivelyInvariant`,
  `Papers.arxiv_2106_15678.isPositivelyInvariant_iff_mapsTo`
- `Papers.arxiv_2106_15678.discreteKoopmanLinearMap_pow_apply`,
  `Papers.arxiv_2106_15678.discreteKoopmanLinearMap_nonneg`,
  `Papers.arxiv_2106_15678.compRightAlgHom_toLinearMap_pow_apply`
- `Papers.arxiv_2106_15678.snapshotMatrix`,
  `Papers.arxiv_2106_15678.matrixMoorePenrose`,
  `Papers.arxiv_2106_15678.edmdOperator`,
  `Papers.arxiv_2106_15678.dmdOperator`,
  `Papers.arxiv_2106_15678.edmdOperator_frobenius_sq_le`,
  `Papers.arxiv_2106_15678.edmdOperator_norm_le_of_isMinimizer`
- `Papers.arxiv_2106_15678.IsKoopmanModeExpansion`,
  `Papers.arxiv_2106_15678.IsKoopmanModeExpansion.iterate_eq_tsum`,
  `Papers.arxiv_2106_15678.discreteKoopmanLinearMap_pow_apply_of_isFixedPt`,
  `Papers.arxiv_2106_15678.discreteKoopmanLinearMap_pow_mul_apply_of_isPeriodicPt`,
  `Papers.arxiv_2106_15678.stateProjection_koopman_pow_eq_iterate`
- `Papers.arxiv_2106_15678.koopmanPredError`,
  `Papers.arxiv_2106_15678.IsKoopmanInvariantOn`,
  `Papers.arxiv_2106_15678.stitchedObservable`

## Source correspondence

- `Sections/DMD_methods.tex:16-18` (Definition, Invariant Subspace): `IsPositivelyInvariant`,
  `isPositivelyInvariant_iff_mapsTo`.
- `Sections/DMD_methods.tex:22-27` (Definition, Koopman operator, linearity and positivity):
  `Dynamics.Semigroup.discreteKoopmanLinearMap`, `ContinuousMap.compRightAlgHom`,
  `discreteKoopmanLinearMap_pow_apply`, `discreteKoopmanLinearMap_nonneg`,
  `compRightAlgHom_toLinearMap_pow_apply`.
- `Sections/DMD_methods.tex:114-138` (`\label{edmd_op}`, EDMD Frobenius optimization and
  Moore–Penrose solution `K = Y_pr† Y_fw`, DMD special case `Ψ(x) = x`): `snapshotMatrix`,
  `matrixMoorePenrose`, `edmdOperator`, `dmdOperator`, `edmdOperator_frobenius_sq_le`,
  `edmdOperator_norm_le_of_isMinimizer`.
- `Sections/Observables.tex:22-38` (`\label{eq:KMD_expansion}`): `IsKoopmanModeExpansion`,
  `IsKoopmanModeExpansion.iterate_eq_tsum`, `koopmanModeExpansion_finset_iterate`.
- `Sections/Observables.tex:56-110` (eigenfunction evolution, equilibrium and periodic orbits,
  state-projection flow): `discreteKoopmanLinearMap_pow_apply_of_smul`,
  `discreteKoopmanLinearMap_pow_apply_of_isFixedPt`,
  `discreteKoopmanLinearMap_pow_mul_apply_of_isPeriodicPt`,
  `eigenvalue_pow_mul_of_isPeriodicPt`, `stateProjection_koopman_pow_eq_iterate`.
- `Sections/global_phase_space.tex:31-56, 236-253, 301-304`: `koopmanPredError`,
  `IsKoopmanInvariantOn`, `Matrix.blockDiagonal'`, `stitchedObservable`, `MulAction.IsEquivariant`.

## Formalization Notes

None in Sections 2 and 3.
-/

public section

namespace Papers.arxiv_2106_15678

open Dynamics.Semigroup Function Matrix Set
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Positively Invariant Subsets (`Sections/DMD_methods.tex`) -/

section InvariantSubsets

variable {X : Type*} {T : X → X} {M M₁ M₂ : Set X}

/-- A subset `M` of the state space `X` is **(positively) invariant** under a discrete-time
dynamical system `T : X → X` if every forward iterate `T^[n] x₀` of every initial state `x₀ ∈ M`
remains in `M` for all `n : ℕ`. -/
def IsPositivelyInvariant (T : X → X) (M : Set X) : Prop :=
  ∀ x₀ ∈ M, ∀ n : ℕ, T^[n] x₀ ∈ M

lemma isPositivelyInvariant_def (T : X → X) (M : Set X) :
    IsPositivelyInvariant T M = (∀ x₀ ∈ M, ∀ n : ℕ, T^[n] x₀ ∈ M) := by rfl

/-- Multi-step forward invariance of `M` under `T` is equivalent to one-step `Set.MapsTo T M M`. -/
@[simp, grind =]
theorem isPositivelyInvariant_iff_mapsTo :
    IsPositivelyInvariant T M ↔ MapsTo T M M := by
  rw [isPositivelyInvariant_def]
  constructor
  · intro h x hx
    simpa using h x hx 1
  · intro h x₀ hx₀ n
    exact h.iterate n hx₀

theorem IsPositivelyInvariant.mapsTo (h : IsPositivelyInvariant T M) : MapsTo T M M :=
  isPositivelyInvariant_iff_mapsTo.mp h

theorem IsPositivelyInvariant.of_mapsTo (h : MapsTo T M M) : IsPositivelyInvariant T M :=
  isPositivelyInvariant_iff_mapsTo.mpr h

theorem IsPositivelyInvariant.apply_mem (h : IsPositivelyInvariant T M) {x : X} (hx : x ∈ M) :
    T x ∈ M :=
  h.mapsTo hx

theorem IsPositivelyInvariant.iterate_mem (h : IsPositivelyInvariant T M) {x₀ : X}
    (hx₀ : x₀ ∈ M) (n : ℕ) : T^[n] x₀ ∈ M :=
  (isPositivelyInvariant_def T M ▸ h) x₀ hx₀ n

/-- Restriction of a discrete-time dynamical system `T : X → X` to a positively invariant
subset `M`. -/
def IsPositivelyInvariant.restrictMap (h : IsPositivelyInvariant T M) : M → M :=
  h.mapsTo.restrict T M M

lemma IsPositivelyInvariant.restrictMap_def (h : IsPositivelyInvariant T M) :
    h.restrictMap = h.mapsTo.restrict T M M := by rfl

@[simp, grind =]
lemma IsPositivelyInvariant.coe_restrictMap_apply (h : IsPositivelyInvariant T M) (x : M) :
    (h.restrictMap x : X) = T x := by rfl

@[simp]
theorem IsPositivelyInvariant.coe_restrictMap_iterate (h : IsPositivelyInvariant T M)
    (n : ℕ) (x : M) : ((h.restrictMap^[n] x : M) : X) = T^[n] (x : X) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, ih, coe_restrictMap_apply]

theorem IsPositivelyInvariant.empty (T : X → X) : IsPositivelyInvariant T ∅ := by
  simp

theorem IsPositivelyInvariant.univ (T : X → X) : IsPositivelyInvariant T Set.univ := by
  simp

theorem IsPositivelyInvariant.inter (h₁ : IsPositivelyInvariant T M₁)
    (h₂ : IsPositivelyInvariant T M₂) : IsPositivelyInvariant T (M₁ ∩ M₂) :=
  isPositivelyInvariant_iff_mapsTo.mpr (h₁.mapsTo.inter_inter h₂.mapsTo)

theorem IsPositivelyInvariant.iUnion {ι : Sort*} {S : ι → Set X}
    (hS : ∀ i, IsPositivelyInvariant T (S i)) : IsPositivelyInvariant T (⋃ i, S i) := by
  rw [isPositivelyInvariant_iff_mapsTo]
  rintro x ⟨_, ⟨i, rfl⟩, hxi⟩
  exact mem_iUnion.mpr ⟨i, (hS i).apply_mem hxi⟩

end InvariantSubsets

/-! ### 2. Koopman Composition Operators (`Sections/DMD_methods.tex`) -/

section KoopmanOperator

variable (𝕜 : Type*) {X E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- Iteration of `Dynamics.Semigroup.discreteKoopmanLinearMap` matches forward iteration of `T`. -/
@[simp]
theorem discreteKoopmanLinearMap_pow_apply (T : X → X) (n : ℕ) (ψ : X → E) (x : X) :
    ((discreteKoopmanLinearMap 𝕜 T ^ n) ψ) x = ψ (T^[n] x) := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (discreteKoopmanLinearMap 𝕜 T ψ),
      discreteKoopmanLinearMap_apply, Function.iterate_succ_apply']

/-- Positivity of the Koopman operator: if an observable `g : X → E` is pointwise nonnegative,
then `discreteKoopmanLinearMap 𝕜 T g` is pointwise nonnegative (`Sections/DMD_methods.tex:27`). -/
theorem discreteKoopmanLinearMap_nonneg [Preorder E] (T : X → X) {g : X → E} (hg : 0 ≤ g) :
    0 ≤ discreteKoopmanLinearMap 𝕜 T g :=
  fun x ↦ hg (T x)

end KoopmanOperator

section ContinuousKoopmanOperator

variable (𝕜 : Type*) {X : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜]
  [TopologicalSpace X]

/-- Iteration of `ContinuousMap.compRightAlgHom` on `C(X, 𝕜)` matches forward iteration of `T`. -/
@[simp]
theorem compRightAlgHom_toLinearMap_pow_apply (T : C(X, X)) (n : ℕ) (ψ : C(X, 𝕜)) (x : X) :
    (((ContinuousMap.compRightAlgHom 𝕜 𝕜 T).toLinearMap ^ n) ψ) x = ψ ((⇑T)^[n] x) := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih ((ContinuousMap.compRightAlgHom 𝕜 𝕜 T).toLinearMap ψ)]
    simp [Function.iterate_succ_apply']

end ContinuousKoopmanOperator

/-! ### 3. EDMD Frobenius Least-Squares & Moore–Penrose Operator (`Sections/DMD_methods.tex`) -/

section EDMD

/-- The snapshot observable matrix `Y ∈ 𝕜^{m × n}` formed by evaluating a vector-valued dictionary
`Ψ : X → (n → 𝕜)` along a family of snapshots `x : m → X` (`Sections/DMD_methods.tex:122`). -/
def snapshotMatrix {X 𝕜 m n : Type*} (x : m → X) (Ψ : X → n → 𝕜) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ Ψ (x i) j

lemma snapshotMatrix_def {X 𝕜 m n : Type*} (x : m → X) (Ψ : X → n → 𝕜) :
    snapshotMatrix x Ψ = Matrix.of fun i j ↦ Ψ (x i) j := by rfl

@[simp, grind =]
lemma snapshotMatrix_apply {X 𝕜 m n : Type*} (x : m → X) (Ψ : X → n → 𝕜) (i : m) (j : n) :
    snapshotMatrix x Ψ i j = Ψ (x i) j := by rfl

/-- The **Moore–Penrose pseudoinverse** `Y† : Matrix n m 𝕜` of a matrix `Y : Matrix m n 𝕜` over
`𝕜` (`ℝ` or `ℂ`), transported from `LinearMap.moorePenroseInverse` via `Matrix.toEuclideanLin`. -/
noncomputable def matrixMoorePenrose {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Y : Matrix m n 𝕜) : Matrix n m 𝕜 :=
  Matrix.toEuclideanLin.symm Y.toEuclideanLin.moorePenroseInverse

lemma matrixMoorePenrose_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Y : Matrix m n 𝕜) :
    matrixMoorePenrose Y =
      Matrix.toEuclideanLin.symm Y.toEuclideanLin.moorePenroseInverse := by rfl

@[simp]
theorem toEuclideanLin_matrixMoorePenrose {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Y : Matrix m n 𝕜) :
    (matrixMoorePenrose Y).toEuclideanLin = Y.toEuclideanLin.moorePenroseInverse := by
  rw [matrixMoorePenrose_def, Matrix.toEuclideanLin.apply_symm_apply]

/-- First Penrose identity: `Y * Y† * Y = Y`. -/
theorem mul_matrixMoorePenrose_mul {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Y : Matrix m n 𝕜) :
    Y * matrixMoorePenrose Y * Y = Y := by
  apply Matrix.toEuclideanLin.injective
  have h := Y.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self
  simpa only [Matrix.toLpLin_mul_same, toEuclideanLin_matrixMoorePenrose, LinearMap.comp_assoc]
    using h

/-- Second Penrose identity: `Y† * Y * Y† = Y†`. -/
theorem matrixMoorePenrose_mul_self {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Y : Matrix m n 𝕜) :
    matrixMoorePenrose Y * Y * matrixMoorePenrose Y = matrixMoorePenrose Y := by
  apply Matrix.toEuclideanLin.injective
  have h := Y.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self'
  simpa only [Matrix.toLpLin_mul_same, toEuclideanLin_matrixMoorePenrose, LinearMap.comp_assoc]
    using h

/-- Third Penrose identity: `Y * Y†` is Hermitian. -/
theorem isHermitian_mul_matrixMoorePenrose {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Y : Matrix m n 𝕜) :
    (Y * matrixMoorePenrose Y).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, Matrix.toLpLin_mul_same,
    toEuclideanLin_matrixMoorePenrose]
  exact Y.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp

/-- Fourth Penrose identity: `Y† * Y` is Hermitian. -/
theorem isHermitian_matrixMoorePenrose_mul {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (Y : Matrix m n 𝕜) :
    (matrixMoorePenrose Y * Y).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, Matrix.toLpLin_mul_same,
    toEuclideanLin_matrixMoorePenrose]
  exact Y.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'

/-- Uniqueness characterization of `matrixMoorePenrose` by the four Penrose equations. -/
theorem eq_matrixMoorePenrose_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Y : Matrix m n 𝕜} {D : Matrix n m 𝕜} :
    D = matrixMoorePenrose Y ↔
      Y * D * Y = Y ∧ D * Y * D = D ∧ (Y * D).IsHermitian ∧ (D * Y).IsHermitian := by
  constructor
  · rintro rfl
    exact ⟨mul_matrixMoorePenrose_mul Y, matrixMoorePenrose_mul_self Y,
      isHermitian_mul_matrixMoorePenrose Y, isHermitian_matrixMoorePenrose_mul Y⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have hmp := Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂ h₃ h₄
    have heq := (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse
      Y.toEuclideanLin).mp hmp
    exact Matrix.toEuclideanLin.injective (heq.trans (toEuclideanLin_matrixMoorePenrose Y).symm)

@[simp]
theorem matrixMoorePenrose_zero {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    matrixMoorePenrose (0 : Matrix m n 𝕜) = 0 := by
  simp [matrixMoorePenrose_def]

/-- The explicit **Extended Dynamic Mode Decomposition (EDMD) operator**
`K = Y_pr† * Y_fw` (`Sections/DMD_methods.tex:135`). -/
noncomputable def edmdOperator {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (YPr YFw : Matrix m n 𝕜) : Matrix n n 𝕜 :=
  matrixMoorePenrose YPr * YFw

lemma edmdOperator_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (YPr YFw : Matrix m n 𝕜) :
    edmdOperator YPr YFw = matrixMoorePenrose YPr * YFw := by rfl

/-- Snapshot-based EDMD Koopman approximation computed directly from past/future snapshot sequences
`xPr, xFw : m → X` and dictionary `Ψ : X → n → 𝕜`. -/
noncomputable def edmdSnapshotOperator {X 𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (xPr xFw : m → X) (Ψ : X → n → 𝕜) : Matrix n n 𝕜 :=
  edmdOperator (snapshotMatrix xPr Ψ) (snapshotMatrix xFw Ψ)

lemma edmdSnapshotOperator_def {X 𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (xPr xFw : m → X) (Ψ : X → n → 𝕜) :
    edmdSnapshotOperator xPr xFw Ψ =
      edmdOperator (snapshotMatrix xPr Ψ) (snapshotMatrix xFw Ψ) := by rfl

/-- Standard **Dynamic Mode Decomposition (DMD)** is the special case of EDMD with the identity
state dictionary `Ψ(x) = x` (`Sections/DMD_methods.tex:138`). -/
noncomputable def dmdOperator {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (xPr xFw : m → n → 𝕜) : Matrix n n 𝕜 :=
  edmdSnapshotOperator xPr xFw id

lemma dmdOperator_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (xPr xFw : m → n → 𝕜) :
    dmdOperator xPr xFw = edmdSnapshotOperator xPr xFw id := by rfl

private lemma frobenius_norm_sq_eq_sum {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  have hnn := Matrix.frobenius_nnNorm_def A
  have hreal : (‖A‖₊ : ℝ) = (∑ i : m, ∑ j : n, (‖A i j‖₊ : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    exact_mod_cast hnn
  rw [coe_nnNorm] at hreal
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hreal' : ‖A‖ = (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) ^ (1 / 2 : ℝ) := by
    simpa [Real.rpow_two] using hreal
  rw [hreal', ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
  norm_num

private lemma frobenius_pythagoras_of_conjTranspose_mul_eq_zero {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] {A B : Matrix m n 𝕜} (horth : Aᴴ * B = 0) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  rw [Finset.sum_comm (f := fun i j ↦ ‖(A + B) i j‖ ^ 2)]
  rw [Finset.sum_comm (f := fun i j ↦ ‖A i j‖ ^ 2)]
  rw [Finset.sum_comm (f := fun i j ↦ ‖B i j‖ ^ 2)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let a : EuclideanSpace 𝕜 m := WithLp.toLp 2 (fun i ↦ A i j)
  let b : EuclideanSpace 𝕜 m := WithLp.toLp 2 (fun i ↦ B i j)
  have hinner : ⟪a, b⟫_𝕜 = 0 := by
    have hjj : (Aᴴ * B) j j = 0 := by rw [horth]; rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm, a, b] using hjj
  have hpyth : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b hinner
    linarith
  simpa [EuclideanSpace.norm_sq_eq, a, b] using hpyth

/-- Exact Pythagorean decomposition of the EDMD Frobenius objective (`\label{edmd_op}`):
for every candidate matrix `M`, `‖YPr * M - YFw‖_F^2 = ‖YPr * K* - YFw‖_F^2 +
‖YPr * (M - K*)‖_F^2` where `K* = edmdOperator YPr YFw = YPr† * YFw`. -/
theorem edmdOperator_frobenius_pythagoras {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (YPr YFw : Matrix m n 𝕜) (M : Matrix n n 𝕜) :
    ‖YPr * M - YFw‖ ^ 2 =
      ‖YPr * edmdOperator YPr YFw - YFw‖ ^ 2 +
        ‖YPr * (M - edmdOperator YPr YFw)‖ ^ 2 := by
  let Kstar := edmdOperator YPr YFw
  let A := YPr * (M - Kstar)
  let B := YPr * Kstar - YFw
  have hsplit : YPr * M - YFw = A + B := by
    simp [A, B, Matrix.mul_sub]
  have horth : Aᴴ * B = 0 := by
    have hP : (YPr * matrixMoorePenrose YPr)ᴴ = YPr * matrixMoorePenrose YPr :=
      isHermitian_mul_matrixMoorePenrose YPr
    have hPY : YPrᴴ * (YPr * matrixMoorePenrose YPr) = YPrᴴ := by
      calc
        YPrᴴ * (YPr * matrixMoorePenrose YPr)
            = YPrᴴ * (YPr * matrixMoorePenrose YPr)ᴴ := by rw [hP]
        _ = (YPr * matrixMoorePenrose YPr * YPr)ᴴ := by rw [← Matrix.conjTranspose_mul]
        _ = YPrᴴ := by rw [mul_matrixMoorePenrose_mul]
    calc
      Aᴴ * B = (M - Kstar)ᴴ * YPrᴴ * (YPr * (matrixMoorePenrose YPr * YFw) - YFw) := by
          simp [A, B, Kstar, edmdOperator_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (M - Kstar)ᴴ * (YPrᴴ * (YPr * matrixMoorePenrose YPr) * YFw - YPrᴴ * YFw) := by
          simp [Matrix.mul_sub, Matrix.mul_assoc]
      _ = 0 := by rw [hPY, sub_self, Matrix.mul_zero]
  rw [hsplit, frobenius_pythagoras_of_conjTranspose_mul_eq_zero horth, add_comm]

/-- Global Frobenius least-squares optimality of the EDMD operator `K* = YPr† * YFw`
(`Sections/DMD_methods.tex:128-136`). -/
theorem edmdOperator_frobenius_sq_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (YPr YFw : Matrix m n 𝕜) (M : Matrix n n 𝕜) :
    ‖YPr * edmdOperator YPr YFw - YFw‖ ^ 2 ≤ ‖YPr * M - YFw‖ ^ 2 := by
  rw [edmdOperator_frobenius_pythagoras YPr YFw M]
  linarith [sq_nonneg ‖YPr * (M - edmdOperator YPr YFw)‖]

/-- Minimum-Frobenius-norm optimality of `edmdOperator`: among all matrices `M` achieving the
minimum EDMD Frobenius residual, `K* = YPr† * YFw` satisfies the Pythagorean norm identity
`‖K*‖_F^2 + ‖M - K*‖_F^2 = ‖M‖_F^2` and hence `‖K*‖_F ≤ ‖M‖_F`. -/
theorem edmdOperator_norm_le_of_isMinimizer {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {YPr YFw : Matrix m n 𝕜} {M : Matrix n n 𝕜}
    (hmin : ‖YPr * M - YFw‖ ^ 2 ≤ ‖YPr * edmdOperator YPr YFw - YFw‖ ^ 2) :
    ‖edmdOperator YPr YFw‖ ^ 2 + ‖M - edmdOperator YPr YFw‖ ^ 2 = ‖M‖ ^ 2 ∧
      ‖edmdOperator YPr YFw‖ ≤ ‖M‖ := by
  let Kstar := edmdOperator YPr YFw
  have hzero_sq : ‖YPr * (M - Kstar)‖ ^ 2 ≤ 0 := by
    have hpy := edmdOperator_frobenius_pythagoras YPr YFw M
    linarith
  have hYM : YPr * (M - Kstar) = 0 := by
    have hn : ‖YPr * (M - Kstar)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hzero_sq (sq_nonneg _))
    exact norm_eq_zero.mp hn
  have horth : Kstarᴴ * (M - Kstar) = 0 := by
    have hQ : (matrixMoorePenrose YPr * YPr)ᴴ = matrixMoorePenrose YPr * YPr :=
      isHermitian_matrixMoorePenrose_mul YPr
    have hQP : (matrixMoorePenrose YPr)ᴴ * (matrixMoorePenrose YPr * YPr) =
        (matrixMoorePenrose YPr)ᴴ := by
      calc
        (matrixMoorePenrose YPr)ᴴ * (matrixMoorePenrose YPr * YPr)
            = (matrixMoorePenrose YPr)ᴴ * (matrixMoorePenrose YPr * YPr)ᴴ := by rw [hQ]
        _ = (matrixMoorePenrose YPr * YPr * matrixMoorePenrose YPr)ᴴ := by
            rw [← Matrix.conjTranspose_mul]
        _ = (matrixMoorePenrose YPr)ᴴ := by rw [matrixMoorePenrose_mul_self]
    calc
      Kstarᴴ * (M - Kstar) = YFwᴴ * (matrixMoorePenrose YPr)ᴴ * (M - Kstar) := by
          simp [Kstar, edmdOperator_def, Matrix.conjTranspose_mul]
      _ = YFwᴴ * ((matrixMoorePenrose YPr)ᴴ * (matrixMoorePenrose YPr * YPr)) * (M - Kstar) := by
          conv_lhs => rw [← hQP]
      _ = YFwᴴ * ((matrixMoorePenrose YPr)ᴴ * matrixMoorePenrose YPr) * (YPr * (M - Kstar)) := by
          simp [Matrix.mul_assoc]
      _ = 0 := by rw [hYM, Matrix.mul_zero]
  have hsplit : M = Kstar + (M - Kstar) := by abel
  have hpyth : ‖M‖ ^ 2 = ‖Kstar‖ ^ 2 + ‖M - Kstar‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    exact frobenius_pythagoras_of_conjTranspose_mul_eq_zero horth
  refine ⟨hpyth.symm, ?_⟩
  have hle : ‖Kstar‖ * ‖Kstar‖ ≤ ‖M‖ * ‖M‖ := by
    linarith [sq_nonneg ‖M - Kstar‖, sq ‖Kstar‖, sq ‖M‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg M) hle

end EDMD

/-! ### 4. Koopman Eigenfunctions, Mode Decomposition & State Projection (`Observables.tex`) -/

section ObservablesAndKMD

/-- Trajectory scaling of a Koopman eigenfunction (`Sections/Observables.tex:58`):
if `U_T φ = μ • φ`, then `(U_T ^ t) φ x₀ = φ (T^[t] x₀) = μ ^ t • φ x₀`. -/
theorem discreteKoopmanLinearMap_pow_apply_of_smul {𝕜 X E : Type*} [CommSemiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {T : X → X} {φ : X → E} {μ : 𝕜}
    (hφ : discreteKoopmanLinearMap 𝕜 T φ = μ • φ) (t : ℕ) (x₀ : X) :
    ((discreteKoopmanLinearMap 𝕜 T ^ t) φ) x₀ = (μ ^ t) • φ x₀ := by
  induction t generalizing x₀ with
  | zero => simp
  | succ t ih =>
    rw [discreteKoopmanLinearMap_pow_apply, Function.iterate_succ_apply,
      ← discreteKoopmanLinearMap_pow_apply 𝕜 T t φ (T x₀), ih (T x₀),
      ← discreteKoopmanLinearMap_apply 𝕜 T φ x₀, hφ, Pi.smul_apply, smul_smul, pow_succ]

/-- Finite Koopman mode decomposition along forward trajectories (`Sections/Observables.tex:36`):
if `f x = ∑ i, φ i x • ϑ i` where each `φ i` satisfies `U_T (φ i) = μ i • φ i`, then
`f (T^[t] x₀) = ∑ i, (μ i ^ t * φ i x₀) • ϑ i`. -/
theorem koopmanModeExpansion_finset_iterate {𝕜 X E ι : Type*} [CommSemiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] {T : X → X} {s : Finset ι} {f : X → E} {μ : ι → 𝕜} {φ : ι → X → 𝕜}
    {ϑ : ι → E} (hf : ∀ x, f x = ∑ i ∈ s, φ i x • ϑ i)
    (heig : ∀ i ∈ s, discreteKoopmanLinearMap 𝕜 T (φ i) = μ i • φ i) (t : ℕ) (x₀ : X) :
    f (T^[t] x₀) = ∑ i ∈ s, (μ i ^ t * φ i x₀) • ϑ i := by
  rw [hf (T^[t] x₀)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h := discreteKoopmanLinearMap_pow_apply_of_smul (heig i hi) t x₀
  rw [discreteKoopmanLinearMap_pow_apply] at h
  simp [h, smul_eq_mul]

/-- Infinite-series **Koopman mode decomposition (KMD)** (`\label{eq:KMD_expansion}` and
`\label{eq:KMD_expansion_TC}`): an observable `f : X → E` admits a KMD with respect to the
Koopman tuple `(μ, φ, ϑ)` if each `φ j` satisfies `U_T (φ j) = μ j • φ j`, the series
`j ↦ φ j x • ϑ j` is summable at every state `x`, and `f x = ∑' j, φ j x • ϑ j`. -/
structure IsKoopmanModeExpansion {𝕜 X E ι : Type*} [CommSemiring 𝕜] [AddCommMonoid E]
    [TopologicalSpace E] [Module 𝕜 E] (T : X → X) (f : X → E) (μ : ι → 𝕜) (φ : ι → X → 𝕜)
    (ϑ : ι → E) : Prop where
  /-- Each `φ j` satisfies the Koopman eigenfunction equation `U_T (φ j) = μ j • φ j`. -/
  koopman_eigen : ∀ j : ι, discreteKoopmanLinearMap 𝕜 T (φ j) = μ j • φ j
  /-- Pointwise summability of the mode series across the state space. -/
  summable_modes : ∀ x : X, Summable (fun j : ι ↦ φ j x • ϑ j)
  /-- Pointwise series representation `f(x) = ∑' j, φ_j(x) ϑ_j`. -/
  eq_tsum : ∀ x : X, f x = ∑' j : ι, φ j x • ϑ j

/-- Spatio-temporal Koopman mode evolution (`Sections/Observables.tex:36`):
`f (T^[t] x₀) = ∑' j, (μ j ^ t * φ j x₀) • ϑ j`. -/
theorem IsKoopmanModeExpansion.iterate_eq_tsum {𝕜 X E ι : Type*} [CommSemiring 𝕜]
    [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E] {T : X → X} {f : X → E}
    {μ : ι → 𝕜} {φ : ι → X → 𝕜} {ϑ : ι → E}
    (hkmd : IsKoopmanModeExpansion T f μ φ ϑ) (t : ℕ) (x₀ : X) :
    f (T^[t] x₀) = ∑' j : ι, (μ j ^ t * φ j x₀) • ϑ j := by
  rw [hkmd.eq_tsum (T^[t] x₀)]
  refine tsum_congr fun j ↦ ?_
  have h := discreteKoopmanLinearMap_pow_apply_of_smul (hkmd.koopman_eigen j) t x₀
  rw [discreteKoopmanLinearMap_pow_apply] at h
  simp [h, smul_eq_mul]

/-- At an equilibrium (fixed) point `x_*` of `T`, every observable is invariant under all powers
of the Koopman operator (`Sections/Observables.tex:83`). -/
theorem discreteKoopmanLinearMap_pow_apply_of_isFixedPt (𝕜 : Type*) {X E : Type*} [Semiring 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] {T : X → X} {xStar : X} (hx : IsFixedPt T xStar)
    (φ : X → E) (n : ℕ) :
    ((discreteKoopmanLinearMap 𝕜 T ^ n) φ) xStar = φ xStar := by
  rw [discreteKoopmanLinearMap_pow_apply, hx.iterate n]

/-- At a periodic point `x_*` of period `n₀` (`T^[n₀] x_* = x_*`), every observable satisfies
`(U_T ^ (k * n₀)) φ x_* = φ x_*` (`Sections/Observables.tex:86`). -/
theorem discreteKoopmanLinearMap_pow_mul_apply_of_isPeriodicPt (𝕜 : Type*) {X E : Type*}
    [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] {T : X → X} {xStar : X} {n₀ : ℕ}
    (hx : IsPeriodicPt T n₀ xStar) (φ : X → E) (k : ℕ) :
    ((discreteKoopmanLinearMap 𝕜 T ^ (k * n₀)) φ) xStar = φ xStar := by
  rw [discreteKoopmanLinearMap_pow_apply]
  have hiter : T^[k * n₀] xStar = xStar := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hx.eq, ih]
  rw [hiter]

/-- Along a periodic point `x_*` of period `n₀`, any Koopman eigenfunction `U_T φ = μ • φ`
satisfies `φ (T^[n₀] x_*) = φ x_* = (μ ^ n₀) • φ x_*` (`Sections/Observables.tex:92`). -/
theorem eigenvalue_pow_mul_of_isPeriodicPt {𝕜 X E : Type*} [CommSemiring 𝕜] [AddCommMonoid E]
    [Module 𝕜 E] {T : X → X} {xStar : X} {n₀ : ℕ} (hx : IsPeriodicPt T n₀ xStar)
    {φ : X → E} {μ : 𝕜} (hφ : discreteKoopmanLinearMap 𝕜 T φ = μ • φ) :
    φ xStar = (μ ^ n₀) • φ xStar := by
  have h := discreteKoopmanLinearMap_pow_apply_of_smul hφ n₀ xStar
  rwa [discreteKoopmanLinearMap_pow_apply, hx.eq] at h

/-- State-inclusive observable projection identity (`Sections/Observables.tex:103-110`):
if `Ψ : X → W` intertwines `T` with a linear evolution `U : W →ₗ[𝕜] W` (`Ψ (T x) = U (Ψ x)`) and
`P_x : W → X` recovers the state (`P_x (Ψ x) = x`), then `P_x ((U ^ n) (Ψ x₀)) = T^[n] x₀`. -/
theorem stateProjection_koopman_pow_eq_iterate {𝕜 X W : Type*} [Semiring 𝕜] [AddCommMonoid W]
    [Module 𝕜 W] {T : X → X} {Ψ : X → W} {U : W →ₗ[𝕜] W} {Px : W → X}
    (hU : ∀ x : X, Ψ (T x) = U (Ψ x)) (hPx : ∀ x : X, Px (Ψ x) = x) (n : ℕ) (x₀ : X) :
    (U ^ n) (Ψ x₀) = Ψ (T^[n] x₀) ∧ Px ((U ^ n) (Ψ x₀)) = T^[n] x₀ := by
  have hiter : (U ^ n) (Ψ x₀) = Ψ (T^[n] x₀) := by
    induction n generalizing x₀ with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, ← hU x₀, ih (T x₀), Function.iterate_succ_apply]
  exact ⟨hiter, by rw [hiter, hPx]⟩

end ObservablesAndKMD

/-! ### 5. Shared Phase-Space Exploration & Stitching Carriers (`Section 4`) -/

section SharedSectionFour

/-- Multi-step local Koopman prediction error `E_M(Ψ, n) = sup_{x₀ ∈ M} ‖Ψ(T^n(x₀)) - K^n Ψ(x₀)‖`
measured in the Euclidean `ℓ²` norm on `EuclideanSpace 𝕜 n` (`Sections/global_phase_space.tex:32`).
Guarded via `sSup` on the image over `M`. -/
noncomputable def koopmanPredError {X 𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (T : X → X) (M : Set X) (Ψ : X → n → 𝕜) (K : Matrix n n 𝕜) (k : ℕ) : ℝ :=
  sSup ((fun x₀ : X ↦
    ‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖) '' M)

lemma koopmanPredError_def {X 𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (T : X → X) (M : Set X) (Ψ : X → n → 𝕜) (K : Matrix n n 𝕜) (k : ℕ) :
    koopmanPredError T M Ψ K k =
      sSup ((fun x₀ : X ↦
        ‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖) '' M) := by rfl

/-- Extended-nonnegative-real (`ℝ≥0∞`) multi-step local Koopman prediction error, unconditionally
free of unbounded/empty supremum defaults. -/
noncomputable def koopmanPredErrorENNReal {X 𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (T : X → X) (M : Set X) (Ψ : X → n → 𝕜) (K : Matrix n n 𝕜) (k : ℕ) : ENNReal :=
  ⨆ x₀ ∈ M, (‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖₊ : ENNReal)

lemma koopmanPredErrorENNReal_def {X 𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (T : X → X) (M : Set X) (Ψ : X → n → 𝕜) (K : Matrix n n 𝕜) (k : ℕ) :
    koopmanPredErrorENNReal T M Ψ K k =
      ⨆ x₀ ∈ M, (‖WithLp.toLp 2 (Ψ (T^[k] x₀) - (K ^ k) *ᵥ Ψ x₀)‖₊ : ENNReal) := by rfl

/-- Exact local **Koopman-invariant subspace** (`\label{ass:Koopman-invariant}`): `M` is positively
invariant under `T` and the dictionary `Ψ : X → (n → 𝕜)` evolves linearly on `M` via
`Ψ (T x) = K *ᵥ Ψ x` for every `x ∈ M`. -/
structure IsKoopmanInvariantOn {X 𝕜 n : Type*} [Semiring 𝕜] [Fintype n]
    (T : X → X) (M : Set X) (Ψ : X → n → 𝕜) (K : Matrix n n 𝕜) : Prop where
  /-- Positive invariance of `M` under `T`. -/
  invariant : IsPositivelyInvariant T M
  /-- Exact one-step linear Koopman evolution on `M`. -/
  map_apply : ∀ x ∈ M, Ψ (T x) = K *ᵥ Ψ x

@[simp, grind =]
theorem isKoopmanInvariantOn_iff {X 𝕜 n : Type*} [Semiring 𝕜] [Fintype n]
    {T : X → X} {M : Set X} {Ψ : X → n → 𝕜} {K : Matrix n n 𝕜} :
    IsKoopmanInvariantOn T M Ψ K ↔
      IsPositivelyInvariant T M ∧ ∀ x ∈ M, Ψ (T x) = K *ᵥ Ψ x :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The **stitched observable vector** `Ψ_S(x)` stacking the indicator-weighted local dictionaries
`χ_{M_i}(x) Ψ_i(x)` across `i : ι` (`\label{eq:stitched_observables}`). -/
noncomputable def stitchedObservable {X 𝕜 ι : Type*} {n : ι → Type*} [Zero 𝕜]
    (M : ι → Set X) (Ψ : ∀ i : ι, X → n i → 𝕜) (x : X) : (Σ i, n i) → 𝕜 :=
  fun ⟨i, j⟩ ↦ Set.indicator (M i) (fun y ↦ Ψ i y j) x

lemma stitchedObservable_def {X 𝕜 ι : Type*} {n : ι → Type*} [Zero 𝕜]
    (M : ι → Set X) (Ψ : ∀ i : ι, X → n i → 𝕜) :
    stitchedObservable M Ψ =
      fun x ⟨i, j⟩ ↦ Set.indicator (M i) (fun y ↦ Ψ i y j) x := by rfl

@[simp, grind =]
lemma stitchedObservable_apply {X 𝕜 ι : Type*} {n : ι → Type*} [Zero 𝕜]
    (M : ι → Set X) (Ψ : ∀ i : ι, X → n i → 𝕜) (x : X) (i : ι) (j : n i) :
    stitchedObservable M Ψ x ⟨i, j⟩ = Set.indicator (M i) (fun y ↦ Ψ i y j) x := by rfl

end SharedSectionFour

end Papers.arxiv_2106_15678
