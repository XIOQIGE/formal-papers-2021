module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Liang Wu, Cui-Xia Li, "Sufficient
   conditions for the unique solution of a class of new Sylvester-like absolute value equation",
   arXiv:2101.12575 (v1), https://arxiv.org/abs/2101.12575. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.Optimization.Complementarity.MixedP
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Analysis.Matrix.SubmatrixSingularValues
import PaperLib.LinearAlgebra.Matrix.Kronecker
import PaperLib.LinearAlgebra.Matrix.PMatrixScaling
import PaperLib.LinearAlgebra.Matrix.PerronSpectralBounds
import PaperLib.LinearAlgebra.Matrix.SingularValueLimit
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Foundations for New Generalized and Sylvester-Like Absolute Value Equations

This module introduces the basic definitions and Kronecker/spectral/singular-value bridges used
throughout the formalization of `arXiv:2101.12575v1` (Wu & Li, 2021):

* `IsNGAVESolution`: solution predicate for the new generalized absolute value equation (NGAVE)
  `A *ᵥ x - |B *ᵥ x| = d`.
* `IsNSAVESolution`: solution predicate for the new Sylvester-like absolute value equation (NSAVE)
  `A * X * B - |C * X * D| = F`.
* `isNSAVESolution_iff_kronecker_vec`, `isNSAVESolution_iff_isNGAVESolution_vec`,
  `forall_existsUnique_isNSAVESolution_iff`: vectorization equivalence identifying
  `A * X * B - |C * X * D| = F` with `(Bᵀ ⊗ₖ A) *ᵥ vec X - |(Dᵀ ⊗ₖ C) *ᵥ vec X| = vec F`.
* `HasRowWProperty`, `hasRowWProperty_comm`, `hasRowWProperty_iff_isUnit_and_isPMatrix`,
  `hasRowWProperty_iff_forall_rowRepresentative_det_same_sign`,
  `hasRowWProperty_iff_forall_nonneg_diagonal_det_ne_zero`: the row `W`-property for pairs of
  square real matrices (defined via `Matrix.HasWProperty M₁ᵀ M₂ᵀ`) and its P-matrix,
  row-representative determinant, and diagonal-scaling characterizations.
* Spectral-radius and Euclidean singular-value inequalities for Kronecker products, matrix
  negations, submatrix reindexings, and `[0, 1]`-diagonal contractions (`perronRoot_neg`,
  `perronRoot_le_singularValues_zero`, `perronRoot_kronecker_le`,
  `singularValues_submatrix_equiv`, `singularValues_zero_kronecker_le`,
  `le_singularValues_last_kronecker`, `singularValues_one_sub_two_smul_diagonal_mul_le`).

## Source correspondence

* Equation `(1.4)` (``): `IsNGAVESolution`.
* Equation `(1.5)` (``): `IsNSAVESolution`.
* Equation `(2.1)` (``): `isNSAVESolution_iff_kronecker_vec`,
  `isNSAVESolution_iff_isNGAVESolution_vec`, `forall_existsUnique_isNSAVESolution_iff`.
* Row `W`-property (Theorem 2.5(2)): `HasRowWProperty`,
  `hasRowWProperty_iff_forall_rowRepresentative_det_same_sign`.
-/

public section

namespace Papers.arxiv_2101_12575

open Filter Matrix
open scoped BigOperators Kronecker Matrix NNReal Topology

/-! ### 1. NGAVE and NSAVE solution predicates and Kronecker vectorization -/

section Equations

/-- A vector `x : ι → ℝ` is a solution to the new generalized absolute value equation (NGAVE)
`A *ᵥ x - |B *ᵥ x| = d`. -/
@[expose]
def IsNGAVESolution {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (d x : ι → ℝ) : Prop :=
  A *ᵥ x - |B *ᵥ x| = d

/-- Definitional expansion of `IsNGAVESolution`. -/
theorem isNGAVESolution_def {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (d x : ι → ℝ) :
    IsNGAVESolution A B d x ↔ A *ᵥ x - |B *ᵥ x| = d :=
  Iff.rfl

/-- Coordinatewise characterization of `IsNGAVESolution`. -/
@[simp, grind =]
theorem isNGAVESolution_iff {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (d x : ι → ℝ) :
    IsNGAVESolution A B d x ↔ ∀ i, (A *ᵥ x) i - |(B *ᵥ x) i| = d i := by
  simp only [IsNGAVESolution, funext_iff, Pi.sub_apply, Pi.abs_apply]

/-- A matrix `X : Matrix n p ℝ` is a solution to the new Sylvester-like absolute value equation
(NSAVE) `A * X * B - |C * X * D| = F`, where `|·|` denotes the entrywise absolute value. -/
@[expose]
def IsNSAVESolution {m n p q : Type*} [Fintype n] [Fintype p]
    (A C : Matrix m n ℝ) (B D : Matrix p q ℝ) (F : Matrix m q ℝ) (X : Matrix n p ℝ) : Prop :=
  A * X * B - (C * X * D).entrywiseAbs = F

/-- Definitional expansion of `IsNSAVESolution`. -/
theorem isNSAVESolution_def {m n p q : Type*} [Fintype n] [Fintype p]
    (A C : Matrix m n ℝ) (B D : Matrix p q ℝ) (F : Matrix m q ℝ) (X : Matrix n p ℝ) :
    IsNSAVESolution A C B D F X ↔ A * X * B - (C * X * D).entrywiseAbs = F :=
  Iff.rfl

/-- Entrywise characterization of `IsNSAVESolution`. -/
@[simp, grind =]
theorem isNSAVESolution_iff {m n p q : Type*} [Fintype n] [Fintype p]
    (A C : Matrix m n ℝ) (B D : Matrix p q ℝ) (F : Matrix m q ℝ) (X : Matrix n p ℝ) :
    IsNSAVESolution A C B D F X ↔ ∀ i j, (A * X * B) i j - |(C * X * D) i j| = F i j := by
  simp only [IsNSAVESolution, ← Matrix.ext_iff, Matrix.sub_apply, Matrix.entrywiseAbs_apply,
    Real.norm_eq_abs]

/-- Rectangular Kronecker-vectorization equivalence between the NSAVE
`A * X * B - |C * X * D| = F` and `(Bᵀ ⊗ₖ A) *ᵥ X.vec - |(Dᵀ ⊗ₖ C) *ᵥ X.vec| = F.vec`. -/
theorem isNSAVESolution_iff_kronecker_vec {m n p q : Type*} [Fintype n] [Fintype p]
    (A C : Matrix m n ℝ) (B D : Matrix p q ℝ) (F : Matrix m q ℝ) (X : Matrix n p ℝ) :
    IsNSAVESolution A C B D F X ↔
      (Bᵀ ⊗ₖ A) *ᵥ X.vec - |(Dᵀ ⊗ₖ C) *ᵥ X.vec| = F.vec := by
  rw [isNSAVESolution_iff, funext_iff]
  simp only [Pi.sub_apply, Pi.abs_apply, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_transpose]
  exact ⟨fun h ji ↦ h ji.2 ji.1, fun h i j ↦ h (j, i)⟩

/-- Kronecker-vectorization equivalence between the NSAVE `A * X * B - |C * X * D| = F` and
the NGAVE `(Bᵀ ⊗ₖ A) *ᵥ vec X - |(Dᵀ ⊗ₖ C) *ᵥ vec X| = vec F`. -/
theorem isNSAVESolution_iff_isNGAVESolution_vec {m p : Type*} [Fintype m] [Fintype p]
    (A C : Matrix m m ℝ) (B D : Matrix p p ℝ) (F X : Matrix m p ℝ) :
    IsNSAVESolution A C B D F X ↔
      IsNGAVESolution (Bᵀ ⊗ₖ A) (Dᵀ ⊗ₖ C) F.vec X.vec := by
  rw [isNSAVESolution_iff, isNGAVESolution_iff]
  simp only [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  exact ⟨fun h ji ↦ h ji.2 ji.1, fun h i j ↦ h (j, i)⟩

/-- For a fixed right-hand side `F : Matrix m p ℝ`, unique solvability of the NSAVE
`A * X * B - |C * X * D| = F` is equivalent to unique solvability of the vectorized NGAVE
`(Bᵀ ⊗ₖ A) *ᵥ x - |(Dᵀ ⊗ₖ C) *ᵥ x| = F.vec`. -/
theorem existsUnique_isNSAVESolution_iff_vec {m p : Type*} [Fintype m] [Fintype p]
    (A C : Matrix m m ℝ) (B D : Matrix p p ℝ) (F : Matrix m p ℝ) :
    (∃! X : Matrix m p ℝ, IsNSAVESolution A C B D F X) ↔
      (∃! x : p × m → ℝ, IsNGAVESolution (Bᵀ ⊗ₖ A) (Dᵀ ⊗ₖ C) F.vec x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨X, hX, huniq⟩
    refine ⟨X.vec, (isNSAVESolution_iff_isNGAVESolution_vec A C B D F X).mp hX, fun y hy ↦ ?_⟩
    let Y : Matrix m p ℝ := (Matrix.vecLinearEquiv ℝ m p).symm y
    have hYvec : Y.vec = y := by
      have h := (Matrix.vecLinearEquiv ℝ m p).apply_symm_apply y
      rwa [Matrix.coe_vecLinearEquiv] at h
    rw [← hYvec, ← isNSAVESolution_iff_isNGAVESolution_vec] at hy
    rw [← hYvec, huniq Y hy]
  · rintro ⟨x, hx, huniq⟩
    let X : Matrix m p ℝ := (Matrix.vecLinearEquiv ℝ m p).symm x
    have hXvec : X.vec = x := by
      have h := (Matrix.vecLinearEquiv ℝ m p).apply_symm_apply x
      rwa [Matrix.coe_vecLinearEquiv] at h
    refine ⟨X, (isNSAVESolution_iff_isNGAVESolution_vec A C B D F X).mpr (hXvec ▸ hx),
      fun Y hY ↦ ?_⟩
    change IsNSAVESolution A C B D F Y at hY
    rw [isNSAVESolution_iff_isNGAVESolution_vec] at hY
    exact Matrix.vec_inj.mp ((huniq Y.vec hY).trans hXvec.symm)

/-- Unique solvability of `A * X * B - |C * X * D| = F` for all `F : Matrix m p ℝ` is
equivalent to unique solvability of `(Bᵀ ⊗ₖ A) *ᵥ x - |(Dᵀ ⊗ₖ C) *ᵥ x| = f` for all
`f : p × m → ℝ`. -/
theorem forall_existsUnique_isNSAVESolution_iff {m p : Type*} [Fintype m] [Fintype p]
    (A C : Matrix m m ℝ) (B D : Matrix p p ℝ) :
    (∀ F : Matrix m p ℝ, ∃! X : Matrix m p ℝ, IsNSAVESolution A C B D F X) ↔
      (∀ f : p × m → ℝ, ∃! x : p × m → ℝ, IsNGAVESolution (Bᵀ ⊗ₖ A) (Dᵀ ⊗ₖ C) f x) := by
  refine ⟨fun h f ↦ ?_, fun h F ↦ (existsUnique_isNSAVESolution_iff_vec A C B D F).mpr (h F.vec)⟩
  let F : Matrix m p ℝ := (Matrix.vecLinearEquiv ℝ m p).symm f
  have hF : F.vec = f := by
    have h := (Matrix.vecLinearEquiv ℝ m p).apply_symm_apply f
    rwa [Matrix.coe_vecLinearEquiv] at h
  rw [← hF, ← existsUnique_isNSAVESolution_iff_vec]
  exact h F

end Equations

/-! ### 2. The row `W`-property and its P-matrix and diagonal-scaling equivalences -/

section RowWProperty

/-- A pair `(M₁, M₂)` of square real matrices has the **row `W`-property** if `(M₁ᵀ, M₂ᵀ)` has
the column `W`-property `Matrix.HasWProperty`. -/
@[expose]
def HasRowWProperty {ι : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : Matrix ι ι ℝ) : Prop :=
  Matrix.HasWProperty M₁ᵀ M₂ᵀ

/-- Definitional expansion of `HasRowWProperty`. -/
theorem hasRowWProperty_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : Matrix ι ι ℝ) :
    HasRowWProperty M₁ M₂ ↔ Matrix.HasWProperty M₁ᵀ M₂ᵀ :=
  Iff.rfl

/-- Symmetry of the row `W`-property in its two matrix arguments. -/
theorem hasRowWProperty_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : Matrix ι ι ℝ) :
    HasRowWProperty M₁ M₂ ↔ HasRowWProperty M₂ M₁ :=
  Matrix.hasWProperty_symm M₁ᵀ M₂ᵀ

/-- Sznajder–Gowda characterization of `HasRowWProperty M₁ M₂`: all `2 ^ |ι|` row-representative
matrices formed by choosing row `i` from either `M₁` or `M₂` have strictly positive determinants,
or all have strictly negative determinants. -/
theorem hasRowWProperty_iff_forall_rowRepresentative_det_same_sign {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M₁ M₂ : Matrix ι ι ℝ) :
    HasRowWProperty M₁ M₂ ↔
      (∀ s : Finset ι, 0 < (Matrix.of fun i j ↦ if i ∈ s then M₂ i j else M₁ i j).det) ∨
      (∀ s : Finset ι, (Matrix.of fun i j ↦ if i ∈ s then M₂ i j else M₁ i j).det < 0) := by
  have hrep : ∀ s : Finset ι,
      (Matrix.of fun i j ↦ if i ∈ s then M₂ i j else M₁ i j).det =
        (Matrix.columnRep M₂ᵀ M₁ᵀ s).det := fun s ↦ by
    rw [← Matrix.det_transpose, Matrix.columnRep_def]
    congr 1
  rw [hasRowWProperty_def, Matrix.hasWProperty_symm M₁ᵀ M₂ᵀ, Matrix.hasWProperty_iff]
  simp_rw [hrep]

/-- Characterization of `HasRowWProperty M₁ M₂` via nonsingularity of all positive-diagonal
combinations `diagonal f₁ * M₁ + diagonal f₂ * M₂` with `f₁, f₂ ≥ 0` and `f₁ + f₂ > 0`. -/
theorem hasRowWProperty_iff_forall_nonneg_diagonal_det_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M₁ M₂ : Matrix ι ι ℝ) :
    HasRowWProperty M₁ M₂ ↔
      ∀ f₁ f₂ : ι → ℝ, (∀ i, 0 ≤ f₁ i) → (∀ i, 0 ≤ f₂ i) → (∀ i, 0 < f₁ i + f₂ i) →
        (diagonal f₁ * M₁ + diagonal f₂ * M₂).det ≠ 0 := by
  have hconv : ∀ θ : ι → ℝ, (Matrix.convexComboCols M₁ᵀ M₂ᵀ θ).det =
      (diagonal θ * M₁ + diagonal (fun i ↦ 1 - θ i) * M₂).det := fun θ ↦ by
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    simp [Matrix.convexComboCols_apply]
  rw [hasRowWProperty_def, Matrix.hasWProperty_iff_forall_det_convexComboCols_ne_zero M₁ᵀ M₂ᵀ]
  simp_rw [hconv]
  refine ⟨fun h f₁ f₂ hf₁ hf₂ hf12 ↦ ?_, fun h θ hθ ↦
    h θ (fun i ↦ 1 - θ i) (fun i ↦ (hθ i).1) (fun i ↦ sub_nonneg.mpr (hθ i).2)
      (fun i ↦ by linarith)⟩
  let θ : ι → ℝ := fun i ↦ f₁ i / (f₁ i + f₂ i)
  have hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨div_nonneg (hf₁ i) (hf12 i).le, (div_le_one (hf12 i)).mpr (by linarith [hf₂ i])⟩
  have hfac : diagonal f₁ * M₁ + diagonal f₂ * M₂ =
      diagonal (fun i ↦ f₁ i + f₂ i) *
        (diagonal θ * M₁ + diagonal (fun i ↦ 1 - θ i) * M₂) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_mul]
    have h1 : (f₁ i + f₂ i) * θ i = f₁ i := mul_div_cancel₀ (f₁ i) (hf12 i).ne'
    have h2 : (f₁ i + f₂ i) * (1 - θ i) = f₂ i := by
      dsimp only [θ]
      field_simp [(hf12 i).ne']
      ring
    calc f₁ i * M₁ i j + f₂ i * M₂ i j
        = ((f₁ i + f₂ i) * θ i) * M₁ i j + ((f₁ i + f₂ i) * (1 - θ i)) * M₂ i j := by
          rw [h1, h2]
      _ = (f₁ i + f₂ i) * (θ i * M₁ i j + (1 - θ i) * M₂ i j) := by ring
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hf12 i).ne') (h θ hθ)

/-- Unfolding characterization of `HasRowWProperty`. -/
@[simp, grind =]
theorem hasRowWProperty_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (M₁ M₂ : Matrix ι ι ℝ) :
    HasRowWProperty M₁ M₂ ↔
      ∀ x : ι → ℝ, x ≠ 0 → ∃ i : ι, 0 < (M₁ *ᵥ x) i * (M₂ *ᵥ x) i := by
  rw [hasRowWProperty_iff_forall_nonneg_diagonal_det_ne_zero]
  refine ⟨fun h x hx0 ↦ ?_, fun h f₁ f₂ hf₁ hf₂ hf12 hdet ↦ ?_⟩
  · by_contra hno
    push Not at hno
    let f₁ : ι → ℝ := fun i ↦
      |(M₂ *ᵥ x) i| + if (M₁ *ᵥ x) i = 0 ∧ (M₂ *ᵥ x) i = 0 then 1 else 0
    let f₂ : ι → ℝ := fun i ↦ |(M₁ *ᵥ x) i|
    have hf₁ : ∀ i, 0 ≤ f₁ i := fun i ↦ by dsimp only [f₁]; split_ifs <;> positivity
    have hf₂ : ∀ i, 0 ≤ f₂ i := fun i ↦ abs_nonneg _
    have hf12 : ∀ i, 0 < f₁ i + f₂ i := fun i ↦ by
      dsimp only [f₁, f₂]
      split_ifs with h0
      · linarith [abs_nonneg ((M₂ *ᵥ x) i), abs_nonneg ((M₁ *ᵥ x) i)]
      · rw [not_and_or] at h0
        rcases h0 with h1 | h2
        · linarith [abs_pos.mpr h1, abs_nonneg ((M₂ *ᵥ x) i)]
        · linarith [abs_pos.mpr h2, abs_nonneg ((M₁ *ᵥ x) i)]
    have hmul : (diagonal f₁ * M₁ + diagonal f₂ * M₂) *ᵥ x = 0 := by
      ext i
      have h1 : (diagonal f₁ * M₁) *ᵥ x = diagonal f₁ *ᵥ (M₁ *ᵥ x) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      have h2 : (diagonal f₂ * M₂) *ᵥ x = diagonal f₂ *ᵥ (M₂ *ᵥ x) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      rw [Matrix.add_mulVec, h1, h2, Pi.zero_apply, Pi.add_apply,
        Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
      dsimp only [f₁, f₂]
      split_ifs with h0
      · simp [h0.1, h0.2]
      · rw [add_zero]
        have hxi := hno i
        rcases le_total ((M₁ *ᵥ x) i) 0 with ha | ha <;>
          rcases le_total ((M₂ *ᵥ x) i) 0 with hb | hb
        · rw [abs_of_nonpos ha, abs_of_nonpos hb]
          nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hb]
        · rw [abs_of_nonpos ha, abs_of_nonneg hb]; ring
        · rw [abs_of_nonneg ha, abs_of_nonpos hb]; ring
        · rw [abs_of_nonneg ha, abs_of_nonneg hb]
          nlinarith [mul_nonneg ha hb]
    exact h f₁ f₂ hf₁ hf₂ hf12 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx0, hmul⟩)
  · obtain ⟨x, hx0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨i, hi⟩ := h x hx0
    have hrow : f₁ i * (M₁ *ᵥ x) i + f₂ i * (M₂ *ᵥ x) i = 0 := by
      have hi0 := congrFun hker i
      have h1 : (diagonal f₁ * M₁) *ᵥ x = diagonal f₁ *ᵥ (M₁ *ᵥ x) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      have h2 : (diagonal f₂ * M₂) *ᵥ x = diagonal f₂ *ᵥ (M₂ *ᵥ x) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      rw [Matrix.add_mulVec, h1, h2, Pi.zero_apply, Pi.add_apply,
        Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at hi0
      exact hi0
    have hmul : f₁ i * ((M₁ *ᵥ x) i * (M₁ *ᵥ x) i) +
        f₂ i * ((M₁ *ᵥ x) i * (M₂ *ᵥ x) i) = 0 := by
      linear_combination (M₁ *ᵥ x) i * hrow
    have ha2 : 0 < (M₁ *ᵥ x) i * (M₁ *ᵥ x) i :=
      mul_self_pos.mpr (left_ne_zero_of_mul hi.ne')
    rcases lt_trichotomy (f₁ i) 0 with h1 | h1 | h1
    · linarith [hf₁ i]
    · have h2 : 0 < f₂ i := by linarith [hf12 i]
      rw [h1, zero_mul, zero_add] at hmul
      linarith [mul_pos h2 hi]
    · linarith [mul_pos h1 ha2, mul_nonneg (hf₂ i) hi.le]

/-- Characterization of `HasRowWProperty M₁ M₂` via nonsingularity of `M₁` and the P-matrix
property of `M₂ * M₁⁻¹`. -/
theorem hasRowWProperty_iff_isUnit_and_isPMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₁ M₂ : Matrix ι ι ℝ) :
    HasRowWProperty M₁ M₂ ↔ IsUnit M₁ ∧ (M₂ * M₁⁻¹).IsPMatrix := by
  rw [hasRowWProperty_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hM₁, hP⟩ ↦ ?_⟩
  · have hinj : Function.Injective M₁.mulVec := by
      intro x y hxy
      by_contra hne
      have hsub : M₁ *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      obtain ⟨i, hi⟩ := h (x - y) (sub_ne_zero.mpr hne)
      rw [hsub, Pi.zero_apply, zero_mul] at hi
      exact lt_irrefl 0 hi
    have hM₁ : IsUnit M₁ := Matrix.mulVec_injective_iff_isUnit.mp hinj
    have hdet : IsUnit M₁.det := (Matrix.isUnit_iff_isUnit_det M₁).mp hM₁
    refine ⟨hM₁, Matrix.isPMatrix_of_forall_exists_mul_mulVec_pos fun y hy ↦ ?_⟩
    let x : ι → ℝ := M₁⁻¹ *ᵥ y
    have hMx : M₁ *ᵥ x = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₁ hdet, Matrix.one_mulVec]
    have hx : x ≠ 0 := fun hx0 ↦ hy (by simpa [hx0] using hMx.symm)
    obtain ⟨i, hi⟩ := h x hx
    refine ⟨i, ?_⟩
    rwa [hMx, Matrix.mulVec_mulVec] at hi
  · have hdet : IsUnit M₁.det := (Matrix.isUnit_iff_isUnit_det M₁).mp hM₁
    intro x hx
    let y : ι → ℝ := M₁ *ᵥ x
    have hy : y ≠ 0 := fun hy0 ↦ hx <| by
      have h1 : M₁⁻¹ *ᵥ y = x := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₁ hdet, Matrix.one_mulVec]
      simpa [hy0] using h1.symm
    obtain ⟨i, hi⟩ := hP.exists_mul_mulVec_pos hy
    refine ⟨i, ?_⟩
    have hM2 : (M₂ * M₁⁻¹) *ᵥ y = M₂ *ᵥ x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul M₁ hdet,
        Matrix.mul_one]
    simpa [y, hM2] using hi

end RowWProperty

/-! ### 3. Kronecker spectral-radius and singular-value bridges -/

section KroneckerSpectralAndSingular

/-- Entrywise modulus distributes over the Kronecker product. -/
theorem entrywiseAbs_kronecker {l m n p R : Type*} [SeminormedRing R] [NormMulClass R]
    (A : Matrix l m R) (B : Matrix n p R) :
    (A ⊗ₖ B).entrywiseAbs = A.entrywiseAbs ⊗ₖ B.entrywiseAbs := by
  ext ⟨i, k⟩ ⟨j, r⟩
  simp [Matrix.entrywiseAbs_apply, norm_mul]

/-- Negating a real square matrix preserves its Perron root (spectral radius). -/
theorem perronRoot_neg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    perronRoot (-M) = perronRoot M := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  refine le_antisymm ?_ ?_ <;>
  · refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius _) (tendsto_gelfandRadius _) ?_
    filter_upwards [eventually_ne_atTop 0] with k _
    have hneg : (-M).map Complex.ofReal = -(M.map Complex.ofReal) := by ext i j; simp
    have hpow : ∀ n : ℕ, (-(M.map Complex.ofReal)) ^ n =
        (-1 : ℂ) ^ n • ((M.map Complex.ofReal) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, ih, smul_mul_assoc, mul_neg, smul_neg, ← neg_smul, mul_neg_one,
          ← pow_succ]
    have hnorm : ‖((-M).map Complex.ofReal) ^ k‖ = ‖(M.map Complex.ofReal) ^ k‖ := by
      rw [hneg, hpow k, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [hnorm]

/-- Reindexing a square real matrix by an equivalence preserves all Euclidean singular values. -/
theorem singularValues_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (toEuclideanLin (A.submatrix e e)).singularValues = (toEuclideanLin A).singularValues := by
  ext i
  refine le_antisymm
    (Matrix.singularValues_submatrix_le A e.injective e.injective i) ?_
  have h := Matrix.le_singularValues_submatrix A e.injective e.injective i
  simpa [Fintype.card_congr e] using h

/-- The Perron root (real spectral radius) of `M : Matrix ι ι ℝ` is bounded above by its
largest Euclidean singular value `σ₀(M)`. -/
theorem perronRoot_le_singularValues_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    perronRoot M ≤ (toEuclideanLin M).singularValues 0 := by
  rw [Matrix.singularValues_zero_eq_l2OpNorm, ← Matrix.cstar_norm_def]
  exact Matrix.perronRoot_le_l2OpNorm M

private lemma sup_rowSum_kronecker_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    ((Finset.univ.sup fun r : ι × κ ↦ ∑ c : ι × κ, ‖(X ⊗ₖ Y) r c‖₊ : ℝ≥0) : ℝ) ≤
      ((Finset.univ.sup fun r : ι ↦ ∑ a : ι, ‖X r a‖₊ : ℝ≥0) : ℝ) *
        ((Finset.univ.sup fun s : κ ↦ ∑ b : κ, ‖Y s b‖₊ : ℝ≥0) : ℝ) := by
  rw [← NNReal.coe_mul, NNReal.coe_le_coe]
  refine Finset.sup_le fun ⟨i, j⟩ _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_mul]
  simp only [Matrix.kronecker_apply, Fintype.sum_prod_type, nnNorm_mul, NNReal.coe_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  have hi_nn : (∑ a : ι, ‖X i a‖₊) ≤
      Finset.univ.sup fun r : ι ↦ ∑ a : ι, ‖X r a‖₊ :=
    Finset.le_sup (f := fun r : ι ↦ ∑ a : ι, ‖X r a‖₊) (Finset.mem_univ i)
  have hj_nn : (∑ b : κ, ‖Y j b‖₊) ≤
      Finset.univ.sup fun s : κ ↦ ∑ b : κ, ‖Y s b‖₊ :=
    Finset.le_sup (f := fun s : κ ↦ ∑ b : κ, ‖Y s b‖₊) (Finset.mem_univ j)
  have hi : (∑ a : ι, ‖X i a‖) ≤
      ↑(Finset.univ.sup fun r : ι ↦ ∑ a : ι, ‖X r a‖₊) := by
    simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr hi_nn
  have hj : (∑ b : κ, ‖Y j b‖) ≤
      ↑(Finset.univ.sup fun s : κ ↦ ∑ b : κ, ‖Y s b‖₊) := by
    simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr hj_nn
  exact mul_le_mul hi hj (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (NNReal.coe_nonneg _)

/-- Submultiplicativity of the Perron root (spectral radius) under Kronecker products:
`perronRoot (A ⊗ₖ B) ≤ perronRoot A * perronRoot B`. -/
theorem perronRoot_kronecker_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    perronRoot (A ⊗ₖ B) ≤ perronRoot A * perronRoot B := by
  classical
  let _ : NormedRing (Matrix (ι × κ) (ι × κ) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedRing (Matrix κ κ ℂ) := Matrix.linftyOpNormedRing
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  refine le_of_tendsto_of_tendsto (tendsto_gelfandRadius _)
    ((tendsto_gelfandRadius _).mul (tendsto_gelfandRadius _)) ?_
  filter_upwards [eventually_ne_atTop 0] with k _
  rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by positivity)
  let Ac : Matrix ι ι ℂ := A.map Complex.ofReal
  let Bc : Matrix κ κ ℂ := B.map Complex.ofReal
  have hmap : (A ⊗ₖ B).map Complex.ofReal = Ac ⊗ₖ Bc := by
    ext ⟨i, j⟩ ⟨a, b⟩; simp [Ac, Bc]
  have hpow : ∀ n : ℕ, (Ac ⊗ₖ Bc) ^ n = (Ac ^ n) ⊗ₖ (Bc ^ n) := by
    intro n
    induction n with
    | zero =>
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
    | succ n ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul (Ac ^ n) Ac (Bc ^ n) Bc]
  rw [hmap, hpow k, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  exact sup_rowSum_kronecker_le _ _

private lemma unitaryGroup_kronecker_mem {m p : ℕ}
    (U : unitaryGroup (Fin m) ℝ) (V : unitaryGroup (Fin p) ℝ) :
    (U : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (V : Matrix (Fin p) (Fin p) ℝ) ∈
      unitaryGroup (Fin m × Fin p) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
    Unitary.mul_star_self_of_mem U.2, Unitary.mul_star_self_of_mem V.2, Matrix.one_kronecker_one]

private lemma singularValues_zero_kronecker_le_fin {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin p) (Fin p) ℝ) :
    (toEuclideanLin (A ⊗ₖ B)).singularValues 0 ≤
      (toEuclideanLin A).singularValues 0 * (toEuclideanLin B).singularValues 0 := by
  rw [Matrix.singularValues_zero_eq_l2OpNorm]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (LinearMap.singularValues_nonneg _ 0) (LinearMap.singularValues_nonneg _ 0))
    fun x ↦ ?_
  obtain ⟨UA, VA, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  obtain ⟨UB, VB, hB⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary B
  let U : unitaryGroup (Fin m × Fin p) ℝ := ⟨_, unitaryGroup_kronecker_mem UA UB⟩
  let V : unitaryGroup (Fin m × Fin p) ℝ := ⟨_, unitaryGroup_kronecker_mem VA VB⟩
  let DA : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun i ↦ (toEuclideanLin A).singularValues i
  let DB : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.diagonal fun j ↦ (toEuclideanLin B).singularValues j
  let D : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ :=
    Matrix.diagonal fun ij ↦
      (toEuclideanLin A).singularValues ij.1 * (toEuclideanLin B).singularValues ij.2
  have hD : DA ⊗ₖ DB = D := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [DA, DB, D, hi, hj, Prod.ext_iff]
  have hA' : A = (UA.1 * DA) * VA.1 := hA
  have hB' : B = (UB.1 * DB) * VB.1 := hB
  have hAB : A ⊗ₖ B = (U : Matrix _ _ ℝ) * D * (V : Matrix _ _ ℝ) := by
    conv_lhs => rw [hA', hB']
    rw [Matrix.mul_kronecker_mul (UA.1 * DA) VA.1 (UB.1 * DB) VB.1,
      Matrix.mul_kronecker_mul UA.1 DA UB.1 DB, hD]
  have hU_norm : ∀ z : EuclideanSpace ℝ (Fin m × Fin p), ‖U.1.toEuclideanLin z‖ = ‖z‖ :=
    fun z ↦ ContinuousLinearMap.norm_map_of_mem_unitary
      (Unitary.map_mem (toEuclideanCLM (𝕜 := ℝ)) U.property) z
  have hV_norm : ∀ z : EuclideanSpace ℝ (Fin m × Fin p), ‖V.1.toEuclideanLin z‖ = ‖z‖ :=
    fun z ↦ ContinuousLinearMap.norm_map_of_mem_unitary
      (Unitary.map_mem (toEuclideanCLM (𝕜 := ℝ)) V.property) z
  have hABx : toEuclideanCLM (n := Fin m × Fin p) (𝕜 := ℝ) (A ⊗ₖ B) x =
      U.1.toEuclideanLin (D.toEuclideanLin (V.1.toEuclideanLin x)) := by
    change (A ⊗ₖ B).toEuclideanLin x = _
    rw [hAB]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hABx, hU_norm, ← hV_norm x]
  set z := V.1.toEuclideanLin x
  set σA0 := (toEuclideanLin A).singularValues 0
  set σB0 := (toEuclideanLin B).singularValues 0
  have hσA0 : 0 ≤ σA0 := LinearMap.singularValues_nonneg _ 0
  have hσB0 : 0 ≤ σB0 := LinearMap.singularValues_nonneg _ 0
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun ij _ ↦ ?_
  have hDz : (D.toEuclideanLin z).ofLp ij =
      ((toEuclideanLin A).singularValues ij.1 * (toEuclideanLin B).singularValues ij.2) *
        z.ofLp ij := by
    simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [hDz, norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : ‖(toEuclideanLin A).singularValues ij.1‖ ≤ σA0 := by
    rw [Real.norm_of_nonneg (LinearMap.singularValues_nonneg _ _)]
    exact (toEuclideanLin A).singularValues_antitone (Nat.zero_le _)
  have h2 : ‖(toEuclideanLin B).singularValues ij.2‖ ≤ σB0 := by
    rw [Real.norm_of_nonneg (LinearMap.singularValues_nonneg _ _)]
    exact (toEuclideanLin B).singularValues_antitone (Nat.zero_le _)
  have h12 : ‖(toEuclideanLin A).singularValues ij.1 *
      (toEuclideanLin B).singularValues ij.2‖ ≤ σA0 * σB0 := by
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) hσA0
  rw [sq, sq]
  exact mul_le_mul h12 h12 (norm_nonneg _) (mul_nonneg hσA0 hσB0)

/-- Largest singular value submultiplicativity for Kronecker products of square real matrices:
`σ₀(A ⊗ₖ B) ≤ σ₀(A) * σ₀(B)`. -/
theorem singularValues_zero_kronecker_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    (toEuclideanLin (A ⊗ₖ B)).singularValues 0 ≤
      (toEuclideanLin A).singularValues 0 * (toEuclideanLin B).singularValues 0 := by
  let eι := (Fintype.equivFin ι).symm
  let eκ := (Fintype.equivFin κ).symm
  have hsub : (A.submatrix eι eι) ⊗ₖ (B.submatrix eκ eκ) =
      (A ⊗ₖ B).submatrix (Equiv.prodCongr eι eκ) (Equiv.prodCongr eι eκ) := by
    ext ⟨i, k⟩ ⟨j, r⟩; rfl
  have h := singularValues_zero_kronecker_le_fin (A.submatrix eι eι) (B.submatrix eκ eκ)
  rwa [hsub, singularValues_submatrix_equiv (A ⊗ₖ B) (Equiv.prodCongr eι eκ),
    singularValues_submatrix_equiv A eι, singularValues_submatrix_equiv B eκ] at h

/-- Smallest singular value supermultiplicativity for Kronecker products of nonempty square real
matrices: `σ_{m-1}(A) * σ_{p-1}(B) ≤ σ_{mp-1}(A ⊗ₖ B)`. -/
theorem le_singularValues_last_kronecker {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin p) (Fin p) ℝ) :
    (toEuclideanLin A).singularValues (m - 1) * (toEuclideanLin B).singularValues (p - 1) ≤
      (toEuclideanLin (A ⊗ₖ B)).singularValues (m * p - 1) := by
  have hmp : m * p - 1 < Fintype.card (Fin m × Fin p) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.sub_lt (Nat.mul_pos hm hp) zero_lt_one
  refine Matrix.le_singularValues_of_mul_norm_le ?_ hmp
  obtain ⟨UA, VA, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  obtain ⟨UB, VB, hB⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary B
  let U : unitaryGroup (Fin m × Fin p) ℝ := ⟨_, unitaryGroup_kronecker_mem UA UB⟩
  let V : unitaryGroup (Fin m × Fin p) ℝ := ⟨_, unitaryGroup_kronecker_mem VA VB⟩
  let DA : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun i ↦ (toEuclideanLin A).singularValues i
  let DB : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.diagonal fun j ↦ (toEuclideanLin B).singularValues j
  let D : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ :=
    Matrix.diagonal fun ij ↦
      (toEuclideanLin A).singularValues ij.1 * (toEuclideanLin B).singularValues ij.2
  have hD : DA ⊗ₖ DB = D := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [DA, DB, D, hi, hj, Prod.ext_iff]
  have hA' : A = (UA.1 * DA) * VA.1 := hA
  have hB' : B = (UB.1 * DB) * VB.1 := hB
  have hAB : A ⊗ₖ B = (U : Matrix _ _ ℝ) * D * (V : Matrix _ _ ℝ) := by
    conv_lhs => rw [hA', hB']
    rw [Matrix.mul_kronecker_mul (UA.1 * DA) VA.1 (UB.1 * DB) VB.1,
      Matrix.mul_kronecker_mul UA.1 DA UB.1 DB, hD]
  have hU_norm : ∀ z : EuclideanSpace ℝ (Fin m × Fin p), ‖U.1.toEuclideanLin z‖ = ‖z‖ :=
    fun z ↦ ContinuousLinearMap.norm_map_of_mem_unitary
      (Unitary.map_mem (toEuclideanCLM (𝕜 := ℝ)) U.property) z
  have hV_norm : ∀ z : EuclideanSpace ℝ (Fin m × Fin p), ‖V.1.toEuclideanLin z‖ = ‖z‖ :=
    fun z ↦ ContinuousLinearMap.norm_map_of_mem_unitary
      (Unitary.map_mem (toEuclideanCLM (𝕜 := ℝ)) V.property) z
  intro v
  have hv_eq : (A ⊗ₖ B).toEuclideanLin v =
      U.1.toEuclideanLin (D.toEuclideanLin (V.1.toEuclideanLin v)) := by
    rw [hAB]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hv_eq, hU_norm, ← hV_norm v]
  set z := V.1.toEuclideanLin v
  set c := (toEuclideanLin A).singularValues (m - 1) * (toEuclideanLin B).singularValues (p - 1)
  have hc : 0 ≤ c := mul_nonneg (LinearMap.singularValues_nonneg _ _)
    (LinearMap.singularValues_nonneg _ _)
  rw [← sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _), mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun ij _ ↦ ?_
  have hDz : (D.toEuclideanLin z).ofLp ij =
      ((toEuclideanLin A).singularValues ij.1 * (toEuclideanLin B).singularValues ij.2) *
        z.ofLp ij := by
    simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hcpow : (toEuclideanLin A).singularValues (m - 1) ^ 2 *
      (toEuclideanLin B).singularValues (p - 1) ^ 2 = c ^ 2 := (mul_pow _ _ 2).symm
  rw [hDz, norm_mul, mul_pow, mul_pow, hcpow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖z.ofLp ij‖)
  have hij1 : ij.1.val ≤ m - 1 := by omega
  have hij2 : ij.2.val ≤ p - 1 := by omega
  have h1 : (toEuclideanLin A).singularValues (m - 1) ≤
      (toEuclideanLin A).singularValues ij.1.val :=
    (toEuclideanLin A).singularValues_antitone hij1
  have h2 : (toEuclideanLin B).singularValues (p - 1) ≤
      (toEuclideanLin B).singularValues ij.2.val :=
    (toEuclideanLin B).singularValues_antitone hij2
  have h12 : c ≤ ‖(toEuclideanLin A).singularValues ij.1 *
      (toEuclideanLin B).singularValues ij.2‖ := by
    rw [norm_mul, Real.norm_of_nonneg (LinearMap.singularValues_nonneg _ _),
      Real.norm_of_nonneg (LinearMap.singularValues_nonneg _ _)]
    exact mul_le_mul h1 h2 (LinearMap.singularValues_nonneg _ _)
      (LinearMap.singularValues_nonneg _ _)
  rw [sq, sq]
  exact mul_le_mul h12 h12 hc (norm_nonneg _)

/-- Left multiplication by `1 - 2 • diagonal D` with `D i ∈ [0, 1]` does not increase any
Euclidean singular value of `B`. -/
theorem singularValues_one_sub_two_smul_diagonal_mul_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {D : ι → ℝ} (hD : ∀ i, D i ∈ Set.Icc (0 : ℝ) 1)
    (B : Matrix ι κ ℝ) (k : ℕ) :
    (toEuclideanLin ((1 - (2 : ℝ) • diagonal D) * B)).singularValues k ≤
      (toEuclideanLin B).singularValues k := by
  have hcomp : toEuclideanLin ((1 - (2 : ℝ) • diagonal D) * B) =
      toEuclideanLin (1 - (2 : ℝ) • diagonal D) ∘ₗ toEuclideanLin B := by
    ext v i
    simp [Matrix.toLpLin_mul_same]
  rw [hcomp]
  refine (LinearMap.singularValues_comp_le _ _ (c := 1) (fun y ↦ ?_) k).trans_eq (one_mul _)
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hyi : (toEuclideanLin (1 - (2 : ℝ) • diagonal D) y).ofLp i = (1 - 2 * D i) * y.ofLp i := by
    simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hyi, norm_mul, mul_pow]
  have habs : |1 - 2 * D i| ≤ 1 := abs_le.mpr ⟨by linarith [(hD i).2], by linarith [(hD i).1]⟩
  have hsq : ‖1 - 2 * D i‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq]
    nlinarith [abs_nonneg (1 - 2 * D i)]
  exact mul_le_of_le_one_left (sq_nonneg _) hsq

end KroneckerSpectralAndSingular

end Papers.arxiv_2101_12575
